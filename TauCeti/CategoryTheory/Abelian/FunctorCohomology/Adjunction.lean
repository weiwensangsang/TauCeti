/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison

/-!
# Adjunction invariance of functor cohomology

Let `adj : L ⊣ U` with `L : C' ⥤ C`, `U : C ⥤ C'`, `N : C' ⥤ AddCommGrpCat`, and
`F : C ⥤ AddCommGrpCat`. The counit and unit induce `adjCounit adj F : U ⋙ L ⋙ F ⟶ F` and
`adjUnit adj N : N ⟶ L ⋙ U ⋙ N`. By `extComparison_extComparison`,
`extComparison_whiskerRight_comp`, and the triangle identities, the induced comparison maps between
`Extⁿ(N, L ⋙ F)` and `Extⁿ(U ⋙ N, F)` are mutually inverse (`extComparison_adj_left_inv`,
`extComparison_adj_right_inv`), giving a natural equivalence `extAdjEquiv adj` and transferring
bijectivity of comparison maps across `L ⊣ U`.

## Main definitions

* `CategoryTheory.Functor.adjCounit`, `CategoryTheory.Functor.adjUnit`: counit and unit maps.
* `CategoryTheory.Functor.extAdjEquiv`: `Extⁿ(N, L ⋙ F) ≃+ Extⁿ(U ⋙ N, F)` from `L ⊣ U`.

## Main results

* `CategoryTheory.Functor.adjCounit_app`, `CategoryTheory.Functor.adjUnit_app`: component formulas.
* `CategoryTheory.Functor.extComparison_adj_left_inv`,
  `CategoryTheory.Functor.extComparison_adj_right_inv`, `CategoryTheory.Functor.extAdjEquiv_apply`,
  `CategoryTheory.Functor.extAdjEquiv_symm_apply`: inverse identities and evaluation.
* `CategoryTheory.Functor.bijective_extComparison_of_adj`,
  `CategoryTheory.Functor.extAdjEquiv_mk₀_comp`, `CategoryTheory.Functor.extAdjEquiv_comp_mk₀`:
  bijectivity and naturality in `N` and `F`.
* `CategoryTheory.Functor.extComparison_comp_counit`,
  `CategoryTheory.Functor.bijective_extComparison_counit_iff`,
  `CategoryTheory.Functor.bijective_extComparison_unit_iff`: counit/unit transfer across `L ⊣ U`.

## References

* [ShortProof]: `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/Cohomology/Etale/BijectiveComparisons.lean` (`New.Variety.Comparison.isBijective_of_adj`)
  and `src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` (`New.Variety.counitCoeff`,
  `New.Variety.coeffCompBijective_counitCoeff`). Generalized here from free abelian group functors
  to arbitrary `N : C' ⥤ AddCommGrpCat` via the triangle identities for `extComparison`.
-/

public section

open CategoryTheory Abelian

universe t t' t'' w v u v' u' v'' u''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {C'' : Type u''} [Category.{v''} C''] {L : C' ⥤ C} {U : C ⥤ C'} (adj : L ⊣ U)

/-- The natural transformation `U ⋙ L ⋙ F ⟶ F` with components `F.map (adj.counit.app Y)`. -/
def adjCounit (F : C ⥤ AddCommGrpCat.{w}) : U ⋙ L ⋙ F ⟶ F where
  app Y := F.map (adj.counit.app Y)
  naturality _ _ f := by
    rw [comp_map, comp_map, ← F.map_comp, ← F.map_comp]
    exact congrArg F.map (adj.counit.naturality f)

@[simp]
lemma adjCounit_app (F : C ⥤ AddCommGrpCat.{w}) (Y : C) :
    (adjCounit adj F).app Y = F.map (adj.counit.app Y) := (rfl)

/-- The natural transformation `N ⟶ L ⋙ U ⋙ N` with components `N.map (adj.unit.app X)`. -/
def adjUnit (N : C' ⥤ AddCommGrpCat.{w}) : N ⟶ L ⋙ U ⋙ N where
  app X := N.map (adj.unit.app X)
  naturality _ _ f := by
    rw [comp_map, comp_map, ← N.map_comp, ← N.map_comp]
    exact congrArg N.map (adj.unit.naturality f)

@[simp]
lemma adjUnit_app (N : C' ⥤ AddCommGrpCat.{w}) (X : C') :
    (adjUnit adj N).app X = N.map (adj.unit.app X) := (rfl)

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  [HasExt.{t''} (C'' ⥤ AddCommGrpCat.{w})]
  {N M : C' ⥤ AddCommGrpCat.{w}} {F G : C ⥤ AddCommGrpCat.{w}} {n : ℕ}

/-- Restricting along `U` with the counit, followed by `L` with the unit, is the identity. -/
lemma extComparison_adj_left_inv (x : Ext.{t'} N (L ⋙ F) n) :
    extComparison L (𝟙 (L ⋙ F)) (adjUnit adj N) n
      (extComparison U (adjCounit adj F) (𝟙 (U ⋙ N)) n x) = x := by
  have hunit : (𝟙 N : N ⟶ 𝟭 C' ⋙ N) ≫ whiskerRight adj.unit N = adjUnit adj N := by
    ext X; simp
  have htri : whiskerRight adj.unit (L ⋙ F) ≫ L.whiskerLeft (adjCounit adj F) =
      (𝟙 (L ⋙ F) : 𝟭 C' ⋙ L ⋙ F ⟶ L ⋙ F) := by ext X; simp [← F.map_comp]
  rw [extComparison_extComparison, Category.comp_id, whiskerLeft_id', Category.comp_id, ← hunit,
    ← extComparison_whiskerRight_comp adj.unit, htri, extComparison_id_apply, Ext.comp_mk₀_id,
    Ext.mk₀_id_comp]

/-- Restricting along `L` with the unit, followed by `U` with the counit, is the identity. -/
lemma extComparison_adj_right_inv (y : Ext.{t} (U ⋙ N) F n) :
    extComparison U (adjCounit adj F) (𝟙 (U ⋙ N)) n
      (extComparison L (𝟙 (L ⋙ F)) (adjUnit adj N) n y) = y := by
  have hcounit : whiskerRight adj.counit F ≫ (𝟙 F : 𝟭 C ⋙ F ⟶ F) = adjCounit adj F := by
    ext Y; simp
  have hid : 𝟙 (U ⋙ L ⋙ F) ≫ adjCounit adj F = adjCounit adj F := Category.id_comp _
  have htri : U.whiskerLeft (adjUnit adj N) ≫ whiskerRight adj.counit (U ⋙ N) =
      (𝟙 (U ⋙ N) : U ⋙ N ⟶ 𝟭 C ⋙ U ⋙ N) := by ext Y; simp [← N.map_comp]
  rw [extComparison_extComparison, whiskerLeft_id', Category.id_comp, hid, ← hcounit,
    extComparison_whiskerRight_comp adj.counit, htri, extComparison_id_apply, Ext.comp_mk₀_id,
    Ext.mk₀_id_comp]

/-- Additive equivalence `Extⁿ(N, L ⋙ F) ≃+ Extⁿ(U ⋙ N, F)` induced by `adj : L ⊣ U`. -/
noncomputable def extAdjEquiv : Ext.{t'} N (L ⋙ F) n ≃+ Ext.{t} (U ⋙ N) F n where
  toFun := extComparison U (adjCounit adj F) (𝟙 (U ⋙ N)) n
  invFun := extComparison L (𝟙 (L ⋙ F)) (adjUnit adj N) n
  left_inv := extComparison_adj_left_inv adj
  right_inv := extComparison_adj_right_inv adj
  map_add' := _root_.map_add _

@[simp]
lemma extAdjEquiv_apply (x : Ext.{t'} N (L ⋙ F) n) :
    extAdjEquiv adj x = extComparison U (adjCounit adj F) (𝟙 (U ⋙ N)) n x := (rfl)

@[simp]
lemma extAdjEquiv_symm_apply (y : Ext.{t} (U ⋙ N) F n) :
    (extAdjEquiv adj).symm y = extComparison L (𝟙 (L ⋙ F)) (adjUnit adj N) n y := (rfl)

/-- The counit comparison `(U, adjCounit adj F)` along `𝟙 (U ⋙ N)` is bijective. -/
lemma bijective_extComparison_of_adj :
    Function.Bijective (extComparison.{t', t} U (adjCounit adj F) (𝟙 (U ⋙ N)) n) :=
  (extAdjEquiv adj).bijective

/-- Naturality of `extAdjEquiv` in the source functor `N`. -/
lemma extAdjEquiv_mk₀_comp (γ : M ⟶ N) (x : Ext.{t'} N (L ⋙ F) n) :
    extAdjEquiv adj ((Ext.mk₀ γ).comp x (zero_add n)) =
      (Ext.mk₀ (U.whiskerLeft γ)).comp (extAdjEquiv adj x) (zero_add n) :=
  (mk₀_comp_extComparison U (adjCounit adj F)
    (by rw [Category.comp_id, Category.id_comp]) x).symm

/-- Naturality of `extAdjEquiv` in the coefficient functor `F`. -/
lemma extAdjEquiv_comp_mk₀ (γ : F ⟶ G) (x : Ext.{t'} N (L ⋙ F) n) :
    extAdjEquiv adj (x.comp (Ext.mk₀ (L.whiskerLeft γ)) (add_zero n)) =
      (extAdjEquiv adj x).comp (Ext.mk₀ γ) (add_zero n) :=
  extComparison_comp_mk₀ U (by ext Y; simp [adjCounit]) _ x

/-- Factoring the counit-transferred comparison map through `extAdjEquiv`. -/
lemma extComparison_comp_counit (φ : C'' ⥤ C) {F'' N'' : C'' ⥤ AddCommGrpCat.{w}}
    (β : φ ⋙ F ⟶ F'') (α : N'' ⟶ φ ⋙ U ⋙ N) (x : Ext.{t'} N (L ⋙ F) n) :
    extComparison (φ ⋙ U) (φ.whiskerLeft (adjCounit adj F) ≫ β) α n x =
      extComparison φ β α n (extAdjEquiv adj x) := by
  rw [extAdjEquiv_apply, extComparison_extComparison, whiskerLeft_id', Category.comp_id]

/-- Transferring bijectivity of a comparison map across `L ⊣ U` via the counit. -/
lemma bijective_extComparison_counit_iff (φ : C'' ⥤ C) {F'' N'' : C'' ⥤ AddCommGrpCat.{w}}
    (β : φ ⋙ F ⟶ F'') (α : N'' ⟶ φ ⋙ U ⋙ N) :
    Function.Bijective (extComparison.{t', t''} (F := L ⋙ F) (φ ⋙ U)
        (φ.whiskerLeft (adjCounit adj F) ≫ β) α n) ↔
      Function.Bijective (extComparison.{t, t''} φ β α n) := by
  have hcomp : ⇑(extComparison.{t', t''} (F := L ⋙ F) (φ ⋙ U)
      (φ.whiskerLeft (adjCounit adj F) ≫ β) α n) =
      extComparison.{t, t''} φ β α n ∘ extAdjEquiv adj :=
    funext (extComparison_comp_counit adj φ β α)
  rw [hcomp]
  exact (extAdjEquiv adj).bijective.of_comp_iff _

/-- Dual transfer of bijectivity across `L ⊣ U` via the unit. -/
lemma bijective_extComparison_unit_iff (ψ : C'' ⥤ C') {F'' N'' : C'' ⥤ AddCommGrpCat.{w}}
    (β : ψ ⋙ L ⋙ F ⟶ F'') (α : N'' ⟶ ψ ⋙ N) :
    Function.Bijective (extComparison.{t, t''} (N := U ⋙ N) (ψ ⋙ L) β
        (α ≫ ψ.whiskerLeft (adjUnit adj N)) n) ↔
      Function.Bijective (extComparison.{t', t''} ψ β α n) := by
  have hid : 𝟙 (ψ ⋙ L ⋙ F) ≫ β = β := Category.id_comp _
  have hcomp : ⇑(extComparison.{t, t''} (N := U ⋙ N) (ψ ⋙ L) β
      (α ≫ ψ.whiskerLeft (adjUnit adj N)) n) =
      extComparison.{t', t''} ψ β α n ∘ (extAdjEquiv adj).symm := funext fun y ↦ by
    rw [Function.comp_apply, extAdjEquiv_symm_apply, extComparison_extComparison, whiskerLeft_id',
      hid]
  rw [hcomp]
  exact (extAdjEquiv adj).symm.bijective.of_comp_iff _

end CategoryTheory.Functor
