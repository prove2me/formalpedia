-- Prove2me | solution 1 for WeilConjectures.Etale.shriekBaseChangePlus_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:22.364158+00:00
-- url     : https://prove2.me/submissions/1fe343a4-9ff3-469d-8b34-9d1bca763d1e

import Mathlib
import Definitions.hex_de.hex_2a.Def_WeilConjectures_Etale_RestrBaseChangePlusShriekCompDefs
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_c5.hex_b9.Thm_WeilConjectures_TraceFormula_Glue_conj_eq_of_unit
import Theorems.hex_2d.hex_80.Thm_WeilConjectures_Homological_derivedSquareIso_unit

attribute [local instance] WeilConjectures.Etale.o3bc5fhSolShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekBaseChangePlus_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Conj

variable {C D : Type*} [Category C] [Category D]

theorem conj_leftAdjointUniq_ofNatIsoRight {F F' : C ⥤ D} {G G' : D ⥤ C} (adj1 : F ⊣ G)
    (adj2 : F' ⊣ G') (e : G' ≅ G) :
    conjugateEquiv adj2 adj1 (adj1.leftAdjointUniq (adj2.ofNatIsoRight e)).hom = e.hom := by
  apply conj_eq_of_unit
  intro c
  rw [Adjunction.unit_leftAdjointUniq_hom_app, unit_ofNatIsoRight_app]

end Conj

end WeilConjectures.TraceFormula.Glue
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting
open WeilConjectures.TraceFormula.Glue (conj_leftAdjointUniq_ofNatIsoRight)

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction

variable {U P U' P' : Scheme.{0}} (j : U ⟶ P) [Etale j]
  (i : P' ⟶ P) (u : U' ⟶ U) (j' : U' ⟶ P') [Etale j']
  (h : IsPullback u j' j i)

set_option backward.isDefEq.respectTransparency.types false in
private theorem shriekCartesian_conjugate_inv :
    conjugateEquiv ((shriekAdj j).comp (adj i)) ((adj u).comp (shriekAdj j'))
      (shriekCartesianIso j i u j' h).inv =
    (restrCartesianPushforwardIso j i u j' h).hom := by
  let a := (shriekAdj j).comp (adj i)
  let b := (adj u).comp (shriekAdj j')
  let e := restrCartesianPushforwardIso j i u j' h
  let c := a.leftAdjointUniq (b.ofNatIsoRight e.symm)
  have hc : conjugateEquiv b a c.hom = e.inv :=
    conj_leftAdjointUniq_ofNatIsoRight a b e.symm
  have he : conjugateEquiv a b c.inv ≫ e.inv = 𝟙 _ := by
    rw [← hc, conjugateEquiv_comp, Iso.hom_inv_id, conjugateEquiv_id]
  change conjugateEquiv a b c.inv = e.hom
  apply (cancel_mono e.inv).1
  exact he.trans e.hom_inv_id.symm

set_option backward.isDefEq.respectTransparency.types false in
private theorem shriekCartesian_mate_inv :
    (mateEquiv (shriekAdj j) (shriekAdj j') (shriekCartesianIso j i u j' h).inv).natTrans =
      restrCartesianMate j i u j' h := by
  let C := (shriekCartesianIso j i u j' h).inv
  let α : TwoSquare (PB u) (shriek j) (shriek j') (PB i) := C
  let m := mateEquiv (G := restr j) (H := restr j') (adj i) (adj u)
  let β := mateEquiv (shriekAdj j) (shriekAdj j') α
  let R := (restrCartesianPushforwardIso j i u j' h).hom
  have hm : (m β).natTrans = R :=
    (iterated_mateEquiv_conjugateEquiv (shriekAdj j) (shriekAdj j') (adj u) (adj i) α).trans
      (shriekCartesian_conjugate_inv j i u j' h)
  have he : m β = (show TwoSquare (PF i) (restr j') (restr j) (PF u) from R) :=
    (TwoSquare.equivNatTrans _ _ _ _).injective hm
  exact congrArg (fun q ↦ q.natTrans) ((m.apply_eq_iff_eq_symm_apply).1 he)

end WeilConjectures.Etale.TraceFlat
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction openShriekUnitNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Homological

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  {L₁ : A ⥤ B}
  {R₁ : B ⥤ A}
  {L₂ : C ⥤ D}
  {R₂ : D ⥤ C}
  {G : A ⥤ C}
  {H : B ⥤ D}
  [L₁.Additive]
  [R₁.Additive]
  [L₂.Additive]
  [R₂.Additive]
  [G.Additive]
  [H.Additive]
  [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits R₁]
  [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits R₂]
  [PreservesFiniteColimits R₂]
  [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]
  [PreservesFiniteLimits H]
  [PreservesFiniteColimits H]

end WeilConjectures.Homological

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Base change of the unit of $j_!\dashv j^*$ -/
theorem _root_.solution {U P U' P' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j]
    {i : P' ⟶ P} {u : U' ⟶ U} {j' : U' ⟶ P'} [IsOpenImmersion j'] (h : IsPullback u j' j i)
    (N : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (pullPlus (smallEtalePullback u)).map ((openShriekUnitNatIso j).hom.app N) ≫
        (restrBaseChangePlus h).hom.app ((pullPlus (shriek j)).obj N) ≫
        (pullPlus (restr j')).map ((shriekBaseChangePlus h).hom.app N) =
      (openShriekUnitNatIso j').hom.app ((pullPlus (smallEtalePullback u)).obj N) := by
  apply DerivedCategory.Plus.ι.map_injective
  have hσ : DerivedCategory.Plus.ι.map ((shriekBaseChangePlus h).hom.app N) =
      (derivedSquareIso (shriekCartesianIso j i u j' h).symm).inv.app
        (DerivedCategory.Plus.ι.obj N) :=
    congrArg (fun t ↦ t.app N)
      (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
        (X := pullPlus (shriek j) ⋙ pullPlus (smallEtalePullback i))
        (Y := pullPlus (smallEtalePullback u) ⋙ pullPlus (shriek j'))
        (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
          (derivedSquareIso (shriekCartesianIso j i u j' h).symm)).inv)
  have hκ : DerivedCategory.Plus.ι.map
      ((restrBaseChangePlus h).hom.app ((pullPlus (shriek j)).obj N)) =
      (derivedSquareIso (restrBaseChangeIso h)).hom.app
        (DerivedCategory.Plus.ι.obj ((pullPlus (shriek j)).obj N)) :=
    congrArg (fun t ↦ t.app ((pullPlus (shriek j)).obj N))
      (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage
        (X := pullPlus (restr j) ⋙ pullPlus (smallEtalePullback u))
        (Y := pullPlus (smallEtalePullback i) ⋙ pullPlus (restr j'))
        (Functor.isoWhiskerLeft DerivedCategory.Plus.ι (derivedSquareIso (restrBaseChangeIso h))).hom)
  have hm : mateEquiv (shriekAdj j) (shriekAdj j') (shriekCartesianIso j i u j' h).symm.hom =
      (restrBaseChangeIso h).hom :=
    WeilConjectures.Etale.TraceFlat.shriekCartesian_mate_inv j i u j' h
  have hu := derivedSquareIso_unit (shriekAdj j) (shriekAdj j')
    (shriekCartesianIso j i u j' h).symm (restrBaseChangeIso h) hm (DerivedCategory.Plus.ι.obj N)
  have h1 : DerivedCategory.Plus.ι.map ((pullPlus (smallEtalePullback u)).map
      ((openShriekUnitNatIso j).hom.app N)) =
      (smallEtalePullback u).mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        ((openShriekUnitNatIso j).hom.app N)) := rfl
  have h2 : DerivedCategory.Plus.ι.map ((pullPlus (restr j')).map
      ((shriekBaseChangePlus h).hom.app N)) =
      (restr j').mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        ((shriekBaseChangePlus h).hom.app N)) := rfl
  have hη : ∀ {V W : Scheme.{0}} (k : V ⟶ W) [IsOpenImmersion k]
      (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf V)),
      DerivedCategory.Plus.ι.map ((openShriekUnitNatIso k).hom.app M) =
        (exactDerivedAdjunction (shriekAdj k)).unit.app (DerivedCategory.Plus.ι.obj M) := by
    intro V W k _ M
    change DerivedCategory.Plus.ι.map
      ((WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction k).unit.app M) = _
    unfold WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    change _ ≫ (restr k).mapDerivedCategory.map (𝟙 _) ≫ 𝟙 _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  simp only [Functor.map_comp]
  rw [h1, h2, hσ, hκ, hη, hη]
  erw [reassoc_of% hu, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.comp_id]
  rfl

variable {U P X U' P' X' : Scheme.{0}}
  {j : U ⟶ P}
  [IsOpenImmersion j]
  {jP : P ⟶ X}
  [IsOpenImmersion jP]
  {j' : U' ⟶ P'}
  [IsOpenImmersion j']
  {jP' : P' ⟶ X'}
  [IsOpenImmersion jP']

end WeilConjectures.Etale
end

end
