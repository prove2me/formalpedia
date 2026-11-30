-- Prove2me | solution 1 for GlobalTheory.LieLatCompare.modPt_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:38:20.628408+00:00
-- url     : https://prove2.me/submissions/11bc6b4d-4c39-4743-ad04-bbc7c3bac03b

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
import Theorems.hex_54.hex_70.Thm_GlobalTheory_LieLatCompare_modLift_zR
import Theorems.hex_76.hex_0d.Thm_GlobalTheory_LieLatCompare_fst_modPt
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_LieLatCompare_univ_mod
import Theorems.hex_48.hex_0c.Thm_GlobalTheory_LieLatCompare_modPt_inj
import Theorems.hex_e6.hex_6e.Thm_GlobalTheory_LieLatCompare_map_modPt
import Theorems.hex_0b.hex_16.Thm_GlobalTheory_LieLatCompare_modPt_zero
import Theorems.hex_7e.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetAug_zR
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LieLatCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (OAct Host Datum SAB SABMap DetCond LieMult IsLieEigen epsPt epsScale Sp)
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G}
variable {M : Type} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
namespace GlobalTheory.LieLatCompare
theorem _root_.solution (hx : IsUnivChart G n x) (c c' : Fin n → M) :
    spMap (modLift (R := R) (c + c')) ≫ x 1 = (spMap (modLift c) ≫ x 1) * (spMap (modLift c') ≫ x 1) := by
  let P : sp (R₀ := R) (TrivSqZeroExt R (M × M)) ⟶ G :=
    (spMap (modLift (LinearMap.inl R M M ∘ c)) ≫ x 1) * (spMap (modLift (LinearMap.inr R M M ∘ c')) ≫ x 1)
  have hP : spMap (TrivSqZeroExt.fstHom R R (M × M)) ≫ P = 1 := by
    refine (MonObj.comp_mul _ _ _).trans ?_
    rw [fst_modPt hx, fst_modPt hx, _root_.mul_one]
  obtain ⟨ψ, ⟨h1, h2⟩, -⟩ := univ_mod hx P hP
  obtain ⟨a, rfl⟩ : ∃ a : Fin n → M × M, ψ = modLift a :=
    ⟨fun j => (ψ (zR 1 j)).snd, jet_ext fun j => by
      rw [modLift_zR]
      refine TrivSqZeroExt.ext ?_ rfl
      have := AlgHom.congr_fun h1 (zR 1 j)
      rw [AlgHom.comp_apply, jetAug_zR] at this
      exact this⟩
  have key : ∀ l : M × M →ₗ[R] M, spMap (modLift (l ∘ a)) ≫ x 1 =
      (spMap (modLift (l ∘ LinearMap.inl R M M ∘ c)) ≫ x 1) *
        (spMap (modLift (l ∘ LinearMap.inr R M M ∘ c')) ≫ x 1) := fun l => by
    rw [← map_modPt, ← h2, MonObj.comp_mul, map_modPt, map_modPt]
  have k1 := key (LinearMap.fst R M M)
  have k2 := key (LinearMap.snd R M M)
  have k3 := key (LinearMap.fst R M M + LinearMap.snd R M M)
  rw [show (LinearMap.fst R M M) ∘ LinearMap.inr R M M ∘ c' = 0 from rfl, modPt_zero hx, _root_.mul_one] at k1
  rw [show (LinearMap.snd R M M) ∘ LinearMap.inl R M M ∘ c = 0 from rfl, modPt_zero hx, _root_.one_mul] at k2
  have e1 := modPt_inj hx k1
  have e2 := modPt_inj hx k2
  have f1 : (LinearMap.fst R M M + LinearMap.snd R M M) ∘ LinearMap.inl R M M ∘ c = c := by funext j; simp
  have f2 : (LinearMap.fst R M M + LinearMap.snd R M M) ∘ LinearMap.inr R M M ∘ c' = c' := by funext j; simp
  have f3 : (LinearMap.fst R M M + LinearMap.snd R M M) ∘ a = c + c' := by
    funext j
    exact congrArg₂ (· + ·) (congrFun e1 j) (congrFun e2 j)
  rwa [f1, f2, f3] at k3
end GlobalTheory.LieLatCompare
