-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.Unif.sF_decay_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:29.179201+00:00
-- url     : https://prove2.me/submissions/c69db34e-b450-4750-8912-b87420e5c42d

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Theorems.hex_a9.hex_84.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_pS_mono
import Theorems.hex_37.hex_97.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_P6_le_pS_six
import Theorems.hex_aa.hex_75.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_exists_P6_comp_le_mul_seminorm
import Theorems.hex_78.hex_79.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_weightConst_nonneg
import Theorems.hex_71.hex_0d.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_sF_bound_unif
import Theorems.hex_ed.hex_32.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_decay_of_bounds
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_secondLineDeriv_apply
import Theorems.hex_49.hex_72.Thm_GlobalTheory_CompanionTheory_GodementFE_dd_pos
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.Unif
namespace GlobalTheory.CompanionTheory.GodementFE.Unif
theorem _root_.solution : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (f : SchwartzMap (Fin 2 → ℂ) ℂ) (x ξ : ℂ),
    ‖sF f x ξ‖ ≤ C * pS N f * (dd x * dd ξ) := by
  obtain ⟨N1, D1, hD1, b1⟩ := exists_P6_comp_le_mul_seminorm (T2 1)
  obtain ⟨N2, D2, hD2, b2⟩ := exists_P6_comp_le_mul_seminorm (T2 Complex.I)
  have hc := weightConst_nonneg
  refine ⟨c0 * (1 + D1 + D2), max 6 (max N1 N2), by positivity, fun f x ξ => ?_⟩
  set N := max 6 (max N1 N2) with hN
  set A := pS N f with hA
  have h0 : P6 f ≤ A := (P6_le_pS_six f).trans (pS_mono (le_max_left _ _) f)
  have h1 : P6 (T2 1 f) ≤ D1 * A :=
    (b1 f).trans (mul_le_mul_of_nonneg_left
      (pS_mono ((le_max_left _ _).trans (le_max_right _ _)) f) hD1)
  have h2 : P6 (T2 Complex.I f) ≤ D2 * A :=
    (b2 f).trans (mul_le_mul_of_nonneg_left
      (pS_mono ((le_max_right _ _).trans (le_max_right _ _)) f) hD2)
  have hdx := (dd_pos x).le
  have key : ∀ (g : Sp) (B : ℝ), P6 g ≤ B → ‖sF g x ξ‖ ≤ c0 * B * dd x := fun g B hB =>
    (sF_bound_unif g x ξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB hc) hdx)
  have := decay_of_bounds f (c0 * A) (c0 * (D1 * A)) (c0 * (D2 * A)) x ξ (key f A h0)
    (by rw [← secondLineDeriv_apply]; exact key _ _ h1) (by rw [← secondLineDeriv_apply]; exact key _ _ h2)
  calc _ ≤ _ := this
    _ = _ := by ring
end GlobalTheory.CompanionTheory.GodementFE.Unif
