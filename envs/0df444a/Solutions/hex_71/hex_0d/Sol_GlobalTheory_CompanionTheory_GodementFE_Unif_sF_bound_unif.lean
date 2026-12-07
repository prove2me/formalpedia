-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.Unif.sF_bound_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:26.314667+00:00
-- url     : https://prove2.me/submissions/64ad80b2-80e1-4b79-abcb-f30259a8fdbf

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Theorems.hex_44.hex_76.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_schw_unif
import Theorems.hex_e4.hex_39.Thm_GlobalTheory_CompanionTheory_GodementFE_dd_sq_int
import Theorems.hex_bb.hex_e2.Thm_GlobalTheory_CompanionTheory_GodementFE_norm_psiC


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
theorem _root_.solution (f : Sp) (x ξ : ℂ) : ‖sF f x ξ‖ ≤ c0 * P6 f * dd x := by
  have h1 : ‖sF f x ξ‖ ≤ ∫ u : ℂ, 2 ^ 6 * P6 f * dd x * dd u ^ 2 := by
    refine norm_integral_le_of_norm_le (dd_sq_int.const_mul _)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_mul, norm_psiC, mul_one]
    calc ‖f ![x, u]‖ ≤ 2 ^ 6 * P6 f * (dd x * dd u ^ 2) := schw_unif f x u
      _ = _ := by ring
  rw [integral_const_mul] at h1
  calc _ ≤ _ := h1
    _ = _ := by unfold c0; ring
end GlobalTheory.CompanionTheory.GodementFE.Unif
