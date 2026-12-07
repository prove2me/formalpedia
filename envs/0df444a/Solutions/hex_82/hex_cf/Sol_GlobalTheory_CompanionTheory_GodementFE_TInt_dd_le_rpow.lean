-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.TInt.dd_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:58.798955+00:00
-- url     : https://prove2.me/submissions/a0140cb2-991e-4811-8926-ce2303245b01

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_5b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPow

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.TInt
namespace GlobalTheory.CompanionTheory.GodementFE.TInt
theorem _root_.solution (e : ℝ) (h0 : 0 ≤ e) (h2 : e ≤ 2) (x : ℂ) (hx : x ≠ 0) :
    dd x ≤ ‖x‖ ^ (-e) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rcases le_total ‖x‖ 1 with h | h
  · have h1 : 1 ≤ ‖x‖ ^ (-e) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h (by linarith)
    have h3 : dd x ≤ 1 := by
      unfold dd
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖])
    linarith
  · have h1 : ‖x‖ ^ (-2 : ℝ) ≤ ‖x‖ ^ (-e) :=
      Real.rpow_le_rpow_of_exponent_le h (by linarith)
    have h3 : dd x ≤ ‖x‖ ^ (-2 : ℝ) := by
      unfold dd
      rw [Real.rpow_neg hr.le, Real.rpow_two]
      exact inv_anti₀ (by positivity) (by linarith)
    linarith
end GlobalTheory.CompanionTheory.GodementFE.TInt
