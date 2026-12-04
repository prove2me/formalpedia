-- Prove2me | solution 1 for PositivityTheory.ThKF0.RealL.ph_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:10:45.457798+00:00
-- url     : https://prove2.me/submissions/63ab59af-21df-42b9-bc9f-6d1a3926d96c

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_36.hex_8e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory
open scoped Real ContDiff RealInnerProductSpace FourierTransform
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.RealL
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem solution {q : V → ℝ} (hq : q.HasTemperateGrowth) (f : SchwartzMap V ℂ) (x : V) : ph q f x = ec (q x) * f x := by
  have hasDerivAt_ec : ∀ (c : ℂ) (t : ℝ), HasDerivAt (fun s => c * ec s) (c * (2 * π * I) * ec t) t := by
    intro c t
    have h : HasDerivAt (fun s : ℝ => 2 * π * I * (s : ℂ)) (2 * π * I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * π * I)
    have h2 := h.cexp.const_mul c
    exact h2.congr_deriv (by simp only [ec]; ring)
  have norm_ec : ∀ t : ℝ, ‖ec t‖ = 1 := by
    intro t
    rw [ec, show 2 * π * I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have ec_temp : ec.HasTemperateGrowth := by
    refine ⟨(contDiff_const.mul Complex.ofRealCLM.contDiff).cexp, fun n => ⟨0, ‖(2 * π * I : ℂ) ^ n‖, fun x => ?_⟩⟩
    have h : iteratedDeriv n ec = fun s => (2 * π * I : ℂ) ^ n * ec s := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iteratedDeriv_succ, ih]
        funext s
        rw [(hasDerivAt_ec _ s).deriv, pow_succ]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h, norm_mul, norm_ec]
    simp
  exact SchwartzMap.smulLeftCLM_apply_apply (ec_temp.comp hq) f x
