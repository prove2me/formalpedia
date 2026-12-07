-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PhTau_proof_300b8550d427
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:22.473432+00:00
-- url     : https://prove2.me/submissions/c74f59e6-9f88-4fdf-b72c-ad0976be919f

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_22.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPhTau
import Theorems.hex_34.hex_07.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeArea_latticeOfTau_c6147a57b170

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open GroundTheory.Global.Elliptic MeasureTheory ZSpan
open scoped Real ModularForm UpperHalfPlane
noncomputable section
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
namespace PhTau
theorem _root_.solution (hΔ : DeltaEta.Statement) : PhTau.Statement := by
  intro τ
  have hy : 0 < τ.im := τ.im_pos
  have hη : η (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero (z := (τ : ℂ)) τ.im_pos
  have hn : 0 < ‖η (τ : ℂ)‖ := norm_pos_iff.2 hη
  have h1 : ‖((2 * π : ℝ) : ℂ) ^ 12 * η (τ : ℂ) ^ 24‖ = ((2 * π) ^ 2 * ‖η (τ : ℂ)‖ ^ 4) ^ 6 := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  have h6 : (1 / 6 : ℝ) * Real.log (((2 * π) ^ 2 * ‖η (τ : ℂ)‖ ^ 4) ^ 6) =
      Real.log ((2 * π) ^ 2 * ‖η (τ : ℂ)‖ ^ 4) := by
    rw [Real.log_pow]; push_cast; ring
  unfold logPeriod
  rw [latticeArea_latticeOfTau, hΔ τ, h1, h6, ← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  ring
end PhTau
end GroundTheory.Heights₂.Heights.ChowlaSelberg
