-- Prove2me | solution 1 for GlobalTheory.GalTheta.Avg.int_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:14:41.127252+00:00
-- url     : https://prove2.me/submissions/7f84a559-9bf1-4103-8f99-6ba29ce7c8c0

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_26.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNonzeroThetaOfFiniteLevelAverage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.GalTheta GlobalTheory.GalTheta.Avg
variable (D : D7) (T : Tor D) {N N' : ℕ}
namespace GlobalTheory.GalTheta.Avg
theorem _root_.solution (t : ℝ) (h : Complex.exp (-(2 * Real.pi * Complex.I) * (t : ℂ)) = 1) : ∃ m : ℤ, t = m := by
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨-m, ?_⟩
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have : (t : ℂ) = ((-m : ℤ) : ℝ) := by
    apply mul_left_cancel₀ h2
    push_cast
    linear_combination -hm
  exact_mod_cast this
end GlobalTheory.GalTheta.Avg
