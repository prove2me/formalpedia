-- Prove2me | solution 1 for UpperTheory.GalN.V.Win.of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:31:09.291687+00:00
-- url     : https://prove2.me/submissions/6635a7e1-266e-41cf-8ff7-0283cb1e1242

import Mathlib
import Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree
import Theorems.hex_6b.hex_bf.Thm_UpperTheory_GalN_V_WinC_of_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
namespace UpperTheory.GalN.V
namespace Win
theorem _root_.solution {p f : ℕ} (hf : 1 ≤ f) {wt : ℝ} {B : Multiset ℂ} (h : Win (p ^ f) wt (B.map (· ^ f))) : Win p wt B := by
  unfold Win at *
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine WinC.of_pow hf (Real.rpow_nonneg hp _) (Real.sqrt_nonneg _) ?_
  have e1 : ((p : ℝ) ^ (wt / 2)) ^ f = (((p ^ f : ℕ) : ℝ)) ^ (wt / 2) := by
    push_cast
    rw [← Real.rpow_natCast ((p : ℝ) ^ (wt / 2)), ← Real.rpow_natCast (p : ℝ) f,
      ← Real.rpow_mul hp, ← Real.rpow_mul hp, mul_comm]
  have e2 : Real.sqrt (p : ℝ) ^ f = Real.sqrt (((p ^ f : ℕ) : ℝ)) := by
    push_cast
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg (p : ℝ)) f), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt hp]
  rw [e1, e2]
  exact h
end Win
end UpperTheory.GalN.V
