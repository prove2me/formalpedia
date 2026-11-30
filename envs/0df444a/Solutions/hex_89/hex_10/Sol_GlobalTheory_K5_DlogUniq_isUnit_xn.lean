-- Prove2me | solution 1 for GlobalTheory.K5.DlogUniq.isUnit_xn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:12:32.698788+00:00
-- url     : https://prove2.me/submissions/02cbc147-7d6d-4da0-a10d-85bd06ca6238

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivativeCyclotomicMul
import Theorems.hex_f8.hex_71.Thm_GlobalTheory_K5_DlogUniq_aeval_xn_cyclotomic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial TrivSqZeroExt
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.DlogUniq
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.K5.DlogUniq
theorem _root_.solution (m : ℕ) : IsUnit (xn p (m + 1)) := by
  have h := congrArg (aeval (xn p (m + 1))) (cyclotomic_prime_pow_mul_X_pow_sub_one (O0 p) p m)
  rw [map_mul, aeval_xn_cyclotomic, zero_mul, map_sub, map_pow, aeval_X, map_one] at h
  exact IsUnit.of_pow_eq_one (sub_eq_zero.1 h.symm) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
end GlobalTheory.K5.DlogUniq
