-- Prove2me | solution 1 for GlobalTheory.EisCong.frc_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:55:27.941915+00:00
-- url     : https://prove2.me/submissions/8a9313a4-cee4-46c4-8e90-d8e4886cb0ec

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisCong
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]
omit [Fact p.Prime]
namespace GlobalTheory.EisCong
theorem _root_.solution {N : ℕ} (hN : 0 < N) (Q : ℕ) (x : ℤ) : frc (N * Q) (N * x) = ((x % (Q : ℤ) : ℤ) : ℚ) / Q := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold frc
  rw [Nat.cast_mul, Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast hN)]
  push_cast
  rw [mul_div_mul_left _ _ hN']
end GlobalTheory.EisCong
