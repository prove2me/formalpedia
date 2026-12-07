-- Prove2me | solution 1 for GlobalTheory.T.encard_seminormBall_le_pow_mul_smaller
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:26:41.555508+00:00
-- url     : https://prove2.me/submissions/90ed5d34-a985-4ab0-9401-c60a2fd67fd6

import Mathlib
import Definitions.hex_bd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallLePowMulSmaller
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_39.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallLePowMulSmallerStatement
import Theorems.hex_51.hex_88.Thm_GlobalTheory_VolBr_encard_ball_le_pow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.VolBr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [AddCommGroup G] [IsAddTorsionFree G] (Λ : AddSubgroup G) (B : ℝ → Set G), IsBallFam Λ B → ∀ (R : ℝ) (q r : ℕ), 0 < q → (∀ (n : ℕ) (e : Fin n → G), LinearIndependent ℤ e → (∀ j, e j ∈ B R) → n ≤ r) → (B R).encard ≤ ((q ^ r : ℕ) : ℕ∞) * (B (2 * R / q)).encard := by
  first | exact @GlobalTheory.VolBr.encard_ball_le_pow_mul | exact GlobalTheory.VolBr.encard_ball_le_pow_mul | (intros; apply GlobalTheory.VolBr.encard_ball_le_pow_mul <;> assumption)
end _root_.GlobalTheory.T
