-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.summable_norm_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:04:26.674353+00:00
-- url     : https://prove2.me/submissions/dd53d472-964d-4b14-b9b3-f196fe543f7a

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_7b.hex_02.Thm_GlobalTheory_MomOne_Shift_norm_coeff_sS_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.Shift
theorem _root_.solution {ζ : ℂ_[q]} (h : ‖ζ - 1‖ < 1) {a : ℕ → ℂ_[q]} {B : ℝ} (ha : ∀ m, ‖a m‖ ≤ B)
    (n : ℕ) : Summable fun m => ‖a m * coeff n (sS ζ ^ m)‖ := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (ha 0)
  have hg : Summable fun m : ℕ => B * ‖ζ - 1‖ ^ (m - n) := by
    refine Summable.mul_left B ((summable_nat_add_iff n).mp ?_)
    simpa using summable_geometric_of_lt_one (norm_nonneg (ζ - 1)) h
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hg
  rw [norm_mul]
  exact mul_le_mul (ha m) (norm_coeff_sS_pow h m n) (norm_nonneg _) hB0
end GlobalTheory.MomOne.Shift
