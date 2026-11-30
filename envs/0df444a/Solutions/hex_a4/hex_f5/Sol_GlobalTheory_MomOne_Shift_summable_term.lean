-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.summable_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:11:33.092805+00:00
-- url     : https://prove2.me/submissions/2a82a775-3bd3-439a-b2c8-a957c5424b66

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_64.hex_a4.Thm_GlobalTheory_MomOne_Shift_summable_norm_term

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
    (n : ℕ) : Summable fun m => a m * coeff n (sS ζ ^ m) := (summable_norm_term h ha n).of_norm
end GlobalTheory.MomOne.Shift
