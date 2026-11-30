-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.norm_coeff_sS_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:54:35.640873+00:00
-- url     : https://prove2.me/submissions/8cc50022-1c38-4bce-8d18-a8f50becc614

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_9a.hex_4c.Thm_GlobalTheory_MomOne_Shift_coeff_sS_pow
import Theorems.hex_4f.hex_fa.Thm_GlobalTheory_MomOne_Shift_norm_le_one_of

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
theorem _root_.solution {ζ : ℂ_[q]} (h : ‖ζ - 1‖ < 1) (m n : ℕ) :
    ‖coeff n (sS ζ ^ m)‖ ≤ ‖ζ - 1‖ ^ (m - n) := by
  rw [coeff_sS_pow, norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 := IsUltrametricDist.norm_natCast_le_one ℂ_[q] (m.choose n)
  have h2 : ‖ζ‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_le_one_of h)
  calc ‖(m.choose n : ℂ_[q])‖ * ‖ζ‖ ^ n * ‖ζ - 1‖ ^ (m - n) ≤ 1 * 1 * ‖ζ - 1‖ ^ (m - n) := by gcongr
    _ = ‖ζ - 1‖ ^ (m - n) := by ring
end GlobalTheory.MomOne.Shift
