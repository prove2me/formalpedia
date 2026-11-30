-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.bd_shiftS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:21:37.681613+00:00
-- url     : https://prove2.me/submissions/033be269-5455-43a9-8e21-04265595c1cb

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_18.hex_af.Thm_GlobalTheory_MomOne_Shift_coeff_shiftS
import Theorems.hex_7b.hex_02.Thm_GlobalTheory_MomOne_Shift_norm_coeff_sS_pow
import Theorems.hex_a4.hex_f5.Thm_GlobalTheory_MomOne_Shift_summable_term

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
theorem _root_.solution {ζ : ℂ_[q]} (h : ‖ζ - 1‖ < 1) {f : ℂ_[q]⟦X⟧} {B : ℝ} (hf : Bd B f) :
    Bd B (shiftS ζ f) := by
  intro n
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hf 0)
  rw [coeff_shiftS]
  have hs := summable_term (a := fun m => coeff m f) h hf n
  have hterm : ∀ m, ‖coeff m f * coeff n (sS ζ ^ m)‖ ≤ B := fun m => by
    rw [norm_mul]
    calc ‖coeff m f‖ * ‖coeff n (sS ζ ^ m)‖ ≤ B * 1 :=
          mul_le_mul (hf m) ((norm_coeff_sS_pow h m n).trans (pow_le_one₀ (norm_nonneg _) h.le))
            (norm_nonneg _) hB0
      _ = B := mul_one B
  have hcl : IsClosed {x : ℂ_[q] | ‖x‖ ≤ B} := isClosed_le continuous_norm continuous_const
  refine hcl.mem_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0 fun m _ => hterm m
end GlobalTheory.MomOne.Shift
