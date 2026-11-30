-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.shiftS_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:21:13.303942+00:00
-- url     : https://prove2.me/submissions/8b63792b-39d6-4b1a-84a8-d7619db30aa2

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_18.hex_af.Thm_GlobalTheory_MomOne_Shift_coeff_shiftS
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
theorem _root_.solution {ζ : ℂ_[q]} (h : ‖ζ - 1‖ < 1) {f g : ℂ_[q]⟦X⟧} (hf : Bdd f) (hg : Bdd g) :
    shiftS ζ (f + g) = shiftS ζ f + shiftS ζ g := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨B', hB'⟩ := hg
  ext n
  rw [map_add, coeff_shiftS, coeff_shiftS, coeff_shiftS]
  simp only [map_add, add_mul]
  exact (summable_term (a := fun m => coeff m f) h hB n).tsum_add
    (summable_term (a := fun m => coeff m g) h hB' n)
end GlobalTheory.MomOne.Shift
