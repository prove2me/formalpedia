-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.shift_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:31:09.078743+00:00
-- url     : https://prove2.me/submissions/be4f2e0f-4bc0-4210-b760-90daa6215372

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_8b.hex_74.Thm_GlobalTheory_MomOne_Shift_bd_shiftS
import Theorems.hex_89.hex_17.Thm_GlobalTheory_MomOne_Shift_shiftS_add
import Theorems.hex_f0.hex_6f.Thm_GlobalTheory_MomOne_Shift_shiftS_mul
import Theorems.hex_92.hex_24.Thm_GlobalTheory_MomOne_Shift_shiftS_C
import Theorems.hex_54.hex_b9.Thm_GlobalTheory_MomOne_Shift_shiftS_X
import Theorems.hex_fa.hex_bc.Thm_GlobalTheory_MomOne_Shift_constantCoeff_shiftS
import Theorems.hex_5c.hex_39.Thm_GlobalTheory_MomOne_Shift_shiftS_one
import Theorems.hex_6f.hex_fd.Thm_GlobalTheory_MomOne_Shift_DT_shiftS
import Theorems.hex_21.hex_d7.Thm_GlobalTheory_MomOne_Basic_shiftS_X
import Theorems.hex_03.hex_4b.Thm_GlobalTheory_MomOne_Basic_shiftS_one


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
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (ζ : ℂ_[q]), ‖ζ - 1‖ < 1 → (∀ (f : ℂ_[q]⟦X⟧) (B : ℝ), Bd B f → Bd B (shiftS ζ f)) ∧ (∀ f g : ℂ_[q]⟦X⟧, Bdd f → Bdd g → shiftS ζ (f + g) = shiftS ζ f + shiftS ζ g ∧ shiftS ζ (f * g) = shiftS ζ f * shiftS ζ g) ∧ (∀ c : ℂ_[q], shiftS ζ (C c) = C c) ∧ shiftS ζ X = C ζ * (1 + X) - 1 ∧ (∀ f : ℂ_[q]⟦X⟧, constantCoeff (shiftS ζ f) = ev f (ζ - 1)) ∧ (∀ f : ℂ_[q]⟦X⟧, Bdd f → DT (shiftS ζ f) = shiftS ζ (DT f)) ∧ (∀ f : ℂ_[q]⟦X⟧, shiftS 1 f = f) := by
  intro q _ ζ h
  exact ⟨fun f B hf => bd_shiftS h hf, fun f g hf hg => ⟨shiftS_add h hf hg, shiftS_mul h hf hg⟩,
    shiftS_C ζ, shiftS_X ζ, constantCoeff_shiftS ζ, fun f hf => DT_shiftS h hf, shiftS_one⟩
end GlobalTheory.MomOne.Shift
