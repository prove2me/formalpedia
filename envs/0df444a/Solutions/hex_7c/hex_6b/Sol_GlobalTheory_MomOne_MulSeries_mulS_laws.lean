-- Prove2me | solution 1 for GlobalTheory.MomOne.MulSeries.mulS_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:13:52.935255+00:00
-- url     : https://prove2.me/submissions/ca571103-a9cd-4cea-9cc0-ca87b020842b

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Theorems.hex_a1.hex_83.Thm_GlobalTheory_MomOne_MulSeries_norm_zc
import Theorems.hex_b5.hex_12.Thm_GlobalTheory_MomOne_MulSeries_constantCoeff_mulS
import Theorems.hex_23.hex_1f.Thm_GlobalTheory_MomOne_MulSeries_DT_logS
import Theorems.hex_19.hex_b9.Thm_GlobalTheory_MomOne_MulSeries_logS_subst
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_MomOne_MulSeries_mulS_subst
import Theorems.hex_7d.hex_b6.Thm_GlobalTheory_MomOne_MulSeries_mulS_one
import Theorems.hex_95.hex_05.Thm_GlobalTheory_MomOne_MulSeries_bd_mulS
import Theorems.hex_40.hex_a5.Thm_GlobalTheory_MomOne_MulSeries_bd_subst_mulS_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.MulSeries
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.MulSeries
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime], (∀ a : ℤ_[q], Bd 1 (mulS a : ℂ_[q]⟦X⟧) ∧ constantCoeff (mulS a : ℂ_[q]⟦X⟧) = 0 ∧ coeff 1 (mulS a : ℂ_[q]⟦X⟧) = zc a ∧ (logS : ℂ_[q]⟦X⟧).subst (mulS a : ℂ_[q]⟦X⟧) = C (zc a) * logS) ∧ (∀ a b : ℤ_[q], (mulS a : ℂ_[q]⟦X⟧).subst (mulS b : ℂ_[q]⟦X⟧) = mulS (a * b)) ∧ (mulS (1 : ℤ_[q]) : ℂ_[q]⟦X⟧) = X ∧ (∀ (a : ℤ_[q]) (f : ℂ_[q]⟦X⟧) (B : ℝ), ‖a‖ = 1 → (Bd B (f.subst (mulS a : ℂ_[q]⟦X⟧)) ↔ Bd B f)) ∧ DT (logS : ℂ_[q]⟦X⟧) = 1 ∧ (∀ a : ℤ_[q], ‖zc a‖ = ‖a‖) :=
  fun _ _ => ⟨fun a => ⟨bd_mulS a, constantCoeff_mulS a, by simp [mulS], logS_subst a⟩, mulS_subst,
    mulS_one, bd_subst_mulS_iff, DT_logS, norm_zc⟩
end GlobalTheory.MomOne.MulSeries
