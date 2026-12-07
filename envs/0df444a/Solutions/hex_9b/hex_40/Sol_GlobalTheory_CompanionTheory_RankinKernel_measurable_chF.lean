-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.measurable_chF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:43.609546+00:00
-- url     : https://prove2.me/submissions/81803dca-59fc-4810-8944-f453f1806008

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
import Theorems.hex_60.hex_12.Thm_GlobalTheory_CompanionTheory_RankinKernel_continuous_char_units
import Theorems.hex_32.hex_5e.Thm_GlobalTheory_CompanionTheory_RankinKernel_chF_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinKernel
theorem _root_.solution {c : Fˣ →* ℂˣ} (hc : Continuous c) (s : ℂ) : Measurable (chF c s) := by
  refine measurable_of_continuousOn_compl_singleton (0 : F) ?_
  intro t ht
  have ht0 : t ≠ 0 := ht
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨u, rfl⟩ : ∃ u : Fˣ, (u : F) = t := ⟨Units.mk0 t ht0, rfl⟩
  rw [← (isOpenEmbedding_units_val (K := F)).continuousAt_iff]
  have : chF c s ∘ (Units.val : Fˣ → F) = fun u => ((c u : ℂˣ) : ℂ) * mp u s :=
    funext (chF_coe c s)
  rw [this]
  exact (continuous_char_units hc s).continuousAt
end GlobalTheory.CompanionTheory.RankinKernel
