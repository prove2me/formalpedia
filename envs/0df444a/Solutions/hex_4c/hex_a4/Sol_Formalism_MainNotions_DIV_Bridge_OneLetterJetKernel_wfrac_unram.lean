-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.wfrac_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:14:26.844447+00:00
-- url     : https://prove2.me/submissions/5a94e35f-b1d4-49cc-b0e6-3f15967c9fbd

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Theorems.hex_66.hex_21.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_norm_l_ne_zero
import Theorems.hex_36.hex_6e.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_norm_Wfrac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
variable (l : ℕ) [Fact l.Prime]
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution (hl2 : l ≠ 2) : ∃ K0 : Subfield ℂ_[l], (∀ x ∈ product_zeroth_first_parts.Wfrac l, x ∈ K0) ∧ Unram l K0 := by
  refine ⟨Subfield.closure (product_zeroth_first_parts.Wfrac l : Set ℂ_[l]), fun x hx => Subfield.subset_closure hx, ?_⟩
  intro a ha ha0
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.mp ha
  have hS : Subring.closure (product_zeroth_first_parts.Wfrac l : Set ℂ_[l]) = (product_zeroth_first_parts.Wfrac l).toSubring :=
    Subring.closure_eq (product_zeroth_first_parts.Wfrac l).toSubring
  rw [hS] at hy hz
  have hz0 : z ≠ 0 := by rintro rfl; exact ha0 (div_zero y)
  have hy0 : y ≠ 0 := by rintro rfl; exact ha0 (zero_div z)
  obtain ⟨k1, hk1⟩ := norm_Wfrac l hl2 hy hy0
  obtain ⟨k2, hk2⟩ := norm_Wfrac l hl2 hz hz0
  exact ⟨k1 - k2, by rw [norm_div, hk1, hk2, zpow_sub₀ (norm_l_ne_zero l)]⟩
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
