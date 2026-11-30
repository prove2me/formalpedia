-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.norm_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:55:13.393572+00:00
-- url     : https://prove2.me/submissions/7aa2ef4e-0920-48e9-8457-fc6386bc8dfd

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Theorems.hex_17.hex_7c.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_norm_RN
import Theorems.hex_7f.hex_0d.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_adjoin_RN
import Theorems.hex_66.hex_21.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_norm_l_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
theorem _root_.solution (hl2 : l ≠ 2) {y : ℂ_[l]} (hy : y ∈ Algebra.adjoin ℚ_[l] (product_zeroth_first_parts.rootsPrimeTo l))
    (hy0 : y ≠ 0) : ∃ k : ℤ, ‖y‖ = ‖(l : ℂ_[l])‖ ^ k := by
  obtain ⟨N, hN, hcop, K, hK⟩ := adjoin_RN l hy
  have hl0 : (l : ℂ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  obtain ⟨k, hk⟩ := norm_RN l hN hcop hl2 hK (mul_ne_zero (pow_ne_zero _ hl0) hy0)
  refine ⟨(k : ℤ) - K, ?_⟩
  rw [norm_mul, norm_pow] at hk
  rw [zpow_sub₀ (norm_l_ne_zero l), zpow_natCast, zpow_natCast, ← hk]
  field_simp [pow_ne_zero K (norm_l_ne_zero l)]
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
