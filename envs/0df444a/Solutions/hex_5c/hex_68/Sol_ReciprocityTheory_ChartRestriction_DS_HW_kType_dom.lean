-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.kType_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:30:11.789589+00:00
-- url     : https://prove2.me/submissions/2e4dd012-4a52-49b9-a80f-4ba6cfa27058

import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_3e.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KtintExpApplyOfEig
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_InnerLowerSelf
import Theorems.hex_fb.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_HW_inner_lower_self
import Theorems.hex_90.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kHighest_w
import Theorems.hex_b3.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kRel
import Theorems.hex_be.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) : KDom ε Λ := by
  intro a b hab he
  have h := inner_lower_self (KType.kRel T) (KType.kUnit T) (KType.kHighest_w T) hab he
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, T.w_norm] at h
  have h2 : ‖kunits T b a T.w‖ ^ 2 = Λ a - Λ b := by
    have h' : ((‖kunits T b a T.w‖ ^ 2 : ℝ) : ℂ) = ((Λ a - Λ b : ℝ) : ℂ) := by
      have h0 := h
      simp only [RCLike.ofReal_one, one_pow, mul_one] at h0
      simpa using h0
    exact Complex.ofReal_injective h'
  have h3 : (0 : ℝ) ≤ ‖kunits T b a T.w‖ ^ 2 := sq_nonneg _
  linarith
end ReciprocityTheory.ChartRestriction.DS.HW
