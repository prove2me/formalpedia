-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_norm_mem_Ioo_of_perfect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:43:42.696452+00:00
-- url     : https://prove2.me/submissions/ab6a9a85-ebe0-489a-bbed-d422a5798b8e

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace GroundTheory.PAdicHodge
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] {L : Type*}
    [NontriviallyNormedField L] [CharP L p] [PerfectRing L p] {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∃ c : L, α < ‖c‖ ∧ ‖c‖ < β := by
  have hβ : 0 < β := hα.trans hαβ
  obtain ⟨t, ht0, ht1⟩ := NormedField.exists_norm_lt_one L
  have hr0 : 0 < α / β := div_pos hα hβ
  have hr1 : α / β < 1 := (div_lt_one hβ).2 hαβ
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ht0 hr1
  set s : L := (iterateFrobeniusEquiv L p m).symm t
  have hs : s ^ p ^ m = t := by
    rw [← iterateFrobeniusEquiv_def]; exact RingEquiv.apply_symm_apply _ _
  have hsn : ‖s‖ ^ p ^ m = ‖t‖ := by rw [← norm_pow, hs]
  have hpm : m ≤ p ^ m := (Nat.lt_pow_self hp.out.one_lt).le
  have hγ1 : ‖s‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := p ^ m) (not_lt.1 h)
    linarith
  have hγ0 : 0 < ‖s‖ := by
    rcases (norm_nonneg s).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow (pow_ne_zero _ hp.out.ne_zero)] at hsn; linarith
  have hγ : α / β < ‖s‖ := by
    have h1 : (α / β) ^ p ^ m < ‖s‖ ^ p ^ m := by
      rw [hsn]; exact (pow_le_pow_of_le_one hr0.le hr1.le hpm).trans_lt hm
    exact lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) h1
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hβ (one_lt_inv₀ hγ0 |>.2 hγ1)
  refine ⟨s⁻¹ ^ n, ?_, ?_⟩
  · rw [norm_zpow, norm_inv]
    have e : ‖s‖⁻¹ ^ n = ‖s‖ * ‖s‖⁻¹ ^ (n + 1) := by
      rw [zpow_add_one₀ (inv_ne_zero hγ0.ne'), mul_comm (‖s‖⁻¹ ^ n), ← mul_assoc,
        mul_inv_cancel₀ hγ0.ne', one_mul]
    rw [e]
    calc α = α / β * β := by field_simp
      _ < ‖s‖ * β := mul_lt_mul_of_pos_right hγ hβ
      _ ≤ ‖s‖ * ‖s‖⁻¹ ^ (n + 1) := mul_le_mul_of_nonneg_left hn2 hγ0.le
  · rw [norm_zpow, norm_inv]; exact hn1
end GroundTheory.PAdicHodge
