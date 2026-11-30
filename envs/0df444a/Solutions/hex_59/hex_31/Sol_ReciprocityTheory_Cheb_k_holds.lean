-- Prove2me | solution 1 for ReciprocityTheory.Cheb.k_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:38:51.085656+00:00
-- url     : https://prove2.me/submissions/a43b8189-d286-4573-b8c2-056a75bbb224

import Definitions.hex_42.hex_7a.Def_ReciprocityTheory_Chebotarev_KHoldA
import Definitions.hex_10.hex_0b.Def_ReciprocityTheory_Chebotarev_CTrick
import Definitions.hex_0a.hex_be.Def_ReciprocityTheory_Chebotarev_PowerSeriesDiagonalLinear
import Definitions.hex_fb.hex_8e.Def_ReciprocityTheory_Chebotarev_SummableGfun
import Theorems.hex_9b.hex_2f.Thm_ReciprocityTheory_Cheb_summable_gfun
import Theorems.hex_d3.hex_ee.Thm_ReciprocityTheory_Cheb_tsum_gfun
import Theorems.hex_81.hex_d7.Thm_ReciprocityTheory_Cheb_chebyshev_split_estimate
import Theorems.hex_ce.hex_fe.Thm_ReciprocityTheory_Cheb_exists_class_cont
import Theorems.hex_e6.hex_5e.Thm_ReciprocityTheory_Cheb_exists_cls_eq
import Theorems.hex_84.hex_9b.Thm_ReciprocityTheory_Cheb_tsum_eq_sum_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units Filter Topology Set
open scoped Classical
open ReciprocityTheory ReciprocityTheory.Cheb
namespace ReciprocityTheory.Cheb
theorem _root_.solution : KProp := by
  intro E _ _ l _ hirr χ hχ
  choose b hb using fun C : ClassGroup (𝓞 E) => exists_cls_eq (E := E) C⁻¹
  have hM : (∏ C, Ideal.absNorm (b C).1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun C _ => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (b C).2
  obtain ⟨q, hqcop, hqχ⟩ := chebyshev_split_estimate E l hirr χ hχ _ hM
  let c : NZIdeal E := ⟨q.asIdeal, q.ne_bot⟩
  have hcop : ∀ C, Nat.Coprime (Ideal.absNorm c.1) (l * Ideal.absNorm (b C).1) := fun C =>
    Nat.Coprime.coprime_dvd_right (by
      rw [mul_comm l]
      exact Nat.mul_dvd_mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ C)) l) hqcop
  choose F hF hFeq using fun C => exists_class_cont χ (b C) c (hcop C)
  set n : ℕ := Ideal.absNorm c.1 with hn
  have hn0 : n ≠ 0 := by rw [hn, Ne, Ideal.absNorm_eq_zero_iff]; exact c.2
  set D : ℝ → ℂ := fun s => ∑ C, ((torsionOrder E : ℕ) : ℂ)⁻¹ *
    ((Ideal.absNorm (b C).1 : ℕ) : ℂ) ^ (s : ℂ) * F C s with hD
  set den : ℝ → ℂ := fun s => 1 - (n : ℂ) * (χ (n : ZMod l) * (n : ℂ) ^ (-(s : ℂ))) with hden
  have hid : ∀ s ∈ Ioc (1 : ℝ) 2, Lser E χ s * den s = D s := by
    intro s hs
    rw [hden, hD]
    dsimp only
    rw [hn, ← tsum_gfun χ c hs.1, tsum_eq_sum_cls _ (summable_gfun χ c hs.1)]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← hFeq C s hs (summable_gfun χ c hs.1)]
    congr 1; funext a
    rw [hb C, mul_inv_eq_one]
  have hDc : ContinuousOn D (Icc 1 2) := by
    refine continuousOn_finsetSum _ fun C _ => ?_
    refine ContinuousOn.mul (Continuous.continuousOn ?_) (hF C)
    refine continuous_const.mul (Continuous.const_cpow Complex.continuous_ofReal (Or.inl ?_))
    have : Ideal.absNorm (b C).1 ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (b C).2
    exact_mod_cast this
  have hdenc : Continuous den := continuous_const.sub (continuous_const.mul (continuous_const.mul
    (Continuous.const_cpow Complex.continuous_ofReal.neg (Or.inl (by exact_mod_cast hn0)))))
  have hden1 : den 1 ≠ 0 := by
    rw [hden]
    dsimp only
    rw [Complex.ofReal_one, Complex.cpow_neg_one, mul_left_comm, mul_inv_cancel₀ (by exact_mod_cast hn0),
      mul_one, sub_ne_zero]
    exact fun h => hqχ h.symm
  refine ⟨D 1 / den 1, ?_⟩
  have hcw : ContinuousWithinAt (fun s => D s / den s) (Icc 1 2) 1 :=
    (hDc 1 ⟨le_rfl, by norm_num⟩).div hdenc.continuousWithinAt hden1
  have ht : Tendsto (fun s => D s / den s) (𝓝[>] 1) (𝓝 (D 1 / den 1)) :=
    (hcw.mono_of_mem_nhdsWithin (mem_of_superset (Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 2))
      Ioc_subset_Icc_self)).tendsto
  refine ht.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 2),
    nhdsWithin_le_nhds (hdenc.continuousAt.eventually_ne hden1)] with s hs hs0
  rw [div_eq_iff hs0, hid s hs]
end ReciprocityTheory.Cheb
