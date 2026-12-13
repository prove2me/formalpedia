-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveDriftNoLevelOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:08:03.703572+00:00
-- url     : https://prove2.me/submissions/fdc196a4-97ca-49fd-aafc-8eece8cd9b0c

import Mathlib

open Set Filter MeasureTheory
open scoped Topology

theorem solution (F C : ℝ → ℝ) (d δ a : ℝ) (hd : δ < d)
    (hC : ∀ t s : ℝ, 0 ≤ t → t ≤ s → C s-C t ≤ δ*(s-t))
    (hF : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), HasDerivAt F d t) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), F t - C t ≠ a := by
  let S : Set ℝ := {t | F t-C t = a}
  let J : Set ℝ := {t ∈ S | 𝓝[S ∩ Ioi t] t = ⊥}
  have hJ : J.Countable := countable_setOfPred_isolated_right_within
  have hn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ∉ J :=
    compl_mem_ae_iff.mpr (le_antisymm ((Measure.restrict_le_self (s := Ioi (0 : ℝ))) _ |>.trans_eq (hJ.measure_zero volume)) bot_le)
  filter_upwards [hn,hF,ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht hFt ht0
  intro ha
  apply ht
  refine ⟨ha,?_⟩
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hFt).mono_left
    (nhdsWithin_mono t (show Ioi t ⊆ {t}ᶜ from fun s hs =>
      (mem_Ioi.mp hs).ne' : _))
  have he := (tendsto_order.mp hsl).1 δ hd
  have hRight : ∀ᶠ s in 𝓝[>] t, F s - C s > a := by
    filter_upwards [he,self_mem_nhdsWithin] with s hs hst
    have hdif : 0 < s-t := sub_pos.mpr (mem_Ioi.mp hst)
    rw [slope_fun_def_field] at hs
    have hFs : δ*(s-t) < F s-F t := (lt_div_iff₀ hdif).mp hs
    linarith [hC t s (mem_Ioi.mp ht0).le (mem_Ioi.mp hst).le]
  have hRight' := hRight.filter_mono (nhdsWithin_mono t inter_subset_right :
    𝓝[S ∩ Ioi t] t ≤ 𝓝[>] t)
  apply eventually_false_iff_eq_bot.mp
  filter_upwards [hRight', self_mem_nhdsWithin] with s hss hs
  exact hss.ne' hs.1
