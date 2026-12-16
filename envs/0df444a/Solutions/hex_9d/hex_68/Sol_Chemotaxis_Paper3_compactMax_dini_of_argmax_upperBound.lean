-- Prove2me | solution 1 for Chemotaxis.Paper3.compactMax_dini_of_argmax_upperBound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:46:05.996652+00:00
-- url     : https://prove2.me/submissions/0c1e74fc-cb31-4339-a31a-a0c94018ed5b

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Set Filter Topology

theorem solution
    {K : Type*} [PseudoMetricSpace K] [CompactSpace K] [Nonempty K]
    {F : ℝ → K → ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ (Set.univ : Set K)))
    (hslice_cont : ∀ q : K, ContinuousOn (fun r => F r q) (Icc a b))
    (hslice_diff : ∀ q : K, ∀ s ∈ Ioo a b,
      HasDerivAt (fun r => F r q) (deriv (fun r => F r q) s) s)
    (hM_cont : ContinuousOn
      (fun t => sSup (F t '' (Set.univ : Set K))) (Icc a b))
    (hdF_cont : ContinuousOn
      (Function.uncurry (fun s q => deriv (fun r => F r q) s))
      (Icc a b ×ˢ (Set.univ : Set K)))
    (hbound : ∀ s ∈ Icc a b, ∀ q : K,
      F s q = sSup (F s '' (Set.univ : Set K)) →
      deriv (fun r => F r q) s ≤ g s) :
    ∀ x ∈ Ico a b, ∀ r : ℝ, g x < r →
      ∃ᶠ z in nhdsWithin x (Ioi x),
        (z - x)⁻¹ *
          (sSup (F z '' (Set.univ : Set K)) -
            sSup (F x '' (Set.univ : Set K))) < r := by
  intro x hx r hr
  set M : ℝ → ℝ := fun t => sSup (F t '' (Set.univ : Set K)) with hM_def
  by_contra hcon
  rw [not_frequently] at hcon
  have hev : ∀ᶠ z in nhdsWithin x (Ioi x),
      r ≤ (z - x)⁻¹ * (M z - M x) := by
    filter_upwards [hcon] with z hz using le_of_not_gt hz
  obtain ⟨c0, hc0_gt, hc0_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  set c : ℝ := min c0 b with hc_def
  have hxc : x < c := lt_min hc0_gt hx.2
  have hcb : c ≤ b := min_le_right c0 b
  have hcc0 : c ≤ c0 := min_le_left c0 b
  set zs : ℕ → ℝ := fun n => x + (c - x) / (n + 2) with hzs_def
  have hcx : 0 < c - x := by linarith
  have hzs_gt : ∀ n, x < zs n := fun n => by
    simp only [hzs_def]
    have : 0 < (c - x) / ((n : ℝ) + 2) := by positivity
    linarith
  have hzs_lt : ∀ n, zs n < c := fun n => by
    simp only [hzs_def]
    have hlt : (c - x) / ((n : ℝ) + 2) < c - x := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hcx, (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    linarith
  have hzs_mem : ∀ n, zs n ∈ Icc a b := fun n =>
    ⟨le_trans hx.1 (hzs_gt n).le, le_trans (hzs_lt n).le hcb⟩
  have hzs_mem0 : ∀ n, zs n ∈ Ioo x c0 := fun n =>
    ⟨hzs_gt n, lt_of_lt_of_le (hzs_lt n) hcc0⟩
  have hzs_lim : Tendsto zs atTop (nhds x) := by
    have h0 : Tendsto (fun n : ℕ => (c - x) / ((n : ℝ) + 2))
        atTop (nhds 0) := by
      apply Tendsto.div_atTop tendsto_const_nhds
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [hzs_def] using tendsto_const_nhds.add h0
  have hxIcc : x ∈ Icc a b := ⟨hx.1, hx.2.le⟩
  have hstep : ∀ n, ∃ ξ q,
      ξ ∈ Ioo x (zs n) ∧
        F (zs n) q = M (zs n) ∧
        r ≤ deriv (fun w => F w q) ξ := by
    intro n
    have hslice : ContinuousOn (F (zs n)) (Set.univ : Set K) := by
      have hmap : ContinuousOn (fun q : K => (zs n, q)) Set.univ :=
        (continuous_const.prodMk continuous_id).continuousOn
      exact hF.comp hmap (fun q _ => ⟨hzs_mem n, Set.mem_univ q⟩)
    obtain ⟨q, _, hMq, hqmax⟩ :=
      isCompact_univ.exists_sSup_image_eq_and_ge Set.univ_nonempty hslice
    have hcontxz : ContinuousOn (fun w => F w q) (Icc x (zs n)) :=
      (hslice_cont q).mono
        (Icc_subset_Icc hx.1 (le_trans (hzs_lt n).le hcb))
    have hdiffxz : ∀ w ∈ Ioo x (zs n),
        HasDerivAt (fun s => F s q) (deriv (fun s => F s q) w) w := by
      intro w hw
      exact hslice_diff q w
        ⟨lt_of_le_of_lt hx.1 hw.1,
          lt_of_lt_of_le hw.2 (le_trans (hzs_lt n).le hcb)⟩
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope
      (fun w => F w q) (deriv (fun w => F w q)) (hzs_gt n)
      hcontxz hdiffxz
    refine ⟨ξ, q, hξ, hMq.symm, ?_⟩
    have hFx_le : F x q ≤ M x := by
      have hxSlice : ContinuousOn (F x) (Set.univ : Set K) := by
        have hmap : ContinuousOn (fun z : K => (x, z)) Set.univ :=
          (continuous_const.prodMk continuous_id).continuousOn
        exact hF.comp hmap (fun z _ => ⟨hxIcc, Set.mem_univ z⟩)
      have hbdd := (isCompact_univ.image_of_continuousOn hxSlice).bddAbove
      exact le_csSup hbdd (Set.mem_image_of_mem _ (Set.mem_univ q))
    have hnum : M (zs n) - M x ≤ F (zs n) q - F x q := by
      rw [← hMq]
      linarith [hFx_le]
    have hzx : 0 < zs n - x := by linarith [hzs_gt n]
    have hrle : r ≤ (zs n - x)⁻¹ * (M (zs n) - M x) :=
      hc0_sub (hzs_mem0 n)
    have hquot : r ≤ (F (zs n) q - F x q) / (zs n - x) := by
      rw [inv_mul_eq_div] at hrle
      exact hrle.trans (div_le_div_of_nonneg_right hnum hzx.le)
    rw [hξeq]
    exact hquot
  choose ξs qs hξ harg hkey using hstep
  obtain ⟨qstar, _, φ, hφ, hq_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := qs) (fun _ => Set.mem_univ _)
  have hξ_lim : Tendsto (fun k => ξs (φ k)) atTop (nhds x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hzs_lim.comp hφ.tendsto_atTop)
      (fun k => (hξ (φ k)).1.le) (fun k => (hξ (φ k)).2.le)
  have hzsφ_lim : Tendsto (fun k => zs (φ k)) atTop (nhds x) :=
    hzs_lim.comp hφ.tendsto_atTop
  have hpair_arg_lim : Tendsto (fun k => (zs (φ k), qs (φ k))) atTop
      (nhds (x, qstar)) := hzsφ_lim.prodMk_nhds hq_lim
  have hFarg_lim : Tendsto (fun k => F (zs (φ k)) (qs (φ k))) atTop
      (nhds (F x qstar)) := by
    have hc := hF (x, qstar) ⟨hxIcc, Set.mem_univ qstar⟩
    exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hpair_arg_lim, Eventually.of_forall fun k =>
        ⟨hzs_mem (φ k), Set.mem_univ _⟩⟩)
  have hM_lim : Tendsto (fun k => M (zs (φ k))) atTop (nhds (M x)) := by
    have hc := hM_cont x hxIcc
    exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hzsφ_lim, Eventually.of_forall fun k => hzs_mem (φ k)⟩)
  have hqstar : F x qstar = M x := by
    have heq : (fun k => F (zs (φ k)) (qs (φ k))) =
        fun k => M (zs (φ k)) := funext fun k => harg (φ k)
    rw [heq] at hFarg_lim
    exact tendsto_nhds_unique hFarg_lim hM_lim
  have hpair_der_lim : Tendsto (fun k => (ξs (φ k), qs (φ k))) atTop
      (nhds (x, qstar)) := hξ_lim.prodMk_nhds hq_lim
  have hd_lim : Tendsto
      (fun k => deriv (fun w => F w (qs (φ k))) (ξs (φ k))) atTop
      (nhds (deriv (fun w => F w qstar) x)) := by
    have hc := hdF_cont (x, qstar) ⟨hxIcc, Set.mem_univ qstar⟩
    exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hpair_der_lim, Eventually.of_forall fun k =>
        ⟨⟨le_trans hx.1 (hξ (φ k)).1.le,
          le_trans (hξ (φ k)).2.le
            (le_trans (hzs_lt (φ k)).le hcb)⟩, Set.mem_univ _⟩⟩)
  have hrle : r ≤ deriv (fun w => F w qstar) x :=
    ge_of_tendsto hd_lim (Eventually.of_forall fun k => hkey (φ k))
  have hgle := hbound x hxIcc qstar hqstar
  exact (not_lt_of_ge (hrle.trans hgle)) hr
