-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.proposition_4_1_ii_skorokhod_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:28:54.273188+00:00
-- url     : https://prove2.me/submissions/51c1b598-7f06-42d9-9cf6-1f18d7aa5208

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Theorems.hex_a1.hex_89.Thm_RankBasedSDI_LoadBalancing_lemma_4_2
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_sklim
open RankBasedSDI.LoadBalancing

theorem bdd_of_cont {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici 0)) (t : ℝ) :
    ∃ C, ∀ s ∈ Set.Icc 0 t, |u s| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.mono (Set.Icc_subset_Ici_self : Set.Icc 0 t ⊆ Set.Ici 0))
  exact ⟨C, fun s hs => by simpa [Real.norm_eq_abs] using hC s hs⟩

theorem bddAbove_img {y : ℝ → ℝ} {t C : ℝ} (h : ∀ s ∈ Set.Icc 0 t, |y s| ≤ C) :
    BddAbove ((fun s => max (-y s) 0) '' Set.Icc 0 t) := by
  refine ⟨max C 0, ?_⟩
  rintro v ⟨s, hs, rfl⟩
  have := h s hs
  rw [abs_le] at this
  exact max_le_max (by linarith) le_rfl

theorem le_reg {y : ℝ → ℝ} {t C : ℝ} (h : ∀ s ∈ Set.Icc 0 t, |y s| ≤ C) {s : ℝ}
    (hs : s ∈ Set.Icc 0 t) : max (-y s) 0 ≤ skorokhodReg y t :=
  le_csSup (bddAbove_img h) ⟨s, hs, rfl⟩

/-- The Skorokhod regulator is 1-Lipschitz for the uniform distance on `[0, t]`. -/
theorem reg_le {y y' : ℝ → ℝ} {t C ε : ℝ} (ht : 0 ≤ t) (h' : ∀ s ∈ Set.Icc 0 t, |y' s| ≤ C)
    (hyy : ∀ s ∈ Set.Icc 0 t, |y s - y' s| < ε) : skorokhodReg y t ≤ skorokhodReg y' t + ε := by
  unfold skorokhodReg
  refine csSup_le ((Set.nonempty_Icc.2 ht).image _) ?_
  rintro v ⟨s, hs, rfl⟩
  have h1 := le_reg h' hs
  have h2 := hyy s hs
  rw [abs_lt] at h2
  have : max (-y s) 0 ≤ max (-y' s) 0 + ε := by
    rcases le_total (-y s) 0 with h | h
    · rw [max_eq_right h]; linarith [le_max_right (-y' s) 0]
    · rw [max_eq_left h]; linarith [le_max_left (-y' s) 0]
  exact this.trans (by unfold skorokhodReg at h1; linarith)

theorem cadlag_of_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) : IsCadlag f := by
  refine ⟨fun t ht => (hf t ht).mono (Set.Ici_subset_Ici.2 ht), fun t ht => ⟨f t, ?_⟩⟩
  have hc : ContinuousAt f t := hf.continuousAt (Ici_mem_nhds ht)
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

end Aux_RankBasedSDI_sklim

open Aux_RankBasedSDI_sklim RankBasedSDI.LoadBalancing in
theorem solution (un xn ln : ℕ → ℝ → ℝ) (u x l : ℝ → ℝ)
    (hu : ContinuousOn u (Set.Ici 0)) (hx : ContinuousOn x (Set.Ici 0))
    (hl : ContinuousOn l (Set.Ici 0))
    (hreg : ∀ n t, 0 ≤ t → ln n t = skorokhodReg (un n) t ∧ xn n t = un n t + ln n t)
    (hun : ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ s ∈ Set.Icc 0 t, |un n s - u s| < ε)
    (hxn : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => xn n t) atTop (𝓝 (x t)))
    (hln : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => ln n t) atTop (𝓝 (l t))) :
    (∀ t : ℝ, 0 ≤ t → x t = u t + l t ∧ l t = skorokhodReg u t) ∧
      MonotoneOn l (Set.Ici 0) ∧ StieltjesComplementary x l := by
  -- the regulators converge
  have hregconv : ∀ t, 0 ≤ t → Tendsto (fun n => skorokhodReg (un n) t) atTop
      (𝓝 (skorokhodReg u t)) := by
    intro t ht
    obtain ⟨C, hC⟩ := bdd_of_cont hu t
    rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [hun t ht (e / 2) (by positivity)] with n hn
    have hC' : ∀ s ∈ Set.Icc 0 t, |un n s| ≤ C + e / 2 := by
      intro s hs
      have h1 := hn s hs
      have h2 := hC s hs
      have := abs_sub_abs_le_abs_sub (un n s) (u s)
      linarith
    have a1 := reg_le ht hC hn
    have a2 := reg_le ht hC' (fun s hs => by rw [abs_sub_comm]; exact hn s hs)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hlt : ∀ t, 0 ≤ t → l t = skorokhodReg u t := by
    intro t ht
    refine tendsto_nhds_unique (hln t ht) ?_
    refine (hregconv t ht).congr' (Eventually.of_forall fun n => (hreg n t ht).1.symm)
  have hupt : ∀ t, 0 ≤ t → Tendsto (fun n => un n t) atTop (𝓝 (u t)) := by
    intro t ht
    rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [hun t ht e he] with n hn
    rw [Real.dist_eq]
    exact hn t ⟨ht, le_rfl⟩
  have hxt : ∀ t, 0 ≤ t → x t = u t + l t := by
    intro t ht
    refine tendsto_nhds_unique (hxn t ht) ?_
    refine ((hupt t ht).add (hln t ht)).congr' (Eventually.of_forall fun n => ?_)
    exact (hreg n t ht).2.symm
  have hl0 : ∀ t, 0 ≤ t → 0 ≤ l t := by
    intro t ht
    obtain ⟨C, hC⟩ := bdd_of_cont hu t
    rw [hlt t ht]
    exact (le_max_right _ _).trans (le_reg hC (⟨le_rfl, ht⟩ : (0 : ℝ) ∈ Set.Icc 0 t))
  have hx0 : ∀ t, 0 ≤ t → 0 ≤ x t := by
    intro t ht
    obtain ⟨C, hC⟩ := bdd_of_cont hu t
    rw [hxt t ht, hlt t ht]
    have := (le_max_left _ _).trans (le_reg hC (⟨ht, le_rfl⟩ : t ∈ Set.Icc 0 t))
    linarith
  have hk := (lemma_4_2 u x l (cadlag_of_cont hu) (cadlag_of_cont hx) (cadlag_of_cont hl)
    hx0 hl0 hxt).2 (fun t ht => ⟨by rw [← hlt t ht]; exact hxt t ht, hlt t ht⟩)
  exact ⟨fun t ht => ⟨hxt t ht, hlt t ht⟩, hk.1, hk.2⟩
