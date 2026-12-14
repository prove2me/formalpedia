-- Prove2me | solution 1 for Kyprianou.Ch02.cadlagMonotoneEqContPlusPosJumpTsumV1
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T01:07:12.235977+00:00
-- url     : https://prove2.me/submissions/316d1c84-15af-4589-8fd3-17fd9c5d8c9e

import Mathlib
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

noncomputable def cadlagmonoJump (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  f s - Function.leftLim f s

lemma cadlagmonoJump_nonneg {f : ℝ≥0 → ℝ} (hm : Monotone f) (s : ℝ≥0) :
    0 ≤ cadlagmonoJump f s :=
  sub_nonneg.mpr (hm.leftLim_le le_rfl)

lemma cadlagmonoJump_eq {f : ℝ≥0 → ℝ} (hm : Monotone f) {s : ℝ≥0} (hs : 0 < s) :
    cadlagmonoJump f s =
      max (f s - Filter.limUnder (nhdsWithin s (Set.Iio s)) f) 0 := by
  haveI : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hlim : Filter.limUnder (nhdsWithin s (Set.Iio s)) f = Function.leftLim f s :=
    (hm.tendsto_leftLim s).limUnder_eq
  have hnn : 0 ≤ f s - Function.leftLim f s := sub_nonneg.mpr (hm.leftLim_le le_rfl)
  rw [hlim]
  exact (max_eq_left hnn).symm

lemma cadlagmono_finset_bound {f : ℝ≥0 → ℝ} (hm : Monotone f) :
    ∀ (F : Finset ℝ≥0) (a b : ℝ≥0), a ≤ b → (∀ s ∈ F, a < s ∧ s ≤ b) →
      ∑ s ∈ F, cadlagmonoJump f s ≤ f b - f a := by
  intro F
  refine Finset.strongInductionOn F fun F ih a b hab hF => ?_
  by_cases hFe : F = ∅
  · subst hFe
    simp only [Finset.sum_empty]
    exact sub_nonneg.mpr (hm hab)
  · have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
    set m := F.max' hne with hm_def
    have hm_mem : m ∈ F := Finset.max'_mem F hne
    obtain ⟨ha_m, hb_m⟩ := hF m hm_mem
    have hsum : ∑ s ∈ F, cadlagmonoJump f s
        = cadlagmonoJump f m + ∑ s ∈ F.erase m, cadlagmonoJump f s :=
      (Finset.add_sum_erase F _ hm_mem).symm
    rw [hsum]
    by_cases hRe : F.erase m = ∅
    · rw [hRe, Finset.sum_empty, add_zero]
      have h1 : f a ≤ Function.leftLim f m := hm.le_leftLim ha_m
      have h2 : f m ≤ f b := hm hb_m
      show f m - Function.leftLim f m ≤ f b - f a
      linarith
    · have hneR : (F.erase m).Nonempty := Finset.nonempty_iff_ne_empty.mpr hRe
      set p := (F.erase m).max' hneR with hp_def
      have hp_mem : p ∈ F.erase m := Finset.max'_mem _ hneR
      have hp_ne : p ≠ m := (Finset.mem_erase.mp hp_mem).1
      have hpF : p ∈ F := (Finset.mem_erase.mp hp_mem).2
      have hp_lt : p < m := lt_of_le_of_ne (Finset.le_max' F p hpF) hp_ne
      obtain ⟨ha_p, -⟩ := hF p hpF
      have hih := ih (F.erase m) (Finset.erase_ssubset hm_mem) a p ha_p.le
        (fun s hs => ⟨(hF s (Finset.mem_erase.mp hs).2).1, Finset.le_max' _ s hs⟩)
      have hfp : f p ≤ Function.leftLim f m := hm.le_leftLim hp_lt
      have hmb : f m ≤ f b := hm hb_m
      show f m - Function.leftLim f m + ∑ s ∈ F.erase m, cadlagmonoJump f s ≤ f b - f a
      linarith

lemma cadlagmono_finset_indicator_le {f : ℝ≥0 → ℝ} (hm : Monotone f) {a b : ℝ≥0}
    (hab : a ≤ b) (u : Finset ℝ≥0) :
    ∑ x ∈ u, (Set.Ioc a b).indicator (cadlagmonoJump f) x ≤ f b - f a := by
  classical
  have h_eq : ∑ x ∈ u, (Set.Ioc a b).indicator (cadlagmonoJump f) x
      = ∑ x ∈ u.filter (· ∈ Set.Ioc a b), cadlagmonoJump f x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ Set.Ioc a b <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [h_eq]
  exact cadlagmono_finset_bound hm _ a b hab
    (fun s hs => (Finset.mem_filter.mp hs).2)

lemma cadlagmono_summable_indicator {f : ℝ≥0 → ℝ} (hm : Monotone f) {a b : ℝ≥0}
    (hab : a ≤ b) :
    Summable ((Set.Ioc a b).indicator (cadlagmonoJump f)) :=
  summable_of_sum_le
    (fun s => Set.indicator_nonneg (fun x _ => cadlagmonoJump_nonneg hm x) s)
    (fun u => cadlagmono_finset_indicator_le hm hab u)

lemma cadlagmono_tsum_indicator_le {f : ℝ≥0 → ℝ} (hm : Monotone f) {a b : ℝ≥0}
    (hab : a ≤ b) :
    ∑' s, (Set.Ioc a b).indicator (cadlagmonoJump f) s ≤ f b - f a :=
  (cadlagmono_summable_indicator hm hab).tsum_le_of_sum_le
    (fun u => cadlagmono_finset_indicator_le hm hab u)

noncomputable def cadlagmonoJ (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∑' s, (Set.Ioc 0 t).indicator (cadlagmonoJump f) s

lemma cadlagmono_indicator_split {f : ℝ≥0 → ℝ} {a b : ℝ≥0} (hab : a ≤ b) (s : ℝ≥0) :
    (Set.Ioc 0 b).indicator (cadlagmonoJump f) s
      = (Set.Ioc 0 a).indicator (cadlagmonoJump f) s
        + (Set.Ioc a b).indicator (cadlagmonoJump f) s := by
  by_cases hs0 : 0 < s
  · by_cases hsa : s ≤ a
    · have h1 : s ∈ Set.Ioc 0 b := ⟨hs0, hsa.trans hab⟩
      have h2 : s ∈ Set.Ioc 0 a := ⟨hs0, hsa⟩
      have h3 : s ∉ Set.Ioc a b := fun h => not_lt_of_ge hsa h.1
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h3,
        add_zero]
    · have has : a < s := lt_of_not_ge hsa
      by_cases hsb : s ≤ b
      · have h1 : s ∈ Set.Ioc 0 b := ⟨hs0, hsb⟩
        have h2 : s ∉ Set.Ioc 0 a := fun h => hsa h.2
        have h3 : s ∈ Set.Ioc a b := ⟨has, hsb⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3,
          zero_add]
      · have h1 : s ∉ Set.Ioc 0 b := fun h => hsb h.2
        have h2 : s ∉ Set.Ioc 0 a := fun h => hsa h.2
        have h3 : s ∉ Set.Ioc a b := fun h => hsb h.2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem h3, add_zero]
  · have hs_eq : s = 0 := le_antisymm (le_of_not_gt hs0) (zero_le : (0 : ℝ≥0) ≤ s)
    subst hs_eq
    have h1 : (0 : ℝ≥0) ∉ Set.Ioc 0 b := fun h => lt_irrefl _ h.1
    have h2 : (0 : ℝ≥0) ∉ Set.Ioc 0 a := fun h => lt_irrefl _ h.1
    have h3 : (0 : ℝ≥0) ∉ Set.Ioc a b := fun h => not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ a) h.1
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
      Set.indicator_of_notMem h3, add_zero]

lemma cadlagmonoJ_split {f : ℝ≥0 → ℝ} (hm : Monotone f) {a b : ℝ≥0} (hab : a ≤ b) :
    cadlagmonoJ f b = cadlagmonoJ f a
      + ∑' s, (Set.Ioc a b).indicator (cadlagmonoJump f) s := by
  have hfun : (Set.Ioc 0 b).indicator (cadlagmonoJump f)
      = (Set.Ioc 0 a).indicator (cadlagmonoJump f)
        + (Set.Ioc a b).indicator (cadlagmonoJump f) :=
    funext fun s => cadlagmono_indicator_split hab s
  unfold cadlagmonoJ
  rw [hfun]
  exact (cadlagmono_summable_indicator hm (zero_le : (0 : ℝ≥0) ≤ a)).tsum_add
    (cadlagmono_summable_indicator hm hab)

lemma cadlagmonoJ_sub_le {f : ℝ≥0 → ℝ} (hm : Monotone f) {a b : ℝ≥0} (hab : a ≤ b) :
    cadlagmonoJ f b - cadlagmonoJ f a ≤ f b - f a
      ∧ 0 ≤ cadlagmonoJ f b - cadlagmonoJ f a := by
  rw [cadlagmonoJ_split hm hab]
  constructor
  · have h := cadlagmono_tsum_indicator_le hm hab
    linarith
  · have h0 : 0 ≤ ∑' s, (Set.Ioc a b).indicator (cadlagmonoJump f) s :=
      tsum_nonneg (fun s => Set.indicator_nonneg (fun x _ => cadlagmonoJump_nonneg hm x) s)
    linarith

lemma cadlagmono_residual_mono {f : ℝ≥0 → ℝ} (hm : Monotone f) :
    Monotone (fun t => f t - cadlagmonoJ f t) := by
  intro a b hab
  show f a - cadlagmonoJ f a ≤ f b - cadlagmonoJ f b
  have h := (cadlagmonoJ_sub_le hm hab).1
  linarith

lemma cadlagmono_tendsto_right {f : ℝ≥0 → ℝ} (hf : ProbabilityTheory.IsCadlag f)
    (hm : Monotone f) (t : ℝ≥0) :
    Tendsto (fun u => f u - cadlagmonoJ f u) (𝓝[≥] t)
      (𝓝 (f t - cadlagmonoJ f t)) := by
  have hf_t : Tendsto f (𝓝[≥] t) (𝓝 (f t)) := (hf t).1
  have hJ : Tendsto (fun u => cadlagmonoJ f u - cadlagmonoJ f t) (𝓝[≥] t) (𝓝 0) := by
    apply squeeze_zero' (g := fun u => f u - f t)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have htu : t ≤ u := hu
      exact (cadlagmonoJ_sub_le hm htu).2
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have htu : t ≤ u := hu
      exact (cadlagmonoJ_sub_le hm htu).1
    · have h := hf_t.sub_const (f t)
      simpa using h
  have hJ2 : Tendsto (fun u => cadlagmonoJ f u) (𝓝[≥] t) (𝓝 (cadlagmonoJ f t)) := by
    have h := hJ.add_const (cadlagmonoJ f t)
    simpa using h
  exact hf_t.sub hJ2

lemma cadlagmono_tendsto_left {f : ℝ≥0 → ℝ} (hm : Monotone f) (t : ℝ≥0) :
    Tendsto (fun u => f u - cadlagmonoJ f u) (𝓝[<] t)
      (𝓝 (f t - cadlagmonoJ f t)) := by
  have hdiff : Tendsto
      (fun u => (f t - cadlagmonoJ f t) - (f u - cadlagmonoJ f u)) (𝓝[<] t) (𝓝 0) := by
    apply squeeze_zero' (g := fun u => Function.leftLim f t - f u)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hut : u < t := hu
      have hmono : f u - cadlagmonoJ f u ≤ f t - cadlagmonoJ f t :=
        cadlagmono_residual_mono hm hut.le
      show 0 ≤ (f t - cadlagmonoJ f t) - (f u - cadlagmonoJ f u)
      linarith
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hut : u < t := hu
      have hsplit := cadlagmonoJ_split hm hut.le
      have hDt : cadlagmonoJump f t
          ≤ ∑' s, (Set.Ioc u t).indicator (cadlagmonoJump f) s := by
        have hle := (cadlagmono_summable_indicator hm hut.le).le_tsum t
          (fun j _ => Set.indicator_nonneg (fun x _ => cadlagmonoJump_nonneg hm x) j)
        have htmem : t ∈ Set.Ioc u t := ⟨hut, le_rfl⟩
        rwa [Set.indicator_of_mem htmem] at hle
      have hD : cadlagmonoJump f t = f t - Function.leftLim f t := rfl
      show (f t - cadlagmonoJ f t) - (f u - cadlagmonoJ f u)
        ≤ Function.leftLim f t - f u
      linarith
    · have hlim := hm.tendsto_leftLim t
      have h : Tendsto (fun u => Function.leftLim f t - f u) (𝓝[<] t)
          (𝓝 (Function.leftLim f t - Function.leftLim f t)) :=
        tendsto_const_nhds.sub hlim
      simpa using h
  have hfun : (fun u => (f t - cadlagmonoJ f t)
        - ((f t - cadlagmonoJ f t) - (f u - cadlagmonoJ f u)))
      = (fun u => f u - cadlagmonoJ f u) :=
    funext fun u => by ring
  have h2 : Tendsto (fun u => (f t - cadlagmonoJ f t)
        - ((f t - cadlagmonoJ f t) - (f u - cadlagmonoJ f u))) (𝓝[<] t)
      (𝓝 ((f t - cadlagmonoJ f t) - 0)) :=
    tendsto_const_nhds.sub hdiff
  rw [hfun] at h2
  simpa using h2

theorem solution (f : ℝ≥0 → ℝ) (hf : ProbabilityTheory.IsCadlag f) (hm : Monotone f) :
    Continuous (fun t => f t - ∑' s : Set.Ioc (0 : ℝ≥0) t,
      max (f s.1 - Filter.limUnder (nhdsWithin s.1 (Set.Iio s.1)) f) 0) ∧
    Monotone (fun t => f t - ∑' s : Set.Ioc (0 : ℝ≥0) t,
      max (f s.1 - Filter.limUnder (nhdsWithin s.1 (Set.Iio s.1)) f) 0) := by
  have htsum : ∀ t : ℝ≥0, (∑' s : Set.Ioc (0 : ℝ≥0) t,
        max (f s.1 - Filter.limUnder (nhdsWithin s.1 (Set.Iio s.1)) f) 0)
      = cadlagmonoJ f t := by
    intro t
    show (∑' s : Set.Ioc (0 : ℝ≥0) t,
        max (f s.1 - Filter.limUnder (nhdsWithin s.1 (Set.Iio s.1)) f) 0)
      = ∑' s, (Set.Ioc 0 t).indicator (cadlagmonoJump f) s
    have hsub := tsum_subtype (Set.Ioc 0 t)
      (fun s => max (f s - Filter.limUnder (nhdsWithin s (Set.Iio s)) f) 0)
    refine hsub.trans (tsum_congr fun s => ?_)
    by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) t
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, cadlagmonoJump_eq hm hs.1]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
  have hfun : (fun t => f t - ∑' s : Set.Ioc (0 : ℝ≥0) t,
        max (f s.1 - Filter.limUnder (nhdsWithin s.1 (Set.Iio s.1)) f) 0)
      = (fun t => f t - cadlagmonoJ f t) :=
    funext fun t => by rw [htsum t]
  rw [hfun]
  constructor
  · rw [continuous_iff_continuousAt]
    intro t
    have hL := cadlagmono_tendsto_left hm t
    have hR := cadlagmono_tendsto_right hf hm t
    show Tendsto _ (𝓝 t) (𝓝 _)
    rw [← nhdsLT_sup_nhdsGE t]
    exact tendsto_sup.mpr ⟨hL, hR⟩
  · exact cadlagmono_residual_mono hm
