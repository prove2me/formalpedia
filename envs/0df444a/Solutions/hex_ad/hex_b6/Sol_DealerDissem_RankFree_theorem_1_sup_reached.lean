-- Prove2me | solution 1 for DealerDissem.RankFree.theorem_1_sup_reached
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:52:06.642191+00:00
-- url     : https://prove2.me/submissions/87643d14-a516-4d00-abb2-bfec1f6f2114

import Mathlib
import Definitions.hex_47.hex_df.Def_DealerDissem_RankFree_Model

open MeasureTheory DealerDissem.RankFree

lemma tsr_survival_nonneg (μ : Measure ℝ) (ω : ℝ) : 0 ≤ survival μ ω := ENNReal.toReal_nonneg

lemma tsr_survival_le_one (μ : Measure ℝ) (hμ : IsDemandDist μ) (ω : ℝ) : survival μ ω ≤ 1 := by
  have := hμ.prob
  unfold survival
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma tsr_survival_anti (μ : Measure ℝ) (hμ : IsDemandDist μ) {a b : ℝ} (hab : a ≤ b) :
    survival μ b ≤ survival μ a := by
  have := hμ.prob
  unfold survival
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ici_subset_Ici.mpr hab))

/-- `H(ω) = μ([ω, ∞))` is upper semicontinuous (left-continuous and antitone). -/
lemma tsr_survival_usc (μ : Measure ℝ) (hμ : IsDemandDist μ) :
    UpperSemicontinuous (survival μ) := by
  have := hμ.prob
  intro x c hc
  set s : ℕ → Set ℝ := fun n => Set.Ici (x - 1 / ((n : ℝ) + 1)) with hs
  have hanti : Antitone s := by
    intro m n hmn
    apply Set.Ici_subset_Ici.mpr
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hmn 1
    linarith
  have hinter : (⋂ n, s n) = Set.Ici x := by
    ext z
    simp only [Set.mem_iInter, Set.mem_Ici, hs]
    constructor
    · intro h
      by_contra hz
      rw [not_le] at hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      linarith [h n]
    · intro h n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hlim := hanti.measure_iInter (μ := μ) (fun n => measurableSet_Ici.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hlim
  have hc' : μ (Set.Ici x) < ENNReal.ofReal c :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 hc
  rw [hlim, iInf_lt_iff] at hc'
  obtain ⟨n, hn⟩ := hc'
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hmem : Set.Ioi (x - 1 / ((n : ℝ) + 1)) ∈ nhds x := Ioi_mem_nhds (by linarith)
  filter_upwards [hmem] with z hz
  unfold survival
  apply ENNReal.toReal_lt_of_lt_ofReal
  exact lt_of_le_of_lt (measure_mono (Set.Ici_subset_Ici.mpr (le_of_lt hz))) hn

lemma tsr_obj_usc (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) {β : ℝ → ℝ}
    (hβ : InFPlus β) (y : ℝ) :
    UpperSemicontinuousOn (objective P μ β y) (Set.Icc 0 y) := by
  have hq0 := P.hq0
  set g : ℝ → ℝ := fun ω => ω + β (y - ω) with hg
  have hgc : ContinuousOn g (Set.Icc 0 y) := by
    apply continuousOn_id.add
    apply hβ.2.1.comp (continuousOn_const.sub continuousOn_id)
    intro ω hω
    show (0 : ℝ) ≤ y - ω
    linarith [hω.2]
  intro x hx c hc
  set a := survival μ x
  set b := g x
  have hb : 0 ≤ b := by
    have := hβ.2.2.2 (y - x) (by linarith [hx.2])
    simp only [b, hg]; linarith [hx.1]
  have hfx : objective P μ β y x = P.q * a * b := rfl
  rw [hfx] at hc
  set ε := (c - P.q * a * b) / (P.q * (b + 2)) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  set η := min ε 1
  have hη : 0 < η := lt_min hεpos one_pos
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  have h1 : ∀ᶠ z in nhdsWithin x (Set.Icc 0 y), survival μ z < a + η :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (tsr_survival_usc μ hμ x (a + η) (by linarith))
  have h2 : ∀ᶠ z in nhdsWithin x (Set.Icc 0 y), g z ∈ Set.Ioo (b - η) (b + η) :=
    (hgc x hx).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [h1, h2] with z hz1 hz2
  have hH0 := tsr_survival_nonneg μ z
  have hH1 := tsr_survival_le_one μ hμ z
  have hgz : g z < b + η := hz2.2
  have e1 : survival μ z * g z ≤ survival μ z * (b + η) :=
    mul_le_mul_of_nonneg_left hgz.le hH0
  have e2 : survival μ z * b ≤ (a + η) * b := mul_le_mul_of_nonneg_right hz1.le hb
  have e3 : survival μ z * η ≤ η := by nlinarith
  have e4 : survival μ z * g z ≤ a * b + η * (b + 1) := by nlinarith
  have e5 : P.q * (η * (b + 1)) < c - P.q * a * b := by
    have : P.q * (ε * (b + 2)) = c - P.q * a * b := by
      rw [hε]; field_simp
    have h6 : η * (b + 1) < ε * (b + 2) := by nlinarith
    nlinarith
  show P.q * survival μ z * g z < c
  nlinarith

lemma tsr_attain (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) {β : ℝ → ℝ}
    (hβ : InFPlus β) {y : ℝ} (hy : 0 ≤ y) :
    ∃ ω ∈ Set.Icc 0 y, IsMaxOn (objective P μ β y) (Set.Icc 0 y) ω :=
  (tsr_obj_usc P μ hμ hβ y).exists_isMaxOn (Set.nonempty_Icc.2 hy) isCompact_Icc

lemma tsr_nonneg (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ)
    (Ω : ℝ → ℝ) (hΩb : BoundedOnNonneg Ω) (hΩ : SolvesCollected P μ Ω) :
    ∀ y, 0 ≤ y → 0 ≤ Ω y := by
  intro y hy
  rcases hy.eq_or_lt with h | h
  · rw [← h, hΩ.1]
  obtain ⟨C, hC⟩ := hΩb
  have hq0 := P.hq0
  have hq1 := P.hq1
  have hbdd : BddAbove (objective P μ Ω y '' Set.Icc 0 y) := by
    refine ⟨P.q * (y + C), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    unfold objective
    have hH0 := tsr_survival_nonneg μ z
    have hH1 := tsr_survival_le_one μ hμ z
    have hc := (abs_le.1 (hC (y - z) (by linarith [hz.2]))).2
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
    have : survival μ z * (z + Ω (y - z)) ≤ y + C := by
      rcases le_or_gt 0 (z + Ω (y - z)) with h0 | h0
      · nlinarith [hz.2]
      · nlinarith [hz.1]
    nlinarith
  have hle : objective P μ Ω y 0 ≤ Ω y := by
    rw [hΩ.2 y h]
    exact le_csSup hbdd (Set.mem_image_of_mem _ ⟨le_rfl, h.le⟩)
  unfold objective at hle
  rw [zero_add, sub_zero] at hle
  have hH0 := tsr_survival_nonneg μ 0
  have hH1 := tsr_survival_le_one μ hμ 0
  by_contra hneg
  rw [not_le] at hneg
  nlinarith [mul_nonneg hq0.le (sub_nonneg.2 hH1)]

theorem solution (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ)
    (Ω : ℝ → ℝ) (hΩb : BoundedOnNonneg Ω) (hΩc : ContinuousOn Ω (Set.Ici 0))
    (hΩ : SolvesCollected P μ Ω) :
    ∀ y, 0 ≤ y → ∃ ω ∈ targets P μ Ω y, Ω y = objective P μ Ω y ω := by
  intro y hy
  have hF : InFPlus Ω := ⟨hΩb, hΩc, hΩ.1, tsr_nonneg P μ hμ Ω hΩb hΩ⟩
  obtain ⟨ω, hω, hmax⟩ := tsr_attain P μ hμ hF hy
  refine ⟨ω, ⟨hω, fun ω' hω' => hmax hω'⟩, ?_⟩
  rcases hy.eq_or_lt with h | h
  · subst h
    have hω0 : ω = 0 := le_antisymm hω.2 hω.1
    subst hω0
    unfold objective
    rw [sub_self, hΩ.1]
    ring
  · rw [hΩ.2 y h]
    apply IsGreatest.csSup_eq
    refine ⟨Set.mem_image_of_mem _ hω, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmax hz
