-- Prove2me | solution 1 for MultiunitProphetEVT.U_eventually_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:38:26.068951+00:00
-- url     : https://prove2.me/submissions/1481ba66-a8fb-46e2-b4d1-1f71d9ad180e

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

private lemma evdCDF_zero (γ : ℝ) : evdCDF γ 0 = Real.exp (-1) := by
  unfold evdCDF
  split_ifs with h h'
  · simp
  · simp
  · simp at h'
  · simp at h'

private lemma evdCDF_continuousAt_zero (γ : ℝ) : ContinuousAt (evdCDF γ) 0 := by
  by_cases h : γ = 0
  · subst h
    have : evdCDF 0 = fun x => Real.exp (-Real.exp (-x)) := by
      funext x; simp [evdCDF]
    rw [this]; fun_prop
  · have hev : (fun x : ℝ => Real.exp (-((1 + γ * x) ^ (-1 / γ)))) =ᶠ[nhds 0] evdCDF γ := by
      have hopen : IsOpen {x : ℝ | 0 < 1 + γ * x} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) ∈ {x : ℝ | 0 < 1 + γ * x})] with x hx
      simp only [evdCDF, if_neg h, if_pos (show 0 < 1 + γ * x from hx)]
    refine ContinuousAt.congr ?_ hev
    have h1 : ContinuousAt (fun x : ℝ => 1 + γ * x) 0 := by fun_prop
    have h2 : ContinuousAt (fun x : ℝ => (1 + γ * x) ^ (-1 / γ)) 0 :=
      h1.rpow_const (Or.inl (by simp))
    exact (h2.neg).rexp

/-- A law in some extreme value domain is not the point mass at `0`. -/
private lemma cdf_zero_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) : cdf μ 0 < 1 := by
  obtain ⟨a, b, -, hconv⟩ := hD
  have hlim := hconv 0 (evdCDF_continuousAt_zero γ)
  rw [evdCDF_zero] at hlim
  by_contra hF
  have hF1 : cdf μ 0 = 1 := le_antisymm (cdf_le_one μ 0) (not_lt.mp hF)
  -- every value of the cdf is 0 or 1
  have h01 : ∀ y : ℝ, cdf μ y = 0 ∨ cdf μ y = 1 := by
    intro y
    rcases lt_or_ge y 0 with hy | hy
    · left
      rw [cdf_eq_real]
      have : μ (Iic y) = 0 := measure_mono_null (Iic_subset_Iio.mpr hy) hμ
      simp [Measure.real, this]
    · right
      exact le_antisymm (cdf_le_one μ y) (hF1 ▸ (cdf μ).mono hy)
  have hval : ∀ n : ℕ, (cdf μ (a n * 0 + b n)) ^ n = 0 ∨ (cdf μ (a n * 0 + b n)) ^ n = 1 := by
    intro n
    rcases h01 (a n * 0 + b n) with h | h
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · right; simp [hn]
      · left; rw [h]; exact zero_pow hn.ne'
    · right; rw [h, one_pow]
  have he0 : (0 : ℝ) < Real.exp (-1) := Real.exp_pos _
  have he1 : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  set ε := min (Real.exp (-1)) (1 - Real.exp (-1)) with hε
  have hεpos : 0 < ε := lt_min he0 (by linarith)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hεpos
  have := hN N le_rfl
  rw [Real.dist_eq] at this
  simp only at this
  rcases hval N with h | h <;> rw [h] at this
  · simp only [zero_sub, abs_neg, abs_of_pos he0] at this
    exact absurd this (not_lt.mpr (min_le_left _ _))
  · rw [abs_of_pos (by linarith)] at this
    exact absurd this (not_lt.mpr (min_le_right _ _))

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (γ : ℝ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∀ᶠ n : ℕ in atTop, 0 < U μ n := by
  have hF0 := cdf_zero_lt_one μ hμ γ hD
  -- a level strictly between F(0) and 1
  set p := (cdf μ 0 + 1) / 2 with hp
  have hp0 : cdf μ 0 < p := by rw [hp]; linarith
  have hp1 : p < 1 := by rw [hp]; linarith
  -- right-continuity at 0 gives δ > 0 with F(δ) < p
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ cdf μ δ < p := by
    have hrc : ContinuousWithinAt (cdf μ) (Ioi 0) 0 :=
      ((cdf μ).right_continuous 0).mono Ioi_subset_Ici_self
    have hev : ∀ᶠ y in nhdsWithin (0 : ℝ) (Ioi 0), cdf μ y < p :=
      hrc.eventually (gt_mem_nhds hp0)
    obtain ⟨y, hy1, hy2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨y, hy2, hy1⟩
  have hlev : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (nhds 1) := by
    have := tendsto_one_div_atTop_nhds_zero_nat.const_sub (1 : ℝ)
    simpa using this
  filter_upwards [hlev.eventually (lt_mem_nhds hp1), eventually_gt_atTop 0] with n hn hn0
  -- the defining set lies to the right of δ
  set S := {v : ℝ | 1 - 1 / (n : ℝ) ≤ cdf μ v} with hS
  have hne : S.Nonempty := by
    have h1 : (1 : ℝ) - 1 / n < 1 := by
      have : (0 : ℝ) < 1 / n := by positivity
      linarith
    obtain ⟨v, hv⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds h1)).exists
    exact ⟨v, hv.le⟩
  have hlb : ∀ v ∈ S, δ ≤ v := by
    intro v hv
    by_contra h
    push Not at h
    have := (cdf μ).mono h.le
    simp only [hS, mem_ofPred_eq] at hv
    linarith
  have : δ ≤ U μ n := le_csInf hne hlb
  linarith
