-- Prove2me | solution 1 for NullConeAreaBand.positive_mass_iff_moment_margin
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T17:55:34.990384+00:00
-- url     : https://prove2.me/submissions/3d8cbf3b-d62d-480d-ab5e-d469ae792782

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open MeasureTheory Set Filter

noncomputable section

namespace LocalProof

variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α) [IsFiniteMeasure μ]
variable {f : α → ℝ}

private theorem integrable_power
    (hf : Measurable f) (hunit : ∀ x, f x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    Integrable (fun x => f x ^ n) μ := by
  apply (integrable_const (1 : ℝ)).mono' (hf.pow_const n).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hunit x).1 n)]
    exact pow_le_one₀ (hunit x).1 (hunit x).2

/-- A strict moment margin gives a quantitative lower bound on mass above the threshold. -/
theorem moment_upper_bound (hf : Measurable f) (hunit : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (c : ℝ) (n : ℕ) :
    (∫ x, f x ^ n ∂μ) ≤
      μ.real univ * c ^ n + μ.real {x | c < f x} * (1 - c ^ n) := by
  let above : Set α := {x | c < f x}
  have habove : MeasurableSet above := measurableSet_lt measurable_const hf
  have hconst : Integrable (fun _ : α => c ^ n) μ := integrable_const _
  have hind : Integrable (above.indicator (fun _ => 1 - c ^ n)) μ :=
    (integrable_const _).indicator habove
  have hpoint :
      (fun x => f x ^ n) ≤ᵐ[μ] fun x => c ^ n + above.indicator (fun _ => 1 - c ^ n) x := by
    apply Filter.Eventually.of_forall
    intro x
    change f x ^ n ≤ c ^ n + above.indicator (fun _ => 1 - c ^ n) x
    by_cases hx : x ∈ above
    · rw [indicator_of_mem hx]
      have h := pow_le_one₀ (hunit x).1 (hunit x).2 (n := n)
      linarith
    · rw [indicator_of_notMem hx, add_zero]
      exact pow_le_pow_left₀ (hunit x).1 (le_of_not_gt hx) n
  calc
    (∫ x, f x ^ n ∂μ) ≤ ∫ x, c ^ n + above.indicator (fun _ => 1 - c ^ n) x ∂μ :=
      integral_mono_ae (integrable_power μ hf hunit n) (hconst.add hind) hpoint
    _ = μ.real univ * c ^ n + μ.real {x | c < f x} * (1 - c ^ n) := by
      rw [integral_add hconst hind, integral_const, integral_indicator_const _ habove]
      simp [smul_eq_mul, above]

private theorem moment_lower_bound (hf : Measurable f)
    (hunit : ∀ x, f x ∈ Icc (0 : ℝ) 1) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    μ.real {x | d ≤ f x} * d ^ n ≤ ∫ x, f x ^ n ∂μ := by
  let above : Set α := {x | d ≤ f x}
  have habove : MeasurableSet above := measurableSet_le measurable_const hf
  have hind : Integrable (above.indicator (fun _ => d ^ n)) μ :=
    (integrable_const _).indicator habove
  have hpoint : above.indicator (fun _ => d ^ n) ≤ᵐ[μ] (fun x => f x ^ n) := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ above
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ hd hx n
    · rw [indicator_of_notMem hx]
      exact pow_nonneg (hunit x).1 n
  calc
    μ.real {x | d ≤ f x} * d ^ n = ∫ x, above.indicator (fun _ => d ^ n) x ∂μ := by
      rw [integral_indicator_const _ habove]
      simp [smul_eq_mul, above]
    _ ≤ ∫ x, f x ^ n ∂μ :=
      integral_mono_ae hind (integrable_power μ hf hunit n) hpoint

/-- The moment excess bounds the mass strictly above a threshold in the unit interval. -/
theorem mass_lower_bound (hf : Measurable f) (hunit : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 ≤ c) (hc₁ : c < 1) {n : ℕ} (hn : n ≠ 0) :
    ((∫ x, f x ^ n ∂μ) - μ.real univ * c ^ n) / (1 - c ^ n) ≤
      μ.real {x | c < f x} := by
  apply (div_le_iff₀ (sub_pos.mpr (pow_lt_one₀ hc hc₁ hn))).2
  linarith [moment_upper_bound μ hf hunit c n]

/-- Positive mass strictly above the threshold is detected by some finite power. -/
theorem positive_mass_iff_moment_margin
    (hf : Measurable f) (hunit : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 ≤ c) :
    μ {x | c < f x} ≠ 0 ↔
      ∃ n : ℕ, μ.real univ * c ^ n < ∫ x, f x ^ n ∂μ := by
  constructor
  · intro hmass
    let level (k : ℕ) : ℝ := c + (1 / 2 : ℝ) ^ k
    have hcover : {x | c < f x} = ⋃ k : ℕ, {x | level k ≤ f x} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hx)
          (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨k, by dsimp [level]; linarith⟩
      · rintro ⟨k, hk⟩
        have hpos : 0 < (1 / 2 : ℝ) ^ k := by positivity
        dsimp [level] at hk
        linarith
    have hlevel : ∃ k, μ {x | level k ≤ f x} ≠ 0 := by
      by_contra! hzero
      exact hmass (hcover ▸ measure_iUnion_null hzero)
    obtain ⟨k, hk⟩ := hlevel
    let d := level k
    have hcd : c < d := lt_add_of_pos_right c (by positivity)
    have hd : 0 < d := hc.trans_lt hcd
    have hkreal : 0 < μ.real {x | d ≤ f x} :=
      ENNReal.toReal_pos hk (measure_ne_top μ _)
    have huniv : 0 < μ.real univ := by
      apply ENNReal.toReal_pos _ (measure_ne_top μ _)
      intro h
      exact hk (nonpos_iff_eq_zero.mp (h ▸ measure_mono (subset_univ _)))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hkreal huniv)
      ((div_lt_one hd).2 hcd)
    rw [div_pow] at hn
    have hn' := (div_lt_div_iff₀ (pow_pos hd n) huniv).mp hn
    exact ⟨n, by simpa only [mul_comm (c ^ n) (μ.real univ)] using
      hn'.trans_le (moment_lower_bound μ hf hunit hd.le n)⟩
  · rintro ⟨n, hn⟩ hmass
    have hupper := moment_upper_bound μ hf hunit c n
    have hreal : μ.real {x | c < f x} = 0 := by
      change (μ {x | c < f x}).toReal = 0
      simp [hmass]
    rw [hreal, zero_mul, add_zero] at hupper
    exact (not_lt_of_ge hupper) hn


end LocalProof

theorem solution
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ}
    (hf : Measurable f) (hunit : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 ≤ c) :
    μ {x | c < f x} ≠ 0 ↔
      ∃ n : ℕ, μ.real univ * c ^ n < ∫ x, f x ^ n ∂μ := by
  exact LocalProof.positive_mass_iff_moment_margin μ hf hunit hc
