-- Prove2me | solution 1 for BOLDSelect.Balance.bold_gamma_ratio_bounded_of_consistent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:46:16.771173+00:00
-- url     : https://prove2.me/submissions/253140ee-b51d-4cb0-81c2-c024a77007fe

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_10.hex_ad.Thm_BOLDSelect_Balance_sampleMean_mem
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_27.hex_ea.Thm_BOLDSelect_Balance_bold_same_order_of_consistent
import Theorems.hex_28.hex_33.Thm_BOLDSelect_Balance_gammaRate_ge_min
import Theorems.hex_fd.hex_88.Thm_BOLDSelect_Balance_gammaRate_le_mul_count

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
      limsup (fun n => gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar y /
        gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar z) atTop < ⊤ := by
  intro y z hy hz
  set N : ℕ → Fin M → ℕ := fun n => sampleCount xs n with hNdef
  set θ : ℕ → Fin M → ℝ := fun n => sampleMean θ0 w xs n with hθdef
  have hθΘ : ∀ n x, θ n x ∈ Θ x := fun n x =>
    sampleMean_mem θ0 w xs x (Θ x) (hΘ.1 x).2.1 (hθ0 x) (hwΘ x) n
  have hμH : ∀ x, μ x ∈ Ioo (a x) (b x) := fun x => (hH x).2
  have hlim : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)) := fun x =>
    sampleMean_tendsto θ0 w xs x (μ x) (hLLN x) (hcons x)
  have hord := bold_same_order_of_consistent hM Fam hFam μ hμ a b hH Θ hΘ hA1 hA2 hA3 w hwΘ hLLN
    θ0 hθ0 xs hxs hcons
  -- eventual bounds `N_x ≤ B N_y` in `[0, ∞)`
  have hB : ∀ x x', ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ᶠ n in atTop,
      (N n x : ℝ≥0∞) ≤ B * (N n x' : ℝ≥0∞) := by
    intro x x'
    obtain ⟨B, hB1, hB2⟩ := exists_between (hord x x')
    refine ⟨B, hB2.ne, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hB1, (hcons x').eventually_gt_atTop 0] with n hn hp
    have h0 : (N n x' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
    exact (ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _)).1 hn.le
  obtain ⟨B1, hB1t, hB1⟩ := hB y xstar
  obtain ⟨B2, hB2t, hB2⟩ := hB y z
  obtain ⟨c, hc, hlow⟩ := gammaRate_ge_min Fam μ a b hA1 N θ xstar z (hxstar z hz).ne'
    (hμH xstar) (hμH z) (hlim xstar) (hlim z)
  obtain ⟨C, hC0, hup⟩ := gammaRate_le_mul_count Fam hFam μ Θ a b hΘ hA2 N θ xstar y
    (hμH xstar) (hμH y) hθΘ (hlim xstar) (hlim y)
  set D := max B1 B2 * ENNReal.ofReal C / ENNReal.ofReal c
  have hD : D ≠ ⊤ := by
    refine ENNReal.div_ne_top (ENNReal.mul_ne_top (max_ne_top hB1t hB2t) ENNReal.ofReal_ne_top) ?_
    simpa using hc
  refine lt_of_le_of_lt (limsup_le_of_le (a := D) (by isBoundedDefault) ?_) (lt_top_iff_ne_top.2 hD)
  filter_upwards [hB1, hB2, hlow, hup] with n h1 h2 h3 h4
  apply ENNReal.div_le_of_le_mul
  have hmin : (N n y : ℝ≥0∞) ≤ max B1 B2 * ((min (N n xstar) (N n z) : ℕ) : ℝ≥0∞) := by
    rcases le_total (N n xstar) (N n z) with hm | hm
    · rw [min_eq_left hm]; exact h1.trans (by gcongr; exact le_max_left _ _)
    · rw [min_eq_right hm]; exact h2.trans (by gcongr; exact le_max_right _ _)
  have hc' : ENNReal.ofReal c ≠ 0 := by simpa using hc
  calc gammaRate Fam (N n) (θ n) xstar y ≤ (N n y : ℝ≥0∞) * ENNReal.ofReal C := h4
    _ ≤ max B1 B2 * ((min (N n xstar) (N n z) : ℕ) : ℝ≥0∞) * ENNReal.ofReal C := by gcongr
    _ = D * (ENNReal.ofReal c * ((min (N n xstar) (N n z) : ℕ) : ℝ≥0∞)) := by
        simp only [D]
        rw [div_eq_mul_inv]
        have : (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c = 1 :=
          ENNReal.inv_mul_cancel hc' ENNReal.ofReal_ne_top
        calc max B1 B2 * ((min (N n xstar) (N n z) : ℕ) : ℝ≥0∞) * ENNReal.ofReal C
            = max B1 B2 * ENNReal.ofReal C * ((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c) *
              ((min (N n xstar) (N n z) : ℕ) : ℝ≥0∞) := by rw [this]; ring
          _ = _ := by ring
    _ ≤ D * gammaRate Fam (N n) (θ n) xstar z := by gcongr

