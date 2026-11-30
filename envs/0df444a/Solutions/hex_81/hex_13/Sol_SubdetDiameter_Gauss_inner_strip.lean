-- Prove2me | solution 1 for SubdetDiameter.Gauss.inner_strip
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:34.702774+00:00
-- url     : https://prove2.me/submissions/d0158d81-1bc3-474a-b18b-9f6173b46ddf

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
import Theorems.hex_ef.hex_c8.Thm_SubdetDiameter_Gauss_stdGaussian_density
import Theorems.hex_fa.hex_75.Thm_SubdetDiameter_Gauss_cone_second_moment
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
theorem solution (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) (hC : IsClosed C)
    (hsmul : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (ρ : ℝ) (hρ : 0 < ρ)
    (hball : Metric.ball u ρ ⊆ C) (ε : ℝ) (hε : 0 < ε) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) {x | x ∈ C ∧ ¬ Metric.ball x ε ⊆ C} ≤
      ENNReal.ofReal (ε / ρ * Real.sqrt n + (ε / ρ) ^ 2 / 2) *
        stdGaussian (EuclideanSpace ℝ (Fin n)) C := by
  set a : ℝ := ε / ρ with ha
  have ha0 : 0 < a := div_pos hε hρ
  set h : EuclideanSpace ℝ (Fin n) := a • u with hh
  have hnh : ‖h‖ = a := by rw [hh, norm_smul, hu, Real.norm_eq_abs, abs_of_pos ha0, mul_one]
  have huC : u ∈ C := hball (Metric.mem_ball_self hρ)
  have hhC : h ∈ C := hsmul u huC a ha0.le
  set T : Set (EuclideanSpace ℝ (Fin n)) := {x | x - h ∈ C} with hT
  have hTm : MeasurableSet T := (hC.preimage (continuous_id.sub continuous_const)).measurableSet
  have hTC : T ⊆ C := by
    intro x hx
    have := hadd _ hx h hhC
    simpa using this
  have hSsub : {x | x ∈ C ∧ ¬ Metric.ball x ε ⊆ C} ⊆ C \ T := by
    rintro x ⟨hxC, hx⟩
    refine ⟨hxC, fun hxT => hx ?_⟩
    intro y hy
    have hmem : u + a⁻¹ • (y - x) ∈ C := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ha0)]
      rw [Metric.mem_ball, dist_eq_norm] at hy
      rw [inv_mul_lt_iff₀ ha0, ha, div_mul_cancel₀ _ hρ.ne']
      exact hy
    have := hadd _ hxT _ (hsmul _ hmem a ha0.le)
    convert this using 1
    rw [smul_add, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul, ← hh]
    abel
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n with hc
  have hc0 : 0 ≤ c := by positivity
  set φ : EuclideanSpace ℝ (Fin n) → ENNReal := fun x =>
    ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2)) with hφ
  have hφm : Measurable φ := by
    apply ENNReal.measurable_ofReal.comp; fun_prop
  have hγ : stdGaussian (EuclideanSpace ℝ (Fin n)) = volume.withDensity φ :=
    SubdetDiameter.Gauss.stdGaussian_density n
  have hmom : ∫⁻ y in C, ‖y‖ₑ ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      ENNReal.ofReal (Real.sqrt n) * stdGaussian (EuclideanSpace ℝ (Fin n)) C := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : ∀ y : EuclideanSpace ℝ (Fin 0), ‖y‖ₑ = 0 := by
        intro y; rw [Subsingleton.elim y 0]; simp
      simp [this]
    · have h2 := SubdetDiameter.Gauss.cone_second_moment n C hC.measurableSet
        (fun x hx t ht => hsmul x hx t ht.le)
      set s : ℝ := Real.sqrt n
      have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
          ‖y‖ₑ ≤ ENNReal.ofReal (1 / (2 * s)) * ‖y‖ₑ ^ 2 + ENNReal.ofReal (s / 2) := by
        intro y
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have : 0 ≤ (‖y‖ - s) ^ 2 := sq_nonneg _
        rw [div_mul_eq_mul_div, one_mul, div_add_div _ _ (by positivity) (by norm_num),
          le_div_iff₀ (by positivity)]
        nlinarith
      calc ∫⁻ y in C, ‖y‖ₑ ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
          ≤ ∫⁻ y in C, (ENNReal.ofReal (1 / (2 * s)) * ‖y‖ₑ ^ 2 + ENNReal.ofReal (s / 2))
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := lintegral_mono hpt
        _ = ENNReal.ofReal (1 / (2 * s)) *
              ∫⁻ y in C, ‖y‖ₑ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) +
              ENNReal.ofReal (s / 2) * stdGaussian (EuclideanSpace ℝ (Fin n)) C := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
            setLIntegral_const, mul_comm (ENNReal.ofReal (s / 2))]
        _ ≤ ENNReal.ofReal (1 / (2 * s)) * ((n : ENNReal) *
              stdGaussian (EuclideanSpace ℝ (Fin n)) C) +
              ENNReal.ofReal (s / 2) * stdGaussian (EuclideanSpace ℝ (Fin n)) C := by
          gcongr
        _ = ENNReal.ofReal s * stdGaussian (EuclideanSpace ℝ (Fin n)) C := by
          rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          have : (n : ℝ) = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
          rw [this]; field_simp; ring
  have hγT : stdGaussian (EuclideanSpace ℝ (Fin n)) T = ∫⁻ y in C, φ (y + h) ∂volume := by
    rw [hγ, withDensity_apply _ hTm, ← lintegral_indicator hTm, ← lintegral_indicator hC.measurableSet]
    rw [← lintegral_add_right_eq_self (μ := volume) (T.indicator φ) h]
    congr 1; funext y
    by_cases hy : y ∈ C
    · have : y + h ∈ T := by simpa [hT] using hy
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem this]
    · have : y + h ∉ T := by simpa [hT] using hy
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem this]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      φ y ≤ φ (y + h) + φ y * ENNReal.ofReal (‖y‖ * a + a ^ 2 / 2) := by
    intro y
    simp only [hφ]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hn2 : ‖y + h‖ ^ 2 ≤ ‖y‖ ^ 2 + 2 * (‖y‖ * a + a ^ 2 / 2) := by
      have := norm_add_le y h
      rw [hnh] at this
      nlinarith [norm_nonneg (y + h), norm_nonneg y]
    have he : Real.exp (-‖y‖ ^ 2 / 2) * Real.exp (-(‖y‖ * a + a ^ 2 / 2)) ≤
        Real.exp (-‖y + h‖ ^ 2 / 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    have h1 := Real.add_one_le_exp (-(‖y‖ * a + a ^ 2 / 2))
    have hE : 0 ≤ Real.exp (-‖y‖ ^ 2 / 2) := (Real.exp_pos _).le
    have : 0 ≤ c * Real.exp (-‖y‖ ^ 2 / 2) := mul_nonneg hc0 hE
    nlinarith [mul_le_mul_of_nonneg_left h1 this, mul_le_mul_of_nonneg_left he hc0]
  have hmain : stdGaussian (EuclideanSpace ℝ (Fin n)) C ≤
      stdGaussian (EuclideanSpace ℝ (Fin n)) T +
        ENNReal.ofReal (a * Real.sqrt n + a ^ 2 / 2) * stdGaussian (EuclideanSpace ℝ (Fin n)) C := by
    have hγC : stdGaussian (EuclideanSpace ℝ (Fin n)) C = ∫⁻ y in C, φ y ∂volume := by
      rw [hγ, withDensity_apply _ hC.measurableSet]
    have hsplit : ∫⁻ y in C, φ y * ENNReal.ofReal (‖y‖ * a + a ^ 2 / 2) ∂volume =
        ENNReal.ofReal a * ∫⁻ y in C, ‖y‖ₑ ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) +
          ENNReal.ofReal (a ^ 2 / 2) * stdGaussian (EuclideanSpace ℝ (Fin n)) C := by
      have e1 : ∀ y : EuclideanSpace ℝ (Fin n), φ y * ENNReal.ofReal (‖y‖ * a + a ^ 2 / 2) =
          ENNReal.ofReal a * (φ y * ‖y‖ₑ) + ENNReal.ofReal (a ^ 2 / 2) * φ y := by
        intro y
        rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_add, ← ofReal_norm,
          ENNReal.ofReal_mul (norm_nonneg _)]
        ring
      simp_rw [e1]
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
        lintegral_const_mul _ hφm, hγC, hγ,
        setLIntegral_withDensity_eq_setLIntegral_mul _ hφm (by fun_prop) hC.measurableSet]
      rfl
    calc stdGaussian (EuclideanSpace ℝ (Fin n)) C = ∫⁻ y in C, φ y ∂volume := hγC
      _ ≤ ∫⁻ y in C, (φ (y + h) + φ y * ENNReal.ofReal (‖y‖ * a + a ^ 2 / 2)) ∂volume :=
          lintegral_mono hpt
      _ = stdGaussian (EuclideanSpace ℝ (Fin n)) T +
            (ENNReal.ofReal a * ∫⁻ y in C, ‖y‖ₑ ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) +
              ENNReal.ofReal (a ^ 2 / 2) * stdGaussian (EuclideanSpace ℝ (Fin n)) C) := by
          rw [lintegral_add_left (f := fun y => φ (y + h)) (hφm.comp (measurable_add_const h)), hγT, hsplit]
      _ ≤ stdGaussian (EuclideanSpace ℝ (Fin n)) T +
            (ENNReal.ofReal a * (ENNReal.ofReal (Real.sqrt n) *
              stdGaussian (EuclideanSpace ℝ (Fin n)) C) +
              ENNReal.ofReal (a ^ 2 / 2) * stdGaussian (EuclideanSpace ℝ (Fin n)) C) := by
          gcongr
      _ = stdGaussian (EuclideanSpace ℝ (Fin n)) T +
            ENNReal.ofReal (a * Real.sqrt n + a ^ 2 / 2) *
              stdGaussian (EuclideanSpace ℝ (Fin n)) C := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul ha0.le, ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  calc stdGaussian (EuclideanSpace ℝ (Fin n)) {x | x ∈ C ∧ ¬ Metric.ball x ε ⊆ C}
      ≤ stdGaussian (EuclideanSpace ℝ (Fin n)) (C \ T) := measure_mono hSsub
    _ = stdGaussian (EuclideanSpace ℝ (Fin n)) C - stdGaussian (EuclideanSpace ℝ (Fin n)) T :=
        measure_diff hTC hTm.nullMeasurableSet (measure_ne_top _ _)
    _ ≤ _ := tsub_le_iff_left.mpr hmain
