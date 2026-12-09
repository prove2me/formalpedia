-- Prove2me | solution 1 for Noba2021.Bridges.compensatedSineIntegralBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:51:13.137138+00:00
-- url     : https://prove2.me/submissions/0f404d9c-5bb1-4260-a872-ea3c8138dfb4

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_00.hex_07.Thm_Noba2021_Bridges_sineCompensatedBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (hν : IsLevyMeasure μ)
    (hbig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 →
      |∫ z, Real.sin (t*z) - (if |z| < 1 then t*z else 0) ∂μ| ≤ B*|t| := by
  let S := {z : ℝ | |z| < 1}
  let g (z : ℝ) := if |z| < 1 then z^2 else |z|
  have hSm : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
  have hSc : Sᶜ = {z : ℝ | 1 ≤ |z|} := by ext z; simp [S,not_lt]
  have hg (z : ℝ) : 0 ≤ g z := by dsimp [g]; split <;> positivity
  have hmin : Integrable (fun z : ℝ => min 1 (z^2)) μ :=
    ⟨(show Measurable (fun z : ℝ => min 1 (z^2)) by fun_prop).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
        (fun z => le_min zero_le_one (sq_nonneg z)))).mpr hν.2⟩
  have hG : Integrable g μ := by
    rw [← integrableOn_univ, ← union_compl_self S, integrableOn_union]
    constructor
    · refine hmin.restrict.congr ?_
      filter_upwards [ae_restrict_mem hSm] with z hz
      have hh : |z| < 1 := hz
      have hq : z^2 ≤ 1 := by have hh' := abs_lt.mp hh; nlinarith
      simp [g,hh,min_eq_right hq]
    · refine (hSc.symm ▸ hbig).congr ?_
      filter_upwards [ae_restrict_mem hSm.compl] with z hz
      have hh : ¬ |z| < 1 := hz
      simp [g,hh]
  refine ⟨∫ z, g z ∂μ,integral_nonneg hg,?_⟩
  intro t ht
  have hp (z : ℝ) : |Real.sin (t*z) - (if |z| < 1 then t*z else 0)| ≤ |t| * g z := by
    by_cases hz : |z| < 1
    · simp only [g,if_pos hz]
      have htz : |t*z| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ ht (abs_nonneg z) hz.le
      have hs := Noba2021.Bridges.sineCompensatedBound (t*z) htz
      have hts : t^2 ≤ |t| := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      have hh := mul_le_mul_of_nonneg_right hts (sq_nonneg z)
      nlinarith [mul_nonneg (abs_nonneg t) (sq_nonneg z)]
    · simp only [g,if_neg hz,sub_zero,← abs_mul]
      exact Real.abs_sin_le_abs
  have hAe : ∀ᵐ z ∂μ, ‖Real.sin (t*z) - (if |z| < 1 then t*z else 0)‖ ≤ |t| * g z :=
    Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hp z
  have hI : Integrable (fun z => |t| * g z) μ := hG.const_mul _
  have h := norm_integral_le_of_norm_le hI hAe
  rw [Real.norm_eq_abs,integral_const_mul,mul_comm (|t|)] at h
  exact h
