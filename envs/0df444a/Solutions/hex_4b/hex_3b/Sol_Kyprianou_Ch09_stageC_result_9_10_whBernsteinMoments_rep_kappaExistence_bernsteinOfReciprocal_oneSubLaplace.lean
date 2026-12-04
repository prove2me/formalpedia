-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_oneSubLaplace
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-04T07:55:02.006267+00:00
-- url     : https://prove2.me/submissions/694f05b1-d432-4068-b58c-c8ca0b7c9fef

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Theorems.hex_c8.hex_f5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
      (Q : ℕ → Polynomial ℝ)
      (hX : Kyprianou.Ch09.B1.SourceModel P X F)
      (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
      (hn : 1 ≤ n) (hq : 0 < q)
      (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
      (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
        (Kyprianou.Ch09.B1.expMaximum X e) n Q),
      ∃ (d0 : ℝ) (νH : Measure ℝ),
        0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
        IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
        (∀ θ : ℝ, 0 ≤ θ → 1 - (∫ pair, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e pair) ∂(P.prod ν)) =
          d0 * θ + ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  obtain ⟨hMeas, hnn, hprob, hIio⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
      P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  refine ⟨0, ((P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e)).restrict (Set.Ioi 0),
    le_rfl, ?_, ?_, ?_⟩
  · -- support: the restricted law charges nothing on Iic 0
    rw [Measure.restrict_apply measurableSet_Iic]
    have hempty : Set.Iic (0 : ℝ) ∩ Set.Ioi 0 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, h2⟩
      exact lt_irrefl 0 (lt_of_lt_of_le h2 h1)
    rw [hempty]
    exact measure_empty
  · -- integrability of (1 ∧ ·) against the restricted law
    show Integrable (fun x : ℝ => min x 1)
      ((((P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e)).restrict (Set.Ioi 0)).restrict
        (Set.Ioi 0))
    rw [Measure.restrict_restrict' measurableSet_Ioi, Set.inter_self]
    apply MeasureTheory.Integrable.of_bound (C := 1)
      (continuous_id.min continuous_const).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1 : min x 1 ≤ 1 := min_le_right x 1
    have h2 : (0 : ℝ) ≤ min x 1 := le_min (Set.mem_Ioi.mp hx).le (by norm_num)
    simp only [id_eq, Real.norm_eq_abs]
    rw [abs_of_nonneg h2]
    exact h1
  · -- the representation, one θ at a time
    intro θ hθ
    have hgcont : Continuous (fun x : ℝ => 1 - Real.exp (-θ * x)) :=
      continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hge : ∀ᵐ x ∂((P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e)), 0 ≤ x := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_Iio, not_le]
      rw [hset]
      exact hIio
    have hgint : Integrable (fun x : ℝ => 1 - Real.exp (-θ * x))
        ((P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e)) := by
      apply MeasureTheory.Integrable.of_bound (C := 1) hgcont.aestronglyMeasurable
      filter_upwards [hge] with x hx
      have h1 : Real.exp (-θ * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have e1 : -θ * x = -(θ * x) := by ring
        rw [e1]
        exact neg_nonpos.mpr (mul_nonneg hθ hx)
      have h2 : (0 : ℝ) ≤ Real.exp (-θ * x) := (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.exp (-θ * x))]
      linarith
    have hA : ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x))
          ∂(((P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e)).restrict (Set.Ioi 0))
        = ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x))
          ∂((P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e)) := by
      rw [Measure.restrict_restrict' measurableSet_Ioi, Set.inter_self]
    have hB : ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x))
          ∂((P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e))
        = ∫ x, (1 - Real.exp (-θ * x))
          ∂((P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e)) := by
      have hcompl : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, (1 - Real.exp (-θ * x))
          ∂((P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e)) = 0 := by
        have hae : ∀ᵐ x ∂((P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e)),
            x ∈ (Set.Ioi (0 : ℝ))ᶜ → (1 - Real.exp (-θ * x)) = 0 := by
          filter_upwards [hge] with x hx hxmem
          have hx0 : x = 0 := le_antisymm (by simpa using hxmem) hx
          rw [hx0]
          simp
        exact integral_eq_zero_of_ae
          ((ae_restrict_iff' measurableSet_Ioi.compl).mpr hae)
      have hadd := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ))
        measurableSet_Ioi hgint
      rw [hcompl, add_zero] at hadd
      exact hadd
    have hC : ∫ x, (1 - Real.exp (-θ * x))
          ∂((P.prod ν).map (Kyprianou.Ch09.B1.expMaximum X e))
        = ∫ p, (1 - Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e p)) ∂(P.prod ν) :=
      MeasureTheory.integral_map hMeas hgcont.aestronglyMeasurable
    have hexpint : Integrable (fun p => Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e p))
        (P.prod ν) := by
      obtain ⟨gY, hgYmeas, hgg⟩ := hMeas
      have h1 : Integrable (fun p => Real.exp (-θ * gY p)) (P.prod ν) := by
        apply MeasureTheory.Integrable.of_bound (C := 1)
          ((hgYmeas.const_mul (-θ)).exp.stronglyMeasurable.aestronglyMeasurable)
        filter_upwards [hnn, hgg] with p hp hpp
        have hp' : (0 : ℝ) ≤ gY p := by
          rw [← hpp]
          exact hp
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have e1 : -θ * gY p = -(θ * gY p) := by ring
        rw [e1]
        exact neg_nonpos.mpr (mul_nonneg hθ hp')
      apply h1.congr
      filter_upwards [hgg] with p hpp
      rw [hpp]
    have hD : ∫ p, (1 - Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e p)) ∂(P.prod ν)
        = 1 - ∫ p, Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e p) ∂(P.prod ν) := by
      have hsub := integral_sub (μ := P.prod ν) (f := fun _ => (1 : ℝ))
        (g := fun p => Real.exp (-θ * Kyprianou.Ch09.B1.expMaximum X e p))
        (integrable_const (1 : ℝ) : Integrable (fun _ => (1 : ℝ)) (P.prod ν)) hexpint
      simpa using hsub
    rw [zero_mul, zero_add, hA, hB, hC, hD]
