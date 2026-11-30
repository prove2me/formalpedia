-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertFinitePositiveIntensityNormalisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:53:18.983155+00:00
-- url     : https://prove2.me/submissions/50768daf-a679-462d-a928-2db7301f09c0

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Normalise any finite positive-mark intensity, including the zero measure. -/
theorem solution (mu : Measure Real) [IsFiniteMeasure mu]
    (hp : ∀ᵐ x ∂mu, 0 < x) :
    ∃ (r : NNReal) (F : Measure Real), IsProbabilityMeasure F ∧
      (∀ᵐ x ∂F, 0 < x) ∧ (r : ENNReal) = mu univ ∧ mu = (r : ENNReal) • F := by
  let r : NNReal := (mu univ).toNNReal
  have hr : (r : ENNReal) = mu univ := ENNReal.coe_toNNReal (measure_ne_top mu univ)
  by_cases hz : r = 0
  · have hmu : mu = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [← hr,hz,ENNReal.coe_zero]
    refine ⟨r,Measure.dirac 1,inferInstance,?_,hr,?_⟩
    · simp [ae_dirac_iff]
    · simp [hmu,hz]
  · let F : Measure Real := (r : ENNReal)⁻¹ • mu
    have hF : IsProbabilityMeasure F := ⟨by
      simp [F,Measure.smul_apply,← hr,ENNReal.inv_mul_cancel,hz]⟩
    have hFpos : ∀ᵐ x ∂F, 0 < x := by
      rw [ae_iff] at hp ⊢
      simp [F,Measure.smul_apply,show mu {a : Real | a ≤ 0} = 0 from by simpa only [not_lt] using hp]
    refine ⟨r,F,hF,hFpos,hr,?_⟩
    change mu = (r : ENNReal) • ((r : ENNReal)⁻¹ • mu)
    rw [smul_smul,ENNReal.mul_inv_cancel (by exact_mod_cast hz) ENNReal.coe_ne_top,one_smul]
