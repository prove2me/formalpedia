-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.infra_smoothLaw_smoothLaw
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:56:00.702115+00:00
-- url     : https://prove2.me/submissions/d16dbd88-3751-4080-826c-6a9139611a3f

import Definitions.hex_71.hex_f7.Def_ParallelDiffusionLB_NearIsotropic_Gaussian

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open ParallelDiffusionLB.NearIsotropic

lemma F2_smoothLaw_eq_conv {d : ℕ} (μ : Measure (E d)) [SFinite μ] (τ : ℝ) :
    smoothLaw μ τ = (μ.prod ((stdGaussian (E d)).map (fun z => τ • z))).map (fun p => p.1 + p.2) := by
  unfold smoothLaw
  have h := Measure.map_prod_map μ (stdGaussian (E d)) (f := id) (g := fun z : E d => τ • z)
    measurable_id (by fun_prop)
  rw [Measure.map_id] at h
  rw [h, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

instance F2_isProb_smoothLaw {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ] (τ : ℝ) :
    IsProbabilityMeasure (smoothLaw μ τ) := by
  unfold smoothLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma F2_charFun_smoothLaw {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ] (τ : ℝ) (t : E d) :
    charFun (smoothLaw μ τ) t = charFun μ t * Complex.exp (-(τ ^ 2 * ‖t‖ ^ 2) / 2) := by
  have : IsProbabilityMeasure ((stdGaussian (E d)).map (fun z => τ • z)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  rw [F2_smoothLaw_eq_conv, charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_map_smul,
    charFun_stdGaussian]
  congr 2
  rw [norm_smul, Real.norm_eq_abs]
  have : ((|τ| : ℝ) : ℂ) ^ 2 = (τ : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, sq_abs]; push_cast; ring
  push_cast
  rw [mul_pow, this]

theorem solution {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (γ σ : ℝ) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) :
    smoothLaw (smoothLaw μ γ) σ = smoothLaw μ (Real.sqrt (γ ^ 2 + σ ^ 2)) := by
  apply Measure.ext_of_charFun
  ext t
  rw [F2_charFun_smoothLaw, F2_charFun_smoothLaw, F2_charFun_smoothLaw, mul_assoc,
    ← Complex.exp_add]
  congr 2
  have h2 : ((Real.sqrt (γ ^ 2 + σ ^ 2) : ℝ) : ℂ) ^ 2 = (γ : ℂ) ^ 2 + (σ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [h2]; ring
