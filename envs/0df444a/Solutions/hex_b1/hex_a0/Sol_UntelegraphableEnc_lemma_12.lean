-- Prove2me | solution 1 for UntelegraphableEnc.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:54:02.308336+00:00
-- url     : https://prove2.me/submissions/63468e68-3040-4c38-9154-bb0e983689c8

import Mathlib

open Matrix MeasureTheory
open scoped ComplexOrder

namespace L12Aux

open Set

/-- `∫₀^∞ r^m e^{-r²} dr = ½ Γ((m+1)/2)`. -/
lemma radial (m : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ m * Real.exp (-r ^ 2) = (1 / 2) * Real.Gamma (((m : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (m : ℝ)) (by norm_num)
    (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [Real.rpow_natCast, Real.rpow_two]

/-- Polar decomposition of an integral of a function of the direction times a function of the
radius. -/
lemma polar (n : ℕ) (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ → ℝ) :
    ∫ v : EuclideanSpace ℝ (Fin n), f (‖v‖⁻¹ • v) * h ‖v‖ =
      (∫ ω, f ω ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) *
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * h r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  calc ∫ v : EuclideanSpace ℝ (Fin n), f (‖v‖⁻¹ • v) * h ‖v‖
      = ∫ x : ({(0)}ᶜ : Set (EuclideanSpace ℝ (Fin n))), f (‖x.1‖⁻¹ • x.1) * h ‖x.1‖
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          (fun v => f (‖v‖⁻¹ • v) * h ‖v‖), restrict_compl_singleton]
    _ = ∫ y, f y.1 * h y.2 ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) := by
        simpa using (Measure.measurePreserving_homeomorphUnitSphereProd
          (volume : Measure (EuclideanSpace ℝ (Fin n)))).integral_comp
          (Homeomorph.measurableEmbedding _)
          (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) =>
            f y.1 * h y.2)
    _ = (∫ ω, f ω ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) *
          ∫ r, h r.1 ∂(Measure.volumeIoiPow
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) :=
        integral_prod_mul (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => f ω)
          (fun r : Ioi (0 : ℝ) => h r)
    _ = _ := by
        rw [hdim]
        congr 1
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul,
          integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ (n - 1)) • h a,
          setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
        · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

end L12Aux

open L12Aux in
theorem solution (n : ℕ) (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => f ω)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    (∫ v : EuclideanSpace ℝ (Fin n), f (‖v‖⁻¹ • v) * Real.exp (-‖v‖ ^ 2) =
        (1 / 2) * Real.Gamma (n / 2) *
          ∫ ω, f ω ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) ∧
    (∫ v : EuclideanSpace ℝ (Fin n), f (‖v‖⁻¹ • v) * Real.exp (-‖v‖ ^ 2) * ‖v‖ ^ 2 =
        ((n : ℝ) / 4) * Real.Gamma (n / 2) *
          ∫ ω, f ω ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub hn]; push_cast; ring
  constructor
  · rw [polar n hn f (fun r => Real.exp (-r ^ 2)), radial (n - 1), hcast]
    ring
  · have e : ∀ v : EuclideanSpace ℝ (Fin n),
        f (‖v‖⁻¹ • v) * Real.exp (-‖v‖ ^ 2) * ‖v‖ ^ 2 =
          f (‖v‖⁻¹ • v) * (fun r => Real.exp (-r ^ 2) * r ^ 2) ‖v‖ := by
      intro v; ring
    simp_rw [e]
    rw [polar n hn f (fun r => Real.exp (-r ^ 2) * r ^ 2)]
    have e2 : ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * (Real.exp (-r ^ 2) * r ^ 2) =
        ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1 + 2) * Real.exp (-r ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      ring
    rw [e2, radial (n - 1 + 2)]
    have hc2 : (((n - 1 + 2 : ℕ) : ℝ) + 1) / 2 = (n : ℝ) / 2 + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hn]; push_cast; ring
    rw [hc2, Real.Gamma_add_one (by positivity)]
    ring
