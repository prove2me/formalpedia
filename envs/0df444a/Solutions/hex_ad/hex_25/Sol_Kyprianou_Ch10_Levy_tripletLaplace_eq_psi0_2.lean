-- Prove2me | solution 2 for Kyprianou.Ch10.Levy.tripletLaplace_eq_psi0
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T01:38:04.609457+00:00
-- url     : https://prove2.me/submissions/9ec9004d-1cf6-42ee-8ffc-f5b547b5a98a

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- F3: `tripletLaplace T.drift σ ν⁻ θ = ψ₀ θ` where `ν⁻` is the mirror of the
    embedded jump measure and `ψ₀ θ = psi T θ + T.killing`. No drift shift,
    no finite-first-moment hypothesis: `x = -z` turns `1_{-1<x}` into `1_{z<1}`. -/
theorem solution (T : Kyprianou.Ch10.Mechanism.Parameters) (σ : ℝ)
    (hσ : σ ^ 2 = (T.gaussianVariance : ℝ)) (θ : ℝ≥0) :
    Kyprianou.Ch08.tripletLaplace T.drift σ
        ((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg) (θ : ℝ) =
      Kyprianou.Ch10.Mechanism.psi T θ + (T.killing : ℝ) := by
  have hpt : ∀ z : ℝ≥0,
      (Real.exp ((θ : ℝ) * (-(z : ℝ))) - 1 -
        (if -1 < -(z : ℝ) then (θ : ℝ) * (-(z : ℝ)) else 0)) =
        Kyprianou.Ch10.Mechanism.jumpIntegrand θ z := by
    intro z
    unfold Kyprianou.Ch10.Mechanism.jumpIntegrand
    have harg : (θ : ℝ) * (-(z : ℝ)) = (-(θ : ℝ)) * (z : ℝ) := by ring
    by_cases hz : z < 1
    · have h1 : -1 < -(z : ℝ) := by
        have : (z : ℝ) < 1 := by exact_mod_cast hz
        linarith
      rw [if_pos h1, if_pos hz, harg]
      ring
    · have h1 : ¬ (-1 < -(z : ℝ)) := by
        have hz1 : (1 : ℝ) ≤ (z : ℝ) := by
          by_contra hc
          push_neg at hc
          exact hz (by exact_mod_cast hc)
        intro hlt
        have : (z : ℝ) < 1 := by linarith
        exact hz (by exact_mod_cast this)
      rw [if_neg h1, if_neg hz, harg]
      ring
  have hint : (∫ x : ℝ, (Real.exp ((θ : ℝ) * x) - 1 -
        (if -1 < x then (θ : ℝ) * x else 0))
          ∂((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg)) =
      ∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand θ z ∂T.jumps := by
    have hmap : (T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg =
        T.jumps.map (fun z : ℝ≥0 => -(z : ℝ)) := by
      rw [MeasureTheory.Measure.map_map measurable_neg measurable_coe_nnreal_real]
      rfl
    rw [hmap]
    have hφmeas : Measurable (fun z : ℝ≥0 => -(z : ℝ)) :=
      measurable_coe_nnreal_real.neg
    have hmeas : Measurable (fun x : ℝ => Real.exp ((θ : ℝ) * x) - 1 -
        (if -1 < x then (θ : ℝ) * x else 0)) := by
      apply Measurable.sub
      · exact (Real.measurable_exp.comp
          (measurable_id.const_mul (θ : ℝ))).sub measurable_const
      · exact Measurable.ite (measurableSet_Ioi (a := (-1 : ℝ)))
          (measurable_id.const_mul (θ : ℝ)) measurable_const
    calc (∫ x : ℝ, (Real.exp ((θ : ℝ) * x) - 1 -
            (if -1 < x then (θ : ℝ) * x else 0))
              ∂(T.jumps.map (fun z : ℝ≥0 => -(z : ℝ))))
        = ∫ z : ℝ≥0, (Real.exp ((θ : ℝ) * (-(z : ℝ))) - 1 -
            (if -1 < -(z : ℝ) then (θ : ℝ) * (-(z : ℝ)) else 0)) ∂T.jumps :=
          MeasureTheory.integral_map hφmeas.aemeasurable hmeas.aestronglyMeasurable
      _ = ∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand θ z ∂T.jumps := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with z
          exact hpt z
  unfold Kyprianou.Ch08.tripletLaplace Kyprianou.Ch10.Mechanism.psi
  rw [hσ, hint]
  ring
