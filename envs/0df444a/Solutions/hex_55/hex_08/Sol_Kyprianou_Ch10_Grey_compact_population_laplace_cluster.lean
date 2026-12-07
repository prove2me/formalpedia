-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.compact_population_laplace_cluster
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:57:10.472149+00:00
-- url     : https://prove2.me/submissions/09c94871-c090-4300-a295-9fc8d75f4f00

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_6e.hex_0f.Thm_Kyprianou_Ch10_Grey_compact_population_path_cluster
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Mathlib.MeasureTheory.Measure.Prokhorov

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {ι : Type} (P : ℕ → ProbabilityMeasure (ι → Mass)) :
    ∃ (ν : ProbabilityMeasure (ι → Mass)) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      ∀ (t : ι) (θ : Time), 0 < θ →
        Tendsto (fun n => ∫ p, (expNegMass θ (p t)).toReal ∂(P n : Measure (ι → Mass))) (U : Filter ℕ)
          (nhds (∫ p, (expNegMass θ (p t)).toReal ∂(ν : Measure (ι → Mass)))) := by
  classical
  obtain ⟨ν,U,hU,H⟩ := Kyprianou.Ch10.Grey.compact_population_path_cluster P
  refine ⟨ν,U,hU,?_⟩
  intro t θ hθ
  let J : Finset ι := {t}
  let j : J := ⟨t,Finset.mem_singleton_self _⟩
  let f : C(J → Mass, ℝ) :=
    ⟨fun a => (expNegMass θ (a j)).toReal,
      (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous θ hθ).2.comp (continuous_apply j)⟩
  let G := fun p : ProbabilityMeasure (J → Mass) => ∫ a, f a ∂(p : Measure (J → Mass))
  have hG : Continuous G := ProbabilityMeasure.continuous_integral_continuousMap f
  have H' := hG.continuousAt.tendsto.comp (H J)
  have he (p : ProbabilityMeasure (ι → Mass)) :
      G (p.map (Finset.measurable_restrict J).aemeasurable) =
        ∫ a, (expNegMass θ (a t)).toReal ∂(p : Measure (ι → Mass)) := by
    change (∫ a, f a ∂((p : Measure (ι → Mass)).map J.restrict)) = _
    exact integral_map (Finset.measurable_restrict J).aemeasurable f.continuous.measurable.aestronglyMeasurable
  rw [he ν] at H'
  exact H'.congr' (Eventually.of_forall fun n => he (P n))
