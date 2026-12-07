-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.shared_cumulant_mechanism_gives_same_rational_population_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T02:48:34.050276+00:00
-- url     : https://prove2.me/submissions/9a3bc915-df46-44e1-90fd-8aaa02263d4e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_e0.hex_cf.Thm_Kyprianou_Ch10_Grey_population_laplace_determines_law
import Theorems.hex_41.hex_a2.Thm_Kyprianou_Ch10_Grey_same_branching_mechanism_has_same_laplace_marginals
import Theorems.hex_6e.hex_6d.Thm_Kyprianou_Ch10_Grey_equal_markov_transitions_give_same_population_path_law
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false
open MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal

theorem solution {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (Y : CSBPRaw Ω) (Z : CSBPRaw D) (T : Mechanism.Parameters)
    (hBY : HasBranching Y) (hBZ : HasBranching Z)
    (hMY : HasPathMarkov Y) (hMZ : HasPathMarkov Z)
    (hTY : HasIdentifiedMechanism Y T) (hTZ : HasIdentifiedMechanism Z T)
    (x : Time) :
    (Y.law x).map (fun w (q : ℚ) => Y.process (Real.toNNReal (q : ℝ)) w) =
      (Z.law x).map (fun w (q : ℚ) => Z.process (Real.toNNReal (q : ℝ)) w) := by
  obtain ⟨u,hu,hYu⟩ := hTY
  obtain ⟨v,hv,hZv⟩ := hTZ
  have E (t : Time) : extendedTransition Y t = extendedTransition Z t := by
    funext a
    by_cases ha : a = ⊤
    · simp [ha,extendedTransition_top]
    · lift a to ℝ≥0 using ha with r
      rw [extendedTransition_finite,extendedTransition_finite]
      letI := Y.probability r
      letI := Z.probability r
      let p : ProbabilityMeasure Mass :=
        ⟨transition Y t r, Measure.isProbabilityMeasure_map (Y.measurable_coordinate t).aemeasurable⟩
      let q : ProbabilityMeasure Mass :=
        ⟨transition Z t r, Measure.isProbabilityMeasure_map (Z.measurable_coordinate t).aemeasurable⟩
      have h := Kyprianou.Ch10.Grey.population_laplace_determines_law p q ?_
      · exact congrArg (fun a : ProbabilityMeasure Mass => (a : Measure Mass)) h
      · intro n hn
        have hK := (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous
          (n : Time) (by exact_mod_cast Nat.pos_of_ne_zero hn)).1.measurable
        change (∫⁻ z, expNegMass (n : Time) z ∂(Y.law r).map (Y.process t)) =
          ∫⁻ z, expNegMass (n : Time) z ∂(Z.law r).map (Z.process t)
        rw [lintegral_map hK (Y.measurable_coordinate t),lintegral_map hK (Z.measurable_coordinate t)]
        exact Kyprianou.Ch10.Grey.same_branching_mechanism_has_same_laplace_marginals
          Y Z T u v hu hv hYu hZv r t n
  let R (p : Time → Mass) (q : ℚ) := p (Real.toNNReal (q : ℝ))
  have hR : Measurable R := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have H := Kyprianou.Ch10.Grey.equal_markov_transitions_give_same_population_path_law Y Z hBY hBZ hMY hMZ E x
  have HY : Measurable (fun w t => Y.process t w) := measurable_pi_lambda _ Y.measurable_coordinate
  have HZ : Measurable (fun w t => Z.process t w) := measurable_pi_lambda _ Z.measurable_coordinate
  change (Y.law x).map (R ∘ fun w t => Y.process t w) =
    (Z.law x).map (R ∘ fun w t => Z.process t w)
  rw [← Measure.map_map hR HY,← Measure.map_map hR HZ,H]
