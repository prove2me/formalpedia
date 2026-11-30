-- Prove2me | solution 1 for Kyprianou.Ch05.atomlessOfVanishingWienerMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:45:24.255238+00:00
-- url     : https://prove2.me/submissions/eec2cc91-991e-488a-a204-cf8c056c3cd1

import Mathlib
import Theorems.hex_56.hex_c4.Thm_wiener_atom_sq_le_cesaro_measurable
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Vanishing characteristic function mean implies atomlessness. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z)
    (hmean : ∀ ε : ℝ≥0∞, 0 < ε → ∃ U0 : ℝ, ∀ U : ℝ, U0 ≤ U →
      (∫⁻ u in Icc (0 : ℝ) U, ENNReal.ofReal
        ((∫ ω, Real.cos (u * Z ω) ∂P)^2 +
          (∫ ω, Real.sin (u * Z ω) ∂P)^2) ∂volume) *
        (ENNReal.ofReal U)⁻¹ ≤ ε) :
    ∀ x : ℝ, P {ω | Z ω = x} = 0 := by
  intro x
  have key : ∀ ε : ℝ≥0∞, 0 < ε → (P {ω | Z ω = x}) ^ 2 ≤ ε + ε := by
    intro ε hε
    obtain ⟨U0, hU0⟩ := hmean ε hε
    obtain ⟨V0, hV0⟩ := wiener_atom_sq_le_cesaro_measurable P Z hZ x ε hε
    exact (hV0 (max U0 V0) (le_max_right _ _)).trans
      (add_le_add_left (hU0 (max U0 V0) (le_max_left _ _)) _)
  by_contra hne
  have hp : P {ω | Z ω = x} ≤ 1 := by
    rw [← measure_univ (μ := P)]
    exact measure_mono (Set.subset_univ _)
  set a : ℝ≥0∞ := (P {ω | Z ω = x}) ^ 2
  have hfin : a ≠ ⊤ := ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hp)
  have hpos : 0 < a := lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero 2 hne))
  have hε : (0 : ℝ≥0∞) < a / 2 / 2 :=
    ENNReal.div_pos (ENNReal.div_pos hpos.ne' (by norm_num)).ne' (by norm_num)
  have h1 := key _ hε
  have h2 : a / 2 / 2 + a / 2 / 2 = a / 2 := ENNReal.add_halves _
  have h3 : a / 2 < a := ENNReal.half_lt_self (pow_ne_zero 2 hne) hfin
  exact absurd (h1.trans_eq h2) (not_le.mpr h3)

