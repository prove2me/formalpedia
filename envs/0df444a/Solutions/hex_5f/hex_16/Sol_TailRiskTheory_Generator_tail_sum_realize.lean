-- Prove2me | solution 1 for TailRiskTheory.Generator.tail_sum_realize
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:44:47.663598+00:00
-- url     : https://prove2.me/submissions/75d8009d-b0eb-4c0d-b739-b9863fd66f91

import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model

open MeasureTheory TailRiskTheory.Generator
open TailRiskSharing.TailConv (Linf)
open TailRiskSharing.VaRConv (distFn)
open scoped ENNReal


theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (p : ℝ) (_hp0 : 0 < p) (_hp1 : p < 1) (A B : Ω → ℝ) (_hA : A ∈ Linf P) (_hB : B ∈ Linf P),
      ∃ (LA LB LC : Ω → ℝ), LA ∈ Linf P ∧ LB ∈ Linf P ∧ LC ∈ Linf P ∧ IsPTailOf P p LA A ∧ IsPTailOf P p LB B ∧ IsPTailOf P p LC (fun ω => A ω + B ω) ∧ LC = fun ω => LA ω + LB ω) := by
  intro h
  let Ω := ULift.{0} Bool
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let a : Ω := ⟨false⟩
  let b : Ω := ⟨true⟩
  let P : Measure Ω := (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b
  have : IsProbabilityMeasure P := by
    constructor
    simp only [P, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, ENNReal.add_halves]
  let A : Ω → ℝ := fun w => if w.down then 1 else 0
  have hA : A ∈ Linf P := by
    refine ⟨?_, 1, Filter.Eventually.of_forall ?_⟩
    · intro s _
      trivial
    · intro w
      dsimp [A]
      split <;> norm_num
  -- Evaluate the distribution function at zero on the two equal atoms.
  have cdf (X : Ω → ℝ) : distFn P X 0 =
      (if X a ≤ 0 then (1 : ℝ)/2 else 0) + (if X b ≤ 0 then (1 : ℝ)/2 else 0) := by
    have hh : ((2 : ℝ≥0∞)⁻¹ + 2⁻¹) = 1 := by simpa using ENNReal.add_halves 1
    by_cases ha : X a ≤ 0 <;> by_cases hb : X b ≤ 0 <;>
      norm_num [distFn, P, measureReal_def, Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply, Set.indicator, ha, hb, hh, ENNReal.toReal_div]
  have h0 : distFn P A 0 = 1 / 2 := by
    rw [cdf]
    norm_num [A, a, b]
  obtain ⟨L, _, _, _, _, _, hL, _⟩ :=
    h P (1 / 2) (by norm_num) (by norm_num) A A hA hA
  have he := hL 0
  rw [h0, tailDistFn, cdf] at he
  by_cases ha : L a ≤ 0 <;> by_cases hb : L b ≤ 0 <;> norm_num [ha, hb] at he
