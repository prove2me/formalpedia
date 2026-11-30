-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.rescaleIndependentExponentialClockV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:52:04.324745+00:00
-- url     : https://prove2.me/submissions/18ad5574-1586-42d2-9ec3-52c3a89a1e92

import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Rescaling an independent exponential clock changes its rate and preserves path independence. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (e : Omega → NNReal) (he : Measurable e)
    (p q : Real) (hp : 0 < p) (hq : 0 < q)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    ∃ E : Omega → NNReal, Measurable E ∧
      (∀ t : NNReal, P {w | t < E w} =
        ENNReal.ofReal (Real.exp (-q*(t : Real)))) ∧
      (∀ (m : Nat) (times : Fin m → NNReal)
        (A : Fin m → Set Real) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {w | E w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
          P {w | E w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) := by
  let k : NNReal := (p/q).toNNReal
  have hk : 0 < k := Real.toNNReal_pos.mpr (div_pos hp hq)
  have hkR : (k : Real) = p/q := Real.coe_toNNReal _ (div_nonneg hp.le hq.le)
  refine ⟨fun w => k*e w,measurable_const.mul he,?_,?_⟩
  · intro t
    have hs : {w | t < k*e w} = {w | t/k < e w} := by
      ext w
      exact div_lt_iff₀' hk |>.symm
    rw [hs,hExp]
    congr 2
    rw [NNReal.coe_div,hkR]
    field_simp
  · intro m times A B hA hB
    let D := (fun t : NNReal => k*t) ⁻¹' B
    exact hind m times A D hA ((measurable_const.mul measurable_id) hB)
