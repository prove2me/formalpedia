-- Prove2me | solution 1 for Kyprianou.Ch06.meshFixedPersistence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:47:12.4372+00:00
-- url     : https://prove2.me/submissions/46ede0c4-6483-4940-b3aa-85c852a0bd25

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A right-continuous path with arbitrarily early strict positive values
eventually violates persistence on every sufficiently fine uniform mesh. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : ∀ t, Measurable (X t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hHit : ∀ᵐ w ∂P, ∀ d : NNReal, 0<d → ∃ t : NNReal, 0<t ∧ t<d ∧ 0<X t w)
    (d : NNReal) (hd : 0<d) :
    Tendsto (fun h : NNReal => P {w | ∀ j : Nat, 0<j → (j:NNReal)*h≤d → X ((j:NNReal)*h) w≤0})
      (𝓝[>] (0:NNReal)) (𝓝 0) := by
  let A (h : NNReal) : Set Omega := {w | ∀ j : Nat, 0<j → (j:NNReal)*h≤d → X ((j:NNReal)*h) w≤0}
  have hA (h : NNReal) : MeasurableSet (A h) := by
    rw [show A h = ⋂ j : Nat, {w | 0<j → (j:NNReal)*h≤d → X ((j:NNReal)*h) w≤0} by ext w; simp [A]]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : 0<j ∧ (j:NNReal)*h≤d
    · simpa [hj.1,hj.2] using measurableSet_le (hX ((j:NNReal)*h)) measurable_const
    · rcases not_and_or.mp hj with he|he <;> simp [he]
  have hEvent : ∀ᵐ w ∂P, ∀ᶠ h in 𝓝[>] (0:NNReal), w∈A h ↔ w∈(∅ : Set Omega) := by
    filter_upwards [hRC,hHit] with w hw hh
    obtain ⟨t,ht,htd,hpos⟩ := hh d hd
    have hv : ∀ᶠ u in 𝓝[Ici t] t, 0<X u w :=
      (hw t).tendsto (Ioi_mem_nhds hpos)
    obtain ⟨e,he,hu⟩ := Metric.mem_nhdsWithin_iff.mp hv
    have hsmall : 0<min e ((d:Real)-(t:Real)) := lt_min he (sub_pos.mpr (by exact_mod_cast htd))
    filter_upwards [Ioo_mem_nhdsGT (show (0:NNReal)<(min e ((d:Real)-(t:Real))).toNNReal from Real.toNNReal_pos.mpr hsmall)] with h hhm
    have hh0 : 0<h := hhm.1
    have hhR : (h:Real)<min e ((d:Real)-(t:Real)) := by
      have hlt : (h:Real)<((min e ((d:Real)-(t:Real))).toNNReal:Real) := by exact_mod_cast hhm.2
      rwa [Real.coe_toNNReal _ hsmall.le] at hlt
    let j := Nat.ceil ((t:Real)/(h:Real))
    have hj : 0<j := Nat.one_le_ceil_iff.mpr (div_pos (by exact_mod_cast ht) (by exact_mod_cast hh0))
    have hlo : (t:Real)≤(j:Real)*(h:Real) := (div_le_iff₀ (by exact_mod_cast hh0)).mp (Nat.le_ceil _)
    have hhi : (j:Real)*(h:Real)<(t:Real)+(h:Real) := by
      have hx := Nat.ceil_lt_add_one (a := (t:Real)/(h:Real)) (by positivity)
      calc
        _ < ((t:Real)/(h:Real)+1)*(h:Real) := mul_lt_mul_of_pos_right hx (by exact_mod_cast hh0)
        _ = _ := by rw [add_mul,div_mul_cancel₀ _ (by exact_mod_cast ne_of_gt hh0),one_mul]
    have htd' : (j:NNReal)*h≤d := by
      exact_mod_cast (show (j:Real)*(h:Real)≤(d:Real) by linarith [lt_of_lt_of_le hhR (min_le_right _ _)])
    have htu : (j:NNReal)*h∈Ici t := by exact_mod_cast hlo
    have hdist : dist ((j:NNReal)*h) t<e := by
      rw [NNReal.dist_eq]
      change |(j:Real)*(h:Real)-(t:Real)|<e
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith [lt_of_lt_of_le hhR (min_le_left _ _)]
    have hpositive : 0<X ((j:NNReal)*h) w := hu ⟨Metric.mem_ball.mpr hdist,htu⟩
    simp only [mem_empty_iff_false,iff_false]
    intro ha
    exact (not_le_of_gt hpositive) (ha j hj htd')
  simpa [A] using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (𝓝[>] (0:NNReal)) MeasurableSet.empty hA hEvent
