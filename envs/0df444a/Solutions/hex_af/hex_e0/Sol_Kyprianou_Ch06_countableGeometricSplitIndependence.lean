-- Prove2me | solution 1 for Kyprianou.Ch06.countableGeometricSplitIndependence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:43:11.408146+00:00
-- url     : https://prove2.me/submissions/972f6167-f1ec-4822-b5a4-d9217dcf6929

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Set Function
open scoped ENNReal
set_option autoImplicit false

/-- Summing the split-time atoms with geometric weights gives independence. -/
theorem solution {Omega E F : Type} [MeasurableSpace Omega]
    [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (U : Omega → E) (V : Omega → F)
    (K L : Omega → Nat)
    (hK : Measurable K) (hL : Measurable L)
    (hU : Measurable U) (hV : Measurable V)
    (a : Set E → Nat → ENNReal) (b : Set F → Nat → ENNReal)
    (c : ENNReal)
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ k l,
      P {w | K w = k ∧ L w = l ∧ U w ∈ A ∧ V w ∈ B} =
        c * a A k * b B l) :
    ∀ A B, MeasurableSet A → MeasurableSet B →
      P {w | U w ∈ A ∧ V w ∈ B} =
        P {w | U w ∈ A} * P {w | V w ∈ B} := by
  have hh (A : Set E) (B : Set F) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      P {w | U w ∈ A ∧ V w ∈ B} =
        c * (∑' k, a A k) * (∑' l, b B l) := by
    let C (i : Nat × Nat) := {w | K w = i.1 ∧ L w = i.2 ∧ U w ∈ A ∧ V w ∈ B}
    have hm (i : Nat × Nat) : MeasurableSet (C i) :=
      (hK (measurableSet_singleton i.1)).inter ((hL (measurableSet_singleton i.2)).inter ((hU hA).inter (hV hB)))
    have hd : Pairwise (Disjoint on C) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro w hi hj
      exact hij (Prod.ext (hi.1.symm.trans hj.1) (hi.2.1.symm.trans hj.2.1))
    have he : {w | U w ∈ A ∧ V w ∈ B} = ⋃ i, C i := by
      ext w
      constructor
      · intro hw
        exact mem_iUnion.mpr ⟨(K w,L w),rfl,rfl,hw⟩
      · intro hw
        obtain ⟨i,hi⟩ := mem_iUnion.mp hw
        exact hi.2.2
    rw [he,measure_iUnion hd hm,ENNReal.tsum_prod']
    simp_rw [C,h A B hA hB,ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  let x := ∑' k, a univ k
  let y := ∑' l, b univ l
  have htotal : c*x*y = 1 := by
    simpa [x,y] using (hh univ univ MeasurableSet.univ MeasurableSet.univ).symm
  intro A B hA hB
  have hleft := hh A univ hA MeasurableSet.univ
  have hright := hh univ B MeasurableSet.univ hB
  simp only [mem_univ,and_true,true_and] at hleft hright
  rw [hh A B hA hB,hleft,hright]
  change c*(∑' k, a A k)*(∑' l, b B l) =
    (c*(∑' k, a A k)*y)*(c*x*(∑' l, b B l))
  calc
    _ = (c*(∑' k, a A k)*(∑' l, b B l)) * 1 := by rw [mul_one]
    _ = (c*(∑' k, a A k)*(∑' l, b B l)) * (c*x*y) := by rw [htotal]
    _ = _ := by ac_rfl
