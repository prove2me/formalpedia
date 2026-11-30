-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.countableGridLipschitzMaximalTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:48:03.218516+00:00
-- url     : https://prove2.me/submissions/57eb3a34-f2c3-424c-906b-60de8dfd5419

import Theorems.hex_13.hex_ee.Thm_Kyprianou_Ch07_Bridges_finiteGridLipschitzMaximalTail
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (g : Real → Real) (hg : Measurable g) (hLip : ∀ x y : Real, g x ≤ g y + |y-x|)
    (samples : Nat → NNReal) (a : Real)
    (hGood : ∀ t : NNReal, t ≤ 1 →
      (1/2 : ENNReal) ≤ P {w | |X 1 w - X t w| ≤ a}) :
    P {w | ∃ i : Nat, samples i ≤ 1 ∧ 2*a < g (X (samples i) w)} *
      (1/2 : ENNReal) ≤ P {w | a < g (X 1 w)} := by
  classical
  obtain ⟨Y, hY, hm, he⟩ :=
    Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1 P X hX
  have hG (t : NNReal) (ht : t ≤ 1) :
      (1/2 : ENNReal) ≤ P {w | |Y 1 w - Y t w| ≤ a} := by
    have e : P {w | |Y 1 w - Y t w| ≤ a} = P {w | |X 1 w - X t w| ≤ a} := by
      apply measure_congr
      filter_upwards [he] with w hw
      change (|Y 1 w - Y t w| ≤ a) = (|X 1 w - X t w| ≤ a)
      rw [hw, hw]
    rw [e]
    exact hGood t ht
  let T (N : Nat) := ((Finset.range N).image samples).filter (fun t => t ≤ 1)
  let S (N : Nat) : Set Omega := {w | ∃ t ∈ T N, 2*a < g (Y t w)}
  have hT (N : Nat) (t : NNReal) (ht : t ∈ T N) : t ≤ 1 :=
    (Finset.mem_filter.mp ht).2
  have hS : Monotone S := by
    intro n m hnm w hw
    obtain ⟨t, ht, hwt⟩ := hw
    refine ⟨t, Finset.mem_filter.mpr ⟨?_, hT n t ht⟩, hwt⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
      ((Finset.mem_range.mp hi).trans_le hnm), rfl⟩
  have hU : (⋃ n : Nat, S n) =
      {w | ∃ i : Nat, samples i ≤ 1 ∧ 2*a < g (Y (samples i) w)} := by
    ext w
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, t, ht, hw⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      exact ⟨i, hT n (samples i) ht, hw⟩
    · rintro ⟨i, hi, hw⟩
      exact ⟨i+1, samples i, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i),rfl⟩,hi⟩,hw⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hS
  rw [hU] at hlim
  have hlim2 := ENNReal.Tendsto.mul_const (b := (1/2 : ENNReal)) hlim (Or.inr (by norm_num))
  have h := le_of_tendsto' hlim2 (fun n =>
    Kyprianou.Ch07.Bridges.finiteGridLipschitzMaximalTail
      P Y hY hm g hg hLip a (T n) (hT n) hG)
  have hleft : P {w | ∃ i : Nat, samples i ≤ 1 ∧ 2*a < g (Y (samples i) w)} =
      P {w | ∃ i : Nat, samples i ≤ 1 ∧ 2*a < g (X (samples i) w)} := by
    apply measure_congr
    filter_upwards [he] with w hw
    change (∃ i : Nat, samples i ≤ 1 ∧ 2*a < g (Y (samples i) w)) =
      (∃ i : Nat, samples i ≤ 1 ∧ 2*a < g (X (samples i) w))
    simp only [hw]
  have hright : P {w | a < g (Y 1 w)} = P {w | a < g (X 1 w)} := by
    apply measure_congr
    filter_upwards [he] with w hw
    change (a < g (Y 1 w)) = (a < g (X 1 w))
    rw [hw]
  rwa [hleft, hright] at h
