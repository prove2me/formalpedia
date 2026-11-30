-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.countableVariableEndpointCrossingBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:55:02.972132+00:00
-- url     : https://prove2.me/submissions/69147918-4dc3-42dc-b4ae-8af69ba25e3b

import Theorems.hex_fa.hex_4e.Thm_Kyprianou_Ch07_Bridges_finiteVariableEndpointCrossingBound
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.MeasureSpace
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (a b : Real) (samples : Nat → NNReal) (v : NNReal → NNReal)
    (hv : ∀ t, t ≤ v t)
    (hGood : ∀ t, (1/2 : ENNReal) ≤ P {w | |X (v t) w-X t w| ≤ a}) :
    P {w | ∃ i : Nat, b+a < X (samples i) w} * (1/2 : ENNReal) ≤
      P {w | ∃ i : Nat, b < X (v (samples i)) w} := by
  classical
  obtain ⟨Y,hY,hm,he⟩ := Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1 P X hX
  have hG (t : NNReal) : (1/2 : ENNReal) ≤ P {w | |Y (v t) w-Y t w|≤a} := by
    have e : P {w | |Y (v t) w-Y t w|≤a} = P {w | |X (v t) w-X t w|≤a} := by
      apply measure_congr
      filter_upwards [he] with w hw
      change (|Y (v t) w-Y t w|≤a) = (|X (v t) w-X t w|≤a)
      rw [hw,hw]
    rw [e]
    exact hGood t
  let T (N : Nat) := (Finset.range N).image samples
  let S (N : Nat) : Set Omega := {w | ∃ t∈T N, b+a<Y t w}
  have hS : Monotone S := by
    intro n m hnm w hw
    obtain ⟨t,ht,hwt⟩ := hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨samples i,Finset.mem_image.mpr ⟨i,
      Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hnm),rfl⟩,hwt⟩
  have hU : (⋃ n : Nat,S n) = {w | ∃ i : Nat,b+a<Y (samples i) w} := by
    ext w
    simp only [mem_iUnion,mem_ofPred_eq]
    constructor
    · rintro ⟨n,t,ht,hw⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨i,hw⟩
    · rintro ⟨i,hw⟩
      exact ⟨i+1,samples i,Finset.mem_image.mpr
        ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self i),rfl⟩,hw⟩
  have hlim := tendsto_measure_iUnion_atTop (μ:=P) hS
  rw [hU] at hlim
  have hlim2 := ENNReal.Tendsto.mul_const (b := (1/2 : ENNReal)) hlim (Or.inr (by norm_num))
  have hbound (N : Nat) : P (S N)*(1/2:ENNReal) ≤
      P {w | ∃ i : Nat,b<Y (v (samples i)) w} := by
    apply (Kyprianou.Ch07.Bridges.finiteVariableEndpointCrossingBound P Y hY hm a b (T N) v
      (fun t _ => hv t) (fun t _ => hG t)).trans
    apply measure_mono
    rintro w ⟨t,ht,hw⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨i,hw⟩
  have hh := le_of_tendsto' hlim2 hbound
  have hleft : P {w | ∃ i : Nat,b+a<Y (samples i) w} =
      P {w | ∃ i : Nat,b+a<X (samples i) w} := by
    apply measure_congr
    filter_upwards [he] with w hw
    change (∃ i : Nat,b+a<Y (samples i) w) = (∃ i : Nat,b+a<X (samples i) w)
    simp only [hw]
  have hright : P {w | ∃ i : Nat,b<Y (v (samples i)) w} =
      P {w | ∃ i : Nat,b<X (v (samples i)) w} := by
    apply measure_congr
    filter_upwards [he] with w hw
    change (∃ i : Nat,b<Y (v (samples i)) w) = (∃ i : Nat,b<X (v (samples i)) w)
    simp only [hw]
  rwa [hleft,hright] at hh
