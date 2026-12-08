-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_base_expansion_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:28:33.410723+00:00
-- url     : https://prove2.me/submissions/fe78bd46-1bc0-41b0-a063-b456401516ef

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (q m S K : ℝ) (hC : ContinuousOn W (Ici 0)) :
    (∀ x ≥ (0 : ℝ), LoeffenRenaud2010.base W q m S K x =
      S + K*(x-m*LoeffenRenaud2010.integratedScale W x +
        q*(∫ z in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W z)) +
        S*q*LoeffenRenaud2010.integratedScale W x) ∧
    (∀ x > (0 : ℝ), HasDerivAt (LoeffenRenaud2010.base W q m S K)
      (LoeffenRenaud2010.A W q m S K x) x) := by
  let I := LoeffenRenaud2010.integratedScale W
  let A := LoeffenRenaud2010.A W q m S K
  have intW (b : ℝ) (hb : 0 ≤ b) : IntervalIntegrable W volume 0 b :=
    (hC.mono (show Icc 0 b ⊆ Ici 0 from fun _ h => h.1)).intervalIntegrable_of_Icc hb
  have contI (b : ℝ) (hb : 0 ≤ b) : ContinuousOn I (Icc 0 b) := by
    change ContinuousOn (fun y => ∫ z in (0 : ℝ)..y, W z) (Icc 0 b)
    simpa only [uIcc_of_le hb] using intervalIntegral.continuousOn_primitive_interval'
      (intW b hb) (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 b)
  constructor
  · intro x hx
    have hW := intW x hx
    have hI : IntervalIntegrable I volume 0 x := (contI x hx).intervalIntegrable_of_Icc hx
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 x :=
      intervalIntegrable_const
    have H (y : ℝ) : LoeffenRenaud2010.A W q m S K y =
        K * (1 - m*W y + q*I y) + (S*q)*W y := rfl
    have hA : (∫ y in (0 : ℝ)..x, LoeffenRenaud2010.A W q m S K y) =
        K * (x - m*I x + q*(∫ y in (0 : ℝ)..x, I y)) + (S*q)*I x := by
      simp_rw [H]
      rw [intervalIntegral.integral_add
        (((hc.sub (hW.const_mul m)).add (hI.const_mul q)).const_mul K) (hW.const_mul (S*q)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hc.sub (hW.const_mul m)) (hI.const_mul q),
        intervalIntegral.integral_sub hc (hW.const_mul m),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp [I,LoeffenRenaud2010.integratedScale]
    rw [LoeffenRenaud2010.base,if_neg (not_lt_of_ge hx),hA]
    change S + (_+_) = S + _ + _
    ring
  · intro x hx
    have ac (b : ℝ) (hb : 0 ≤ b) : ContinuousOn A (Icc 0 b) := by
      have hw := hC.mono (show Icc 0 b ⊆ Ici 0 from fun _ h => h.1)
      change ContinuousOn (fun z => K * (1-m*W z+q*I z) + (S*q)*W z) (Icc 0 b)
      exact (((continuousOn_const.sub (hw.const_mul m)).add ((contI b hb).const_mul q)).const_mul K).add
        (hw.const_mul (S*q))
    have hac : ContinuousAt A x := (ac (x+1) (by linarith) x ⟨hx.le,by linarith⟩).continuousAt
      (Icc_mem_nhds hx (by linarith))
    have hMeas : StronglyMeasurableAtFilter A (𝓝 x) volume :=
      ⟨Icc 0 (x+1),Icc_mem_nhds hx (by linarith),
        (ac (x+1) (by linarith)).aestronglyMeasurable measurableSet_Icc⟩
    have H := (intervalIntegral.integral_hasDerivAt_right
      ((ac x hx.le).intervalIntegrable_of_Icc hx.le) hMeas hac).const_add S
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [LoeffenRenaud2010.base,not_lt_of_ge (le_of_lt (show 0 < y from hy)),A]
