-- Prove2me | solution 2 for Kyprianou.Ch05.creepingLimitFromPotentialLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:21:05.187046+00:00
-- url     : https://prove2.me/submissions/ca3bd8f7-d1d9-4704-8ed1-dc8a97ecc123

import Theorems.hex_41.hex_c5.Thm_Kyprianou_Ch05_creepingProbabilityTendstoZeroOfZeroDrift
import Theorems.hex_ca.hex_ee.Thm_Kyprianou_Ch05_creepingDensityBoundaryPositiveDriftV1
import Theorems.hex_25.hex_c1.Thm_Kyprianou_Ch05_creepingMarkovSandwichPositiveDriftV1
import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Theorems.hex_e7.hex_2f.Thm_Kyprianou_Ch05_creepingProbabilityOccupationMeasurePositiveDriftV1
import Theorems.hex_67.hex_20.Thm_Kyprianou_Ch05_creepingLimitFromSmallWindowAveragesV1
import Theorems.hex_19.hex_18.Thm_Kyprianou_Ch05_creepingWindowAverageFromDensityV1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Short-window averages converge by Blackwell and the creeping density. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ omega, Y 1 omega ∂P)
    (hNonLattice : NonLatticeMeasure (U 0))
    (hPotLim : ∀ y : Real, 0 < y →
      Tendsto (fun x : Real => ((U 0) (Set.Ioc x (x + y))).toReal)
        atTop (nhds (y / (∫ omega, Y 1 omega ∂P)))) :
  Tendsto (fun x : Real => creepingProbability P Y death x)
    atTop (nhds (d / (∫ omega, Y 1 omega ∂P))) := by
  rcases eq_or_lt_of_le hTriplet.2.1 with hd | hd
  · simpa [← hd] using creepingProbabilityTendstoZeroOfZeroDrift P Y Yleft death d Pi Phi
      hKilled hTriplet hLaplaceLaw hLeft U hPotential hFiniteMean hPositiveMean
      hNonLattice hPotLim hd.symm
  let p := creepingProbability P Y death
  have hL (t : NNReal) (theta : Real) (ht : 0 ≤ theta) :
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * (Phi theta-0)) := by
    simpa using hLaplaceLaw t theta ht
  obtain ⟨u,hu,_,_,hpu,hu0⟩ := creepingDensityBoundaryPositiveDriftV1 P Y Yleft death
    0 d Pi Phi hKilled hTriplet hL hLeft hd U hPotential
  have hpcont : ContinuousOn p (Ioi 0) :=
    (continuousOn_const.mul hu).congr (fun x hx => hpu x hx)
  have hp0 : Tendsto p (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1) := by
    have ht := hu0.const_mul d
    rw [show d * (1/d) = 1 by field_simp] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hpu x hx).symm
  have hInt (x r : Real) (hx : 0 < x) (hr : 0 < r) :
      IntervalIntegrable p volume x (x+r) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : x ≤ x+r)]
    exact hpcont.mono (fun t ht => hx.trans_le ht.1)
  have hId := creepingProbabilityOccupationMeasurePositiveDriftV1 P Y Yleft death
    0 d Pi Phi hKilled hTriplet hL hLeft hd U hPotential
  apply creepingLimitFromSmallWindowAveragesV1 p _
    (fun x _ => creepingProbabilityRangeV1 P Y death x)
    (creepingMarkovSandwichPositiveDriftV1 P Y Yleft death 0 d Pi Phi
      hKilled hTriplet hL hLeft hd)
  · intro e he
    have hev := (Metric.tendsto_nhds.mp hp0) e he
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨r/2,half_pos hr,?_⟩
    intro s hs
    have hs' : dist s 0 < r := by rw [Real.dist_eq,sub_zero,abs_of_pos hs.1]; linarith [hs.2]
    have hh := hR hs' hs.1
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).1]
  · exact hInt
  · intro r hr
    have h := ((hPotLim r hr).const_mul d).div_const r
    rw [show d * (r / (∫ w, Y 1 w ∂P)) / r =
      d / (∫ w, Y 1 w ∂P) by field_simp] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
    have hm (a b : Real) (ha : 0 < a) (hb : 0 < b) :
        AEStronglyMeasurable p (volume.restrict (Ioc a (a+b))) :=
      (hInt a b ha hb).1.aestronglyMeasurable
    rw [creepingWindowAverageFromDensityV1 p (U 0) d hd.le
      (fun t _ => (creepingProbabilityRangeV1 P Y death t).1) hm hId x r hx hr]
