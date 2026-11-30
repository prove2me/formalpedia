-- Prove2me | solution 2 for Kyprianou.Ch05.finiteMeanCreepingProbabilityLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:25:21.105071+00:00
-- url     : https://prove2.me/submissions/25317195-9669-4e58-884b-bc7b2e49f6a2

import Theorems.hex_fc.hex_b2.Thm_Kyprianou_Ch05_subordinatorPotentialRenewalLimits
import Theorems.hex_41.hex_c5.Thm_Kyprianou_Ch05_creepingProbabilityTendstoZeroOfZeroDrift
import Theorems.hex_25.hex_c1.Thm_Kyprianou_Ch05_creepingMarkovSandwichPositiveDriftV1
import Theorems.hex_ca.hex_ee.Thm_Kyprianou_Ch05_creepingDensityBoundaryPositiveDriftV1
import Theorems.hex_e7.hex_2f.Thm_Kyprianou_Ch05_creepingProbabilityOccupationMeasurePositiveDriftV1
import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Theorems.hex_19.hex_18.Thm_Kyprianou_Ch05_creepingWindowAverageFromDensityV1
import Theorems.hex_67.hex_20.Thm_Kyprianou_Ch05_creepingLimitFromSmallWindowAveragesV1
open MeasureTheory Filter ProbabilityTheory Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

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
    (hNonLattice : NonLatticeMeasure (U 0)) :
  Tendsto (fun x : Real => creepingProbability P Y death x)
    atTop (nhds (d / (∫ omega, Y 1 omega ∂P)))  := by
  have hpot := (subordinatorPotentialRenewalLimits P Y death hKilled U hPotential
    hFiniteMean hPositiveMean).1 hNonLattice
  have hdn : 0 ≤ d := hTriplet.2.1
  rcases eq_or_lt_of_le hdn with hdz | hd
  · have h0 : d = 0 := hdz.symm
    rw [h0,zero_div]
    exact creepingProbabilityTendstoZeroOfZeroDrift P Y Yleft death d Pi Phi hKilled
      hTriplet hLaplaceLaw hLeft U hPotential hFiniteMean hPositiveMean hNonLattice hpot h0
  have hLap : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - 0)) := by
    simpa only [sub_zero] using hLaplaceLaw
  obtain ⟨u,hu,hup,huD,heq,hlim⟩ :=
    creepingDensityBoundaryPositiveDriftV1 P Y Yleft death 0 d Pi Phi hKilled
      hTriplet hLap hLeft hd U hPotential
  let p := creepingProbability P Y death
  have hcont : ContinuousOn p (Ioi 0) :=
    (continuousOn_const.mul hu).congr (fun x hx => heq x hx)
  have hp0 : Tendsto p (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h := hlim.const_mul d
    rw [mul_one_div_cancel hd.ne'] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (heq x hx).symm
  have hnear (e : ℝ) (he : 0 < e) : ∃ r : ℝ, 0 < r ∧
      ∀ s ∈ Ioc (0 : ℝ) r, 1-e < p s := by
    have h := hp0.eventually_const_lt (show 1-e < 1 by linarith)
    obtain ⟨r,hr,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    change 0 < r at hr
    refine ⟨r/2,half_pos hr,?_⟩
    intro s hs
    exact hsub ⟨hs.1,by linarith [hs.2]⟩
  have hint (x r : ℝ) (hx : 0 < x) (hr : 0 < r) :
      IntervalIntegrable p volume x (x+r) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : x ≤ x+r)]
    exact hcont.mono (fun s hs => hx.trans_le hs.1)
  have hid := creepingProbabilityOccupationMeasurePositiveDriftV1 P Y Yleft death 0 d Pi Phi
    hKilled hTriplet hLap hLeft hd U hPotential
  have havg (r : ℝ) (hr : 0 < r) :
      Tendsto (fun x : ℝ => (∫ t in x..(x+r), p t)/r) atTop
        (nhds (d / (∫ w, Y 1 w ∂P))) := by
    have h := ((hpot r hr).const_mul d).div_const r
    have hc : d * (r / (∫ w, Y 1 w ∂P)) / r =
        d / (∫ w, Y 1 w ∂P) := by field_simp
    rw [hc] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hm (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
        AEStronglyMeasurable p (volume.restrict (Ioc a (a+b))) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : a ≤ a+b)).mp
        (hint a b ha hb) |>.aestronglyMeasurable
    rw [creepingWindowAverageFromDensityV1 p (U 0) d hd.le
      (fun t _ => (creepingProbabilityRangeV1 P Y death t).1) hm hid x r hx hr]
  exact creepingLimitFromSmallWindowAveragesV1 p _ (fun x _ =>
    creepingProbabilityRangeV1 P Y death x)
    (creepingMarkovSandwichPositiveDriftV1 P Y Yleft death 0 d Pi Phi
      hKilled hTriplet hLap hLeft hd) hnear hint havg
