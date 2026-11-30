-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneDensityInfinityReverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:29:43.822123+00:00
-- url     : https://prove2.me/submissions/40aec35a-3d06-4377-9f45-29337280f352

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Theorems.hex_4d.hex_05.Thm_Kyprianou_Ch05_regularVariationRatioFromNormalised
import Theorems.hex_86.hex_52.Thm_Kyprianou_Ch05_densityInfinityClampedDyadicBound
import Theorems.hex_af.hex_c4.Thm_Kyprianou_Ch05_densityPowerEnvelopeIntegrable
import Theorems.hex_b0.hex_e6.Thm_Kyprianou_Ch05_densityIntegralScaleRatio
import Theorems.hex_9f.hex_c6.Thm_Kyprianou_Ch05_densityRatioIntegralLimit
import Theorems.hex_62.hex_d9.Thm_Kyprianou_Ch05_densityNormaliserDiverges
import Theorems.hex_e8.hex_7e.Thm_Kyprianou_Ch05_densityInitialMassNegligible
import Theorems.hex_ba.hex_39.Thm_Kyprianou_Ch05_densityCumulativeIntegral
import Theorems.hex_46.hex_54.Thm_Kyprianou_Ch05_densityTruncatedMassDifference
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

/-- Integrate an eventually monotone regularly varying density at infinity. -/
theorem solution
    (U : Measure Real) (u L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L) (hRho : 0 < rho)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun x : Real => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hMeasurable : Measurable u)
    (hLocallyFinite : ∀ a : Real, U (Icc 0 a) < ⊤)
    (hEventuallyMonotone : UltimatelyMonotone u) :
    Tendsto (fun x : Real => u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
      atTop (nhds 1) →
    Tendsto (fun x : Real => (cumulativePotential U x).toReal /
      (x ^ rho * L x / Real.Gamma (1 + rho))) atTop (nhds 1) := by
  intro h
  have hg := Real.Gamma_pos_of_pos hRho
  have hr (y : Real) (hy : 0 < y) :
      Tendsto (fun x => u (x*y)/u x) atTop (nhds (y^(rho-1))) := by
    simpa only [mul_comm] using regularVariationRatioFromNormalised
      u L (rho-1) (Real.Gamma rho) atTop hg (eventually_gt_atTop 0) hL.1
      (fun a ha => by simpa only [id_eq] using tendsto_id.const_mul_atTop ha)
      (fun a ha => by simpa [Real.rpow_zero] using hL.2 a ha) h y hy
  have hp : ∀ᶠ x : Real in atTop, 0 < u x := by
    filter_upwards [eventually_gt_atTop (0:Real),
      h.eventually (Ioi_mem_nhds (by norm_num : (0:Real)<1))] with x hx hh
    have hd := div_pos (mul_pos (Real.rpow_pos_of_pos hx (rho-1)) (hL.1 x hx)) hg
    exact (div_pos_iff.mp hh).resolve_right (fun hn => hd.not_gt hn.2) |>.1
  let q := max 0 (1-rho/2)
  have hq : 0 ≤ q := le_max_left _ _
  have hq1 : q < 1 := max_lt (by norm_num) (by linarith)
  have hql : 1-rho < q := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hlt : (1/2:Real)^(rho-1) < (2:Real)^q := by
    rw [show (1/2:Real) = (2:Real)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hh : ∀ᶠ x : Real in atTop, u (x/2) ≤ (2:Real)^q*u x := by
    filter_upwards [hp,(hr (1/2) (by norm_num)).eventually (Iio_mem_nhds hlt)] with x hx hh
    exact (div_lt_iff₀ hx).mp (by simpa [div_eq_mul_inv] using hh) |>.le
  obtain ⟨d,hm⟩ := hEventuallyMonotone
  obtain ⟨e,he⟩ := eventually_atTop.1 hh
  obtain ⟨f,hf⟩ := eventually_atTop.1 hp
  let A := max 1 (max d (max e f))
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hd : d ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have heA : e ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hfA : f ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAu : 0 < u A := hf A hfA
  have hdom (x y : Real) (hx : A ≤ x) (hy : 0 < y) (hy1 : y ≤ 1) :
      u (max A (x*y)) ≤ (2/y)^q*u x := by
    rcases hm with hm|hm
    · have hx0 := hA.trans_le hx
      have hle : max A (x*y) ≤ x := max_le hx (by nlinarith)
      have hu := hm (show max A (x*y) ∈ Ici d from hd.trans (le_max_left _ _))
        (show x ∈ Ici d from hd.trans hx) hle
      have hc : 1 ≤ (2/y)^q :=
        Real.one_le_rpow (by apply (le_div_iff₀ hy).2; linarith) hq
      exact hu.trans (by nlinarith [hNonnegative x hx0.le])
    · exact densityInfinityClampedDyadicBound u A q x y hA hq hx hy hy1
        (fun z hz => hNonnegative z (hA.le.trans hz))
        (hm.mono (Ici_subset_Ici.mpr hd))
        (fun z hz => he z (heA.trans (by linarith)))
  let v := (Ioi A).indicator u
  have hv : Measurable v := hMeasurable.indicator measurableSet_Ioi
  have hvr (y : Real) (hy : 0 < y) (_ : y ≤ 1) :
      Tendsto (fun x => v (x*y)/v x) atTop (nhds (y^(rho-1))) := by
    apply (hr y hy).congr'
    have ht : Tendsto (fun x : Real => x*y) atTop atTop := by
      simpa only [mul_comm,id_eq] using tendsto_id.const_mul_atTop hy
    filter_upwards [eventually_gt_atTop A,ht.eventually (eventually_gt_atTop A)] with x hx hxy
    simp [v,Set.indicator_of_mem (show x ∈ Ioi A from hx),
      Set.indicator_of_mem (show x*y ∈ Ioi A from hxy)]
  let B : Real → Real := fun y => (2:Real)^q*y^(-q)
  have hB : IntegrableOn B (Ioc 0 1) := densityPowerEnvelopeIntegrable q ((2:Real)^q) hq1
  have hb : ∀ᶠ x in atTop, ∀ᵐ y ∂volume.restrict (Ioc 0 1), ‖v (x*y)/v x‖ ≤ B y := by
    filter_upwards [eventually_gt_atTop A,hp] with x hx hux
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hve : v x = u x := Set.indicator_of_mem hx _
    rw [hve]
    by_cases hxy : x*y ∈ Ioi A
    · rw [show v (x*y) = u (x*y) from Set.indicator_of_mem hxy _,
        Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hNonnegative _ (hA.le.trans hxy.le)) hux.le)]
      have hh := hdom x y hx.le hy.1 hy.2
      rw [max_eq_right hxy.le] at hh
      have hle := (div_le_iff₀ hux).2 hh
      rw [Real.div_rpow (by norm_num) hy.1.le,
        show (2:Real)^q/y^q = (2:Real)^q*(y^q)⁻¹ by rw [div_eq_mul_inv],
        ← Real.rpow_neg hy.1.le] at hle
      exact hle
    · rw [show v (x*y) = 0 from Set.indicator_of_notMem hxy _,zero_div,norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hy.1.le _)
  have hi := densityRatioIntegralLimit v rho atTop hv hRho hvr B hB hb
  have hlower : ∀ᶠ x : Real in atTop, u A/(2/A)^q*x^(1-q) ≤ x*u x := by
    filter_upwards [eventually_ge_atTop A] with x hx
    have hx0 := hA.trans_le hx
    have hy : 0 < A/x := div_pos hA hx0
    have hy1 : A/x ≤ 1 := (div_le_iff₀ hx0).2 (by simpa using hx)
    have hh := hdom x (A/x) hx hy hy1
    rw [show x*(A/x) = A by field_simp [hx0.ne'],max_self] at hh
    have hc : 0 < (2/A)^q := Real.rpow_pos_of_pos (by positivity) _
    have hxp : 0 < x^q := Real.rpow_pos_of_pos hx0 _
    rw [show 2/(A/x) = (2/A)*x by field_simp [hA.ne',hx0.ne'],
      Real.mul_rpow (by positivity : 0 ≤ 2/A) hx0.le] at hh
    rw [Real.rpow_sub hx0,Real.rpow_one,
      show u A/(2/A)^q*(x/x^q) = u A*x/((2/A)^q*x^q) by field_simp [hc.ne',hxp.ne']]
    apply (div_le_iff₀ (mul_pos hc hxp)).2
    calc
      u A*x ≤ ((2/A)^q*x^q*u x)*x := mul_le_mul_of_nonneg_right hh hx0.le
      _ = x*u x*((2/A)^q*x^q) := by ring
  have hn := densityNormaliserDiverges u (u A/(2/A)^q) (1-q)
    (div_pos hAu (Real.rpow_pos_of_pos (by positivity) _)) (by linarith) hlower
  let K := (cumulativePotential U A).toReal
  let V := ((volume : Measure Real).restrict (Ici 0)).withDensity
    (fun z : Real => ENNReal.ofReal (v z))
  have hvn (z : Real) (hz : 0 ≤ z) : 0 ≤ v z := by
    by_cases h : z ∈ Ioi A
    · simpa [v,Set.indicator_of_mem h] using hNonnegative z hz
    · simp [v,Set.indicator_of_notMem h]
  have ht : Tendsto (fun x => ((cumulativePotential U x).toReal-K)/(x*u x))
      atTop (nhds (1/rho)) := by
    apply hi.congr'
    filter_upwards [eventually_gt_atTop A,hp] with x hx hu
    have hx0 := hA.trans hx
    have he : (cumulativePotential U x).toReal-K = (cumulativePotential V x).toReal :=
      densityTruncatedMassDifference U u A x hA.le hx.le hDensity hLocallyFinite
    rw [he,densityCumulativeIntegral V v rfl hvn hv x]
    have hve : v x = u x := Set.indicator_of_mem hx _
    rw [← hve,densityIntegralScaleRatio v x hx0 (hve ▸ hu)]
  have hh := ht.add (densityInitialMassNegligible u K hn)
  rw [add_zero] at hh
  have hratio : Tendsto (fun x => (cumulativePotential U x).toReal/(x*u x))
      atTop (nhds (1/rho)) := by
    apply hh.congr'
    exact Eventually.of_forall fun x => by dsimp; rw [← add_div,sub_add_cancel]
  have hh := (hratio.mul h).const_mul rho
  have hunit : rho*(1/rho*1) = 1 := by field_simp [hRho.ne']
  rw [hunit] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:Real),hp] with x hx hu
  rw [add_comm 1 rho,Real.Gamma_add_one hRho.ne',Real.rpow_sub hx,Real.rpow_one]
  field_simp [hx.ne',hu.ne',hRho.ne',hg.ne',(hL.1 x hx).ne',
    (Real.rpow_pos_of_pos hx rho).ne']
