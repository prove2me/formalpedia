-- Prove2me | solution 1 for Kyprianou.Ch07.zeroKilledRenewalBandsComparableToTruncatedMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T08:10:17.173581+00:00
-- url     : https://prove2.me/submissions/168c28ea-c3cc-4fcf-8d93-8da863193351

import Mathlib.Tactic
import Theorems.hex_ad.hex_99.Thm_Kyprianou_Ch07_killedHeightLaplaceExponentTruncatedMomentBoundsV1
import Theorems.hex_a5.hex_57.Thm_Kyprianou_Ch07_renewalBandBoundsFromTwoRealLaplaceTestsV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped NNReal ENNReal

set_option autoImplicit false

theorem solution
    (U Pi : Measure ℝ) (d : ℝ) (Phi : ℝ → ℝ)
    (hTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet 0 d Pi Phi)
    (hSupp : U (Iio 0) = 0)
    (hLap : ∀ q : ℝ, 0 < q →
      (∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-q*z)) ∂U) = (ENNReal.ofReal (Phi q))⁻¹)
    (hApos : ∀ r : ℝ, 0 < r →
      0 < d + ∫ z in Ioi (0 : ℝ), min r z ∂Pi)
    (x : ℝ) (hx : 0 < x) :
    let A := d + ∫ z in Ioi (0 : ℝ), min x z ∂Pi
    U (Ico 0 x) < ⊤ ∧
      (1/2 - Real.exp (-1)) * (x / A) ≤ U.real (Ico 0 x) ∧
      U.real (Ico 0 x) ≤ (2 * Real.exp 1) * (x / A) := by
  classical
  let A := d + ∫ z in Ioi (0:ℝ), min x z ∂Pi
  have hAx : 0 < A := hApos x hx
  let q : ℝ := x⁻¹
  have hq : 0 < q := inv_pos.mpr hx
  have hqx : q * x = 1 := inv_mul_cancel₀ hx.ne'
  have hB := Kyprianou.Ch07.killedHeightLaplaceExponentTruncatedMomentBoundsV1 d Pi Phi hTriplet q hq
  change q * (d + ∫ z in Ioi (0:ℝ), min q⁻¹ z ∂Pi) / 2 ≤ Phi q ∧
    Phi q ≤ q * (d + ∫ z in Ioi (0:ℝ), min q⁻¹ z ∂Pi) ∧ Phi (2*q) ≤ 2*Phi q at hB
  have hqi : q⁻¹ = x := inv_inv x
  rw [hqi] at hB
  change q*A/2 ≤ Phi q ∧ Phi q ≤ q*A ∧ Phi (2*q) ≤ 2*Phi q at hB
  have hp : 0 < Phi q := (half_pos (mul_pos hq hAx)).trans_le hB.1
  have hp2 : 0 < Phi (2*q) := by
    have h2 := Kyprianou.Ch07.killedHeightLaplaceExponentTruncatedMomentBoundsV1 d Pi Phi hTriplet (2*q) (by positivity)
    exact (half_pos (mul_pos (by positivity : 0 < 2*q) (hApos _ (by positivity)))).trans_le h2.1
  have hAE : ∀ᵐ z ∂U, 0 ≤ z := by
    rw [ae_iff]
    simpa only [not_le, Iio] using hSupp
  let V : Measure NNReal := U.map Real.toNNReal
  have hmap : Measurable Real.toNNReal := by fun_prop
  have hLapV (r : ℝ) (hr : 0 < r) :
      (∫⁻ y : NNReal, ENNReal.ofReal (Real.exp (-r*(y:ℝ))) ∂V) =
        (ENNReal.ofReal (Phi r))⁻¹ := by
    have hm : Measurable (fun y : NNReal => ENNReal.ofReal (Real.exp (-r*(y:ℝ)))) := by fun_prop
    rw [show V = U.map Real.toNNReal from rfl, lintegral_map hm hmap, ← hLap r hr]
    apply lintegral_congr_ae
    filter_upwards [hAE] with z hz
    rw [Real.coe_toNNReal _ hz]
  have hReal (r : ℝ) (hr : 0 < r) (hpr : 0 < Phi r) :
      (∫ y : NNReal, Real.exp (-r*(y:ℝ)) ∂V) = (Phi r)⁻¹ := by
    have hm : Measurable (fun y : NNReal => Real.exp (-r*(y:ℝ))) := by fun_prop
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => (Real.exp_pos _).le) hm.aestronglyMeasurable,
      hLapV r hr, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpr.le]
  let xn : NNReal := x.toNNReal
  have hxn : (xn:ℝ) = x := Real.coe_toNNReal _ hx.le
  have hxnpos : 0 < xn := NNReal.coe_pos.mp (by rwa [hxn])
  have hI : Integrable (fun y : NNReal => Real.exp (-((y:ℝ)/(xn:ℝ)))) V := by
    have hm : Measurable (fun y : NNReal => Real.exp (-((y:ℝ)/(xn:ℝ)))) := by fun_prop
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr ?_⟩
    have he (y : NNReal) : -((y:ℝ)/(xn:ℝ)) = -q*(y:ℝ) := by rw [hxn]; dsimp [q]; ring_nf
    simp_rw [he]
    rw [hLapV q hq]
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hp)
  have hIeq : (∫ y : NNReal, Real.exp (-((y:ℝ)/(xn:ℝ))) ∂V) = (Phi q)⁻¹ := by
    have he (y : NNReal) : -((y:ℝ)/(xn:ℝ)) = -q*(y:ℝ) := by rw [hxn]; dsimp [q]; ring_nf
    simp_rw [he]
    exact hReal q hq hp
  have hIeq2 : (∫ y : NNReal, Real.exp (-(2*(y:ℝ)/(xn:ℝ))) ∂V) = (Phi (2*q))⁻¹ := by
    have he (y : NNReal) : -(2*(y:ℝ)/(xn:ℝ)) = -(2*q)*(y:ℝ) := by rw [hxn]; dsimp [q]; ring_nf
    simp_rw [he]
    exact hReal (2*q) (by positivity) hp2
  have hTwo : (∫ y : NNReal, Real.exp (-((y:ℝ)/(xn:ℝ))) ∂V) / 2 ≤
      ∫ y : NNReal, Real.exp (-(2*(y:ℝ)/(xn:ℝ))) ∂V := by
    rw [hIeq, hIeq2]
    have h := inv_anti₀ hp2 hB.2.2
    calc
      (Phi q)⁻¹ / 2 = (2 * Phi q)⁻¹ := by field_simp [hp.ne']
      _ ≤ _ := h
  have hV := Kyprianou.Ch07.renewalBandBoundsFromTwoRealLaplaceTestsV1 V xn hxnpos hI hTwo
  rw [hIeq] at hV
  have hBand : V (Iio xn) = U (Ico 0 x) := by
    rw [show V = U.map Real.toNNReal from rfl, Measure.map_apply hmap measurableSet_Iio]
    have he : Real.toNNReal ⁻¹' Iio xn = Iio x := by
      ext z
      change z.toNNReal < xn ↔ z < x
      rw [← NNReal.coe_lt_coe, hxn, Real.coe_toNNReal']
      simp [hx]
    rw [he]
    have hu : Iio x = Iio 0 ∪ Ico 0 x := by
      ext z
      simp only [mem_Iio, mem_union, mem_Ico]
      constructor
      · intro hz
        by_cases h : z < 0
        · exact Or.inl h
        · exact Or.inr ⟨le_of_not_gt h,hz⟩
      · rintro (hn | ⟨_,hp⟩)
        · exact hn.trans hx
        · exact hp
    rw [hu, measure_union (by rw [Set.disjoint_left]; intro z hz hz'; exact (not_lt_of_ge hz'.1) hz) measurableSet_Ico, hSupp, zero_add]
  have hBandReal : V.real (Iio xn) = U.real (Ico 0 x) := by
    exact congrArg ENNReal.toReal hBand
  rw [hBand, hBandReal] at hV
  have hInvLo : x / A ≤ (Phi q)⁻¹ := by
    calc
      x / A = (q*A)⁻¹ := by dsimp [q]; field_simp [hx.ne', hAx.ne']
      _ ≤ _ := inv_anti₀ hp hB.2.1
  have hInvHi : (Phi q)⁻¹ ≤ 2 * (x/A) := by
    calc
      _ ≤ (q*A/2)⁻¹ := inv_anti₀ (half_pos (mul_pos hq hAx)) hB.1
      _ = _ := by dsimp [q]; field_simp [hx.ne', hAx.ne']
  have hc : 0 ≤ 1/2 - Real.exp (-1) := by
    have h := Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)
    rw [show Real.exp (-1) = (Real.exp 1)⁻¹ by rw [Real.exp_neg]]
    have hh : 0 < Real.exp 1 := Real.exp_pos _
    apply sub_nonneg.mpr
    rw [← one_div]
    exact (div_le_div_iff₀ hh (by norm_num : (0:ℝ) < 2)).mpr (by linarith)
  dsimp only
  refine ⟨hV.1, (mul_le_mul_of_nonneg_left hInvLo hc).trans hV.2.1, ?_⟩
  calc
    _ ≤ Real.exp 1 * (Phi q)⁻¹ := hV.2.2
    _ ≤ Real.exp 1 * (2*(x/A)) := mul_le_mul_of_nonneg_left hInvHi (Real.exp_pos _).le
    _ = _ := by ring
