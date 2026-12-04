-- Prove2me | solution 1 for Kyprianou.Ch07.inverseVigonTruncatedHeightMomentBandComparisonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:44:47.093317+00:00
-- url     : https://prove2.me/submissions/4cc99eb7-b26b-44b6-9ae1-6d88905eb3dd

import Theorems.hex_cc.hex_46.Thm_Kyprianou_Ch07_renewalBandIntegratedKernelComparisonV1
import Theorems.hex_db.hex_b4.Thm_Kyprianou_Ch07_integratedPositiveJumpTailViaInverseVigonKernelV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory Filter Set
open scoped ENNReal

set_option autoImplicit false

open Kyprianou.Ch07

private theorem finiteRenewalBandInnerLIntegralAsRealConvolution
    (U : Measure ℝ) (hFin : ∀ r : ℝ, U (Ico 0 r) < ⊤)
    (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (∫⁻ u : ℝ in Ioo 0 (min x t), U (Ico 0 (t-u)) ∂volume) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..min x t, U.real (Ico 0 (t-u))) := by
  let b := min x t
  let W (r : ℝ) := U.real (Ico 0 r)
  let g (u : ℝ) := W (t-u)
  have hb : 0 ≤ b := le_min hx ht
  have hW : Monotone W := fun _ r h =>
    ENNReal.toReal_mono (hFin r).ne (measure_mono (Ico_subset_Ico_right h))
  have hAnti : Antitone g := fun _ _ h => hW (sub_le_sub_left h _)
  have hInt : IntervalIntegrable g volume 0 b := hAnti.intervalIntegrable
  have hProper : Integrable g (volume.restrict (Ioo 0 b)) :=
    hInt.1.mono_set Ioo_subset_Ioc_self
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 b)] g :=
    Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  calc
    _ = (∫⁻ u : ℝ in Ioo 0 b, ENNReal.ofReal (g u) ∂volume) :=
      lintegral_congr (fun u => (ENNReal.ofReal_toReal (hFin (t-u)).ne).symm)
    _ = ENNReal.ofReal (∫ u : ℝ in Ioo 0 b, g u ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hProper hNonneg).symm
    _ = _ := by
      change ENNReal.ofReal (∫ u : ℝ in Ioo 0 b, g u ∂volume) =
        ENNReal.ofReal (∫ u in (0 : ℝ)..b, g u)
      rw [intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]

/-- Conditional inverse-Vigon comparison of the truncated ladder-height
moment with the original positive jump measure. All comparisons remain valid
in the extended nonnegative reals, even when the comparison integral diverges. -/
theorem solution
    (Pi PiH U : Measure ℝ) [SFinite Pi] [SFinite PiH] [SFinite U]
    (A : ℝ → ℝ) (c C x : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hFin : ∀ r : ℝ, U (Ico 0 r) < ⊤)
    (hAmono : Monotone A) (hApos : ∀ r : ℝ, 0 < r → 0 < A r)
    (hBand : ∀ r : ℝ, 0 < r →
      c * r / A r ≤ U.real (Ico 0 r) ∧ U.real (Ico 0 r) ≤ C * r / A r)
    (hV : ∀ u : ℝ, 0 < u →
      PiH (Ioi u) = ∫⁻ z : ℝ in Ici 0, Pi (Ioi (u + z)) ∂U) :
    let J := ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t * min x t / A t) ∂Pi
    let H := ∫⁻ h : ℝ, ENNReal.ofReal (min x h) ∂PiH
    ENNReal.ofReal (c / 4) * J ≤ H ∧ H ≤ ENNReal.ofReal C * J := by
  let W (r : ℝ) := U.real (Ico 0 r)
  let K (t : ℝ) := ∫⁻ u : ℝ in Ioo 0 (min x t), U (Ico 0 (t-u)) ∂volume
  let G (t : ℝ) := ENNReal.ofReal (t * min x t / A t)
  have hW : Monotone W := fun _ r h =>
    ENNReal.toReal_mono (hFin r).ne (measure_mono (Ico_subset_Ico_right h))
  have hW0 (r : ℝ) (_ : 0 ≤ r) : 0 ≤ W r := ENNReal.toReal_nonneg
  have hIdentity : (∫⁻ h : ℝ, ENNReal.ofReal (min x h) ∂PiH) =
      ∫⁻ t : ℝ in Ioi 0, K t ∂Pi := by
    rw [integratedPositiveJumpTailViaInverseVigonKernelV1 Pi PiH U x hV,
      ← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro t
    by_cases ht : 0 < t
    · simp [K, ht]
    · simp [K, ht]
  have hPoint (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal (c / 4) * G t ≤ K t ∧ K t ≤ ENNReal.ofReal C * G t := by
    have hR := renewalBandIntegratedKernelComparisonV1 W A c C x t hc hx ht
      hW hAmono hW0 hApos hBand
    have hK : K t = ENNReal.ofReal (∫ u in (0 : ℝ)..min x t, W (t-u)) :=
      finiteRenewalBandInnerLIntegralAsRealConvolution U hFin x t hx ht.le
    rw [hK]
    constructor
    · simpa only [G, ENNReal.ofReal_mul (div_nonneg hc (show 0 ≤ (4 : ℝ) by norm_num))] using
        (ENNReal.ofReal_le_ofReal hR.1)
    · simpa only [G, ENNReal.ofReal_mul hC] using (ENNReal.ofReal_le_ofReal hR.2)
  change ENNReal.ofReal (c / 4) * (∫⁻ t in Ioi 0, G t ∂Pi) ≤
      (∫⁻ h : ℝ, ENNReal.ofReal (min x h) ∂PiH) ∧
    (∫⁻ h : ℝ, ENNReal.ofReal (min x h) ∂PiH) ≤
      ENNReal.ofReal C * (∫⁻ t in Ioi 0, G t ∂Pi)
  rw [hIdentity]
  constructor
  · rw [← lintegral_const_mul' _ G ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact (hPoint t ht).1
  · rw [← lintegral_const_mul' _ G ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact (hPoint t ht).2


