-- Prove2me | solution 1 for Kyprianou.Ch05.cutoffTailDenormalisedRenewalLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:50:59.733847+00:00
-- url     : https://prove2.me/submissions/e31aecda-2f88-43cd-a6b7-a53870c4d653

import Theorems.hex_3d.hex_2e.Thm_Kyprianou_Ch05_blackwellCutoffAntitoneRenewalLimitV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Remove the normalisation of a cutoff tail in the renewal limit. -/
theorem solution
    (V Pi : Measure Real) (mu a b C : Real) (hmu : 0 < mu)
    (hfinite : ∀ x : Real, V (Icc 0 x) ≠ ⊤)
    (hBlackwell : ∀ r : Real, 0 < r →
      Tendsto (fun x : Real => (V (Ioc x (x+r))).toReal) atTop (nhds (r/mu)))
    (_hC : 0 < C) (g : Real → Real) (hg : Antitone g)
    (hn : ∀ t, 0 ≤ g t) (hb : ∀ t, g t ≤ 1)
    (heq : ∀ t : Real, 0 ≤ t → C * g t = (Pi (Ioi (a+t))).toReal)
    (hi : Integrable (fun t : Real => if b < t then g t else 0)) :
    Tendsto (fun x : Real => ∫ v in Icc 0 x,
      (if b < x-v then (Pi (Ioi (a+(x-v)))).toReal else 0) ∂V) atTop
      (nhds ((∫ t in Ici 0, (if b < t then (Pi (Ioi (a+t))).toReal else 0) ∂volume) / mu)) := by
  have h := blackwellCutoffAntitoneRenewalLimitV1 V mu hmu hfinite hBlackwell
    g hg hn hb b hi
  have hleft (x : Real) :
      (∫ v in Icc 0 x, (if b < x-v then (Pi (Ioi (a+(x-v)))).toReal else 0) ∂V) =
        C * ∫ v in Icc 0 x, (if b < x-v then g (x-v) else 0) ∂V := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := V) measurableSet_Icc] with v hv
    have ht : 0 ≤ x-v := sub_nonneg.mpr hv.2
    by_cases hcut : b < x-v
    · simp only [if_pos hcut, heq (x-v) ht]
    · simp [hcut]
  have hright :
      (∫ t in Ici 0, (if b < t then (Pi (Ioi (a+t))).toReal else 0) ∂volume) =
        C * ∫ t in Ici 0, (if b < t then g t else 0) ∂volume := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
    by_cases hcut : b < t
    · simp only [if_pos hcut, heq t ht]
    · simp [hcut]
  simp only [hleft, hright, mul_div_assoc]
  exact tendsto_const_nhds.mul h
