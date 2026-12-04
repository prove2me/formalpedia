-- Prove2me | solution 1 for Kyprianou.Ch07.killedHeightLaplaceExponentTruncatedMomentBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:59:45.44549+00:00
-- url     : https://prove2.me/submissions/044dc42d-21c1-4b9d-be76-95d992f353ee

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false


private theorem exponentialGapTruncationBounds (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ 1 - Real.exp (-s) ∧
      min 1 s / 2 ≤ 1 - Real.exp (-s) ∧ 1 - Real.exp (-s) ≤ min 1 s := by
  have hbase : 0 < s+1 := by linarith
  have hInv : (Real.exp s)⁻¹ ≤ (s+1)⁻¹ :=
    inv_anti₀ hbase (Real.add_one_le_exp s)
  have hR : s / (s+1) ≤ 1 - Real.exp (-s) := by
    have heq : s / (s+1) = 1 - (s+1)⁻¹ := by
      field_simp [hbase.ne']; ring
    rw [heq, Real.exp_neg]
    exact sub_le_sub_left hInv 1
  have hLo : min 1 s / 2 ≤ s/(s+1) := by
    apply (le_div_iff₀ hbase).2
    by_cases h : s ≤ 1
    · rw [min_eq_right h]
      nlinarith only [mul_nonneg hs (sub_nonneg.mpr h)]
    · have h' : 1 ≤ s := le_of_not_ge h
      rw [min_eq_left h']
      linarith
  have hEn : Real.exp (-s) ≤ 1 := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact neg_nonpos.mpr hs
  exact ⟨sub_nonneg.mpr hEn, hLo.trans hR,
    le_min (sub_le_self _ (Real.exp_pos _).le) (by linarith [Real.one_sub_le_exp_neg s])⟩

private theorem exponentialGapDoubleBound (s : ℝ) :
    1 - Real.exp (-(2 * s)) ≤ 2 * (1 - Real.exp (-s)) := by
  have hProd : Real.exp (-(2*s)) = Real.exp (-s) * Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hProd]
  nlinarith only [sq_nonneg (1 - Real.exp (-s))]

/-- At zero killing, the real ladder exponent is comparable to the
truncated first-moment functional, and is sub-doubling. -/
theorem solution
    (d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet 0 d Pi Phi)
    (q : ℝ) (hq : 0 < q) :
    let A := d + ∫ z in Ioi (0 : ℝ), min q⁻¹ z ∂Pi
    q * A / 2 ≤ Phi q ∧ Phi q ≤ q * A ∧ Phi (2*q) ≤ 2*Phi q := by
  rcases hTriplet with ⟨_, hd, _, hFin, hForm⟩
  let M : Measure ℝ := Pi.restrict (Ioi 0)
  let m (z : ℝ) : ℝ := min q⁻¹ z
  let f (r z : ℝ) : ℝ := 1 - Real.exp (-(r*z))
  have hPositive : ∀ᵐ z ∂M, z ∈ Ioi (0 : ℝ) :=
    ae_restrict_mem (μ := Pi) measurableSet_Ioi
  have hBase : Integrable (fun z : ℝ => min (1 : ℝ) z) M := by
    have hm : Measurable (fun z : ℝ => min (1 : ℝ) z) := measurable_const.min measurable_id
    refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable ?_).mp hFin.ne
    exact hPositive.mono (fun _ h => le_min zero_le_one h.le)
  have hm : Integrable m M := by
    have hmM : Measurable m := measurable_const.min measurable_id
    refine (hBase.const_mul (max 1 q⁻¹)).mono' hmM.aestronglyMeasurable ?_
    filter_upwards [hPositive] with z hz
    have hz0 : 0 ≤ z := (show 0 < z from hz).le
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (inv_nonneg.mpr hq.le) hz0)]
    change min q⁻¹ z ≤ max 1 q⁻¹ * min 1 z
    by_cases h : z ≤ 1
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 q⁻¹) hz0)
    · rw [min_eq_left (le_of_not_ge h), mul_one]
      exact (min_le_left _ _).trans (le_max_right _ _)
  have hfM (r : ℝ) : Measurable (f r) :=
    measurable_const.sub (Real.continuous_exp.measurable.comp
      ((measurable_const.mul measurable_id).neg))
  have hScale (z : ℝ) : q*m z = min 1 (q*z) := by
    change q * min q⁻¹ z = _
    rw [mul_min_of_nonneg _ _ hq.le, mul_inv_cancel₀ hq.ne']
  have hf : Integrable (f q) M := by
    refine (hm.const_mul q).mono' (hfM q).aestronglyMeasurable ?_
    filter_upwards [hPositive] with z hz
    have hh := exponentialGapTruncationBounds (q*z) (mul_nonneg hq.le (show 0 < z from hz).le)
    rw [Real.norm_eq_abs, abs_of_nonneg hh.1, hScale z]
    exact hh.2.2
  have hf2 : Integrable (f (2*q)) M := by
    refine (hf.const_mul 2).mono' (hfM (2*q)).aestronglyMeasurable ?_
    filter_upwards [hPositive] with z hz
    have hPos : 0 ≤ (2*q)*z :=
      mul_nonneg (mul_nonneg (by norm_num) hq.le) (show 0 < z from hz).le
    rw [Real.norm_eq_abs, abs_of_nonneg (exponentialGapTruncationBounds ((2*q)*z) hPos).1]
    simpa only [f, mul_assoc] using exponentialGapDoubleBound (q*z)
  have hL : (q/2) * (∫ z, m z ∂M) ≤ ∫ z, f q z ∂M := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hm.const_mul (q/2)) hf
    filter_upwards [hPositive] with z hz
    calc
      (q/2) * m z = min 1 (q*z) / 2 := by rw [← hScale z]; ring
      _ ≤ f q z :=
        (exponentialGapTruncationBounds (q*z) (mul_nonneg hq.le (show 0 < z from hz).le)).2.1
  have hU : (∫ z, f q z ∂M) ≤ q * (∫ z, m z ∂M) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hf (hm.const_mul q)
    filter_upwards [hPositive] with z hz
    rw [hScale z]
    exact (exponentialGapTruncationBounds (q*z) (mul_nonneg hq.le (show 0 < z from hz).le)).2.2
  have hD : (∫ z, f (2*q) z ∂M) ≤ 2 * (∫ z, f q z ∂M) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hf2 (hf.const_mul 2)
    exact Eventually.of_forall fun z => by
      simpa only [f, mul_assoc] using exponentialGapDoubleBound (q*z)
  have hRep (r : ℝ) (hr : 0 ≤ r) : Phi r = d*r + ∫ z, f r z ∂M := by
    simpa only [zero_add, f, M, neg_mul] using hForm r hr
  have hdq : 0 ≤ d*q := mul_nonneg hd hq.le
  change q * (d + (∫ z, m z ∂M)) / 2 ≤ Phi q ∧
    Phi q ≤ q * (d + (∫ z, m z ∂M)) ∧ Phi (2*q) ≤ 2*Phi q
  rw [hRep q hq.le, hRep (2*q) (mul_nonneg (by norm_num) hq.le)]
  exact ⟨by nlinarith only [hL, hdq], by nlinarith only [hU], by nlinarith only [hD]⟩


