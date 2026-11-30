-- Prove2me | solution 1 for Complex.intervalIntegrable_betaKernel_scaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:48.704537+00:00
-- url     : https://prove2.me/submissions/60191bff-29b2-4100-8c63-4321685588b4

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral

set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {u v : ℂ}
    (hu : 0 < u.re) (hv : 0 < v.re) {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ (u - 1) * ((a : ℂ) - x) ^ (v - 1)) volume 0 a := by
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0
    simp
  have hf := betaIntegral_convergent hu hv
  have hcomp := hf.comp_mul_left (c := a⁻¹) (by finiteness) (by finiteness)
  have hz : (0 : ℝ) / a⁻¹ = 0 := by simp
  have hone : (1 : ℝ) / a⁻¹ = a := by field_simp [hpos.ne']
  have hI : IntervalIntegrable
      (fun x : ℝ => ((a⁻¹ * x : ℝ) : ℂ) ^ (u - 1) *
        (1 - ((a⁻¹ * x : ℝ) : ℂ)) ^ (v - 1)) volume 0 a := by
    simpa [hz, hone] using hcomp
  have hpow : IntervalIntegrable
      (fun x : ℝ => (a : ℂ) ^ (u - 1 + (v - 1)) *
        (((a⁻¹ * x : ℝ) : ℂ) ^ (u - 1) *
          (1 - ((a⁻¹ * x : ℝ) : ℂ)) ^ (v - 1))) volume 0 a :=
    hI.const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha] at hpow ⊢
  refine hpow.congr_fun (fun x hx => ?_) measurableSet_Ioc
  have hx0 : 0 < x := hx.1
  have hxa : x ≤ a := hx.2
  have hx' : 0 ≤ a⁻¹ * x := by positivity
  have hx'' : a⁻¹ * x ≤ 1 := by
    rw [mul_comm, ← div_eq_mul_inv, div_le_one hpos]
    exact hxa
  have h1 : (x : ℂ) ^ (u - 1) =
      (a : ℂ) ^ (u - 1) * ((a⁻¹ * x : ℝ) : ℂ) ^ (u - 1) := by
    have hxeq : x = a * (a⁻¹ * x) := by field_simp [hpos.ne']
    calc
      (x : ℂ) ^ (u - 1) = ((a * (a⁻¹ * x) : ℝ) : ℂ) ^ (u - 1) := by rw [← hxeq]
      _ = (a : ℂ) ^ (u - 1) * ((a⁻¹ * x : ℝ) : ℂ) ^ (u - 1) := by
        rw [ofReal_mul, mul_cpow_ofReal_nonneg ha hx']
  have h2 : ((a : ℂ) - x) ^ (v - 1) =
      (a : ℂ) ^ (v - 1) * (1 - ((a⁻¹ * x : ℝ) : ℂ)) ^ (v - 1) := by
    have hunit : 0 ≤ 1 - a⁻¹ * x := sub_nonneg.mpr hx''
    have hmul : a - x = a * (1 - a⁻¹ * x) := by field_simp [hpos.ne']
    calc
      ((a : ℂ) - x) ^ (v - 1) = ((a - x : ℝ) : ℂ) ^ (v - 1) := by simp
      _ = ((a * (1 - a⁻¹ * x) : ℝ) : ℂ) ^ (v - 1) := by rw [hmul]
      _ = (a : ℂ) ^ (v - 1) * ((1 - a⁻¹ * x : ℝ) : ℂ) ^ (v - 1) := by
        rw [ofReal_mul, mul_cpow_ofReal_nonneg ha hunit]
      _ = (a : ℂ) ^ (v - 1) * (1 - ((a⁻¹ * x : ℝ) : ℂ)) ^ (v - 1) := by simp
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  rw [h1, h2, mul_mul_mul_comm, ← mul_assoc, ← cpow_add _ _ ha0]
  ring
end Complex
