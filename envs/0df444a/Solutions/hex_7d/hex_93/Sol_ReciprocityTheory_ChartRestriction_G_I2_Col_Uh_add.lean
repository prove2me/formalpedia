-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.Uh_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:05:50.088477+00:00
-- url     : https://prove2.me/submissions/bdde602d-7a74-4691-b977-bb0869f0f6c4

import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (X : PT E) (q : ℕ) {a b : Vsp X.dim} (ha : a ∈ X.L) (hb : b ∈ X.L) (F : Vsp X.dim → ℂ) :
    Uh X q a (Uh X q b F) = Uh X q (a + b) F := by
  funext v
  obtain ⟨k, hk⟩ := X.integral a b ha hb
  have hε := X.eps_add a ha b hb
  rw [hk] at hε
  have hsin : Real.sin (Real.pi * k) = 0 := by
    rw [mul_comm]; exact Real.sin_int_mul_pi k
  have hεC : (X.eps (a + b) : ℂ) = X.eps a * X.eps b * (Real.cos (Real.pi * k) : ℝ) := by
    exact_mod_cast hε

  have h1 : Hf v (a + b) = Hf v a + Hf v b := by
    simp only [Hf, PiLp.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  have h2 : Hf (v - a) b = Hf v b - Hf a b := by
    simp only [Hf, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have h3 : Hf (a + b) (a + b) = Hf a a + Hf a b + Hf b a + Hf b b := by
    simp only [Hf, PiLp.add_apply, map_add, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  have h4 : Hf b a = (starRingEnd ℂ) (Hf a b) := by
    simp only [Hf, map_sum, map_mul, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h5 : Hf b a - Hf a b = -(2 * (k : ℂ) * Complex.I) := by
    rw [h4]
    have hz := Complex.re_add_im (Hf a b)
    rw [← hz, hk]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hexp : Complex.exp (-(q * Real.pi * (2 * (k : ℂ) * Complex.I)) / 2) =
      ((Real.cos (Real.pi * k) : ℝ) : ℂ) ^ q := by
    have : -(q * Real.pi * (2 * (k : ℂ) * Complex.I)) / 2 = q * (-((Real.pi * k : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_nat_mul, Complex.exp_mul_I]
    congr 1
    rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin]
    simp
  have hAB : Complex.exp ((q : ℂ) * Real.pi * Hf v a - q * Real.pi * Hf a a / 2) *
      Complex.exp ((q : ℂ) * Real.pi * (Hf v b - Hf a b) - q * Real.pi * Hf b b / 2) =
      Complex.exp ((q : ℂ) * Real.pi * (Hf v a + Hf v b) -
        q * Real.pi * (Hf a a + Hf a b + Hf b a + Hf b b) / 2) *
        ((Real.cos (Real.pi * k) : ℝ) : ℂ) ^ q := by
    rw [← Complex.exp_add, ← hexp, ← Complex.exp_add]
    congr 1
    linear_combination ((q : ℂ) * Real.pi / 2) * h5
  simp only [Uh, Uq]
  rw [sub_sub, hεC, h1, h2, h3]
  linear_combination ((X.eps a : ℂ) ^ q * (X.eps b : ℂ) ^ q * F (v - (a + b))) * hAB
end ReciprocityTheory.ChartRestriction.G.I2.Col
