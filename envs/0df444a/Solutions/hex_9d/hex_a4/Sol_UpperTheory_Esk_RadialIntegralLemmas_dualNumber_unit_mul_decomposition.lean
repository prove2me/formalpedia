-- Prove2me | solution 1 for UpperTheory.Esk.RadialIntegralLemmas.dualNumber_unit_mul_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:13:21.237005+00:00
-- url     : https://prove2.me/submissions/d26e252f-151f-441f-a50d-c1ce980a9bce

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
import Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition
import Theorems.hex_cd.hex_04.Thm_UpperTheory_Esk_RadialIntegralLemmas_ch_mul
import Theorems.hex_87.hex_1c.Thm_UpperTheory_Esk_RadialIntegralLemmas_ch_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.RadialIntegralLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.RadialIntegralLemmas
theorem _root_.solution (k : ℕ) (hk : 2 ≤ k) (a b : ℝ) (hb : b ≠ 0) :
    eta a b ^ k / (1 - eta a b ^ 2) + eta a (-b) ^ k / (1 - eta a (-b) ^ 2) =
      -((ch (2 * a) (a ^ 2 + b ^ 2) (k - 1) * (a ^ 2 + b ^ 2) ^ (1 - (k : ℝ) / 2) : ℝ) : ℂ) := by
  have hp : 0 < a ^ 2 + b ^ 2 := by positivity
  set s := Real.sqrt (a ^ 2 + b ^ 2) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 hp
  have hss : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hp.le
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hr : (a ^ 2 + b ^ 2) ^ (1 - ((n + 2 : ℕ) : ℝ) / 2) = 1 / s ^ n := by
    rw [← hss, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
    rw [show ((2 : ℕ) : ℝ) * (1 - ((n + 2 : ℕ) : ℝ) / 2) = -(n : ℝ) by push_cast; ring]
    rw [Real.rpow_neg hs.le, Real.rpow_natCast, one_div]
  rw [hr, show n + 2 - 1 = n + 1 by omega]
  have hS : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set x : ℂ := (a : ℂ) + b * Complex.I with hx
  set y : ℂ := (a : ℂ) - b * Complex.I with hy
  have hxy : x * y = (s : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, hss, hx, hy]
    push_cast
    linear_combination (-(b : ℂ) ^ 2) * Complex.I_sq
  have hbI : (b : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hb) Complex.I_ne_zero
  have key := ch_mul x y (n + 1)
  have e1 : x + y = ((2 * a : ℝ) : ℂ) := by rw [hx, hy]; push_cast; ring
  have e2 : x * y = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
    rw [hxy, ← Complex.ofReal_pow, hss]
  rw [e1, e2, ← ch_cast] at key
  set c : ℂ := ((ch (2 * a) (a ^ 2 + b ^ 2) (n + 1) : ℝ) : ℂ) with hc
  set u := eta a b with hu_def
  set v := eta a (-b) with hv_def
  have hu : u = y / (s : ℂ) := by rw [hu_def, eta]
  have hv : v = x / (s : ℂ) := by
    rw [hv_def, eta, hx, hs_def]
    push_cast
    rw [neg_sq]
    ring
  have hx0 : x ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; rw [hx] at this; simp at this; exact hb this
  have hy0 : y ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; rw [hy] at this; simp at this; exact hb this
  have hu0 : u ≠ 0 := by rw [hu]; exact div_ne_zero hy0 hS
  have hv0 : v ≠ 0 := by rw [hv]; exact div_ne_zero hx0 hS
  have huv : u * v = 1 := by
    rw [hu, hv, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hS hS)]
    linear_combination hxy
  have hvu : v - u ≠ 0 := by
    rw [hu, hv, ← sub_div]
    apply div_ne_zero _ hS
    rw [hx, hy]; ring_nf
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hb) Complex.I_ne_zero) two_ne_zero
  have huv' : u - v ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hvu
  have hC : c / (s : ℂ) ^ n * (v - u) = v ^ (n + 1) - u ^ (n + 1) := by
    have hx' : x = (s : ℂ) * v := by rw [hv]; field_simp
    have hy' : y = (s : ℂ) * u := by rw [hu]; field_simp
    rw [hx', hy'] at key
    rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero n hS)]
    apply mul_left_cancel₀ hS
    linear_combination key
  have t1 : u ^ (n + 2) / (1 - u ^ 2) = u ^ (n + 1) / (v - u) := by
    rw [show 1 - u ^ 2 = u * (v - u) by linear_combination -huv, pow_succ', mul_div_mul_left _ _ hu0]
  have t2 : v ^ (n + 2) / (1 - v ^ 2) = v ^ (n + 1) / (u - v) := by
    rw [show 1 - v ^ 2 = v * (u - v) by linear_combination -huv, pow_succ', mul_div_mul_left _ _ hv0]
  rw [t1, t2]
  push_cast
  rw [one_div, ← div_eq_mul_inv]
  rw [show u - v = -(v - u) by ring, div_neg, ← sub_eq_add_neg, ← sub_div, div_eq_iff hvu]
  linear_combination hC
end UpperTheory.Esk.RadialIntegralLemmas
