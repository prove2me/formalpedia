-- Prove2me | solution 1 for Kloosterman.sum_norm_sq_addChar
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:19:01.555114+00:00
-- url     : https://prove2.me/submissions/71b4d16d-fd2b-47a5-8908-942b39b28335

import Mathlib
import Definitions.hex_d1.hex_96.Def_KL_Moments

section
open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- `|e(x/q)| = 1`. -/
theorem norm_stdAddChar (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

/-- The conjugate of `e(x/q)` is `e(−x/q)`. -/
theorem conj_stdAddChar (x : ZMod q) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [← Complex.inv_eq_conj (norm_stdAddChar x), AddChar.map_neg_eq_inv]

/-- Orthogonality: `∑_{i mod q} e(i t/q)` is `q` if `t = 0` and `0` otherwise. -/
theorem sum_stdAddChar_mul (t : ZMod q) :
    ∑ i : ZMod q, ZMod.stdAddChar (i * t) = if t = 0 then (q : ℂ) else 0 := by
  simp_rw [mul_comm _ t]
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

end Kloosterman
end

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
theorem solution {ι : Type*} [Fintype ι] (u w : ι → ZMod q) :
    ∑ ab : ZMod q × ZMod q, ‖∑ s, ZMod.stdAddChar (ab.1 * u s + ab.2 * w s)‖ ^ 2 =
      (q : ℝ) ^ 2 * (univ.filter fun st : ι × ι ↦ u st.1 = u st.2 ∧ w st.1 = w st.2).card := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, conj_stdAddChar, sum_mul_sum, ← Fintype.sum_prod_type']
  rw [Fintype.sum_prod_type_right]
  dsimp only
  have key : ∀ st : ι × ι, ∑ ab : ZMod q × ZMod q,
      ZMod.stdAddChar (ab.1 * u st.1 + ab.2 * w st.1) *
        ZMod.stdAddChar (-(ab.1 * u st.2 + ab.2 * w st.2)) =
      if u st.1 = u st.2 ∧ w st.1 = w st.2 then (q : ℂ) ^ 2 else 0 := by
    intro st
    have e : ∀ ab : ZMod q × ZMod q,
        ZMod.stdAddChar (ab.1 * u st.1 + ab.2 * w st.1) *
          ZMod.stdAddChar (-(ab.1 * u st.2 + ab.2 * w st.2)) =
        ZMod.stdAddChar (ab.1 * (u st.1 - u st.2)) *
          ZMod.stdAddChar (ab.2 * (w st.1 - w st.2)) := by
      intro ab
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [e]
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, ← sum_mul, sum_stdAddChar_mul, sub_eq_zero]
    by_cases h1 : u st.1 = u st.2 <;> by_cases h2 : w st.1 = w st.2 <;> simp [h1, h2, sq]
  simp_rw [key]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
