-- Prove2me | solution 1 for SumsDifferences.ConverseAmplification.le_rpow_mul_of_le_of_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:33.895396+00:00
-- url     : https://prove2.me/submissions/95ea891c-ae27-4046-b4f8-8e7599d19145

module
public import Mathlib
public import Definitions.hex_82.hex_3b.Def_SumDifference_ThetaDefs
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.ConverseAmplification
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
namespace SumsDifferences.ConverseAmplification
theorem _root_.solution {x U v lam : ℝ} (hx : 0 ≤ x) (hlam : 1 ≤ lam)
    (hU : x ≤ U) (hv0 : 0 ≤ v) (hv : x ≤ v ^ lam) : x ≤ U ^ (1 - 1 / lam) * v := by
  have hl0 : 0 < lam := by linarith
  have h1 : x = x ^ (1 - 1 / lam) * x ^ (1 / lam) := by
    rw [← Real.rpow_add' hx (by norm_num)]; simp
  have ha : 0 ≤ 1 - 1 / lam := by
    rw [sub_nonneg, div_le_one hl0]; exact hlam
  have h2 : x ^ (1 - 1 / lam) ≤ U ^ (1 - 1 / lam) := Real.rpow_le_rpow hx hU ha
  have h3 : x ^ (1 / lam) ≤ v := by
    calc x ^ (1 / lam) ≤ (v ^ lam) ^ (1 / lam) :=
          Real.rpow_le_rpow hx hv (one_div_pos.2 hl0).le
      _ = v := by rw [one_div, Real.rpow_rpow_inv hv0 hl0.ne']
  rw [h1]
  exact mul_le_mul h2 h3 (Real.rpow_nonneg hx _) (Real.rpow_nonneg (hx.trans hU) _)
end SumsDifferences.ConverseAmplification
