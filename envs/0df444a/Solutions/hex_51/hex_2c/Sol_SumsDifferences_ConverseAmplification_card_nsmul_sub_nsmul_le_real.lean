-- Prove2me | solution 1 for SumsDifferences.ConverseAmplification.card_nsmul_sub_nsmul_le_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:29.626464+00:00
-- url     : https://prove2.me/submissions/d5f761dc-0bd8-4767-85ae-43985f5d03aa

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
theorem _root_.solution {A B : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : (#(A + B) : ℝ) ≤ K * #A) (m n : ℕ) :
    (#(m • B - n • B) : ℝ) ≤ K ^ (m + n) * #A := by
  have hm : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hplu : (#(m • B - n • B) : ℝ) ≤ ((#(A + B) : ℝ) / (#A : ℝ)) ^ (m + n) * (#A : ℝ) := by
    have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B m n
    have := (NNRat.cast_le (K := ℝ)).mpr h
    push_cast at this
    exact this
  refine hplu.trans (mul_le_mul_of_nonneg_right ?_ hm.le)
  have h0 : 0 ≤ (#(A + B) : ℝ) / #A := by positivity
  have h1 : (#(A + B) : ℝ) / #A ≤ K := by rw [div_le_iff₀ hm]; exact hK
  exact pow_le_pow_left₀ h0 h1 _
end SumsDifferences.ConverseAmplification
