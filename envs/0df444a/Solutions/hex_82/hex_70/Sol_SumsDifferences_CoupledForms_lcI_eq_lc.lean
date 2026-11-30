-- Prove2me | solution 1 for SumsDifferences.CoupledForms.lcI_eq_lc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:31.697974+00:00
-- url     : https://prove2.me/submissions/b2ecb71a-800c-409d-9412-386eb149c7d5

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_5f.hex_5f.Def_SumDifference_LinearFormsNormalForm

set_option autoImplicit true
@[expose] public section
public section
open SumsDifferences
open SumsDifferences.CoupledForms
namespace SumsDifferences.CoupledForms
theorem _root_.solution (m : List ℤ) (l : List V4) : lcI m l = lc m l := by
  induction m generalizing l with
  | nil => cases l <;> rfl
  | cons a m ih =>
    cases l with
    | nil => rfl
    | cons c l =>
      simp only [lcI, lc, List.zipWith_cons_cons, List.sum_cons]
      rw [ih l]
      rfl
end SumsDifferences.CoupledForms
