-- Prove2me | solution 3 for circPos_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:33:53.257676+00:00
-- url     : https://prove2.me/submissions/2967cde6-5260-423c-b427-06617dec9cb8

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem solution (g : CircFun) (n : ℕ) : circPos g n = circCoeff ((n : ℤ) + 1) g := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
