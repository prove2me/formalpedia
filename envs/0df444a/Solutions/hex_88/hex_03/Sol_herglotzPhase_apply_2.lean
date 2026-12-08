-- Prove2me | solution 2 for herglotzPhase_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:29.794053+00:00
-- url     : https://prove2.me/submissions/bc5cf45a-567e-4b24-8159-a4cf0d64680a

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem solution (k : ℝ) (w : ℂ) :
    herglotzPhase k w = (-(I * k / 2)) • (w • (fourier (-1) : CircFun) +
      conj w • (fourier 1 : CircFun)) := by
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
  | (try unfold CircFun; first | rfl | simp_all | ring | omega | grind | aesop)
