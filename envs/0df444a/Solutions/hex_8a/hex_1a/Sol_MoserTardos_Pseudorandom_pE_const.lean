-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pE_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:54:47.268552+00:00
-- url     : https://prove2.me/submissions/e2fd4741-354f-4ea2-9cfa-b6ad1dc6ff72

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Theorems.hex_8b.hex_22.Thm_MoserTardos_Pseudorandom_sum_pw

set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}
namespace Pseudorandom
theorem _root_.solution (hP : IsPMF P) (c : ℝ) : pE P (fun _ => c) = c := by
  unfold pE
  rw [← sum_mul, sum_pw hP, one_mul]
end Pseudorandom
