-- Prove2me | solution 3 for MoserTardosTheorem.pProb_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:47:44.215156+00:00
-- url     : https://prove2.me/submissions/973d10cc-8fca-4222-952d-e63f5bf22eef

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
theorem solution {κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] (Q : κ → α → ℝ)
    (S : (κ → α) → Prop) : pProb Q S = Pseudorandom.pProb Q S := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold pProb; try unfold Pseudorandom.pProb; first | rfl | ring | abel | norm_num | simp_all | grind)
