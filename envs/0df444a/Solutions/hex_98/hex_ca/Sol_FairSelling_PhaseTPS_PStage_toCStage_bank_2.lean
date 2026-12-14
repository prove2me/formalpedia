-- Prove2me | solution 2 for FairSelling.PhaseTPS.PStage.toCStage_bank
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:47.712987+00:00
-- url     : https://prove2.me/submissions/19d4f9e0-dca0-4131-a061-d7a87f1767b7

import Mathlib
import Definitions.hex_ec.hex_4f.Def_RequestProject_TPSSefxConfig
import Definitions.hex_35.hex_45.Def_RequestProject_TPSSefxPhase
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.PhaseTPS
open ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
open FairSelling.PhaseTPS.PStage
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
omit [Fintype G]
theorem solution (s : PStage G n) : (s.toCStage).bank = s.bank := by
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
  | (try unfold s.toCStage; try unfold bank; try unfold s.bank; first | rfl | ring | abel | norm_num | simp_all | grind)
