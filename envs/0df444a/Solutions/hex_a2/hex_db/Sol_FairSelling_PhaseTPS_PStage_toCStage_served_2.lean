-- Prove2me | solution 2 for FairSelling.PhaseTPS.PStage.toCStage_served
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:51.787505+00:00
-- url     : https://prove2.me/submissions/d5cf2602-a230-4a35-962e-3a28ca4fe830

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
theorem solution (s : PStage G n) : (s.toCStage).served = s.served := by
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
  | (try unfold s.toCStage; try unfold served; try unfold s.served; first | rfl | ring | abel | norm_num | simp_all | grind)
