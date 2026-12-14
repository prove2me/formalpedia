-- Prove2me | solution 2 for FairSelling.PhaseTPS.PStage.toCStage_cash
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:47.749876+00:00
-- url     : https://prove2.me/submissions/603390fe-dcd6-4b40-8624-3fedd120cb19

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
theorem solution (s : PStage G n) : (s.toCStage).cash = s.cash := by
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
  | (try unfold s.toCStage; try unfold cash; try unfold s.cash; first | rfl | ring | abel | norm_num | simp_all | grind)
