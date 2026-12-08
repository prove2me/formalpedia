-- Prove2me | solution 3 for FairSelling.PhaseTPS.PStage.toCStage_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:12.745884+00:00
-- url     : https://prove2.me/submissions/292318d6-04db-473d-a3b4-6f4b6fda07a8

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
theorem solution (s : PStage G n) : (s.toCStage).total v p = s.total v p := by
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
  | (try unfold s.toCStage; try unfold total; try unfold s.total; first | rfl | ring | abel | norm_num | simp_all | grind)
