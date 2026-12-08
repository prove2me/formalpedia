-- Prove2me | solution 3 for FairSelling.PotTPS.QStage.toStage_pool
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:57.372275+00:00
-- url     : https://prove2.me/submissions/9b5fa6ec-94e2-4870-8f24-a58a018804e7

import Mathlib
import Definitions.hex_ec.hex_4f.Def_RequestProject_TPSSefxConfig
import Definitions.hex_1b.hex_6b.Def_RequestProject_TPSSefxStep
import Definitions.hex_74.hex_05.Def_RequestProject_TPSSefxPot
import Theorems.hex_0b.hex_41.Thm_FairSelling_ChargeTPS_CStage_toStage_pool

set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.PotTPS
open ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
open FairSelling.PotTPS.QStage
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
variable {v p eps}
theorem solution (s : QStage G n) : (s.toStage).pool = s.pool := by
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
  | (try unfold s.toStage; try unfold pool; try unfold s.pool; first | rfl | ring | abel | norm_num | simp_all | grind)
