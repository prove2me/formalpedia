-- Prove2me | solution 2 for FairSelling.PotTPS.QStage.toStage_soldSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:49.810018+00:00
-- url     : https://prove2.me/submissions/40aac91d-a277-4313-b8d0-423afd21702f

import Mathlib
import Definitions.hex_ec.hex_4f.Def_RequestProject_TPSSefxConfig
import Definitions.hex_1b.hex_6b.Def_RequestProject_TPSSefxStep
import Definitions.hex_74.hex_05.Def_RequestProject_TPSSefxPot
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.PotTPS
open ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
open FairSelling.PotTPS.QStage
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
variable {v p eps}
omit [Fintype G]
theorem solution (s : QStage G n) : (s.toStage).soldSet = s.sold := by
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
  | (try unfold s.toStage; try unfold soldSet; try unfold s.sold; first | rfl | ring | abel | norm_num | simp_all | grind)
