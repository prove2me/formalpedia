-- Prove2me | solution 2 for FairSelling.PotTPS.QStage.toStage_bundle
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:50.997366+00:00
-- url     : https://prove2.me/submissions/73893d2b-f879-494c-8eab-72cd823e3ff0

import Mathlib
import Definitions.hex_ec.hex_4f.Def_RequestProject_TPSSefxConfig
import Definitions.hex_1b.hex_6b.Def_RequestProject_TPSSefxStep
import Definitions.hex_74.hex_05.Def_RequestProject_TPSSefxPot
import Theorems.hex_c7.hex_9d.Thm_FairSelling_ChargeTPS_CStage_toStage_bundle
attribute [local simp] FairSelling.ChargeTPS.CStage.toStage_bundle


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
theorem solution (s : QStage G n) : (s.toStage).bundle = s.bundle := by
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
  | (try unfold s.toStage; try unfold bundle; try unfold s.bundle; first | rfl | ring | abel | norm_num | simp_all | grind)
