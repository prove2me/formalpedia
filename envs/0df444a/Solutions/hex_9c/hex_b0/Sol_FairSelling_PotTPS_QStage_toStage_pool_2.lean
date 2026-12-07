-- Prove2me | solution 2 for FairSelling.PotTPS.QStage.toStage_pool
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:21.03649+00:00
-- url     : https://prove2.me/submissions/b82820a3-cc17-43cb-8269-0523e48d6cfc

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
