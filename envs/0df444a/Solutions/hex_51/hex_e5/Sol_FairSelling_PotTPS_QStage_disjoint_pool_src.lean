-- Prove2me | solution 1 for FairSelling.PotTPS.QStage.disjoint_pool_src
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:49:26.714248+00:00
-- url     : https://prove2.me/submissions/03e0f519-f519-49bc-a0bf-5e677ecdbba7

import Mathlib
import Definitions.hex_ec.hex_4f.Def_RequestProject_TPSSefxConfig
import Definitions.hex_1b.hex_6b.Def_RequestProject_TPSSefxStep
import Definitions.hex_74.hex_05.Def_RequestProject_TPSSefxPot
import Theorems.hex_a0.hex_fc.Thm_FairSelling_PotTPS_QStage_src_subset_sold
import Theorems.hex_f7.hex_5e.Thm_FairSelling_PotTPS_QStage_disjoint_pool_sold

set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.PotTPS
open ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
open FairSelling.PotTPS.QStage
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
namespace FairSelling.PotTPS.QStage
theorem _root_.solution (s : QStage G n) (i : Fin n) : Disjoint s.pool (s.src i) :=
  Finset.disjoint_of_subset_right (src_subset_sold s i) (disjoint_pool_sold s)
end FairSelling.PotTPS.QStage
