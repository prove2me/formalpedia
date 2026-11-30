-- Prove2me | solution 1 for FairSelling.PhaseTPS.ptotal_le_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:49:36.223518+00:00
-- url     : https://prove2.me/submissions/6b725b43-667a-46e0-afda-9d273fa6c6dc

import Mathlib
import Definitions.hex_ec.hex_4f.Def_RequestProject_TPSSefxConfig
import Definitions.hex_35.hex_45.Def_RequestProject_TPSSefxPhase
import Theorems.hex_cf.hex_16.Thm_FairSelling_PhaseTPS_PStage_good_toCStage
import Theorems.hex_60.hex_9e.Thm_FairSelling_ChargeTPS_ctotal_le_bound


set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.PhaseTPS
open ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
namespace FairSelling.PhaseTPS
theorem _root_.solution (hn : 0 < n) (heps : 0 ≤ eps) (hp : ∀ g, 0 ≤ p g) {s : PStage G n}
    (hs : s.Good v p eps) : s.total v p ≤ GeneralTPS.totalBound v p :=
  ChargeTPS.ctotal_le_bound v p eps hn heps hp (PStage.good_toCStage v p eps hs)
end FairSelling.PhaseTPS
