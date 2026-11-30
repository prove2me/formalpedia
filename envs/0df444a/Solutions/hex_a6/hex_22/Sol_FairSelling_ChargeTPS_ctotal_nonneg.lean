-- Prove2me | solution 1 for FairSelling.ChargeTPS.ctotal_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:35:42.12544+00:00
-- url     : https://prove2.me/submissions/abd1e9c2-ba16-4342-a492-f48eda60f504

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_16.hex_c1.Def_RequestProject_LemmaEleven
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_f6.hex_f1.Def_RequestProject_TPSSefxGeneral
import Definitions.hex_9f.hex_50.Def_RequestProject_TPSSefxCharge
import Theorems.hex_34.hex_72.Thm_FairSelling_ChargeTPS_good_toStage
import Theorems.hex_2b.hex_7f.Thm_FairSelling_GeneralTPS_total_nonneg


set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
namespace FairSelling.ChargeTPS
theorem _root_.solution (hn : 0 < n) (heps : 0 ≤ eps) (hp : ∀ g, 0 ≤ p g) {s : CStage G n}
    (hs : s.Good v p eps) : 0 ≤ s.total v p :=
  GeneralTPS.total_nonneg v p eps hp (good_toStage v p eps hn heps hp hs)
end FairSelling.ChargeTPS
