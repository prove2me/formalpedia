-- Prove2me | solution 2 for FairSelling.ChargeTPS.CStage.toStage_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:36.197224+00:00
-- url     : https://prove2.me/submissions/d016153d-78c0-4dc9-b5b9-8d40926dce53

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_16.hex_c1.Def_RequestProject_LemmaEleven
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_f6.hex_f1.Def_RequestProject_TPSSefxGeneral
import Definitions.hex_9f.hex_50.Def_RequestProject_TPSSefxCharge
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
open FairSelling.ChargeTPS.CStage
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
omit [Fintype G]
theorem solution (s : CStage G n) : (s.toStage).total v p = s.total v p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
