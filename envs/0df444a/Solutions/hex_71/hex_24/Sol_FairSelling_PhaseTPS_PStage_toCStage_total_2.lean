-- Prove2me | solution 2 for FairSelling.PhaseTPS.PStage.toCStage_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:49.752488+00:00
-- url     : https://prove2.me/submissions/38407396-1865-4969-81e7-fa0d649ba6f9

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
