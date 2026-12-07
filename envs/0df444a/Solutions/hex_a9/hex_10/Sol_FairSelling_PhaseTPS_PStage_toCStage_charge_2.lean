-- Prove2me | solution 2 for FairSelling.PhaseTPS.PStage.toCStage_charge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:52:09.502715+00:00
-- url     : https://prove2.me/submissions/57d64319-6ee5-4388-a13c-235df55fe02c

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
open Classical
theorem solution (s : PStage G n) (i : Fin n) :
    (s.toCStage).charge i = s.own i ∪ (s.ext i).filter (fun g => ∀ k, g ∈ s.charge k → i ≤ k) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
