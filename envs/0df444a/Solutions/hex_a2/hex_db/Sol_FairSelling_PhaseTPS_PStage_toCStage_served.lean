-- Prove2me | solution 1 for FairSelling.PhaseTPS.PStage.toCStage_served
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:20:29.149113+00:00
-- url     : https://prove2.me/submissions/71d2ec33-4df5-4729-b45b-e98799f6caa1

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
namespace FairSelling.PhaseTPS.PStage
theorem _root_.solution (s : PStage G n) : (s.toCStage).served = s.served := rfl
end FairSelling.PhaseTPS.PStage
