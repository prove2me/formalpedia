-- Prove2me | solution 1 for FairSelling.thr_le_thr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:10:27.627398+00:00
-- url     : https://prove2.me/submissions/1f450f84-edbd-4567-b778-8a1cfb05c969

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_4b.hex_3a.Def_RequestProject_SmallN
import Definitions.hex_2c.hex_14.Def_RequestProject_ThreeAgents
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_1b.hex_bf.Def_RequestProject_TwoThirdsCanonical
import Definitions.hex_27.hex_6f.Def_RequestProject_EquiMMS
import Definitions.hex_b8.hex_be.Def_RequestProject_TwoThirdsLoss

set_option autoImplicit true
open scoped BigOperators
open FairSelling
open Finset
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
omit [Fintype G] [DecidableEq G]
namespace FairSelling
theorem _root_.solution (v : Fin n → G → ℝ) (p : G → ℝ) {i j : Fin n}
    (h : MMS n (v i) p ≤ MMS n (v j) p) : thr v p i ≤ thr v p j := by
  unfold thr rho
  have : (0:ℝ) ≤ 2 / 3 := by norm_num
  nlinarith
end FairSelling
