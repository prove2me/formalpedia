-- Prove2me | solution 1 for MehtaSchwabRG.mapping_RG_RBM
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:07:48.008751+00:00
-- url     : https://prove2.me/submissions/da4482f5-915f-4a79-91a4-a387f7b9f686

import Definitions.hex_10.hex_bf.Def_MehtaSchwabRG_Defs

set_option autoImplicit false
open MehtaSchwabRG

variable {V Hid : Type*} [Fintype V] [Nonempty V] [Fintype Hid] [Nonempty Hid]

theorem solution (H : V → ℝ) (E : V → Hid → ℝ) (h : Hid) :
    hamiltonianRG H E h = hamiltonianRBMHidden E h := by
  simp only [hamiltonianRG, hamiltonianRBMHidden, couplingT, add_sub_cancel_right]
