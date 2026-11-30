-- Prove2me | solution 1 for ULHC.par_cellJ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:20:50.630885+00:00
-- url     : https://prove2.me/submissions/2416beef-46de-4a42-8ae1-66438746adca

import Definitions.hex_26.hex_91.Def_ULHC_Phase
import Definitions.hex_ef.hex_96.Def_ULHC_Phase2
import Theorems.hex_3f.hex_2f.Thm_ULHC_par_nb
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_0c.hex_33.Thm_ULHC_cellJ_zero
import Theorems.hex_9e.hex_bd.Thm_ULHC_nb_cellJ
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset Classical
namespace ULHC
theorem _root_.solution (c : Pt) (s : Side) (j : ℕ) :
    par (cellJ c s j) = (par c ^^ decide (j % 2 = 1)) := by
  induction j with
  | zero => simp [cellJ_zero]
  | succ j ih =>
    rw [← nb_cellJ, par_nb, ih]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have : (j + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (j + 1) % 2 = 0 := by omega
      simp [h, this]
end ULHC
