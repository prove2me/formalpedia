-- Prove2me | solution 1 for ULHC.front_nb_opp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:33:36.849128+00:00
-- url     : https://prove2.me/submissions/59a2808b-3fa6-4fe5-825d-d4cc549d2025

import Definitions.hex_ff.hex_4b.Def_ULHC_Near
import Definitions.hex_b2.hex_ee.Def_ULHC_Touch
import Theorems.hex_92.hex_29.Thm_ULHC_Adj_symm
import Theorems.hex_a9.hex_3d.Thm_ULHC_Conn_symm
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_bb.hex_4f.Thm_ULHC_PStep_symm
import Theorems.hex_df.hex_0c.Thm_ULHC_back_nb
import Theorems.hex_1a.hex_67.Thm_ULHC_nb_nb_opp
import Theorems.hex_d2.hex_ff.Thm_ULHC_opp_opp


set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution (c : Pt) (s : Side) : front (nb c s.opp) s = back c s := by
  have := back_nb (nb c s.opp) s
  rw [show nb (nb c s.opp) s = c by
    have h := nb_nb_opp c s.opp; rwa [opp_opp] at h] at this
  exact this.symm
end ULHC
