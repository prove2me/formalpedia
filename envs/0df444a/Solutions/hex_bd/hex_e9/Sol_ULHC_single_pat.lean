-- Prove2me | solution 1 for ULHC.single_pat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:28:58.726811+00:00
-- url     : https://prove2.me/submissions/3f17d664-7481-442a-b50b-d4e75940e30c

import Definitions.hex_0d.hex_ee.Def_ULHC_Reverse
import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_b1.hex_d4.Def_ULHC_Complete
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_0c.hex_33.Thm_ULHC_cellJ_zero
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution {F : Finset Edge} {d : Pt} {tf : Side} (hb : back d tf ∈ F) (hl1 : lat1 d tf ∉ F)
    (hl2 : lat2 d tf ∉ F) (hf : front d tf ∈ F) : StripPat F d tf 1 := by
  refine ⟨hb, fun j hj => ?_, fun j hj => ?_⟩
  · obtain rfl : j = 0 := by omega
    rw [cellJ_zero]; simp [hl1, hl2]
  · obtain rfl : j = 0 := by omega
    rw [cellJ_zero]; simp [hf]
end ULHC
