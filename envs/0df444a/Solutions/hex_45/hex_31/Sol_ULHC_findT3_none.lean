-- Prove2me | solution 1 for ULHC.findT3_none
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:13:38.171673+00:00
-- url     : https://prove2.me/submissions/1d932e2a-0ade-4f4f-8aed-3b7fe678062e

import Definitions.hex_f7.hex_95.Def_ULHC_LinkGraph
import Definitions.hex_4d.hex_33.Def_ULHC_Algorithm
import Theorems.hex_99.hex_34.Thm_ULHC_mem_cellList
import Theorems.hex_6b.hex_75.Thm_ULHC_mem_sidesL
import Theorems.hex_34.hex_00.Thm_ULHC_t3B_iff
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution {V : Finset Pt} {G : Finset Edge} (hGV : Inside V G) (h : findT3 V G = none) :
    NoTypeIII V G := by
  intro d hd tf hb hf hl1 hl2
  by_contra hn
  unfold findT3 at h
  have := List.find?_eq_none.1 h (d, tf) (by
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨d, mem_cellList.2 ⟨hd.1, hd⟩, tf, mem_sidesL tf, rfl⟩)
  exact this ((t3B_iff hGV hd).2 ⟨hb, hf, hl1, hl2, hn⟩)
end ULHC
