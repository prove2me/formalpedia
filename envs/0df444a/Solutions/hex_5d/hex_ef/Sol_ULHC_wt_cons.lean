-- Prove2me | solution 1 for ULHC.wt_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:01:30.601921+00:00
-- url     : https://prove2.me/submissions/be91fe67-c111-4c70-a857-6321a781c78a

import Definitions.hex_9a.hex_46.Def_ULHC_NearChain
import Definitions.hex_df.hex_6b.Def_ULHC_NearLemma
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution (τ w : StripSpec) (L : List StripSpec) : wt τ (w :: L) = τ.n + wt w L := by
  simp [wt]
end ULHC
