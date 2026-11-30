-- Prove2me | solution 1 for ULHC.outflow_oneE_v
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:03:14.105811+00:00
-- url     : https://prove2.me/submissions/115c3209-d87d-49aa-87ca-480c4f0ef59c

import Definitions.hex_6d.hex_d4.Def_ULHC_D
import Definitions.hex_35.hex_10.Def_ULHC_Conn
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
namespace ULHC
theorem _root_.solution (a : Pt) (x : Pt) :
    outflow (oneE ⟨.v, a⟩) x = (if x = a then 1 else 0) - (if x = (a.1, a.2 + 1) then 1 else 0) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨x1, x2⟩ := x
  simp only [outflow, oneE, eR, eU, eL, eD, Edge.mk.injEq, Prod.mk.injEq, reduceCtorEq,
    false_and, ite_false, sub_zero, zero_add]
  by_cases h1 : x1 = a1 <;> by_cases h2 : x2 = a2 <;> by_cases h3 : x2 = a2 + 1 <;>
    (simp [h1, h2, h3]; try omega)
end ULHC
