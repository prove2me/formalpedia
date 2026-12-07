-- Prove2me | solution 2 for Scott1976.DataTypesAsLattices.lam_eq_graph
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:02.598616+00:00
-- url     : https://prove2.me/submissions/4d03789a-87fd-4042-8a7e-232cabe3ec36

import Definitions.hex_d5.hex_f7.Def_Scott1976_DataTypesAsLattices_Continuous
import Definitions.hex_bf.hex_ae.Def_Scott1976_DataTypesAsLattices_Graph
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
theorem solution (τ : Pomega → Pomega) : lam τ = graph τ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
