-- Prove2me | solution 2 for KernelRank.Component.eval_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:36.668267+00:00
-- url     : https://prove2.me/submissions/b6a646af-146d-404f-8710-548676a9baab

import Definitions.hex_7a.hex_b7.Def_KernelRankLean_RealExpPoly
import Definitions.hex_db.hex_b8.Def_KernelRankLean_Defs
import Definitions.hex_82.hex_84.Def_KernelRankLean_Representation
set_option autoImplicit true
open Complex Polynomial
open KernelRank
theorem solution (c : Component) (s : ℝ) : c.eval s = (expPoly c.poly c.rate s).re := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
