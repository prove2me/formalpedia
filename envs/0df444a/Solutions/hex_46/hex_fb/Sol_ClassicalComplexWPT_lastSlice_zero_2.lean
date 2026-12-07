-- Prove2me | solution 2 for ClassicalComplexWPT.lastSlice_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:29:43.845848+00:00
-- url     : https://prove2.me/submissions/7a7223e1-b7b7-4546-989a-e41f74e224b2

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_8c.hex_30.Def_ClassicalComplexWPT_Basic
set_option autoImplicit true
open scoped BigOperators Topology
open ClassicalComplexWPT
theorem solution {n : ℕ} (f : Ambient n → ℂ) : lastSlice f 0 = f 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
