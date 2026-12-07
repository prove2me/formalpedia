-- Prove2me | solution 2 for ClassicalComplexWPT.ambient_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:24.105486+00:00
-- url     : https://prove2.me/submissions/c96a31fd-d7bf-4ace-ae40-21d23d66f612

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_8c.hex_30.Def_ClassicalComplexWPT_Basic
set_option autoImplicit true
open scoped BigOperators Topology
open ClassicalComplexWPT
theorem solution (n : ℕ) : (0 : Ambient n) = ((0 : Base n), 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
