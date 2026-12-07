-- Prove2me | solution 2 for CircuitComplexity.CNF.size_toCircuit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:36.70912+00:00
-- url     : https://prove2.me/submissions/85032e77-d677-4132-8f36-50f1f1e01926

module
public import Definitions.hex_2d.hex_c3.Def_LeanPool_CircuitComplexity_NF_Defs
public import Definitions.hex_cc.hex_28.Def_LeanPool_CircuitComplexity_AON_Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Definitions.hex_8a.hex_d8.Def_LeanPool_CircuitComplexity_Internal_NF
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit true
set_option autoImplicit true
open CircuitComplexity
open CircuitComplexity.CNF
theorem solution [NeZero N] (φ : CNF N) :
    φ.toCircuit.size = φ.complexity + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
