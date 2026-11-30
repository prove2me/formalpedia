-- Prove2me | solution 1 for CircuitComplexity.forallQuantify_eq_true
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T10:10:43.717891+00:00
-- url     : https://prove2.me/submissions/cf57adbf-216a-48d1-af36-c4f7489e670b

module
public import Definitions.hex_71.hex_9b.Def_LeanPool_CircuitComplexity_Basic
public import Mathlib.Data.Fintype.Pi
public import Definitions.hex_2b.hex_d5.Def_LeanPool_CircuitComplexity_Nondeterminism_Defs
public import Theorems.hex_57.hex_5c.Thm_CircuitComplexity_existQuantify_eq_true
public import Theorems.hex_81.hex_36.Thm_CircuitComplexity_Circuit_inputWireDepth
attribute [local simp] CircuitComplexity.Circuit.inputWireDepth


attribute [local simp] CircuitComplexity.existQuantify_eq_true

set_option autoImplicit true
@[expose] public section
public section
open CircuitComplexity
variable {k m : Nat}
namespace CircuitComplexity
theorem _root_.solution {f : BitString (k + m) → Bool} {y : BitString m} :
    forallQuantify f y = true ↔ ∀ x : BitString k, f (Fin.append x y) = true := by
  simp [forallQuantify]
end CircuitComplexity
