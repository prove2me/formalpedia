-- Prove2me | solution 2 for QEC.Semantics.QuantumCode.mem_carrier
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:15.564241+00:00
-- url     : https://prove2.me/submissions/712404fe-13c2-451f-a1eb-1c9b29ddad60

import Mathlib
import Definitions.hex_6d.hex_0b.Def_QEC_Semantics_Core_Definitions
set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped TensorProduct ComplexOrder
open QEC.Semantics.QuantumCode
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteQuantumSystem H]
theorem solution (C : QuantumCode H) {v : H} :
    v ∈ C.carrier ↔ v ∈ (C : Submodule Complex H) := by 
  exact Iff.rfl
