-- Prove2me | solution 2 for GlobalTheory.mem_coactionWeightSpace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:45.148812+00:00
-- url     : https://prove2.me/submissions/53879307-8218-4fab-b394-4f2bae4e5da1

import Mathlib
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Coalgebra
open GlobalTheory
variable {R : Type*} [CommSemiring R] {C : Type*} [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {M : Type*} [AddCommMonoid M] [Module R M] {M' : Type*} [AddCommMonoid M'] [Module R M']
omit [Coalgebra R C]
theorem solution {ρ : M →ₗ[R] M ⊗[R] C} {g : C} {m : M} :
    m ∈ coactionWeightSpace ρ g ↔ ρ m = m ⊗ₜ[R] g := by 
  exact Iff.rfl
