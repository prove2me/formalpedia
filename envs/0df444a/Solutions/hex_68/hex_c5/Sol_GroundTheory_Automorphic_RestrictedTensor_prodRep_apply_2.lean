-- Prove2me | solution 2 for GroundTheory.Automorphic.RestrictedTensor.prodRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:38:52.975094+00:00
-- url     : https://prove2.me/submissions/4f82ae2c-3743-4d40-90f7-40e113f57256

import Mathlib
import Definitions.hex_1d.hex_c8.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Existence
import Definitions.hex_2f.hex_2c.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_OuterTensor
import Definitions.hex_94.hex_08.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_TwoFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open Module Set TensorProduct
open scoped TensorProduct
variable {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] {V : Type*} [AddCommGroup V] [Module ℂ V]
theorem solution (ρ₁ : Representation ℂ M₁ V) (ρ₂ : Representation ℂ M₂ V) (hcomm)
    (p : M₁ × M₂) (v : V) : prodRep ρ₁ ρ₂ hcomm p v = ρ₁ p.1 (ρ₂ p.2 v) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
