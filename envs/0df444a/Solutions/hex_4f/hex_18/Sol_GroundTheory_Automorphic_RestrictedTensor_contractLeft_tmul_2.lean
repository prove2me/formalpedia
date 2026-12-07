-- Prove2me | solution 2 for GroundTheory.Automorphic.RestrictedTensor.contractLeft_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:38:37.319503+00:00
-- url     : https://prove2.me/submissions/67478407-9495-4f8e-9fad-6971781ffcb5

import Mathlib
import Definitions.hex_94.hex_08.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_TwoFactor
import Definitions.hex_57.hex_1c.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_TwoFactorUnique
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
variable {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
  {V₁ V₂ V₁' V₂' : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup V₁'] [Module ℂ V₁'] [AddCommGroup V₂'] [Module ℂ V₂']
theorem solution (l : Dual ℂ V₁) (x : V₁) (y : V₂) :
    contractLeft (V₂ := V₂) l (x ⊗ₜ y) = l x • y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
