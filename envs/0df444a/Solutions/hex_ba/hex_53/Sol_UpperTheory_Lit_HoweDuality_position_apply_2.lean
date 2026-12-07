-- Prove2me | solution 2 for UpperTheory.Lit.HoweDuality.position_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:41:30.520126+00:00
-- url     : https://prove2.me/submissions/2291f3b8-af60-4d83-8c07-a798cd6d6a69

import Mathlib
import Definitions.hex_13.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_FactorApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.HoweDuality
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M₀ : Type} [AddCommGroup M₀] [Module ℂ M₀]
  {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
omit [Fintype ι]
theorem solution (i : ι) (r : M₀ × ∀ j, M j) (x : M i) :
    intersection_update_fsHerm_neg_one i r x = r.1 ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (Function.update r.2 i x) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
