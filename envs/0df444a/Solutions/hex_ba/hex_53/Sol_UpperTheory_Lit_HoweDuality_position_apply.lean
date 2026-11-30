-- Prove2me | solution 1 for UpperTheory.Lit.HoweDuality.position_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:02.46313+00:00
-- url     : https://prove2.me/submissions/5cbc242e-622d-4309-87eb-70a3ba0b566d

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
namespace UpperTheory.Lit.HoweDuality
theorem _root_.solution (i : ι) (r : M₀ × ∀ j, M j) (x : M i) :
    intersection_update_fsHerm_neg_one i r x = r.1 ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (Function.update r.2 i x) := rfl
end UpperTheory.Lit.HoweDuality
