-- Prove2me | solution 1 for GlobalTheory.OneTensorSpanTop.span_one_tmul_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:18:15.609104+00:00
-- url     : https://prove2.me/submissions/4a2f29d6-8be4-4fc3-a849-328143d852a1

import Mathlib
import Definitions.hex_d0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanOneTmulEqTopAlt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.OneTensorSpanTop
namespace GlobalTheory.OneTensorSpanTop
theorem _root_.solution (k : Type) [Field k] (C O : Type) [CommRing C] [Ring O]
    [Algebra C O] [Algebra C k] :
    Submodule.span k (Set.range fun (o : O) ↦ (1 : k) ⊗ₜ[C] o) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a o =>
    have h : a ⊗ₜ[C] o = a • ((1 : k) ⊗ₜ[C] o) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)
  | add x y hx hy => exact Submodule.add_mem _ hx hy
end GlobalTheory.OneTensorSpanTop
