-- Prove2me | solution 2 for GlobalTheory.OneTensorSpanTop.span_one_tmul_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:27:24.491133+00:00
-- url     : https://prove2.me/submissions/08350116-f761-4f2d-b118-0b693ebabdaf

import Definitions.hex_d0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanOneTmulEqTopAlt
import Mathlib
import Mathlib.Tactic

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
theorem _root_.solution (k : Type) [Field k] (C O : Type) [CommRing C] [Ring O]
    [Algebra C O] [Algebra C k] :
    Submodule.span k (Set.range fun (o : O) ↦ (1 : k) ⊗ₜ[C] o) = ⊤  := by
  rw [eq_top_iff]
  intro x _
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a o =>
    have : a ⊗ₜ[C] o = a • ((1:k) ⊗ₜ[C] o) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)
  | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
