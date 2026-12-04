-- Prove2me | solution 1 for GlobalTheory.T.irreducible_tensor_invariant_subspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:20:59.174097+00:00
-- url     : https://prove2.me/submissions/d0375273-982b-4d62-821d-ccac0f73bd5c

import Mathlib
import Definitions.hex_0f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleTensorInvariantSubspace
import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_9a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleTensorInvariantSubspaceStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_1b.hex_65.Thm_GlobalTheory_TensSpanIrr_tensSpan_irr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V Z : Type) [AddCommGroup V] [Module ℂ V] (A : ι → Z → Module.End ℂ V) (H : ι → Submodule ℂ V), (∀ w, FiniteDimensional ℂ (H w)) → (∀ w, H w ≠ ⊥) → (∀ w z, ∀ v ∈ H w, A w z v ∈ H w) → (∀ w (N : Submodule ℂ V), N ≤ H w → (∀ z, ∀ v ∈ N, A w z v ∈ N) → N = ⊥ ∨ N = H w) → ∀ N : Submodule ℂ (⨂[ℂ] _ : ι, V), N ≤ GlobalTheory.KFixIrr.tensSpan H → (∀ w z, ∀ T ∈ N, GlobalTheory.RealLift.atPl (V := fun _ : ι => V) w (A w z) T ∈ N) → N = ⊥ ∨ N = GlobalTheory.KFixIrr.tensSpan H := by
  first | exact @GlobalTheory.TensSpanIrr.tensSpan_irr | exact GlobalTheory.TensSpanIrr.tensSpan_irr | (intros; apply GlobalTheory.TensSpanIrr.tensSpan_irr <;> assumption)
end _root_.GlobalTheory.T
