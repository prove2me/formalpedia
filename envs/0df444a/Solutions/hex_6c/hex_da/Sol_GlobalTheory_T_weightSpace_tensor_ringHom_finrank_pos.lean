-- Prove2me | solution 1 for GlobalTheory.T.weightSpace_tensor_ringHom_finrank_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:09.996331+00:00
-- url     : https://prove2.me/submissions/e3241ab2-9404-429e-9822-63bf3680d4b3

import Mathlib
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSpaceTensorRingHomFinrankPos
import Mathlib
import Definitions.hex_d3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSpaceTensorRingHomFinrankPosStatement
import Theorems.hex_3b.hex_af.Thm_GlobalTheory_weightSpace_tensor_ringHom_pos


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
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (C : Type) [CommRing C] [Module.Free ℤ C] [Module.Finite ℤ C] (χ : C →+* k), 0 < Module.finrank k ↥(⨅ c : C, (((Algebra.lmul k (k ⊗[ℤ] C)).toRingHom.comp (Algebra.TensorProduct.includeRight : C →ₐ[ℤ] k ⊗[ℤ] C).toRingHom) c).maxGenEigenspace (χ c)) := by
  first | (exact @GlobalTheory.weightSpace_tensor_ringHom_pos) | (exact GlobalTheory.weightSpace_tensor_ringHom_pos) | (intros; apply GlobalTheory.weightSpace_tensor_ringHom_pos <;> assumption)
end _root_.GlobalTheory.T
