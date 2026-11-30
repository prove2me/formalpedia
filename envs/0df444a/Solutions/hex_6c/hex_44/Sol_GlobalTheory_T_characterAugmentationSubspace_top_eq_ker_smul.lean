-- Prove2me | solution 1 for GlobalTheory.T.characterAugmentationSubspace_top_eq_ker_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:04:26.690615+00:00
-- url     : https://prove2.me/submissions/fbe9fc05-54c5-4114-9108-d506910c46ed

import Mathlib
import Definitions.hex_ab.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAugmentationSubspaceTopEqKerSmul
import Mathlib
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAugmentationSubspaceTopEqKerSmulStatement
import Theorems.hex_da.hex_7c.Thm_GlobalTheory_HTRho_mSub_top_eq_ker_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
universe u
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (C : Type) [CommRing C] (H : Type u) [AddCommGroup H] [Module k H] (σ : C →+* Module.End k H) (χ : C →+* k), letI : Module (k ⊗[ℤ] C) H := Module.compHom H (Algebra.TensorProduct.lift (Algebra.ofId k (Module.End k H)) σ.toIntAlgHom (fun _ _ => Algebra.commutes _ _)).toRingHom; ∀ x : H, x ∈ GlobalTheory.HTRho.mSub σ χ ⊤ ↔ x ∈ (RingHom.ker (Algebra.TensorProduct.lift (Algebra.ofId k k) χ.toIntAlgHom (fun _ _ => Commute.all _ _) : k ⊗[ℤ] C →ₐ[k] k) • ⊤ : Submodule (k ⊗[ℤ] C) H) := by
  first | (exact @GlobalTheory.HTRho.mSub_top_eq_ker_smul) | (exact GlobalTheory.HTRho.mSub_top_eq_ker_smul) | (intros; apply GlobalTheory.HTRho.mSub_top_eq_ker_smul  <;> assumption)
end _root_.GlobalTheory.T
