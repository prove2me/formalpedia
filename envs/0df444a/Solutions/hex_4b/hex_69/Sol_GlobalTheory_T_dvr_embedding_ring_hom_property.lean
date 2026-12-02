-- Prove2me | solution 1 for GlobalTheory.T.dvr_embedding_ring_hom_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:37:46.816241+00:00
-- url     : https://prove2.me/submissions/f6e2467f-5a3d-4d12-8e53-fbcf0bfbc60b

import Mathlib
import Definitions.hex_45.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrEmbeddingRingHomProperty
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_e7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrEmbeddingRingHomPropertyStatement
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_DetInv_exists_sep_theta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ τ : Λ →+* O, ∃ s : RL p O Λ, (∀ f, IsTheta τ f → f s ≠ 0) ∧ (∀ σ f, σ ≠ τ → IsTheta σ f → f s = 0) ∧ ∀ f, IsTheta τ f → ∀ r, f r = 0 → (inA (xi ε) : RL p O Λ) ∣ s * r := by
  first | exact @GlobalTheory.DetInv.exists_sep_theta | exact GlobalTheory.DetInv.exists_sep_theta | (intros; apply GlobalTheory.DetInv.exists_sep_theta <;> assumption)
end _root_.GlobalTheory.T
