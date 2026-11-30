-- Prove2me | solution 1 for GlobalTheory.T.hasSum_heckeVOperatorExplicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:32:41.278354+00:00
-- url     : https://prove2.me/submissions/9e363e9b-ba54-4877-ab2c-640b2b0d381e

import Mathlib
import Definitions.hex_89.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumHeckeVOperatorExplicit
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_34.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumHeckeVOperatorExplicitStatement
import Theorems.hex_6a.hex_88.Thm_GlobalTheory_Hk_vOp_hasSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) (f : ℍ → ℂ) (a : ℕ → ℂ), 0 < q → (∀ τ : ℍ, HasSum (fun m => a m • Function.Periodic.qParam 1 τ ^ m) (f τ)) → ∀ τ : ℍ, HasSum (fun m => (if q ∣ m then a (m / q) else 0) • Function.Periodic.qParam 1 τ ^ m) (GlobalTheory.Hk.vOp q f τ) := by
  first | exact @GlobalTheory.Hk.vOp_hasSum | exact GlobalTheory.Hk.vOp_hasSum | (intros; apply GlobalTheory.Hk.vOp_hasSum <;> assumption)
end _root_.GlobalTheory.T
