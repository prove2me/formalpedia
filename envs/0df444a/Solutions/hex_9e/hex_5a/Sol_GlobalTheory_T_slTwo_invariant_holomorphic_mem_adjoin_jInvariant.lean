-- Prove2me | solution 1 for GlobalTheory.T.slTwo_invariant_holomorphic_mem_adjoin_jInvariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:34:50.975528+00:00
-- url     : https://prove2.me/submissions/f4d7e193-2ea3-4aa4-aaa9-8de28c1c4db0

import Mathlib
import Definitions.hex_42.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariant
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Theorems.hex_9a.hex_ec.Thm_GlobalTheory_KZ_LevelOne_mem_adjoin_j


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ h : X.K, (∀ γ : SL(2, ℤ), X.sl (ofSL γ) h = h) → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an h = (φ : Mero)) → h ∈ Algebra.adjoin Ω {X.jK} := by
  first | exact @GlobalTheory.KZ.LevelOne.mem_adjoin_j | exact GlobalTheory.KZ.LevelOne.mem_adjoin_j | (intros; apply GlobalTheory.KZ.LevelOne.mem_adjoin_j <;> assumption)
end _root_.GlobalTheory.T
