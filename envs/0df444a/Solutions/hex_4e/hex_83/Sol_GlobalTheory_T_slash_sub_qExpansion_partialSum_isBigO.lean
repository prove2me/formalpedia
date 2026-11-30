-- Prove2me | solution 1 for GlobalTheory.T.slash_sub_qExpansion_partialSum_isBigO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:35.14061+00:00
-- url     : https://prove2.me/submissions/e843adc9-0584-4bf2-942e-a3dcd434de54

import Mathlib
import Definitions.hex_d9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashSubQExpansionPartialSumIsBigO
import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashSubQExpansionPartialSumIsBigOStatement
import Theorems.hex_f3.hex_2f.Thm_GlobalTheory_OddFrame_slash_sub_partialSum_isBigO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M : ℕ) (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ), 0 < M → CongruenceSubgroup.Gamma M ≤ Γ → IsMF Γ k f → ∀ x : SL(2, ℤ), (fun τ : ℍ => (f ∣[k] x) τ - ∑ n ∈ Finset.range M, co M k f x n * Function.Periodic.qParam (M : ℝ) (τ : ℂ) ^ n) =O[atImInfty] fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im) := by
  first | exact @GlobalTheory.OddFrame.slash_sub_partialSum_isBigO | exact GlobalTheory.OddFrame.slash_sub_partialSum_isBigO | (intros; apply GlobalTheory.OddFrame.slash_sub_partialSum_isBigO <;> assumption)
end _root_.GlobalTheory.T
