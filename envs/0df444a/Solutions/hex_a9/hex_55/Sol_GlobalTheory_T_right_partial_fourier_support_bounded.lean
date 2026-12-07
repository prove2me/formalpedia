-- Prove2me | solution 1 for GlobalTheory.T.right_partial_fourier_support_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:04:51.154326+00:00
-- url     : https://prove2.me/submissions/de067155-8cc2-4e6e-955c-5ad00e596966

import Mathlib
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierSupportBounded
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_1b.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierSupportBoundedStatement
import Theorems.hex_73.hex_db.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Supp_support_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ Φ ∈ LFS.SB F, ∀ h : GL (Fin 2) F, ∃ R : ℝ, ∀ z : GL (Fin 2) F, Rpart ψ (Pf Φ h z) ≠ 0 → (∀ i j, (modulus (z.val i j) : ℝ) ≤ R) ∧ (∀ i, (modulus (((z⁻¹ : GL (Fin 2) F).val *ᵥ e1) i) : ℝ) ≤ R) := by
  first | exact @GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.support_bounded | exact GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.support_bounded | (intros; apply GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp.support_bounded <;> assumption)
end _root_.GlobalTheory.T
