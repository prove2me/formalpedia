-- Prove2me | solution 1 for GlobalTheory.T.left_partial_fourier_twisted_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:47.209362+00:00
-- url     : https://prove2.me/submissions/f1d31274-836b-444e-aa62-e9392cccde6a

import Mathlib
import Definitions.hex_5e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegral
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_33.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegralStatement
import Theorems.hex_34.hex_78.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Slice_sliceForm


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ p : Matrix (Fin 2) (Fin 2) F → ℂ, SB2 p → ∫ u, (ψ u : ℂ) * Lpart ψ (fun M => p ((uni2 (-u)).val * M)) ∂selfDualMeasure ψ = rr ψ p 1 := by
  first | exact @GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.sliceForm | exact GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.sliceForm | (intros; apply GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.sliceForm <;> assumption)
end _root_.GlobalTheory.T
