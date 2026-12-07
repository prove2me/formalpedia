-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.hcs_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:46:23.620138+00:00
-- url     : https://prove2.me/submissions/d1262872-ca20-4f17-9f96-a73aad2cd1cf

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_5e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegral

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice
theorem _root_.solution {X : Type} [TopologicalSpace X] [T2Space X] {p : Matrix (Fin 2) (Fin 2) F → ℂ}
    (hp : HasCompactSupport p) (ι : X → Matrix (Fin 2) (Fin 2) F) (r : Matrix (Fin 2) (Fin 2) F → X)
    (hι : Continuous ι) (hr : Continuous r) (h : Function.LeftInverse r ι) :
    HasCompactSupport (fun x => p (ι x)) :=
  hp.comp_isClosedEmbedding (h.isClosedEmbedding hr hι)
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice
