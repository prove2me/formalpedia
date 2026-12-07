-- Prove2me | solution 1 for GlobalTheory.T.pullback_schwartz_bruhat_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:06:03.264718+00:00
-- url     : https://prove2.me/submissions/ff941321-6eb5-49c0-84a2-f2a01bfb1d21

import Mathlib
import Definitions.hex_9b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzBruhatMatrix
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_7e.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzBruhatMatrixStatement
import Theorems.hex_82.hex_7a.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_pullback_schwartz_bruhat_M2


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (Φ : Matrix (Fin 2) (Fin 3) F → ℂ), Φ ∈ LFS.SB F → ∀ h z : GL (Fin 2) F, SB2 (Pf Φ h z) := by
  first | exact @GlobalTheory.CompanionTheory.GL2DualWhittakerPair.pullback_schwartz_bruhat_M2 | exact GlobalTheory.CompanionTheory.GL2DualWhittakerPair.pullback_schwartz_bruhat_M2 | (intros; apply GlobalTheory.CompanionTheory.GL2DualWhittakerPair.pullback_schwartz_bruhat_M2 <;> assumption)
end _root_.GlobalTheory.T
