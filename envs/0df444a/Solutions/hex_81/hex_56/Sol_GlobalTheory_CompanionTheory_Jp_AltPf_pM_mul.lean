-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.pM_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:57:08.86432+00:00
-- url     : https://prove2.me/submissions/c4994639-7517-4abb-93ec-e61d2a572b79

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Jp.AltPf
theorem _root_.solution (a d a' d' : GL (Fin n) R) (b b' : Matrix (Fin n) (Fin n) R) :
    pM a d b * pM a' d' b' = pM (a * a') (d * d') (a.1 * b' + b * d'.1) := by
  apply Units.ext
  simp [pM, fromBlocks_multiply]
end GlobalTheory.CompanionTheory.Jp.AltPf
