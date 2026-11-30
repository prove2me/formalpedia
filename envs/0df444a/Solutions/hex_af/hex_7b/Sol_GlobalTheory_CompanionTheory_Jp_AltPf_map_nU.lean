-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.map_nU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:16.046137+00:00
-- url     : https://prove2.me/submissions/3f003ee6-0503-4e49-a91b-02dcc4f07a74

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
theorem _root_.solution {S : Type} [CommRing S] (f : R →+* S) (y : Matrix (Fin n) (Fin n) R) :
    Matrix.GeneralLinearGroup.map f (nU y) = nU (y.map f) := by
  apply Units.ext
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [nU, Matrix.GeneralLinearGroup.map, Matrix.one_apply, apply_ite f]
end GlobalTheory.CompanionTheory.Jp.AltPf
