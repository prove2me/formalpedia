-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.RedRank.scM_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:06.335036+00:00
-- url     : https://prove2.me/submissions/a5458256-cd09-4db9-9bce-987bd059cc56

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_d0.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionCorankEqRankLowerLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.RedRank
namespace GlobalTheory.CompanionTheory.Jp.RedRank
theorem _root_.solution {L : Type} [Field L] {n : ℕ} (w : Lˣ) : (scM (n := n) w).1 = (w : L) • (1 : Matrix (Fin n) (Fin n) L) := by
  ext i j
  simp [scM, Matrix.one_apply, Matrix.diagonal_apply]
end GlobalTheory.CompanionTheory.Jp.RedRank
