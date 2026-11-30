-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.nU_mul_nU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:49.831036+00:00
-- url     : https://prove2.me/submissions/a58ef1e3-9b3b-4d64-a6e3-f92a8e511ca6

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Pos
theorem _root_.solution (Y' Y : Matrix (Fin n) (Fin n) k) : (nU Y' * nU Y : GL (Ix n) k) = nU (Y' + Y) := by
  apply Units.ext
  simp [nU, fromBlocks_multiply, add_comm]
end GlobalTheory.CompanionTheory.Jp.Pos
