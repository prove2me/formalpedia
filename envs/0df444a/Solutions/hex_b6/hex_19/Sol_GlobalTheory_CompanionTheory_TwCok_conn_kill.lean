-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwCok.conn_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:54:55.798176+00:00
-- url     : https://prove2.me/submissions/f6ccc360-e09b-40c0-a9f7-c000ca6fcc93

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_d3.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinianLimitLiftOfCompatibleStatement
import Definitions.hex_e4.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedCokernelLimitToLevel
import Theorems.hex_02.hex_2c.Thm_GlobalTheory_CompanionTheory_TwCok_conn_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwCok
variable {W : Type} [CommRing W] {l : ℕ} {S S' : Sys.{1} W}
namespace GlobalTheory.CompanionTheory.TwCok
theorem _root_.solution (Q : LSeq l S S') (n : ℕ) (x : S.M n) : ((l : W) ^ n) • conn Q n x = 0 := by
  rw [conn_smul, Q.kill n x]
  apply Subtype.ext
  funext a
  simp [conn]
end GlobalTheory.CompanionTheory.TwCok
