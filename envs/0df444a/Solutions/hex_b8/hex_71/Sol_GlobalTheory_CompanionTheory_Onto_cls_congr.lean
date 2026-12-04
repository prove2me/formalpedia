-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Onto.cls_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:35:42.913318+00:00
-- url     : https://prove2.me/submissions/2076ff50-34d0-4a04-8d0a-882c76cc9592

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHEmptyBij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Onto
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.Onto
theorem _root_.solution {K : Cx.{w} R} {n : ℕ} {a b : K.X n} (h : a = b) (ha : K.d n a = 0) (hb : K.d n b = 0) :
    K.cls a ha = K.cls b hb := by
  subst h; rfl
end GlobalTheory.CompanionTheory.Onto
