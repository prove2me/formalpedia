-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_OneSurjC_DD__ec828d7952d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:55:42.967747+00:00
-- url     : https://prove2.me/submissions/e32098eb-e7ab-4d76-8a93-99c04654ccbf

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution (w : ∀ p q, K.X p q) : K.D (K.D w) = 0 := K.DD w
end GlobalTheory.CompanionTheory.OneSurjC
