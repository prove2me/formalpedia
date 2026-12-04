-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsFacts.isLocalRing_ob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:18:59.655315+00:00
-- url     : https://prove2.me/submissions/73a8a086-46b6-4c65-bdd8-a4728bc56179

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_5c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectionIsUnitOfCoeffZero
import Definitions.hex_42.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementProperties
import Theorems.hex_49.hex_fb.Thm_GlobalTheory_CompanionTheory_EpsFacts_isLocalRing_oc
import Theorems.hex_65.hex_3c.Thm_GlobalTheory_preTilt_isLocalRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsFacts
variable {l : ℕ} [Fact l.Prime]
variable (l)
namespace GlobalTheory.CompanionTheory.EpsFacts
theorem _root_.solution : IsLocalRing (Ob l) :=
  haveI := isLocalRing_oc l
  GlobalTheory.preTilt_isLocalRing l (OC l)
end GlobalTheory.CompanionTheory.EpsFacts
