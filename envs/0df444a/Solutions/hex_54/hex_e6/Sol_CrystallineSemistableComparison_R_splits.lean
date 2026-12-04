-- Prove2me | solution 1 for CrystallineSemistableComparison.R.splits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:46:27.348754+00:00
-- url     : https://prove2.me/submissions/f2a4bb3c-f7bb-4b9a-9d8f-9eb206165c26

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Theorems.hex_89.hex_0a.Thm_CrystallineSemistableComparison_RL_glue
import Theorems.hex_b8.hex_22.Thm_CrystallineSemistableComparison_RL_sec_add
import Theorems.hex_e5.hex_dd.Thm_CrystallineSemistableComparison_RL_sec_rules
import Theorems.hex_24.hex_da.Thm_CrystallineSemistableComparison_RL_split_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.R
variable {S : Type} [CommRing S]
namespace CrystallineSemistableComparison.R
theorem _root_.solution (ha : Aic S) (hl : Loc S) : Splits (Spec (CommRingCat.of S)) := fun Y f he hs =>
  (RL.sec_rules Y f).2.2 (RL.glue (SecOn f) (RL.sec_rules Y f).1 (fun e e' _ _ => (RL.sec_rules Y f).2.1 e e')
    (RL.sec_add Y f) (RL.split_pt ha hl Y f he hs))
end CrystallineSemistableComparison.R
