-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.IsTest.splitUg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:20:41.345399+00:00
-- url     : https://prove2.me/submissions/943d8e23-0ea3-4f95-9ee6-6c547c2d2bee

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Theorems.hex_54.hex_e6.Thm_CrystallineSemistableComparison_R_splits
import Theorems.hex_b4.hex_52.Thm_CrystallineSemistableComparison_PAlg_IsTest_val_aic
import Theorems.hex_1e.hex_21.Thm_CrystallineSemistableComparison_RL_loc_aic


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
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
variable {A}
namespace CrystallineSemistableComparison.PAlg
namespace IsTest
theorem _root_.solution (h : A.IsTest) : R.Splits (Spec (CommRingCat.of A.Ug)) :=
  R.splits ((RL.loc_aic (l : A.U)).2 h.val_aic.2) ((RL.loc_aic (l : A.U)).1 h.val_aic.1).2
end IsTest
end CrystallineSemistableComparison.PAlg
