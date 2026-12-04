-- Prove2me | solution 1 for CrystallineSemistableComparison.B.dd_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:25:33.370208+00:00
-- url     : https://prove2.me/submissions/a8f00df3-f848-4efc-a28e-4f896c16e5e1

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_d0.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapAcrFromBase
import Theorems.hex_a4.hex_65.Thm_CrystallineSemistableComparison_PAlg_dpP_red
import Theorems.hex_d1.hex_23.Thm_CrystallineSemistableComparison_PAlg_dp_red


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
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.B
open PAlg
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O]
namespace CrystallineSemistableComparison.B
theorem _root_.solution (k : Bool) (A : PAlg l) {m n : ℕ} (h : n ≤ m) : IsDPMorphism (DD k A m) (DD k A n) (A.red h) := by
  cases k
  exacts [A.dp_red h, A.dpP_red h]
end CrystallineSemistableComparison.B
