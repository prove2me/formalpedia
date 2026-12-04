-- Prove2me | solution 1 for CrystallineSemistableComparison.B.dd_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:37:23.304305+00:00
-- url     : https://prove2.me/submissions/6b9ea23b-3cce-4305-a278-f3a32f77fe26

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_d0.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapAcrFromBase
import Theorems.hex_6f.hex_ed.Thm_CrystallineSemistableComparison_PAlg_dpP_galBase
import Theorems.hex_4c.hex_8f.Thm_CrystallineSemistableComparison_PAlg_dp_galBase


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
theorem _root_.solution (k : Bool) {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (σ : Gal(PadicAlgCl l/K)) (n : ℕ) :
    IsDPMorphism (DD k (base l) n) (DD k (base l) n) (galBase σ n) := by
  cases k
  exacts [dp_galBase σ n, dpP_galBase σ n]
end CrystallineSemistableComparison.B
