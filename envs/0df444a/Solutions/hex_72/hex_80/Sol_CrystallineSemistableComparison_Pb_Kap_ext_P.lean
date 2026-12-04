-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.ext_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:35:26.40449+00:00
-- url     : https://prove2.me/submissions/0cdd52b3-bc67-422f-820e-1f9d6a2bf6f3

import Mathlib
import Definitions.hex_9e.hex_1d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_FinDefs
import Definitions.hex_cd.hex_8d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ExistsLim
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
set_option maxHeartbeats 1000000
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {S : LevSys R} {G : Model l K → Prop}
  {D : Dat R} {c1K : ∀ {M : Model l K}, D.Ch M → HdR M.q 2 → Prop}
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (hS : S.Good) {x y : R.P} (h : ∀ m, (S.L m).toB x = (S.L m).toB y) : x = y := by
  obtain ⟨z, -, hz⟩ := hS.cpl (fun m => (S.L m).toB x) (fun m => hS.dB_toB m x)
  exact (hz x fun m => rfl).trans (hz y fun m => (h m).symm).symm
end CrystallineSemistableComparison.Pb.Kap
