-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison.pullHc_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:47:42.262694+00:00
-- url     : https://prove2.me/submissions/30292535-80b0-417c-b800-2492d7bb8316

import Mathlib
import Definitions.hex_0d.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RestrictionInclusions_RHofIncl
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_58.hex_af.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RestrictionInclusions_PullHcId
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_b2.hex_31.Thm_CrystallineSemistableComparison_cr_pull_eq
import Theorems.hex_b5.hex_6c.Thm_CrystallineSemistableComparison_pt_id
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
open CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison
namespace CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison
theorem _root_.solution (M : Model l K) (n j : ℕ) (x : M.Hc false n j) :
    B.pullHc (okToOC l K) (B.schMap (𝟙 M.X) (Category.id_comp _)) false n j x = x := by
  refine (CrystallineSemistableComparison.cr_pull_eq (B.pullMorC (okToOC l K) (B.schMap (𝟙 M.X) (Category.id_comp M.p)) false n) (CH.Mor.id _)
    (fun T => CrystallineSemistableComparison.crHom (RingHom.id T.B) (fun _ => rfl) (DPMorphism.id T.δ).isDPMorphism
      (fun h => (CrystallineSemistableComparison.pt_id _ h _).trans (by first | exact Category.comp_id (C := Scheme.{0}) _ | (change _ ≫ 𝟙 M.X = _; exact Category.comp_id _) | erw [Category.comp_id] | rfl))) (fun _ _ => rfl) (fun _ _ => rfl) j x).trans ?_
  exact (CrystallineSemistableComparison.P.pull_comp (CH.Mor.id _) (CH.Mor.id _) j x).2
end CrystallineSemistableComparison.Pb.Kap.RestrictedLevelComparison
