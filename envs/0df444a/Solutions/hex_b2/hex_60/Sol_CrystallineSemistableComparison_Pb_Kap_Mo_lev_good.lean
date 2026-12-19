-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.Mo.lev_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:49:29.708195+00:00
-- url     : https://prove2.me/submissions/2dddf2ac-ebb5-4376-a087-a65359201119

import Definitions.hex_b6.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFirstChernFormula
import Definitions.hex_7d.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFinal
import Theorems.hex_b6.hex_86.Thm_CrystallineSemistableComparison_Pb_Kap_nmHM_nmLevA_rHof_succ
import Theorems.hex_c8.hex_37.Thm_CrystallineSemistableComparison_Pb_Kap_nmHO_nmLevB_bMap
import Theorems.hex_1f.hex_67.Thm_CrystallineSemistableComparison_Pb_nmHM_redM
import Theorems.hex_79.hex_2a.Thm_CrystallineSemistableComparison_Pb_nm_muB
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_CompanionTheory_RedPull_nmHM_redM
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_e3.hex_3c.Thm_P2M_CrystallineSemistableComparison_Pb_Kap_pullR_id__d2398ceb0060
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
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap CrystallineSemistableComparison.Pb.Kap.Mo
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (S : LevSys (per l K)) (hS : S.Good) (hC : ∀ m, (S.L m).CrisOK)
variable [FiniteDimensional ℚ_[l] K]
namespace CrystallineSemistableComparison.Pb.Kap.Mo
theorem _root_.solution (M : Model l K) (m s : ℕ) : (homLev S hS m M s (qb_le (hS.lev (m + 1)) M s) (qb_le (hS.lev m) M s)
    (rHof (dOf S hS hC (m + 1)) (hcOf S hS hC (m + 1)) M s) (rHof (dOf S hS hC m) (hcOf S hS hC m) M s)).Good where
  ℓ := rfl
  lam c := hS.dlam m c
  ι a := hS.dι m a
  o k := hS.dK m k
  tS n j x := rfl
  r n j x := nmHM_nmLevA_rHof_succ S hS hC M m s n j x
  red n j z := nmHM_redM _ l s none n j z
  b j z := nmHO_nmLevB_bMap S hS m M s _ _ j z
  μ j v := (nm_muB (nmLevB S hS m M) (Category.id_comp _) 1 s (hS.dK m) j v).trans (congrArg _ (pullR_id' M.q j v))
end CrystallineSemistableComparison.Pb.Kap.Mo
