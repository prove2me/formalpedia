-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.nmHM_nmLevA_rHof_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:54:30.848551+00:00
-- url     : https://prove2.me/submissions/a1df1808-4bfc-4630-8cfc-bdf22e4ba66a

import Mathlib
import Definitions.hex_58.hex_af.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RestrictionInclusions_PullHcId
import Definitions.hex_2e.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_NmHONmPullBBMap
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_be.hex_b7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_RHofLev
import Theorems.hex_94.hex_fe.Thm_CrystallineSemistableComparison_Pb_Kap_LevelIdentityMorphisms_idMor_pull
import Theorems.hex_8b.hex_ab.Thm_CrystallineSemistableComparison_PAlg_isBase_base
import Theorems.hex_0e.hex_dc.Thm_CrystallineSemistableComparison_Pb_red_nm
import Theorems.hex_25.hex_db.Thm_CrystallineSemistableComparison_RL_base_acr
import Theorems.hex_bb.hex_ee.Thm_GlobalTheory_CompanionTheory_RedNat_red_nm
import Theorems.hex_ea.hex_fd.Thm_GlobalTheory_CompanionTheory_TensOne_isBase_base
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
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
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (S : LevSys (per l K)) (hS : S.Good) (hC : ∀ m, (S.L m).CrisOK)
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (M : Model l K) (m s n j : ℕ) (x : M.Hc false n j) :
    nmHM (nmLevA S hS m M) l s none n j (rHof (dOf S hS hC (m + 1)) (hcOf S hS hC (m + 1)) M s n j x) =
      rHof (dOf S hS hC m) (hcOf S hS hC m) M s n j x := by
  have hρ : ∀ y, (dOf S hS hC m n).ρ (RingHom.id _ y) = lnMap (S.dA m) l le_rfl ((dOf S hS hC (m + 1) n).ρ y) := by
    intro y
    obtain ⟨c, rfl⟩ := ((RL.base_acr (PAlg.base l) PAlg.isBase_base).2 n).1 y
    rw [RingHom.id_apply, hcOf, hcOf]
    exact congrArg (Ideal.Quotient.mk _) (hS.dlam m c).symm
  have e := red_nm (dOf S hS hC (m + 1) n) (dOf S hS hC m n) s (nmLevA S hS m M) (LevelIdentityMorphisms.idMor M n)
    ((PAlg.base l).cris n) ((PAlg.base l).cris n) (S.L (m + 1)).lam (S.L m).lam
    (hcOf S hS hC (m + 1) n) (hcOf S hS hC m n) (RingHom.id _) (fun _ => rfl) (fun _ _ => (Category.comp_id _).symm)
    hρ none j x
  exact (congrArg _ (LevelIdentityMorphisms.idMor_pull M n j x).symm).trans e |>.symm
end CrystallineSemistableComparison.Pb.Kap
