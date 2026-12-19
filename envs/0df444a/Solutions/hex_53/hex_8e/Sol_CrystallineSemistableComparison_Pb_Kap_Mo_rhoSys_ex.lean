-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.Mo.rhoSys_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T09:07:41.021504+00:00
-- url     : https://prove2.me/submissions/b46cfcbe-40ac-4c39-8eb9-d9046e202924

import Definitions.hex_b6.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFirstChernFormula
import Definitions.hex_7d.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RhoFinal
import Theorems.hex_b6.hex_a1.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_rho_lev_pf
import Theorems.hex_87.hex_b5.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_rho_act_of
import Theorems.hex_f6.hex_28.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_rho_nat_of
import Theorems.hex_3e.hex_c3.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_rho_one_of
import Theorems.hex_5f.hex_6e.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_rho_cup_pf
import Theorems.hex_a0.hex_35.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_rho_add_pf
import Theorems.hex_ef.hex_95.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_rho_ex_pf
import Theorems.hex_6f.hex_92.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_rho_fil_pf
import Theorems.hex_49.hex_c9.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_rho_firstChern_formula
import Theorems.hex_52.hex_f5.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_rho_smul_pf
import Theorems.hex_cd.hex_71.Thm_CrystallineSemistableComparison_Pb_Kap_Mo_rho_uniq_pf
import Theorems.hex_b7.hex_ca.Thm_CrystallineSemistableComparison_Pb_Kap_cupOf_rHof_good
import Theorems.hex_cc.hex_8b.Thm_CrystallineSemistableComparison_Pb_Kap_galRed_rHof
import Theorems.hex_e4.hex_99.Thm_CrystallineSemistableComparison_Pb_Kap_homGal_good_of_galRed
import Theorems.hex_78.hex_d9.Thm_CrystallineSemistableComparison_Pb_Kap_homPull_rHof_good
import Theorems.hex_00.hex_03.Thm_Formalism_BasicNotions_CmpTie_Compat_fil
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_6e.hex_f2.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_add
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_CompanionTheory_AltForm_In_add
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_d6.hex_dc.Thm_GlobalTheory_Pst_NoLog_IsLogP_add
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_ba.hex_fc.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_smul
import Theorems.hex_51.hex_b1.Thm_P2M_CrystallineSemistableComparison_Pb_Kap_Mo_rho_lin__pf_fe8fc51e7843
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul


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
include hS hC
namespace CrystallineSemistableComparison.Pb.Kap.Mo
theorem _root_.solution : Nonempty (RhoSys S Model.Sm (dat Amp) fun a c => IsFirstChernDeRham _ (lineK a.1) c) :=
  ⟨{ ρ := rhoK S hS hC
     ex := rho_ex_pf S hS hC
     uniq := rho_uniq_pf S hS hC
     add := rho_add_pf S hS hC
     smul := rho_smul_pf S hS hC
     lin' := rho_lin'_pf S hS hC
     lev := rho_lev_pf S hS hC
     act := rho_act_of S hS hC fun M m s g => homGal_good_of_galRed _ g M s _ _ (galRed_rHof _ _ _ g M s)
     nat := rho_nat_of S hS hC fun M N u hu m s => homPull_rHof_good _ _ u hu s _ _ _
     fil := rho_fil_pf S hS hC
     cup := rho_cup_pf S hS hC
     one := rho_one_of S hS hC fun M m s => cupOf_rHof_good _ M s _ _ _
     c1 := rho_firstChern_formula S hS hC }⟩
end CrystallineSemistableComparison.Pb.Kap.Mo
