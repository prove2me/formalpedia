-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.extensionProperty_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:10:30.421254+00:00
-- url     : https://prove2.me/submissions/2756c39f-d1f6-46a4-ab1c-0edda48f4cac

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
import Theorems.hex_c4.hex_4d.Thm_GlobalTheory_LocM_Loc_pi_Xm
import Theorems.hex_b0.hex_68.Thm_GlobalTheory_LocM_Loc_pi_YY
import Theorems.hex_78.hex_cd.Thm_GlobalTheory_LocM_Loc_pi_Xn
import Theorems.hex_f1.hex_9a.Thm_GlobalTheory_LocM_Loc_pi_fld
import Theorems.hex_35.hex_21.Thm_GlobalTheory_LocM_Loc_pi_be
import Theorems.hex_a3.hex_cc.Thm_GlobalTheory_LocM_Loc_pi_good
import Theorems.hex_c8.hex_24.Thm_GlobalTheory_LocM_Loc_pi_phiCy
import Theorems.hex_94.hex_a0.Thm_GlobalTheory_LocM_Loc_pi_dP
import Theorems.hex_19.hex_be.Thm_GlobalTheory_LocM_Loc_pi_cJ
import Theorems.hex_8d.hex_b8.Thm_GlobalTheory_LocM_Loc_pi_isCp
import Theorems.hex_43.hex_02.Thm_GlobalTheory_LocM_Loc_pi_psiV
import Theorems.hex_c9.hex_c6.Thm_GlobalTheory_LocM_Loc_pi_ht
import Theorems.hex_84.hex_8f.Thm_GlobalTheory_LocM_Loc_pi_om
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_LocM_Loc_pi_abAt
import Theorems.hex_71.hex_7a.Thm_GlobalTheory_LocM_Loc_pi_isInv
import Theorems.hex_c8.hex_5d.Thm_GlobalTheory_LocM_Loc_pi_isLocFree
import Theorems.hex_de.hex_6d.Thm_GlobalTheory_LocM_Loc_pi_nrm
import Theorems.hex_87.hex_61.Thm_GlobalTheory_LocM_Loc_pi_vrat
import Theorems.hex_95.hex_07.Thm_GlobalTheory_LocM_Loc_pi_Lb
import Theorems.hex_bd.hex_d9.Thm_GlobalTheory_LocM_Loc_pi_nrmRef
import Theorems.hex_5c.hex_c7.Thm_GlobalTheory_LocM_Loc_pi_dvRho
import Theorems.hex_9e.hex_c0.Thm_GlobalTheory_LocM_Loc_pi_isChart
import Theorems.hex_86.hex_0a.Thm_GlobalTheory_LocM_Loc_pi_phiAt
import Theorems.hex_dc.hex_19.Thm_GlobalTheory_LocM_Loc_pi_fjN
import Theorems.hex_36.hex_d9.Thm_GlobalTheory_LocM_Loc_pi_piPP
import Theorems.hex_4a.hex_03.Thm_GlobalTheory_LocM_Loc_pi_keySh
import Theorems.hex_86.hex_d6.Thm_GlobalTheory_LocM_Loc_pi_latStd
import Theorems.hex_9f.hex_40.Thm_GlobalTheory_LocM_Loc_pi_symLift
import Theorems.hex_60.hex_f9.Thm_GlobalTheory_LocM_Loc_pi_secJet
import Theorems.hex_37.hex_fd.Thm_GlobalTheory_LocM_Loc_pi_intJet
import Theorems.hex_5e.hex_50.Thm_GlobalTheory_LocM_Loc_pi_isHTBlowup
import Theorems.hex_dc.hex_58.Thm_GlobalTheory_LocM_Loc_pi_degLdR
import Theorems.hex_77.hex_ea.Thm_GlobalTheory_LocM_Loc_mem_sections_pi_iff
import Theorems.hex_4a.hex_39.Thm_GlobalTheory_LocM_ExtA_pi_flagCl
import Theorems.hex_06.hex_da.Thm_GlobalTheory_LocM_ExtA_pi_blowUp
import Theorems.hex_c6.hex_5f.Thm_GlobalTheory_LocM_ExtA_pi_diagCl
import Theorems.hex_39.hex_9c.Thm_GlobalTheory_LocM_ExtA_pi_jIdl_none
import Theorems.hex_89.hex_54.Thm_GlobalTheory_LocM_ExtA_pi_jIdl_some
import Theorems.hex_3b.hex_22.Thm_GlobalTheory_LocM_ExtA_pi_ptK
import Theorems.hex_f4.hex_3f.Thm_GlobalTheory_LocM_ExtA_pi_yEta
import Theorems.hex_70.hex_95.Thm_GlobalTheory_LocM_ExtA_pi_omP
import Theorems.hex_b4.hex_5a.Thm_GlobalTheory_LocM_ExtA_pi_spz
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


attribute [local simp] GlobalTheory.LocM.Loc.pi_Xm
attribute [local simp] GlobalTheory.LocM.Loc.pi_YY
attribute [local simp] GlobalTheory.LocM.Loc.pi_Xn
attribute [local simp] GlobalTheory.LocM.Loc.pi_fld
attribute [local simp] GlobalTheory.LocM.Loc.pi_be
attribute [local simp] GlobalTheory.LocM.Loc.pi_good
attribute [local simp] GlobalTheory.LocM.Loc.pi_phiCy
attribute [local simp] GlobalTheory.LocM.Loc.pi_dP
attribute [local simp] GlobalTheory.LocM.Loc.pi_cJ
attribute [local simp] GlobalTheory.LocM.Loc.pi_isCp
attribute [local simp] GlobalTheory.LocM.Loc.pi_psiV
attribute [local simp] GlobalTheory.LocM.Loc.pi_ht
attribute [local simp] GlobalTheory.LocM.Loc.pi_om
attribute [local simp] GlobalTheory.LocM.Loc.pi_abAt
attribute [local simp] GlobalTheory.LocM.Loc.pi_isInv
attribute [local simp] GlobalTheory.LocM.Loc.pi_isLocFree
attribute [local simp] GlobalTheory.LocM.Loc.pi_nrm
attribute [local simp] GlobalTheory.LocM.Loc.pi_vrat
attribute [local simp] GlobalTheory.LocM.Loc.pi_Lb
attribute [local simp] GlobalTheory.LocM.Loc.pi_nrmRef
attribute [local simp] GlobalTheory.LocM.Loc.pi_dvRho
attribute [local simp] GlobalTheory.LocM.Loc.pi_isChart
attribute [local simp] GlobalTheory.LocM.Loc.pi_phiAt
attribute [local simp] GlobalTheory.LocM.Loc.pi_fjN
attribute [local simp] GlobalTheory.LocM.Loc.pi_piPP
attribute [local simp] GlobalTheory.LocM.Loc.pi_keySh
attribute [local simp] GlobalTheory.LocM.Loc.pi_latStd
attribute [local simp] GlobalTheory.LocM.Loc.pi_symLift
attribute [local simp] GlobalTheory.LocM.Loc.pi_secJet
attribute [local simp] GlobalTheory.LocM.Loc.pi_intJet
attribute [local simp] GlobalTheory.LocM.Loc.pi_isHTBlowup
attribute [local simp] GlobalTheory.LocM.Loc.pi_degLdR
attribute [local simp] GlobalTheory.LocM.Loc.mem_sections_pi_iff
attribute [local simp] GlobalTheory.LocM.ExtA.pi_flagCl
attribute [local simp] GlobalTheory.LocM.ExtA.pi_blowUp
attribute [local simp] GlobalTheory.LocM.ExtA.pi_diagCl
attribute [local simp] GlobalTheory.LocM.ExtA.pi_jIdl_none
attribute [local simp] GlobalTheory.LocM.ExtA.pi_jIdl_some
attribute [local simp] GlobalTheory.LocM.ExtA.pi_ptK
attribute [local simp] GlobalTheory.LocM.ExtA.pi_yEta
attribute [local simp] GlobalTheory.LocM.ExtA.pi_omP
attribute [local simp] GlobalTheory.LocM.ExtA.pi_spz

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable [Finite ι] [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (G : ∀ v, ModuliIntegralCharts.ExtA D (L v))
namespace GlobalTheory.LocM
namespace ExtA
theorem _root_.solution (H : ∀ v, (G v).p0) : (ExtA.pi G).p0 := fun l =>
  ⟨fun f y => (H y.1 l).1 (f y.1) y.2, Set.ext fun f =>
    ⟨fun h y => ((Set.ext_iff.1 (H y.1 l).2 (f y.1)).1 (h y.1 (Set.mem_univ _))) y.2,
      fun h v _ => (Set.ext_iff.1 (H v l).2 (f v)).2 fun y => h ⟨v, y⟩⟩⟩
end ExtA
end GlobalTheory.LocM
