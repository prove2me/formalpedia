-- Prove2me | solution 1 for Formalism.L2.Th1.F2.lattice_ideal_conj_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:59.650666+00:00
-- url     : https://prove2.me/submissions/73030c79-ba86-4639-834e-3b01129d973f

import Definitions.hex_0d.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LamConjLat0
import Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_UniqInvHolds
import Definitions.hex_52.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ConjugateSets_Status
import Definitions.hex_c5.hex_c3.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_LambdaConjLatticeUniform
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_52.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_ComplexMultiplicationLFunction_cmConjSetF_proved
import Theorems.hex_7a.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_jL_eq
import Theorems.hex_dc.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_jL_smul
import Theorems.hex_6d.hex_04.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_lamConj_eq
import Theorems.hex_83.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_brcc_discr_delta_ne
import Theorems.hex_68.hex_5d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_discr_latI_ne_zero
import Theorems.hex_37.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_latI_eq_smul
import Theorems.hex_14.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_uniqInv_holds
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a8.hex_98.Thm_Formalism_L2_Th1_F2_has_cm_smul_holds
import Theorems.hex_89.hex_b7.Thm_Formalism_L2_Th1_F2_is_lattice_smul_holds
import Theorems.hex_0d.hex_2a.Thm_Formalism_L2_Th1_F2_lattice_ideal_lattice_holds
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open NumberField
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
variable [Fact _root_.Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.CMConjSetF]
namespace Formalism.L2.Th1.F2
theorem _root_.solution : LatIConj := by
  intro K _ _ d _ hd4 x hx hK φ 𝔞 δ h𝔞 hdisc M _ h2 h3 ρ
  have hδ0 : δ ≠ 0 := brcc_discr_delta_ne K φ 𝔞 δ hdisc
  have hjδ : IntegralLatticeDensity.jL (latI φ 𝔞 1) = IntegralLatticeDensity.jL (latI φ 𝔞 δ) := by
    rw [latI_eq_smul _ _ δ, br_jL_smul _ _ hδ0]
  have hjM : IntegralLatticeDensity.jL (latI φ 𝔞 δ) ∈ M := by
    rw [br_jL_eq]
    have hd1 : discr (latI φ 𝔞 δ) = 1 := hdisc
    rw [hd1, div_one]
    have h0 : (1728 : ℂ) ∈ M := by simp
    exact M.mul_mem h0 (M.pow_mem h2 3)
  have hjM1 : IntegralLatticeDensity.jL (latI φ 𝔞 1) ∈ M := by rw [hjδ]; exact hjM
  obtain ⟨𝔟, h𝔟, hρ⟩ := (ComplexMultiplicationLFunction.cmConjSetF_proved K d hd4 x hx hK φ 𝔞 h𝔞 M hjM1).1 ρ
  have hj : ρ ⟨IntegralLatticeDensity.jL (latI φ 𝔞 δ), hjM⟩ = IntegralLatticeDensity.jL (latI φ 𝔟 1) := by
    rw [← hρ]; congr 2; exact hjδ.symm
  obtain ⟨c, hc0, hlc, -⟩ := br_lamConj_eq uniqInv_holds M ρ (latI φ 𝔞 δ) (latI φ 𝔟 1) h2 h3 hdisc
    (discr_latI_ne_zero K d hd4 x hx hK φ 𝔟 h𝔟) hjM hj
  obtain ⟨h1, h2'⟩ := lattice_ideal_lattice_holds K d hd4 x hx hK φ 𝔟 1 h𝔟 one_ne_zero
  rw [hlc]
  exact ⟨is_lattice_smul_holds _ c hc0 h1, has_cm_smul_holds _ _ c h2'⟩
end Formalism.L2.Th1.F2
