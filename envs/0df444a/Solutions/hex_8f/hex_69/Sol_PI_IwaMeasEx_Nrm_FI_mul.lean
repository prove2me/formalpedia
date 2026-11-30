-- Prove2me | solution 1 for PI.IwaMeasEx.Nrm.FI_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:59:59.861877+00:00
-- url     : https://prove2.me/submissions/bbc28486-78b6-4083-baa9-ccce14920fbe

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Theorems.hex_2d.hex_c9.Thm_PI_IwaMeasEx_Nrm_mem_cid
import Theorems.hex_ab.hex_69.Thm_PI_IwaMeasEx_Nrm_mem_uO
import Theorems.hex_65.hex_89.Thm_PI_IwaMeasEx_Nrm_coe_FI
import Theorems.hex_c3.hex_c1.Thm_PI_IwaMeasEx_Nrm_mem_of_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
attribute [local simp] Formalism.H.dualEquiv_apply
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



set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Nrm
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open Formalism.MainNotions.S
open Formalism.L2.S.S7.GLOne
variable (I : AutInst)
namespace PI.IwaMeasEx.Nrm
theorem _root_.solution (u v : (AEf I)ˣ) : FI I (u * v) = FI I u * FI I v := by
  rw [← FractionalIdeal.coeToSubmodule_inj, FractionalIdeal.coe_mul, coe_FI, coe_FI, coe_FI]
  apply le_antisymm
  · intro x hx
    rw [mem_cid] at hx
    obtain ⟨Nu, hNu, hNum, hu⟩ := mem_uO I u
    obtain ⟨Nv, hNv, hNvm, hv⟩ := mem_uO I v
    have hy : ((v⁻¹ : (AEf I)ˣ) : AEf I) * (((u⁻¹ : (AEf I)ˣ) : AEf I) * iE I x) ∈ IntAf I.F I.E := by
      rw [← mul_assoc, ← Units.val_mul, ← mul_inv_rev]; exact hx
    obtain ⟨b, hb, z, hz, hbz⟩ := hv _ hy
    have h1 : ((u⁻¹ : (AEf I)ˣ) : AEf I) * (u : AEf I) ∈ IntAf I.F I.E := by
      rw [Units.inv_mul]; exact one_mem _
    have h2 : ((u⁻¹ : (AEf I)ˣ) : AEf I) * ((u : AEf I) * z) ∈ IntAf I.F I.E := by
      rw [← mul_assoc, Units.inv_mul, one_mul]; exact hz
    obtain ⟨b1, hb1, z1, hz1, e1⟩ := hu _ h1
    obtain ⟨b2, hb2, z2, hz2, e2⟩ := hu _ h2
    have hxe : iE I x = (u : AEf I) * (((u⁻¹ : (AEf I)ˣ) : AEf I) * iE I x) := by
      rw [← mul_assoc, Units.mul_inv, one_mul]
    have key : iE I x = ∑ i, iE I (![b1 * b, (Nu : I.E) * b, b2 * (Nv : I.E), (Nu : I.E) * Nv] i) *
        ![1, z1, 1, z2] i := by
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      rw [hxe, hbz]
      have e3 : (u : AEf I) * (iE I b + iE I (Nv : I.E) * z) = iE I b * (u : AEf I) + iE I (Nv : I.E) * ((u : AEf I) * z) := by
        ring
      rw [e3, e2, e1]
      simp only [map_mul]
      ring
    have hd0 : ((Nu : I.E) * Nv) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have hP : ∀ {p q : I.E}, p ∈ cid I u → q ∈ cid I v → p * q ∈ ((FI I u * FI I v : FractionalIdeal (𝓞 I.E)⁰ I.E) : Submodule (𝓞 I.E) I.E) := by
      intro p q hp hq
      rw [FractionalIdeal.coe_mul]
      exact Submodule.mul_mem_mul hp hq
    have hcs : ∀ i, ![b1 * b, (Nu : I.E) * b, b2 * (Nv : I.E), (Nu : I.E) * Nv] i ∈
        ((FI I u * FI I v : FractionalIdeal (𝓞 I.E)⁰ I.E) : Submodule (𝓞 I.E) I.E) := by
      intro i
      match i with
      | 0 => exact hP hb1 hb
      | 1 => exact hP hNum hb
      | 2 => exact hP hb2 hNvm
      | 3 => exact hP hNum hNvm
    have hss : ∀ i, ![1, z1, 1, z2] i ∈ IntAf I.F I.E := by
      intro i
      match i with
      | 0 => exact one_mem _
      | 1 => exact hz1
      | 2 => exact one_mem _
      | 3 => exact hz2
    have hmem := mem_of_sum I (FI I u * FI I v) ((Nu : I.E) * Nv) (hP hNum hNvm) hd0 _ hcs _ hss x key
    rwa [FractionalIdeal.coe_mul] at hmem
  · refine Submodule.mul_le.2 fun m hm n hn => ?_
    rw [mem_cid] at *
    have e : (((u * v)⁻¹ : (AEf I)ˣ) : AEf I) * iE I (m * n) =
        (((u⁻¹ : (AEf I)ˣ) : AEf I) * iE I m) * (((v⁻¹ : (AEf I)ˣ) : AEf I) * iE I n) := by
      rw [mul_inv_rev, Units.val_mul, map_mul]; ring
    rw [e]
    exact mul_mem hm hn
end PI.IwaMeasEx.Nrm
