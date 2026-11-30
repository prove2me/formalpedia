-- Prove2me | solution 1 for UpperTheory.V.Hi.glAx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:31:36.448352+00:00
-- url     : https://prove2.me/submissions/7aa21bf4-848a-4a70-a560-837b9df89cfc

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_5d.hex_22.Thm_UpperTheory_V_Hi_GlAx_conj_up
import Theorems.hex_0a.hex_51.Thm_UpperTheory_V_Hi_GlAx_uniq
import Theorems.hex_b5.hex_05.Thm_UpperTheory_V_Hi_GlAx_val_div_ord
import Theorems.hex_6b.hex_94.Thm_UpperTheory_V_Hi_GlAx_val_zpow
import Theorems.hex_32.hex_bb.Thm_UpperTheory_V_Hi_GlAx_Kc_anti
import Theorems.hex_d8.hex_74.Thm_UpperTheory_V_Hi_GlAx_Kc_le
import Theorems.hex_ef.hex_f0.Thm_UpperTheory_V_Hi_GlAx_index_ne_zero
import Theorems.hex_97.hex_56.Thm_UpperTheory_V_Hi_GlAx_upow_neg
import Theorems.hex_05.hex_3c.Thm_UpperTheory_V_Hi_GlAx_conj_N
import Theorems.hex_f0.hex_e7.Thm_UpperTheory_V_Hi_GlAx_conj_Nm
import Theorems.hex_3e.hex_2f.Thm_P2M_UpperTheory_V_Hi_GlAx_conj_Nm__367d30945e6f
import Theorems.hex_fc.hex_b0.Thm_UpperTheory_V_Hi_GlAx_swap
import Theorems.hex_1f.hex_f3.Thm_UpperTheory_V_Hi_GlAx_T_le_KO
import Theorems.hex_fb.hex_b1.Thm_UpperTheory_V_Hi_GlAx_fin_N
import Theorems.hex_54.hex_0c.Thm_UpperTheory_V_Hi_GlAx_exh
import Theorems.hex_78.hex_61.Thm_UpperTheory_V_Hi_GlAx_z_anti
import Theorems.hex_80.hex_bb.Thm_UpperTheory_V_Hi_GlAx_z_mul
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory.V.Hi.GlAx
namespace UpperTheory.V.Hi
theorem _root_.solution :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), (glData k n).Ax := by
  intro k _ _ _ _ n
  have comm : ∀ s ∈ (glData k n).Tf, ∀ t ∈ (glData k n).Tf, s * t = t * s := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  have hz : (glData k n).z ∈ (glData k n).P := ⟨_, z_anti, rfl⟩
  refine
    { N_le := inf_le_left
      T_le := Subgroup.map_le_range _ _
      P_le := by rintro _ ⟨a, -, rfl⟩; exact ⟨_, rfl⟩
      z_mem := hz
      Tc_le := fun c => inf_le_left
      Tc_anti := fun a b h => inf_le_inf_left _ (Kc_anti (Nat.succ_le_succ h))
      Nm_anti := fun a b h => inf_le_inf_left _ (Kc_anti (Nat.succ_le_succ h))
      comm := comm
      Tf_Nf := by rintro _ ⟨t, rfl⟩ x hx; exact conj_up t hx
      T_N := by
        rintro _ ⟨t, ht, rfl⟩ x hx
        exact conj_N (a := 0) (fun i => (ht i).trans (zpow_zero _).symm) (fun _ _ _ => le_rfl) hx
      T_Nm := by
        rintro c _ ⟨t, ht, rfl⟩ x hx
        exact conj_Nm (a := 0) (fun i => (ht i).trans (zpow_zero _).symm) (fun _ _ _ => le_rfl) hx
      P_N := by
        rintro _ ⟨a, ha, rfl⟩ x hx
        exact conj_N (fun i => val_zpow _) ha hx
      P_Nm := by
        rintro c _ ⟨a, ha, rfl⟩ y hy
        exact conj_Nm' a (fun i j h => by have := ha h.le; omega) hy
      z_Nm := fun c y hy => conj_Nm' _ (fun i j h => by
        have : (j : ℕ) < i := h
        push_cast; omega) hy
      swap := fun c y hy x hx => swap c hy hx
      uniq := by rintro x hx _ ⟨t, rfl⟩ y hy h; exact uniq t hx hy.1 h
      fin_N := by rintro _ ⟨a, -, rfl⟩; exact fin_N a
      fin_Nm := fun c => index_ne_zero (c + 1) (inf_le_right.trans (Kc_le _)) fun y hy => ⟨hy.2.1, hy.1⟩
      fin_Tc := fun c => index_ne_zero (c + 1) T_le_KO fun y hy => ⟨hy.2, hy.1⟩
      exh := fun x hx => exh hx
      exists_pow_mul_inv_mem := by
        rintro _ ⟨a, -, rfl⟩
        rw [← upow_neg]
        exact z_mul _
      gen := ?_ }
  rintro _ ⟨t, rfl⟩
  obtain ⟨m, hm⟩ := z_mul (k := k) fun i => ord k (t i)
  refine ⟨_, ⟨fun i => t i / unif k ^ ord k (t i), fun i => val_div_ord _, rfl⟩, _, hm, _, pow_mem hz m, ?_⟩
  have h : (glData k n).z ^ m * upow k n (fun i => ord k (t i)) = upow k n (fun i => ord k (t i)) * (glData k n).z ^ m :=
    comm _ (pow_mem (⟨_, rfl⟩ : (glData k n).z ∈ (glData k n).Tf) m) _ ⟨_, rfl⟩
  rw [h, mul_assoc, mul_inv_cancel_right, upow, ← map_mul]
  congr 1
  funext i
  simp
end UpperTheory.V.Hi
