-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.D.tIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:39:33.224218+00:00
-- url     : https://prove2.me/submissions/e1131f0e-2a1c-47a1-a031-d00d1cabb593

import Definitions.hex_81.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_UniformExportStatement
import Definitions.hex_1e.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GramBasic
import Definitions.hex_72.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ThInvVal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_e3.hex_f1.Thm_UpperTheory_ConvolutionTheory_D_gramBasic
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
open Matrix Polynomial
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
section
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}
private theorem ct_mul (c : R ≃ₐ[k] R) (M N : Matrix (Fin n) (Fin n) R) :
    ct c (M * N) = ct c N * ct c M := by
  rw [ct, ct, ct, Matrix.map_mul, Matrix.transpose_mul]
private theorem ct_ct {c : R ≃ₐ[k] R} (hc : c ^ 2 = 1) (M : Matrix (Fin n) (Fin n) R) :
    ct c (ct c M) = M := by
  ext i j
  have h := AlgEquiv.congr_fun hc (M i j)
  rw [pow_two, AlgEquiv.mul_apply] at h
  simpa [ct] using h
private theorem th_inv_val (c : R ≃ₐ[k] R) (y : GL (Fin n) R) :
    ((th c y)⁻¹ : GL (Fin n) R).val = ct c y.val := rfl
private theorem thConj_inv (c : R ≃ₐ[k] R) (y d : GL (Fin n) R) :
    ((thConj c y d)⁻¹ : GL (Fin n) R).val = ct c y.val * (d⁻¹ : GL (Fin n) R).val * y.val := by
  have h : (thConj c y d)⁻¹ = (th c y)⁻¹ * d⁻¹ * y := by
    simp [thConj, mul_assoc]
  rw [h, Units.val_mul, Units.val_mul, th_inv_val]
end
end UpperTheory.ConvolutionTheory.D
end

set_option autoImplicit false
open Matrix Polynomial
open scoped TensorProduct
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.D
namespace UpperTheory.ConvolutionTheory.D
theorem _root_.solution : TIso := by
  intro k R _ _ _ A _ _ n b c hc g hg w hw
  obtain ⟨hG1, -, hG3⟩ := gramBasic k R A n b c hc
  obtain ⟨hu, hinj, hcomm⟩ := hG3 g hg
  have hc2 : c ^ 2 = 1 := hc.pow
  have hio : ∀ x : A, io c A ((1 : R) ⊗ₜ[k] x) = (1 : R) ⊗ₜ[k] x := fun x => by simp [io]
  have hu1 : ∀ x : Aˣ, IsUnit ((1 : R) ⊗ₜ[k] (x : A)) := fun x =>
    x.isUnit.map (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)
  have hs : ∀ x : Aˣ, IsUnit (((1 : R) ⊗ₜ[k] (x : A)) * w.val) := fun x => (hu1 x).mul w.isUnit
  have hgs : ∀ x : Aˣ, io c A (((1 : R) ⊗ₜ[k] (x : A)) * w.val) =
      ((1 : R) ⊗ₜ[k] (x : A)) * w.val * g.val := fun x => by
    rw [map_mul, hio, hw]; ring
  have hct : ∀ x : Aˣ, ct c (gramL b (((1 : R) ⊗ₜ[k] (x : A)) * w.val)) =
      gramL b (((1 : R) ⊗ₜ[k] (x : A)) * w.val) * mat b g.val := fun x => by
    rw [(hG1 _ g.val).2.2.1, hgs, (hG1 _ g.val).2.1]
  have hcong : ∀ (z s : R ⊗[k] A), ct c (mat b z) * gramL b s * mat b z =
      gramL b (io c A z * s * z) := fun z s => by
    rw [(hG1 s z).1, (hG1 _ z).2.1]
  have hmm : ∀ u v : R ⊗[k] A, mat b (u * v) = mat b u * mat b v := fun u v =>
    map_mul (Algebra.leftMulMatrix (Algebra.TensorProduct.basis R b)) u v
  have hm1 : mat b (1 : R ⊗[k] A) = 1 :=
    map_one (Algebra.leftMulMatrix (Algebra.TensorProduct.basis R b))
  have hminj : Function.Injective (mat (R := R) b) := Algebra.leftMulMatrix_injective _
  have hdiv : ∀ x x' : Aˣ, (1 : R) ⊗ₜ[k] (x' : A) =
      ((1 : R) ⊗ₜ[k] ((x' / x : Aˣ) : A)) * ((1 : R) ⊗ₜ[k] (x : A)) := fun x x' => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Units.val_mul, div_mul_cancel]
  refine ⟨fun x => ?_, fun x x' d d' hd hd' => ⟨?_, fun y => ?_⟩⟩
  · have hdet : IsUnit (gramL b (((1 : R) ⊗ₜ[k] (x : A)) * w.val)).det := by
      rw [(hG1 _ 1).2.2.2]
      exact ((hs x).map (Algebra.norm R)).mul hu
    refine ⟨(Matrix.nonsingInvUnit _ hdet)⁻¹, ?_⟩
    rw [inv_inv]
    rfl
  · refine Units.ext ?_
    have h1 : (th c d).val = ct c (d⁻¹ : GL (Fin n) R).val := rfl
    rw [Units.val_mul, h1, hd, hct, ← hd, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
    rfl
  · have hiff : d' = thConj c y d ↔
        gramL b (((1 : R) ⊗ₜ[k] (x' : A)) * w.val) =
          ct c y.val * gramL b (((1 : R) ⊗ₜ[k] (x : A)) * w.val) * y.val := by
      rw [← hd, ← hd', ← thConj_inv, ← inv_inj (a := d'), Units.ext_iff]
    rw [hiff]
    constructor
    · intro hy
      have hyM : y.val * mat b g.val = mat b g.val * y.val := by
        have h1 := congrArg (ct c) hy
        rw [hct, ct_mul, ct_mul, ct_ct hc2, hct, hy] at h1
        have hU : IsUnit (ct c y.val * gramL b (((1 : R) ⊗ₜ[k] (x : A)) * w.val)) := by
          rw [← hd, ← th_inv_val, ← Units.val_mul]
          exact Units.isUnit _
        refine hU.mul_left_cancel ?_
        have h2 : ct c y.val * gramL b (((1 : R) ⊗ₜ[k] (x : A)) * w.val) * (y.val * mat b g.val) =
            ct c y.val * (gramL b (((1 : R) ⊗ₜ[k] (x : A)) * w.val) * mat b g.val) * y.val := by
          simpa only [mul_assoc] using h1
        rw [h2]
        simp only [mul_assoc]
      have hyM' : (y⁻¹ : GL (Fin n) R).val * mat b g.val = mat b g.val * (y⁻¹ : GL (Fin n) R).val := by
        have e1 : (y⁻¹ : GL (Fin n) R).val * y.val = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have e2 : y.val * (y⁻¹ : GL (Fin n) R).val = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc (y⁻¹ : GL (Fin n) R).val * mat b g.val
            = (y⁻¹ : GL (Fin n) R).val * (mat b g.val * (y.val * (y⁻¹ : GL (Fin n) R).val)) := by
              rw [e2, mul_one]
          _ = (y⁻¹ : GL (Fin n) R).val * (y.val * mat b g.val) * (y⁻¹ : GL (Fin n) R).val := by
              rw [hyM]; simp only [mul_assoc]
          _ = mat b g.val * (y⁻¹ : GL (Fin n) R).val := by
              rw [← mul_assoc, e1, one_mul]
      obtain ⟨z, hz⟩ := hcomm y.val hyM
      obtain ⟨z', hz'⟩ := hcomm _ hyM'
      have hzz : z * z' = 1 := hminj (by
        rw [hmm, hm1, ← hz, ← hz', ← Units.val_mul, mul_inv_cancel, Units.val_one])
      have hzz' : z' * z = 1 := by rw [mul_comm, hzz]
      refine ⟨⟨z, z', hzz, hzz'⟩, Units.ext hz, ?_⟩
      change (1 : R) ⊗ₜ[k] ((x' / x : Aˣ) : A) = z * io c A z
      rw [hz, hcong] at hy
      have h3 := hinj hy
      rw [hdiv x x'] at h3
      refine (hs x).mul_right_cancel ?_
      rw [← mul_assoc] at h3
      rw [← mul_assoc, h3]
      ring
    · rintro ⟨z, rfl, hz⟩
      change _ = ct c (mat b z.val) * _ * mat b z.val
      rw [hcong, hdiv x x', hz]
      congr 1
      ring
end UpperTheory.ConvolutionTheory.D
