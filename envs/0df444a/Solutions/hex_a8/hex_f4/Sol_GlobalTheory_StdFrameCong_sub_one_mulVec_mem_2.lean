-- Prove2me | solution 2 for GlobalTheory.StdFrameCong.sub_one_mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:50:25.160707+00:00
-- url     : https://prove2.me/submissions/5af7d55b-ee7f-4de9-a256-db60ecc266a5

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
import Theorems.hex_e4.hex_23.Thm_GlobalTheory_StdFrameCong_one_sub_signAt
import Theorems.hex_b4.hex_78.Thm_GlobalTheory_StdFrameCong_swap_mul_single
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.StdFrameCong
variable {A R : Type} [CommRing A] [CommRing R] (e : A →+* R) {n r : ℕ}
  (β : Matrix (Fin r) (Fin n) R) (β' : Matrix (Fin n) (Fin r) R)
variable {e β β'}
namespace GlobalTheory.StdFrameCong
theorem _root_.solution (hββ' : β * β' = 1) (hβ'β : β' * β = 1) (K : AddSubgroup (Fin r → R)) (T : Subring A)
    (hT : ∀ c ∈ T, ∀ w ∈ K, e c • w ∈ K) (hsign : ∀ j : Fin n, Keeps e β β' K (signAt j))
    (hperm : ∀ i j : Fin n, ∀ X, Keeps e β β' K X → Keeps e β β' K ((Equiv.swap i j).permMatrix A * X))
    (N : ℕ) (X : Matrix (Fin n) (Fin n) A)
    (hX : ∀ i j, ∃ y ∈ T, X i j - (1 : Matrix (Fin n) (Fin n) A) i j = ((2 * N : ℕ) : A) * y) :
    ∀ z ∈ K, ∃ w ∈ K, (β * X.map e * β') *ᵥ z - z = N • w := by
  have hf1 : β * (1 : Matrix (Fin n) (Fin n) A).map e * β' = 1 := by
    rw [Matrix.map_one _ (map_zero e) (map_one e), Matrix.mul_one, hββ']
  have hfsub : ∀ X Y : Matrix (Fin n) (Fin n) A, β * (X - Y).map e * β' = β * X.map e * β' - β * Y.map e * β' :=
    fun X Y => by rw [Matrix.map_sub _ (map_sub e), Matrix.mul_sub, Matrix.sub_mul]
  have hfadd : ∀ X Y : Matrix (Fin n) (Fin n) A, β * (X + Y).map e * β' = β * X.map e * β' + β * Y.map e * β' :=
    fun X Y => by rw [Matrix.map_add _ (map_add e), Matrix.mul_add, Matrix.add_mul]
  have hfsmul : ∀ (c : A) (X : Matrix (Fin n) (Fin n) A), β * (c • X).map e * β' = e c • (β * X.map e * β') :=
    fun c X => by
      have : (c • X).map e = e c • X.map e := by
        ext i j; simp
      rw [this, Matrix.mul_smul, Matrix.smul_mul]
  have g1 : Keeps e β β' K 1 := fun y hy => by rw [hf1, Matrix.one_mulVec]; exact hy
  have gsub : ∀ X Y, Keeps e β β' K X → Keeps e β β' K Y → Keeps e β β' K (X - Y) := fun X Y hX hY y hy => by
    unfold Keeps at *; rw [hfsub, Matrix.sub_mulVec]; exact sub_mem (hX y hy) (hY y hy)
  have gadd : ∀ X Y, Keeps e β β' K X → Keeps e β β' K Y → Keeps e β β' K (X + Y) := fun X Y hX hY y hy => by
    unfold Keeps at *; rw [hfadd, Matrix.add_mulVec]; exact add_mem (hX y hy) (hY y hy)
  have g0 : Keeps e β β' K 0 := by
    have h := gsub 1 1 g1 g1
    rwa [sub_self] at h
  have gsmul : ∀ c ∈ T, ∀ X, Keeps e β β' K X → Keeps e β β' K (c • X) := fun c hc X hX y hy => by
    unfold Keeps at *; rw [hfsmul, Matrix.smul_mulVec]; exact hT c hc _ (hX y hy)
  have gsingle : ∀ i j : Fin n, Keeps e β β' K (single i j 2) := fun i j => by
    rw [← swap_mul_single, ← one_sub_signAt]
    exact hperm i j _ (gsub _ _ g1 (hsign j))
  choose y hyI hyE using hX
  let Z : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => 2 * y i j
  have gZ : Keeps e β β' K Z := by
    rw [Matrix.matrix_eq_sum_single Z]
    refine Finset.sum_induction _ (Keeps e β β' K) gadd g0 fun i _ => ?_
    refine Finset.sum_induction _ (Keeps e β β' K) gadd g0 fun j _ => ?_
    have e1 : single i j (Z i j) = y i j • single i j (2 : A) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_comm]
      rfl
    rw [e1]
    exact gsmul _ (hyI i j) _ (gsingle i j)
  have hZ : X - 1 = (N : A) • Z := by
    ext i j
    rw [Matrix.sub_apply, hyE i j]
    simp only [Matrix.smul_apply, smul_eq_mul, Z, Matrix.of_apply]
    push_cast
    ring
  intro z hz
  refine ⟨(β * Z.map e * β') *ᵥ z, gZ z hz, ?_⟩
  have h1 : (β * X.map e * β') *ᵥ z - z = (β * (X - 1).map e * β') *ᵥ z := by
    rw [hfsub, hf1, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [h1, hZ, hfsmul, Matrix.smul_mulVec, map_natCast, Nat.cast_smul_eq_nsmul]
end GlobalTheory.StdFrameCong
