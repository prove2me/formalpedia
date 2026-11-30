-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.exists_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:20:17.699251+00:00
-- url     : https://prove2.me/submissions/f888cdd6-15e4-4975-ad66-16e870981915

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Theorems.hex_1a.hex_35.Thm_GlobalTheory_Eis_Conv_val_uni
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_85.hex_32.Thm_GlobalTheory_Doubling_quot_levi
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  (e : n ⊕ n ≃ ι)
variable [Invertible (2 : A)]
namespace GlobalTheory.Eis.Conv
theorem _root_.solution {σ : A →+* A} (hσ : ∀ x, σ (σ x) = x) {U : GL n A} (hU : cT σ U.1 = U.1) {p : GL ι A}
    (hp : p ∈ UJ σ (dblGram e U.1)) (hk : KeepsDiag e p.1) : ∃ (β : GL n A) (S : Matrix n n A), cT σ S = -S ∧
      leviMat e p.1 = (cti σ β * U).1 ∧
      blkGL e (1, U) * cayley e * p = uni e S * blkGL e (cti σ β * U, β) * cayley e := by
  have hc : ∀ X : Matrix n n A, cT σ (cT σ X) = X := fun X => by ext i j; exact hσ _
  have hu : IsUnit (quotMat e p.1) := by
    have := (isUnit_iff_isUnit_det _).1 p.isUnit
    rw [hk.det_eq] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right this)
  obtain ⟨b₀, hb₀⟩ := hu
  have h0 := quot_levi e hp hk
  have hl : leviMat e p.1 = (cti σ (U * b₀) * U).1 := by
    have h0' : cT σ (U * b₀).1 * leviMat e p.1 = U.1 := by rw [Units.val_mul, _root_.Formalism.UG.cT_mul, hU, hb₀]; exact h0
    refine Eq.trans ?_ (congrArg (cT σ (U * b₀)⁻¹.1 * ·) h0')
    rw [← Matrix.mul_assoc, ← _root_.Formalism.UG.cT_mul, Units.mul_inv, _root_.Formalism.UG.cT_one, Matrix.one_mul]
  have h1 : cT σ (p.1.submatrix e e) * fromBlocks U.1 0 0 (-U.1) * p.1.submatrix e e = fromBlocks U.1 0 0 (-U.1) := by
    rw [← submatrix_blkMat e, show cT σ (p.1.submatrix e e) = (cT σ p.1).submatrix e e from rfl, submatrix_mul_equiv,
      submatrix_mul_equiv]
    exact congrArg (fun X => X.submatrix e e) hp
  have hp' : p.1 = (fromBlocks (p.1.submatrix e e).toBlocks₁₁ (p.1.submatrix e e).toBlocks₁₂
      (p.1.submatrix e e).toBlocks₂₁ (p.1.submatrix e e).toBlocks₂₂).submatrix e.symm e.symm := by
    simp [fromBlocks_toBlocks]
  rw [← fromBlocks_toBlocks (p.1.submatrix e e)] at h1
  unfold KeepsDiag at hk
  unfold leviMat at hk hl ⊢
  unfold quotMat at hb₀
  generalize (p.1.submatrix e e).toBlocks₁₁ = a at *
  generalize (p.1.submatrix e e).toBlocks₁₂ = b at *
  generalize (p.1.submatrix e e).toBlocks₂₁ = c at *
  generalize (p.1.submatrix e e).toBlocks₂₂ = d at *
  obtain rfl : d = a + b - c := by rw [← hk]; abel
  have hs : ∀ X Y : Matrix n n A, cT σ (X - Y) = cT σ X - cT σ Y := fun X Y => by ext; simp [cT]
  have ha : ∀ X Y : Matrix n n A, cT σ (X + Y) = cT σ X + cT σ Y := fun X Y => by ext; simp [cT]
  have hf : cT σ (fromBlocks a b c (a + b - c)) = fromBlocks (cT σ a) (cT σ c) (cT σ b) (cT σ a + cT σ b - cT σ c) := by
    rw [← ha, ← hs]; simp [cT, fromBlocks_map, fromBlocks_transpose]
  simp only [hf, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, fromBlocks_inj] at h1
  have h2 : cT σ (c - b) * (U * b₀).1 + cT σ (U * b₀).1 * (c - b) = 0 := by
    have h3 : (2 : A) • (cT σ (c - b) * (U * b₀).1 + cT σ (U * b₀).1 * (c - b)) = 0 := by
      rw [Units.val_mul, _root_.Formalism.UG.cT_mul, hU, hb₀, hs, hs, two_smul]
      refine Eq.trans ?_ ((congrArg₂ (· + ·) (congrArg₂ (· - ·) h1.1 h1.2.1)
        (congrArg₂ (· - ·) h1.2.2.2 h1.2.2.1)).trans (by simp))
      noncomm_ring
    simpa [smul_smul] using congrArg (⅟(2 : A) • ·) h3
  refine ⟨U * b₀, (c - b) * (U * b₀)⁻¹.1, ?_, hl, Units.ext ?_⟩
  · have := congrArg (fun X => cT σ (U * b₀)⁻¹.1 * X * (U * b₀)⁻¹.1) h2
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at this
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, ← Matrix.mul_assoc, ← _root_.Formalism.UG.cT_mul, ← _root_.Formalism.UG.cT_mul,
      Units.mul_inv, _root_.Formalism.UG.cT_one, Matrix.one_mul] at this
    exact eq_neg_of_add_eq_zero_left this
  · have h4 : (c - b) * (U * b₀)⁻¹.1 * (U * b₀).1 = c - b := by rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    simp only [Units.val_mul (uni e _ * _), Units.val_mul (uni e _), Units.val_mul (blkGL e _ * _),
      Units.val_mul (blkGL e _), val_blkGL, val_uni, blkMat, ← hl]
    rw [hp']
    simp only [cayley, submatrix_mul_equiv, fromBlocks_multiply, h4, Matrix.mul_zero, add_zero, zero_add,
      Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, Units.val_one, Matrix.mul_neg]
    congr 1
    rw [Units.val_mul, hb₀, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring
end GlobalTheory.Eis.Conv
