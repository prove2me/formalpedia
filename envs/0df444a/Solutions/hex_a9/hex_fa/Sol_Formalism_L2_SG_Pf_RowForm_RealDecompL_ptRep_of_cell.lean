-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.RealDecompL.ptRep_of_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:22:55.056828+00:00
-- url     : https://prove2.me/submissions/a337bb4b-cf31-4529-96b7-88856cb01f96

import Mathlib
import Definitions.hex_b3.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompW
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_2c.hex_67.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_hJ_map
import Theorems.hex_53.hex_32.Thm_Formalism_L2_SG_RealObj_HermitianSumRootCoordinateFrames_FrameAtV_holds
import Theorems.hex_5d.hex_62.Thm_Formalism_L2_SG_RealObj_HermitianSumRootCoordinateFrames_ZhatNAct_holds
import Theorems.hex_70.hex_2c.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_NRealize_holds
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_94.hex_5d.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_uMat_inv_mul__dfadc70623e4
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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


section
noncomputable section
open Matrix NumberField
open scoped ComplexConjugate
namespace Formalism.L2.SG.Pf.RowForm.RealDecompL
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Mat
variable {r : ℕ}
private theorem famSc_one' {n : ℕ} (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) : RealObj.famSc 1 e z = RealObj.fam e z := by
  funext a
  simp only [RealObj.famSc, Complex.ofReal_one, one_pow, inv_one, one_smul]
end Mat
section Uni
variable {r : ℕ}
private theorem sgn_sq : sgn r * sgn r = 1 := by
  simp only [sgn, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext b
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
private theorem zhatO_eq (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : RealObj.ZhatO Z = Z * sgn r := by
  ext a b
  simp only [RealObj.ZhatO, sgn, Matrix.mul_diagonal]
  ring
private theorem isLoUni_map {K : Type*} [Field K] (ψ : K →+* ℂ) {L : Matrix (Fin (r + 1)) (Fin (r + 1)) K}
    (h : IsLoUni L) : IsLoUni (L.map ψ) := by
  intro i j
  exact ⟨fun hij => by rw [Matrix.map_apply, (h i j).1 hij, map_zero],
    fun hij => by rw [Matrix.map_apply, (h i j).2 hij, map_one]⟩
private theorem isLoUni_star {L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (h : IsLoUni L) : IsLoUni (L.map star) := by
  intro i j
  exact ⟨fun hij => by rw [Matrix.map_apply, (h i j).1 hij, star_zero],
    fun hij => by rw [Matrix.map_apply, (h i j).2 hij, star_one]⟩
private theorem isLoUni_sgnT {U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (h : IsUpUni U) :
    IsLoUni (sgn r * U * sgn r)ᵀ := by
  intro i j
  simp only [sgn, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine ⟨fun hij => by rw [(h j i).1 hij, mul_zero, zero_mul], fun hij => ?_⟩
  subst hij
  rw [(h i i).2 rfl, mul_one, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
private theorem det_lo {K : Type*} [Field K] {L : Matrix (Fin (r + 1)) (Fin (r + 1)) K} (h : IsLoUni L) :
    L.det = 1 := by
  rw [Matrix.det_of_lowerTriangular L (fun i j hij => (h i j).1 (OrderDual.toDual_lt_toDual.mp hij))]
  exact Finset.prod_eq_one fun i _ => (h i i).2 rfl
private theorem det_up {K : Type*} [Field K] {U : Matrix (Fin (r + 1)) (Fin (r + 1)) K} (h : IsUpUni U) :
    U.det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i j hij => (h i j).1 hij)]
  exact Finset.prod_eq_one fun i _ => (h i i).2 rfl
private theorem isUpUni_map {K : Type*} [Field K] (ψ : K →+* ℂ) {U : Matrix (Fin (r + 1)) (Fin (r + 1)) K}
    (h : IsUpUni U) : IsUpUni (U.map ψ) := by
  intro i j
  exact ⟨fun hij => by rw [Matrix.map_apply, (h i j).1 hij, map_zero],
    fun hij => by rw [Matrix.map_apply, (h i j).2 hij, map_one]⟩
private theorem cancel {L A B U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hL : L.det ≠ 0) (hU : U.det ≠ 0)
    (h : L * A * U = L * B * U) : A = B := by
  have hLu : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hL)
  have hUu : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hU)
  exact hLu.mul_left_cancel (hUu.mul_right_cancel h)
end Uni
section Glob
variable {D : D7} (X : HidaSetting.HidaSetting D)
private theorem zx_eq (u u' : D.what₂.Word) (δ : X.B.I.Ginf) (v : InfinitePlace X.B.I.F) :
    RealObj.ZX X u u' 1 δ v = RealObj.Zhat (X.B.I.ε v)
      (RealObj.fam (fun a => HidaSetting.rv X.B.I v (X.eR a)) (HidaSetting.rv X.B.I v (X.zR u)))
      (RealObj.fam (fun a => HidaSetting.rv X.B.I v (X.eR a)) (HidaSetting.rv X.B.I v (X.zR u'))) (uMat (δ v)) := by
  simp only [RealObj.ZX, RealObj.frm, famSc_one']
end Glob
section Rat
variable {D : D7} (X : HidaSetting.HidaSetting D) (u u' : D.what₂.Word)
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end Rat
section Main
variable {D : D7} (X : HidaSetting.HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
end Main
section Pos
variable {D : D7} (X : HidaSetting.HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
end Pos
end Formalism.L2.SG.Pf.RowForm.RealDecompL
end
end

set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.RealDecompL
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.RowForm.RealDecompL
theorem _root_.solution (u u' : D.what₂.Word) (γ : X.B.I.Ginf) (w : Point D.host.E (D.R.rS + 1))
    (L U : PairVal.MatR D) (hLo : IsLoUni L) (hUp : IsUpUni U)
    (hZ : ∀ v, RealObj.ZhatO (RealObj.ZX X u u' 1 γ v) = (L * ptMat w * U).map (fun x => X.B.I.φ v (X.ιE.symm x))) :
    ∃ s ∈ X.SinfU u, ∃ s' ∈ X.SinfU u', RealObj.IsPtRep X u u' w (s * γ * s'⁻¹) := by
  let ψ : InfinitePlace X.B.I.F → D.host.E →+* ℂ := fun v => (X.B.I.φ v).comp X.ιE.symm.toRingHom
  let P : InfinitePlace X.B.I.F → Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ := fun v => (L.map (ψ v)).map star
  let P' : InfinitePlace X.B.I.F → Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ :=
    fun v => (sgn D.R.rS * U.map (ψ v) * sgn D.R.rS)ᵀ
  have hzz : ∀ (w' : D.what₂.Word) v,
      HidaSetting.hJ (X.B.I.ε v) (HidaSetting.rv X.B.I v (X.zR w')) (HidaSetting.rv X.B.I v (X.zR w')) ≠ 0 := by
    intro w' v
    rw [(RealObj.HermitianSumRootCoordinateFrames.FrameAtV_holds D X w' v).2.2.2.2.2.1]
    exact neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (RealObj.HermitianSumRootCoordinateFrames.FrameAtV_holds D X w' v).2.2.2.2.2.2)
  have hs : ∀ v, ∃ s : Formalism.REAL.UJ (X.B.I.ε v),
      HidaSetting.InN (X.B.I.ε v) (fun a => HidaSetting.rv X.B.I v (X.eR a)) (HidaSetting.rv X.B.I v (X.zR u)) (uMat s) ∧
      ∀ a, uMat s *ᵥ RealObj.fam (fun a => HidaSetting.rv X.B.I v (X.eR a)) (HidaSetting.rv X.B.I v (X.zR u)) a =
        ∑ c, P v a c • RealObj.fam (fun a => HidaSetting.rv X.B.I v (X.eR a)) (HidaSetting.rv X.B.I v (X.zR u)) c := fun v =>
    RealObj.ThreeBlockFrameInverses.NRealize_holds X.B.I.n D.R.rS (X.B.I.ε v) (fun a => HidaSetting.rv X.B.I v (X.eR a))
      (fun a => HidaSetting.rv X.B.I v (X.fR a))
      (HidaSetting.rv X.B.I v (X.zR u)) (RealObj.HermitianSumRootCoordinateFrames.FrameAtV_holds D X u v).1 (RealObj.HermitianSumRootCoordinateFrames.FrameAtV_holds D X u v).2.1
      (RealObj.HermitianSumRootCoordinateFrames.FrameAtV_holds D X u v).2.2.1 (RealObj.HermitianSumRootCoordinateFrames.FrameAtV_holds D X u v).2.2.2.2.1 (hzz u v) (P v)
      (isLoUni_star (isLoUni_map _ hLo))
  have hs' : ∀ v, ∃ s : Formalism.REAL.UJ (X.B.I.ε v),
      HidaSetting.InN (X.B.I.ε v) (fun a => HidaSetting.rv X.B.I v (X.eR a)) (HidaSetting.rv X.B.I v (X.zR u')) (uMat s) ∧
      ∀ a, uMat s *ᵥ RealObj.fam (fun a => HidaSetting.rv X.B.I v (X.eR a)) (HidaSetting.rv X.B.I v (X.zR u')) a =
        ∑ c, P' v a c • RealObj.fam (fun a => HidaSetting.rv X.B.I v (X.eR a)) (HidaSetting.rv X.B.I v (X.zR u')) c := fun v =>
    RealObj.ThreeBlockFrameInverses.NRealize_holds X.B.I.n D.R.rS (X.B.I.ε v) (fun a => HidaSetting.rv X.B.I v (X.eR a))
      (fun a => HidaSetting.rv X.B.I v (X.fR a))
      (HidaSetting.rv X.B.I v (X.zR u')) (RealObj.HermitianSumRootCoordinateFrames.FrameAtV_holds D X u' v).1
      (RealObj.HermitianSumRootCoordinateFrames.FrameAtV_holds D X u' v).2.1
      (RealObj.HermitianSumRootCoordinateFrames.FrameAtV_holds D X u' v).2.2.1 (RealObj.HermitianSumRootCoordinateFrames.FrameAtV_holds D X u' v).2.2.2.2.1 (hzz u' v) (P' v)
      (isLoUni_sgnT (isUpUni_map _ hUp))
  choose s hsN hsP using hs
  choose s' hs'N hs'P using hs'
  have hsS : s ∈ X.SinfU u := fun v => (hsN v).1
  have hs'S : s' ∈ X.SinfU u' := fun v => (hs'N v).1
  refine ⟨s, hsS, s', hs'S, fun v => ?_⟩
  have hg : s⁻¹ * (s * γ * s'⁻¹) * s' = γ := by group
  have h4 := RealObj.HermitianSumRootCoordinateFrames.ZhatNAct_holds _ _ (X.B.I.ε v)
    (RealObj.fam (fun a => HidaSetting.rv X.B.I v (X.eR a)) (HidaSetting.rv X.B.I v (X.zR u)))
    (RealObj.fam (fun a => HidaSetting.rv X.B.I v (X.eR a)) (HidaSetting.rv X.B.I v (X.zR u'))) (uMat (s v)) (uMat (s⁻¹ v))
    (uMat (s' v)) (uMat ((s * γ * s'⁻¹) v)) (P v) (P' v) (RealObj.InfCut.uMat_inv_mul' (s v))
    (RealObj.HermitianBlockSpans.hJ_map _ (s v).2) (hsP v) (hs'P v)
  have hγv : uMat (s⁻¹ v) * uMat ((s * γ * s'⁻¹) v) * uMat (s' v) = uMat (γ v) := by
    calc uMat (s⁻¹ v) * uMat ((s * γ * s'⁻¹) v) * uMat (s' v)
        = uMat ((s⁻¹ * (s * γ * s'⁻¹) * s') v) := by
          simp only [uMat, Pi.mul_apply, Subgroup.coe_mul, Units.val_mul]
      _ = uMat (γ v) := by rw [hg]
  rw [hγv, ← zx_eq, ← zx_eq] at h4
  have h5 : RealObj.ZhatO (RealObj.ZX X u u' 1 γ v) = (L * ptMat w * U).map (ψ v) := hZ v
  rw [Matrix.map_mul, Matrix.map_mul, zhatO_eq, h4] at h5
  have hPs : (P v).map star = L.map (ψ v) := by
    ext i j
    simp only [P, Matrix.map_apply, star_star]
  have hPt' : (P' v)ᵀ = sgn D.R.rS * U.map (ψ v) * sgn D.R.rS := Matrix.transpose_transpose _
  rw [hPs, hPt'] at h5
  have h6 : L.map (ψ v) * RealObj.ZhatO (RealObj.ZX X u u' 1 (s * γ * s'⁻¹) v) * U.map (ψ v) =
      L.map (ψ v) * RealObj.ptC X v w * U.map (ψ v) := by
    refine Eq.trans ?_ h5
    rw [zhatO_eq]
    simp only [Matrix.mul_assoc, sgn_sq, Matrix.mul_one]
  exact cancel (by rw [det_lo (isLoUni_map _ hLo)]; exact one_ne_zero)
    (by rw [det_up (isUpUni_map _ hUp)]; exact one_ne_zero) h6
end Formalism.L2.SG.Pf.RowForm.RealDecompL
