-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.norm_eq_mul_cA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:14:20.739016+00:00
-- url     : https://prove2.me/submissions/a13f82b0-93e4-40fa-a250-083bd60d8000

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_1a.hex_85.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_exists_anti
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_61.Thm_Formalism_IndefR_Fin_cA_incA
import Theorems.hex_f8.hex_46.Thm_Formalism_IndefR_Fin_incA_alg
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 4000000
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution (y : AE D) :
    algebraMap (AF D.host.F) (AE D) (Algebra.norm (AF D.host.F) y) = y * cA D y := by
  classical
  obtain ⟨ω, hω0, hωs, d, hd⟩ := exists_anti (D := D)
  have hli : LinearIndependent D.host.F ![(1 : D.host.E), ω] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
    have hs' : star (algebraMap D.host.F D.host.E s) = algebraMap D.host.F D.host.E s :=
      (D.sp.cm.fixed _).2 ⟨s, rfl⟩
    have ht' : star (algebraMap D.host.F D.host.E t) = algebraMap D.host.F D.host.E t :=
      (D.sp.cm.fixed _).2 ⟨t, rfl⟩
    have hst2 : algebraMap D.host.F D.host.E s - algebraMap D.host.F D.host.E t * ω = 0 := by
      have h3 := congrArg star hst
      rw [star_add, star_mul, hs', ht', hωs, star_zero] at h3
      linear_combination h3
    have hsum : (2 : D.host.E) * algebraMap D.host.F D.host.E s = 0 := by linear_combination hst + hst2
    have hdif : (2 : D.host.E) * algebraMap D.host.F D.host.E t * ω = 0 := by linear_combination hst - hst2
    have h2 : (2 : D.host.E) ≠ 0 := two_ne_zero
    constructor
    · have h4 := (mul_eq_zero.1 hsum).resolve_left h2
      exact (algebraMap D.host.F D.host.E).injective (by rw [h4, map_zero])
    · have h4 := (mul_eq_zero.1 hdif).resolve_right hω0
      have h5 := (mul_eq_zero.1 h4).resolve_left h2
      exact (algebraMap D.host.F D.host.E).injective (by rw [h5, map_zero])
  let B : Module.Basis (Fin 2) D.host.F D.host.E :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, D.sp.cm.deg2])
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = ω := by simp [B]
  let b := Algebra.TensorProduct.basis (AF D.host.F) B
  have hb0 : b 0 = 1 := by
    show Algebra.TensorProduct.basis (AF D.host.F) B 0 = 1
    rw [Algebra.TensorProduct.basis_apply, hB0]; rfl
  have hb1 : b 1 = incA D ω := by
    show Algebra.TensorProduct.basis (AF D.host.F) B 1 = incA D ω
    rw [Algebra.TensorProduct.basis_apply, hB1]; rfl
  have hWW : incA D ω * incA D ω =
      algebraMap (AF D.host.F) (AE D) (algebraMap D.host.F (AF D.host.F) d) := by
    rw [← map_mul, ← hd, incA_alg, IsScalarTower.algebraMap_apply D.host.F (AF D.host.F) (AE D)]
  have hcW : cA D (incA D ω) = - incA D ω := by rw [cA_incA, hωs, map_neg]
  have hy : y = algebraMap (AF D.host.F) (AE D) (b.repr y 0) + algebraMap (AF D.host.F) (AE D) (b.repr y 1) * incA D ω := by
    have h3 := b.sum_repr y
    rw [Fin.sum_univ_two, hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one] at h3
    exact h3.symm
  have hrepr : ∀ α β : AF D.host.F, b.repr (algebraMap (AF D.host.F) (AE D) α +
      algebraMap (AF D.host.F) (AE D) β * incA D ω) = Finsupp.single 0 α + Finsupp.single 1 β := by
    intro α β
    have h3 : algebraMap (AF D.host.F) (AE D) α + algebraMap (AF D.host.F) (AE D) β * incA D ω = α • b 0 + β • b 1 := by
      rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one]
    rw [h3, map_add, map_smul, map_smul, b.repr_self, b.repr_self, Finsupp.smul_single_one, Finsupp.smul_single_one]
  have hy1 : y * b 1 = algebraMap (AF D.host.F) (AE D) (algebraMap D.host.F (AF D.host.F) d * b.repr y 1) +
      algebraMap (AF D.host.F) (AE D) (b.repr y 0) * incA D ω := by
    rw [hb1, map_mul]
    conv_lhs => rw [hy]
    linear_combination (algebraMap (AF D.host.F) (AE D) (b.repr y 1)) * hWW
  have e00 : Algebra.leftMulMatrix b y 0 0 = b.repr y 0 := by rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one]
  have e10 : Algebra.leftMulMatrix b y 1 0 = b.repr y 1 := by rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one]
  have e01 : Algebra.leftMulMatrix b y 0 1 = algebraMap D.host.F (AF D.host.F) d * b.repr y 1 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hy1, hrepr]; simp
  have e11 : Algebra.leftMulMatrix b y 1 1 = b.repr y 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hy1, hrepr]; simp
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two, e00, e11, e01, e10]
  conv_rhs => rw [hy]
  rw [map_add, map_mul, cA_alg, cA_alg, hcW, map_sub, map_mul, map_mul, map_mul]
  linear_combination (algebraMap (AF D.host.F) (AE D) (b.repr y 1) * algebraMap (AF D.host.F) (AE D) (b.repr y 1)) * hWW
end Formalism.IndefR.Fin.LevelGroupLemmas
