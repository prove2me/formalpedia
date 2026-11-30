-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_value_standardTuple_integral_79f05557786e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:29:55.391278+00:00
-- url     : https://prove2.me/submissions/a51635c0-fa95-447b-8664-0c428483ce90

import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
import Definitions.hex_8a.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevK
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_bd.hex_0f.Thm_Formalism_MainNotions_G_Inhab_mem_funMod
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_99.hex_55.Thm_P2M_Formalism_BasicNotions_Examples__NZ_EV_isWH_6cc4cc28691c
import Theorems.hex_e6.hex_7f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_EV_ne_ec79addb10a7
import Theorems.hex_3c.hex_ae.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eval_EV_97b3e2b3284f
import Theorems.hex_29.hex_4e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eval_int_62d8f4d0cf3e
import Theorems.hex_98.hex_97.Thm_P2M_Formalism_BasicNotions_Examples__NZ_extension_standardLattice_3634b6f2078c
import Theorems.hex_1d.hex_7f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_htupW_int_48b65c1f6133
import Theorems.hex_b6.hex_68.Thm_P2M_Formalism_BasicNotions_Examples__NZ_htupW_le_00c05c6530ec
import Theorems.hex_f6.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__NZ_isWH_of_eigen_5b57a1d940ea
import Theorems.hex_d6.hex_a6.Thm_P2M_Formalism_BasicNotions_Examples__NZ_mem_line_070da9b0f036
import Theorems.hex_42.hex_f0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_natAct_tor_ec765600073e
import Theorems.hex_85.hex_e9.Thm_P2M_Formalism_BasicNotions_Examples__NZ_standardTuple_isLattice_dea7c7d11dfc
import Theorems.hex_b1.hex_8f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_tor_mem_d0b49080fd71
import Theorems.hex_a9.hex_30.Thm_P2M_Formalism_BasicNotions_Examples__NZ_tor_stab_79a629a55290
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0) (C : Type) [Fintype C] [DecidableEq C]
variable (v0 : Fin P.nV)
include v0
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (F : (gatC P hp C).Fn) (hF : F ∈ (gatC P hp C).M) (c : C) :
    ∃ o : O, F c (standardTuple P) = algebraMap O Kf o • EV P := by
  have hF' := (Formalism.MainNotions.G.Inhab.mem_funMod (levB P hp) P.HtupW (F c)).mp (hF c (Set.mem_univ c))
  set e : P.Xsp := F c (standardTuple P) with he
  have hmem : e ∈ P.HtupW (standardTuple P) := hF'.1 _ (standardTuple_isLattice P)
  choose cc hcz hc using fun v a => natAct_tor P v a
  choose u hu hnat using fun v a => tor_mem P hp v a
  have hc0 : ∀ v a, cc v a ≠ 0 := fun v a => by
    obtain ⟨z, hz⟩ := hcz v a; rw [hz]; exact zpow_ne_zero _ two_ne_zero
  have hwt : IsWeightedHomogeneous (om P) e (LamTot P) := by
    refine isWH_of_eigen P e (EV P) (EV_ne P) (EV_isWH P)
      (fun v a => (cc v a)⁻¹ * algebraMap O Kf (((u v a)⁻¹ : Oˣ) : O)) (fun v a => ?_) (fun v a => ?_)
    · have h1 := hF'.2.2 ⟨(torM P v a, u v a), hu v a⟩ (standardTuple P)
      rw [tor_stab P hp v a _ (hu v a)] at h1
      have h2 : P.natAct (torM P v a) e = algebraMap O Kf (((u v a)⁻¹ : Oˣ) : O) • e := by
        have h3 : e = ((u v a : O)) • P.natAct (torM P v a) e := h1
        conv_rhs => rw [h3]
        rw [← algebraMap_smul Kf ((u v a : Oˣ) : O) (P.natAct (torM P v a) e), smul_smul, ← map_mul, Units.inv_mul,
          map_one, one_smul]
      rw [hc, LinearMap.smul_apply, AlgHom.toLinearMap_apply] at h2
      rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ (hc0 v a), one_smul]
    · have h2 := hnat v a
      rw [hc, LinearMap.smul_apply, AlgHom.toLinearMap_apply] at h2
      rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ (hc0 v a), one_smul]
  have hlat : ∀ v (s : Fin (P.n' v)), IsLattice O (extO O (P.ι v) (P.σ v) s.val (standardTuple P v)) := fun v s => by
    show IsLattice O (extO O (P.ι v) (P.σ v) s.val (L0 P v))
    rw [extension_standardLattice]; exact ⟨1, by simp, rfl⟩
  obtain ⟨a, ha⟩ := mem_line P e (htupW_le P (standardTuple P) hlat hmem) hwt
  have hint := eval_int P _ (htupW_int P _ hmem)
  rw [ha, smul_eval, eval_EV, mul_one] at hint
  obtain ⟨o, ho⟩ := hint
  exact ⟨o, by rw [ha, ho]⟩
end Formalism.BasicNotions.Examples₂.NZ
