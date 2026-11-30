-- Prove2me | solution 1 for Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.index_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:12:06.236635+00:00
-- url     : https://prove2.me/submissions/bc3e2577-d7f6-4bc5-b959-d760483da929

import Definitions.hex_f4.hex_12.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_StExtInv
import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
import Theorems.hex_89.hex_06.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_ext_mono
import Theorems.hex_ec.hex_41.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_index_step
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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



set_option autoImplicit false
open Module NumberField TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.ExtensionFiltration Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Geo.ExtensionFiltration.ExtInvSk
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  (K' : Type) [Field K'] [NumberField K'] [StarRing K'] [Algebra K K']
namespace Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
theorem _root_.solution (A : HLat K) (M : Submodule (𝓞 K) A.V) (T : Finset A.V) :
    M.toAddSubgroup.relIndex (M ⊔ Submodule.span (𝓞 K) (T : Set A.V)).toAddSubgroup ≠ 0 →
    (ext K' A M).toAddSubgroup.relIndex
        (ext K' A (M ⊔ Submodule.span (𝓞 K) (T : Set A.V))).toAddSubgroup ≠ 0 ∧
    (ext K' A M).toAddSubgroup.relIndex
        (ext K' A (M ⊔ Submodule.span (𝓞 K) (T : Set A.V))).toAddSubgroup ≤
      M.toAddSubgroup.relIndex (M ⊔ Submodule.span (𝓞 K) (T : Set A.V)).toAddSubgroup ^
        finrank K K' := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.coe_empty, Submodule.span_empty, sup_bot_eq, AddSubgroup.relIndex_self,
      one_pow, le_refl, and_true]
    exact one_ne_zero
  | insert x T _ ih =>
    intro h
    set Q := M ⊔ Submodule.span (𝓞 K) (T : Set A.V) with hQ
    have hs : M ⊔ Submodule.span (𝓞 K) ((insert x T : Finset A.V) : Set A.V) =
        Q ⊔ Submodule.span (𝓞 K) {x} := by
      rw [Finset.coe_insert, Set.insert_eq, Submodule.span_union, hQ, sup_assoc,
        sup_comm (Submodule.span (𝓞 K) {x})]
    rw [hs] at h ⊢
    have h1 : M ≤ Q := le_sup_left
    have h2 : Q ≤ Q ⊔ Submodule.span (𝓞 K) {x} := le_sup_left
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ (show M.toAddSubgroup ≤ Q.toAddSubgroup from h1)
      (show Q.toAddSubgroup ≤ (Q ⊔ Submodule.span (𝓞 K) {x}).toAddSubgroup from h2)] at h ⊢
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 h
    obtain ⟨ha1, ha2⟩ := ih ha
    obtain ⟨hb1, hb2⟩ := index_step K' A Q x hb
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _
      (show (ext K' A M).toAddSubgroup ≤ (ext K' A Q).toAddSubgroup from ext_mono K' A h1)
      (show (ext K' A Q).toAddSubgroup ≤ (ext K' A (Q ⊔ Submodule.span (𝓞 K) {x})).toAddSubgroup
        from ext_mono K' A h2), mul_pow]
    exact ⟨mul_ne_zero ha1 hb1, Nat.mul_le_mul ha2 hb2⟩
end Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
