-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.strict_joint_lower_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:21:21.673136+00:00
-- url     : https://prove2.me/submissions/2fca3c91-9726-4054-9af0-3bd7e61c0c02

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Theorems.hex_0c.hex_ef.Thm_Formalism_MainNotions_G_ColumnFamilies_lower_part_eq_span
import Theorems.hex_59.hex_21.Thm_Formalism_MainNotions_G_ColumnFamilies_strict_lower_part_eq_span
import Theorems.hex_aa.hex_09.Thm_Formalism_MainNotions_G_ColumnFamilies_basis_mem_joint_lower_part
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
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


section
noncomputable section
open Finset
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
section dec
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V] {W : I → Submodule K V} {e : I → Module.End K V}
end dec
section main
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)
private theorem mem_span_image_iInter_of_forall_mem_span {ι' : Type} [Nonempty ι'] (A : ι' → Set X) (x : V)
    (hA : ∀ k, x ∈ Submodule.span K (J.b '' A k)) : x ∈ Submodule.span K (J.b '' ⋂ k, A k) := by
  obtain ⟨k0⟩ := ‹Nonempty ι'›
  obtain ⟨l0, hl0, hl0x⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp (hA k0)
  refine (Finsupp.mem_span_image_iff_linearCombination K).mpr ⟨l0, ?_, hl0x⟩
  rw [Finsupp.mem_supported]
  intro y hy
  rw [Set.mem_iInter]
  intro k
  obtain ⟨lk, hlk, hlkx⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp (hA k)
  have hkk : lk = l0 := J.li (hlkx.trans hl0x.symm)
  rw [hkk, Finsupp.mem_supported] at hlk
  exact hlk hy
end main
section sum
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)
end sum
end Formalism.MainNotions.G.ColumnFamilies
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution [Nonempty κ] (lam : ∀ i, Λ i) :
    strictJointLower J lam = Submodule.span K (J.b '' {x | (∀ i, J.P x i ∈ lowerLabels J lam i) ∧ J.P x ≠ lam}) := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    intro x hx
    have hx' := hx
    simp only [strictLowerPart, jointLowerPart, Submodule.mem_inf, Submodule.mem_iInf] at hx'
    let A : Option κ → Set X := fun o =>
      o.elim {y | J.P y j ∈ strictLowerLabels J lam j} (fun i => {y | J.P y i ∈ lowerLabels J lam i})
    have hA : ∀ o, x ∈ Submodule.span K (J.b '' A o) := by
      intro o
      cases o with
      | none =>
        show x ∈ Submodule.span K (J.b '' {y | J.P y j ∈ strictLowerLabels J lam j})
        rw [← strict_lower_part_eq_span]; exact Submodule.mem_inf.mpr ⟨hx'.1.1, hx'.2⟩
      | some i =>
        show x ∈ Submodule.span K (J.b '' {y | J.P y i ∈ lowerLabels J lam i})
        rw [← lower_part_eq_span]; exact Submodule.mem_inf.mpr ⟨hx'.1.1, hx'.1.2 i⟩
    have := mem_span_image_iInter_of_forall_mem_span J A x hA
    refine Submodule.span_mono (Set.image_mono ?_) this
    intro y hy
    rw [Set.mem_iInter] at hy
    refine ⟨fun i => hy (some i), fun h => ?_⟩
    have h0 : J.P y j ∈ strictLowerLabels J lam j := hy none
    exact h0.2.2 (congrFun h j)
  · rw [Submodule.span_le]
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, J.P y j ≠ lam j := by
      by_contra hcon
      push_neg at hcon
      exact hy2 (funext hcon)
    refine Submodule.mem_iSup_of_mem j ?_
    simp only [strictLowerPart, Submodule.mem_inf]
    refine ⟨basis_mem_joint_lower_part J lam y hy1, ?_⟩
    have : J.b y ∈ J.Pl ⊓ componentSum J j (strictLowerLabels J lam j) := by
      rw [strict_lower_part_eq_span]
      exact Submodule.subset_span ⟨y, ⟨J.Pdom y j, (hy1 j).2, hj⟩, rfl⟩
    exact (Submodule.mem_inf.mp this).2
end Formalism.MainNotions.G.ColumnFamilies
