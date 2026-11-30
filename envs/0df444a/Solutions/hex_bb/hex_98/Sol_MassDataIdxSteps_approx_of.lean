-- Prove2me | solution 1 for MassDataIdxSteps.approx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:16.399732+00:00
-- url     : https://prove2.me/submissions/48749570-9515-497c-aff2-373ce1237ac5

import Mathlib
import Definitions.hex_73.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_DenomHolds
import Definitions.hex_51.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstEmbeddingAlgebraMap
import Theorems.hex_85.hex_b2.Thm_MassDataIdxSteps_hform_iota2
import Theorems.hex_d9.hex_a5.Thm_MassDataIdxSteps_hform_iota1
import Theorems.hex_94.hex_c8.Thm_MassDataIdxSteps_firstEmbedding_algebraMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_78.hex_5d.Thm_MassDataIdxSteps_dual_fwd
import Theorems.hex_52.hex_a1.Thm_MassDataIdxSteps_secondEmbedding_algebraMap
import Theorems.hex_00.hex_ea.Thm_MassDataIdxSteps_unitElt_holds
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
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
namespace MassDataIdxSteps
theorem _root_.solution (hθ : IsSplitEquiv X p θ) (hD : DenseF X p) (hE : EpsLat X p θ) : ApproxP X p θ := by
  intro z hz
  obtain ⟨ε, hε0, hε⟩ := hE
  obtain ⟨a, w, hw, hwa⟩ := unitElt_holds X p θ hθ
  set α1 := iota1 X p θ (a : X.B.I.E) with hα1
  set α2 := iota2 X p θ (a : X.B.I.E) with hα2
  have val : ∀ β : FpX X p, ∃ d : FpX X p, d ≠ 0 ∧ d ∈ OpX X p ∧ d * β ∈ OpX X p := by
    intro β
    by_cases hβ : β ∈ OpX X p
    · exact ⟨1, one_ne_zero, one_mem _, by simpa using hβ⟩
    · have hβ0 : β ≠ 0 := fun h => hβ (h ▸ zero_mem _)
      refine ⟨β⁻¹, inv_ne_zero hβ0, ?_, by rw [inv_mul_cancel₀ hβ0]; exact one_mem _⟩
      exact ((OpX X p).mem_or_inv_mem β).resolve_left hβ
  obtain ⟨d1, hd10, hd1, hd1α⟩ := val α1
  obtain ⟨d2, hd20, hd2, hd2α⟩ := val α2
  have hδ0 : d1 * d2 ≠ 0 := mul_ne_zero hd10 hd20
  have hδ1 : d1 * d2 * α1 ∈ OpX X p := by
    rw [mul_right_comm]
    exact mul_mem hd1α hd2
  have hδ2 : d1 * d2 * α2 ∈ OpX X p := by
    rw [mul_assoc]
    exact mul_mem hd1 hd2α
  have hεδ : ε * (d1 * d2) ≠ 0 := mul_ne_zero hε0 hδ0
  choose b o ho hb using fun j => hD (w * z j * α1) (ε * (d1 * d2)) hεδ
  choose b' o' ho' hb' using fun j => hD (-(w * z j)) (ε * (d1 * d2)) hεδ
  set x : Fin X.B.I.n → X.B.I.E := fun j =>
    algebraMap X.B.I.F X.B.I.E (b j) + algebraMap X.B.I.F X.B.I.E (b' j) * (a : X.B.I.E) with hx
  set u1 : Fin X.B.I.n → FpX X p := fun j => d1 * d2 * o j + o' j * (d1 * d2 * α1) with hu1
  set u2 : Fin X.B.I.n → FpX X p := fun j => d1 * d2 * o j + o' j * (d1 * d2 * α2) with hu2
  have hu1m : ∀ j, u1 j ∈ OpX X p := fun j =>
    add_mem (mul_mem (mul_mem hd1 hd2) (ho j)) (mul_mem (ho' j) hδ1)
  have hu2m : ∀ j, u2 j ∈ OpX X p := fun j =>
    add_mem (mul_mem (mul_mem hd1 hd2) (ho j)) (mul_mem (ho' j) hδ2)
  have e1 : (fun j => iota1 X p θ (x j)) = ε • u1 := by
    funext j
    simp only [hx, hu1, map_add, map_mul, firstEmbedding_algebraMap, Pi.smul_apply, smul_eq_mul]
    rw [← hα1]
    linear_combination hb j + α1 * hb' j
  have e2 : (fun j => iota2 X p θ (x j)) = z + ε • u2 := by
    funext j
    simp only [hx, hu2, map_add, map_mul, secondEmbedding_algebraMap, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← hα2]
    linear_combination hb j + α2 * hb' j + z j * hwa
  have M1mem : ε • u1 ∈ Mlat1 X p θ := (hε u1 hu1m).1
  have M2mem : ε • u2 ∈ Mlat2 X p θ := (hε u2 hu2m).2
  have mem1 : ∀ l ∈ X.B.I.L, (fun j => iota1 X p θ (l j)) ∈ Mlat1 X p θ := fun l hl =>
    Submodule.subset_span ⟨l, hl, rfl⟩
  have mem2 : ∀ l ∈ X.B.I.L, (fun j => iota2 X p θ (l j)) ∈ Mlat2 X p θ := fun l hl =>
    Submodule.subset_span ⟨l, hl, rfl⟩
  refine ⟨x, fun l hl => ⟨?_, ?_⟩, ?_⟩
  · rw [hform_iota1 X p θ hθ, e1]
    exact dual_fwd X p θ hθ _ (mem2 l hl) _ M1mem
  · rw [hform_iota2 X p θ hθ, e2, add_dotProduct]
    exact add_mem (hz _ (mem1 l hl)) (dual_fwd X p θ hθ _ M2mem _ (mem1 l hl))
  · rw [e2, sub_add_cancel_left]
    exact neg_mem M2mem
end MassDataIdxSteps
