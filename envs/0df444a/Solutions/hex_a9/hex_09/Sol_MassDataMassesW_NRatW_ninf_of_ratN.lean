-- Prove2me | solution 1 for MassDataMassesW.NRatW.ninf_of_ratN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:47:10.066151+00:00
-- url     : https://prove2.me/submissions/f51f6dce-ec3d-4300-8585-ae682185197c

import Definitions.hex_84.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
import Definitions.hex_4f.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NfinOfRatN
import Theorems.hex_c7.hex_79.Thm_MassDataMassesW_NRatW_hJ_rv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0b.hex_76.Thm_MassDataMassesW_NRatW_hKf_f
import Theorems.hex_76.hex_f2.Thm_MassDataMassesW_NRatW_map_sub_one_mulVec
import Theorems.hex_6f.hex_3b.Thm_MassDataMassesW_NRatW_perp_up
import Theorems.hex_95.hex_77.Thm_MassDataMassesW_NRatW_sum_Kf_mul_zR_eq_zero
import Theorems.hex_92.hex_63.Thm_MassDataMassesW_NRatW_up_span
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
open scoped TensorProduct
open Matrix NumberField
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
open MassDataMassesW MassDataMassesW.NRatW
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace MassDataMassesW.NRatW
theorem _root_.solution (γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) (s : X.B.I.Ginf)
    (hs : ∀ v, Formalism.MainNotions.S.uMat (s v) = (X.B.I.P v)⁻¹ * γ.map (X.B.I.φ v) * X.B.I.P v) (hR : RatN X.eR (Kf X X.eR) γ) :
    s ∈ X.NinfU u := by
  simp only [HidaSetting.NinfU, Ninf, Set.mem_ofPred_eq]
  intro v
  rw [hs v]
  have hdet : IsUnit (X.B.I.P v).det := (Matrix.isUnit_iff_isUnit_det _).1 (X.B.I.P_unit v)
  have hPP : X.B.I.P v * (X.B.I.P v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hPP' : (X.B.I.P v)⁻¹ * X.B.I.P v = 1 := Matrix.nonsing_inv_mul _ hdet
  have key1 : ∀ y : Fin X.B.I.n → ℂ, ((X.B.I.P v)⁻¹ * γ.map (X.B.I.φ v) * X.B.I.P v - 1) *ᵥ y =
      (X.B.I.P v)⁻¹ *ᵥ ((γ.map (X.B.I.φ v) - 1) *ᵥ (X.B.I.P v *ᵥ y)) := by
    intro y
    have hmat : (X.B.I.P v)⁻¹ * (γ.map (X.B.I.φ v) - 1) * X.B.I.P v =
        (X.B.I.P v)⁻¹ * γ.map (X.B.I.φ v) * X.B.I.P v - 1 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPP']
    conv_rhs => rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]
  have key2 : ∀ x : Fin X.B.I.n → ℂ, ((X.B.I.P v)⁻¹ * γ.map (X.B.I.φ v) * X.B.I.P v - 1) *ᵥ ((X.B.I.P v)⁻¹ *ᵥ x) =
      (X.B.I.P v)⁻¹ *ᵥ ((γ.map (X.B.I.φ v) - 1) *ᵥ x) := by
    intro x
    have hx : X.B.I.P v *ᵥ ((X.B.I.P v)⁻¹ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]
    rw [key1, hx]
  have spanP : ∀ (t : Set (Fin D.R.rS)) (w : Fin X.B.I.n → ℂ),
      w ∈ Submodule.span ℂ ((fun b i => X.B.I.φ v (X.eR b i)) '' t) →
      (X.B.I.P v)⁻¹ *ᵥ w ∈ Submodule.span ℂ ((fun b => rv X.B.I v (X.eR b)) '' t) := by
    intro t w hw
    have := Submodule.apply_mem_span_image_of_mem_span (Matrix.mulVecLin (X.B.I.P v)⁻¹) hw
    rw [Set.image_image] at this
    exact this
  have hu : {b : Fin D.R.rS | b.1 < D.R.rS} = Set.univ := Set.eq_univ_of_forall fun b => b.2
  refine ⟨⟨fun a => ?_, ?_⟩, fun y hy => ?_⟩
  · show _ *ᵥ ((X.B.I.P v)⁻¹ *ᵥ fun i => X.B.I.φ v (X.eR a i)) ∈ _
    rw [key2, map_sub_one_mulVec]
    exact spanP _ _ (up_span (X.B.I.φ v) X.eR _ (hR.1 a))
  · show _ *ᵥ ((X.B.I.P v)⁻¹ *ᵥ fun i => X.B.I.φ v (X.zR u i)) ∈ _
    rw [key2, map_sub_one_mulVec]
    have h := up_span (X.B.I.φ v) X.eR Set.univ (w := (γ - 1) *ᵥ X.zR u)
      (by rw [Set.image_univ]; exact hR.2 _ (sum_Kf_mul_zR_eq_zero X u))
    unfold spanLt
    rw [hu]
    exact spanP _ _ h
  · rw [key1]
    have h := perp_up (X.B.I.φ v) γ X.eR X.fR (Kf X X.eR) (hKf_f X u) hR.2 (X.B.I.P v *ᵥ y)
      (fun a => by have := hy a; rw [hJ_rv] at this; exact this)
    rw [← Set.image_univ] at h
    unfold spanLt
    rw [hu]
    exact spanP _ _ h
end MassDataMassesW.NRatW
