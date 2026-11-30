-- Prove2me | solution 1 for GlobalTheory.Mem.DivInhab.exists_frames_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:00:27.22859+00:00
-- url     : https://prove2.me/submissions/573044c9-e855-4f6a-9e24-98cabe762920

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup
import Theorems.hex_a9.hex_11.Thm_GlobalTheory_Mem_DivInhab_map_eq_sum
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_Mem_DivInhab_linearIndependent_map
import Theorems.hex_5b.hex_b3.Thm_GlobalTheory_Mem_DivInhab_exists_frame
import Theorems.hex_a8.hex_ab.Thm_GlobalTheory_Mem_DivInhab_cnorm_mulVec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
variable {K V ι : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Mem.DivInhab
theorem _root_.solution (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (hX : ∀ v, IsUnit (X v).det) (U : Submodule K V) {κ : Type} [Fintype κ] [DecidableEq κ]
    (c : Module.Basis κ K U) : ∃ Y : InfinitePlace K → Matrix κ κ ℂ, (∀ v, IsUnit (Y v).det) ∧
      ∀ v (x : U), Formalism.HermitianLatticesTheory.normAt c Y v x = Formalism.HermitianLatticesTheory.normAt b X v (x : V) := by
  let E : InfinitePlace K → Matrix ι κ ℂ := fun v => Matrix.of fun i j => vecMap b v (c j : V) i
  have hE : ∀ v, Function.Injective (E v).mulVec := by
    intro v
    rw [Matrix.mulVec_injective_iff]
    refine linearIndependent_map (vecMap b v) b ?_ (c.linearIndependent.map' U.subtype U.ker_subtype)
    have : (fun i => vecMap b v (b i)) = Pi.basisFun ℂ ι := by
      funext i k
      show v.embedding (b.repr (b i) k) = _
      by_cases hik : i = k
      · subst hik; simp
      · simp [Ne.symm hik]
    rw [this]
    exact (Pi.basisFun ℂ ι).linearIndependent
  have hM : ∀ v, Function.Injective ((X v)⁻¹ * E v).mulVec := by
    intro v y y' hy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hy
    exact hE v (Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det _ (hX v))) hy)
  choose Y hY1 hY2 using fun v => exists_frame _ (Matrix.PosDef.conjTranspose_mul_self _ (hM v))
  refine ⟨Y, hY1, fun v x => ?_⟩
  have hx : Formalism.HermitianLatticesTheory.vecAt b v (x : V) = E v *ᵥ Formalism.HermitianLatticesTheory.vecAt c v x := by
    have := map_eq_sum ((vecMap b v).comp U.subtype) c x
    funext i
    have h2 := congrFun this i
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    refine h2.trans (Finset.sum_congr rfl fun j _ => ?_)
    exact mul_comm _ _
  unfold Formalism.HermitianLatticesTheory.normAt Formalism.HermitianLatticesTheory.fcoord
  rw [hx, Matrix.mulVec_mulVec, cnorm_mulVec, cnorm_mulVec, hY2]
end GlobalTheory.Mem.DivInhab
