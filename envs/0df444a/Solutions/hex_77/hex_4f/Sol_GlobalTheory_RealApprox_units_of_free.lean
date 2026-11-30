-- Prove2me | solution 1 for GlobalTheory.RealApprox.units_of_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:59:59.225854+00:00
-- url     : https://prove2.me/submissions/0d077e27-401b-4609-86b9-46e0bd021f7b

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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


section
noncomputable section
namespace GlobalTheory.RealApprox
open scoped TensorProduct Matrix
private lemma isUnit_iff_isUnit_det_leftMulMatrix {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {ι : Type}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A R) (x : R) :
    IsUnit x ↔ IsUnit (Algebra.leftMulMatrix b x).det := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  constructor
  · intro hx
    exact (Matrix.isUnit_iff_isUnit_det _).1 (hx.map (Algebra.leftMulMatrix b))
  · intro hd
    rw [Algebra.leftMulMatrix_apply, LinearMap.det_toMatrix, ← LinearMap.isUnit_iff_isUnit_det] at hd
    obtain ⟨y, hy⟩ : ∃ y, Algebra.lmul A R x y = 1 := ((Module.End.isUnit_iff _).1 hd).2 1
    have hxy : x * y = 1 := by simpa using hy
    exact ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩
private lemma sum_leftMulMatrix_mulVec_repr_one_smul_eq {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {ι : Type}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A R) (y : R) :
    ∑ i, (Algebra.leftMulMatrix b y *ᵥ ⇑(b.repr 1)) i • b i = y := by
  rw [Algebra.leftMulMatrix_mulVec_repr, mul_one]
  exact b.sum_repr y
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.RealApprox
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealApprox
open scoped TensorProduct Matrix
namespace GlobalTheory.RealApprox
theorem _root_.solution {A R : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CommRing R]
    [Algebra A R] [TopologicalSpace R] [IsModuleTopology A R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A R) (h1 : IsOpen {x : A | IsUnit x})
    (h2 : ∀ x : A, IsUnit x → ContinuousAt Ring.inverse x) :
    IsOpen {x : R | IsUnit x} ∧ ∀ x : R, IsUnit x → ContinuousAt Ring.inverse x := by
  set M := Algebra.leftMulMatrix b with hM
  have hMc : Continuous M := IsModuleTopology.continuous_of_linearMap M.toLinearMap
  have hdet : Continuous (fun x : R => (M x).det) := hMc.matrix_det
  refine ⟨?_, ?_⟩
  · have hset : {x : R | IsUnit x} = (fun x => (M x).det) ⁻¹' {a : A | IsUnit a} := by
      ext x
      exact isUnit_iff_isUnit_det_leftMulMatrix b x
    rw [hset]
    exact h1.preimage hdet
  · intro x hx
    have := IsModuleTopology.toContinuousSMul A R
    have := IsModuleTopology.toContinuousAdd A R
    let L : Matrix ι ι A → R := fun N => ∑ i, (N *ᵥ ⇑(b.repr 1)) i • b i
    have hL : Continuous L := by
      refine continuous_finsetSum _ fun i _ => ?_
      exact ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).smul continuous_const
    have heq : (Ring.inverse : R → R) = fun y => L ((M y)⁻¹) := by
      funext y
      show Ring.inverse y = L ((M y)⁻¹)
      by_cases hy : IsUnit y
      · have hinv : (M y)⁻¹ = M (Ring.inverse y) := by
          refine Matrix.inv_eq_left_inv ?_
          rw [← map_mul, Ring.inverse_mul_cancel y hy, map_one]
        rw [hinv]
        exact (sum_leftMulMatrix_mulVec_repr_one_smul_eq b _).symm
      · have hd : ¬ IsUnit (M y).det := fun h => hy ((isUnit_iff_isUnit_det_leftMulMatrix b y).2 h)
        rw [Ring.inverse_non_unit y hy, Matrix.nonsing_inv_apply_not_isUnit _ hd]
        simp [L]
    have hu : IsUnit (M x).det := (isUnit_iff_isUnit_det_leftMulMatrix b x).1 hx
    have hinvc : ContinuousAt (fun N : Matrix ι ι A => N⁻¹) (M x) := by
      have hform : (fun N : Matrix ι ι A => N⁻¹) = fun N => Ring.inverse N.det • N.adjugate := by
        funext N
        exact Matrix.inv_def N
      rw [hform]
      exact ((h2 _ hu).comp (continuous_id.matrix_det.continuousAt)).smul
        continuous_id.matrix_adjugate.continuousAt
    rw [heq]
    exact hL.continuousAt.comp (hinvc.comp hMc.continuousAt)
end GlobalTheory.RealApprox
