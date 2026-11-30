-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.NearPair.exists_inv_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:01:47.03589+00:00
-- url     : https://prove2.me/submissions/b8730c88-c0ac-412a-a053-7c6aa05fd2f3

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a0.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearby
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NearPair
namespace GlobalTheory.CompanionTheory.SaGen.NearPair
theorem _root_.solution {K R : Type} [NontriviallyNormedField K] [CommRing R] [Algebra K R] [Module.Finite K R]
    [TopologicalSpace R] [IsModuleTopology K R] (u₀ : R) (hu : IsUnit u₀) :
    ∃ g : R → R, ContinuousAt g u₀ ∧ ∀ᶠ u in 𝓝 u₀, u * g u = 1 := by
  classical
  haveI : ContinuousAdd R := IsModuleTopology.toContinuousAdd K R
  let b := Module.finBasis K R
  let L : R →ₐ[K] Matrix _ _ K := Algebra.leftMulMatrix b
  have hL : Continuous fun u => L u := by
    refine continuous_matrix fun i j => ?_
    exact IsModuleTopology.continuous_of_linearMap ((Matrix.entryLinearMap K K i j) ∘ₗ L.toLinearMap)
  have hd0 : (L u₀).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (hu.map L)).ne_zero
  have hdetC : Continuous fun u => (L u).det := hL.matrix_det
  have hadjC : Continuous fun u => (L u).adjugate := hL.matrix_adjugate
  have hinv : ContinuousAt (fun u => (L u)⁻¹) u₀ := by
    have e : (fun u => (L u)⁻¹) = fun u => ((L u).det)⁻¹ • (L u).adjugate := by
      funext u
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [e]
    exact (hdetC.continuousAt.inv₀ hd0).smul hadjC.continuousAt
  have hsymm : Continuous b.equivFun.symm :=
    IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap
  have hmv : ContinuousAt (fun u => Matrix.mulVec (L u)⁻¹ (b.equivFun 1)) u₀ :=
    ContinuousAt.comp (f := fun u => (L u)⁻¹) (g := fun A => Matrix.mulVec A (b.equivFun 1))
      (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt hinv
  refine ⟨fun u => b.equivFun.symm (Matrix.mulVec (L u)⁻¹ (b.equivFun 1)), hsymm.continuousAt.comp hmv, ?_⟩
  have hev : ∀ᶠ u in 𝓝 u₀, (L u).det ≠ 0 := hdetC.continuousAt.eventually_ne hd0
  filter_upwards [hev] with u hdu
  have e : ∀ x y : R, b.equivFun (x * y) = Matrix.mulVec (L x) (b.equivFun y) := by
    intro x y
    simp only [Module.Basis.equivFun_apply, L, Algebra.leftMulMatrix_mulVec_repr]
  apply b.equivFun.injective
  rw [e, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdu), Matrix.one_mulVec]
end GlobalTheory.CompanionTheory.SaGen.NearPair
