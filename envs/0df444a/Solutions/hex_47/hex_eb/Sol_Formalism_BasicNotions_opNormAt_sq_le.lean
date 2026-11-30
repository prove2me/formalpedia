-- Prove2me | solution 1 for Formalism.BasicNotions.opNormAt_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:09:06.527281+00:00
-- url     : https://prove2.me/submissions/73afa69f-66d1-4454-88eb-883c71d9b059

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_a9.hex_0d.Thm_Formalism_BasicNotions_normAt_sq_eq_majAt
import Theorems.hex_e8.hex_6c.Thm_Formalism_BasicNotions_normAt_nonneg
import Theorems.hex_8b.hex_7b.Thm_Formalism_BasicNotions_denseRange_embedding_of_isComplex
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d8.hex_7d.Thm_Formalism_HN_PlaceOperatorNorms_cnorm_eq
import Theorems.hex_89.hex_ed.Thm_Formalism_HN_PlaceOperatorNorms_fcoord_map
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
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K]
    {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    {W κ : Type} [AddCommGroup W] [Module K W] [Fintype κ] [DecidableEq κ]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (b' : Basis κ K W)
    (X' : InfinitePlace K → Matrix κ κ ℂ) (hX : ∀ v, IsUnit (X v).det) (v : InfinitePlace K) (hv : v.IsComplex)
    (φ : V →ₗ[K] W) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x : V, (Formalism.HermitianLatticesTheory.majAt b' X' v (φ x) (φ x)).re ≤ c * (Formalism.HermitianLatticesTheory.majAt b X v x x).re) :
    Formalism.HN.opNormAt b X b' X' v φ ^ 2 ≤ c := by
  set T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    ((X' v)⁻¹ * (LinearMap.toMatrix b b' φ).map v.embedding * X v)) with hT

  let g : (ι → ℂ) → EuclideanSpace ℂ ι := fun z => WithLp.toLp 2 ((X v)⁻¹.mulVec z)
  have hgc : Continuous g := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact Continuous.matrix_mulVec continuous_const continuous_id
  have hgs : Function.Surjective g := by
    intro ξ
    refine ⟨(X v).mulVec (WithLp.ofLp ξ), ?_⟩
    simp only [g, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hX v), Matrix.one_mulVec]
  have hd0 : DenseRange (Pi.map (fun _ : ι => (v.embedding : K → ℂ))) :=
    DenseRange.piMap (fun _ => denseRange_embedding_of_isComplex v hv)
  have hd : DenseRange (fun x : V => (WithLp.toLp 2 (Formalism.HermitianLatticesTheory.fcoord b X v x) : EuclideanSpace ℂ ι)) := by
    have h1 : DenseRange (g ∘ Pi.map (fun _ : ι => (v.embedding : K → ℂ))) := hgs.denseRange.comp hd0 hgc
    have h2 : DenseRange ((g ∘ Pi.map (fun _ : ι => (v.embedding : K → ℂ))) ∘ (b.equivFun : V → ι → K)) := by
      rw [DenseRange, b.equivFun.surjective.range_comp]
      exact h1
    exact h2
  have hbound : ∀ ξ : EuclideanSpace ℂ ι, ‖T ξ‖ ≤ Real.sqrt c * ‖ξ‖ := by
    intro ξ
    induction ξ using hd.induction_on with
    | hp => exact isClosed_le (T.continuous.norm) (continuous_const.mul continuous_norm)
    | ih x =>
      have h1 : T (WithLp.toLp 2 (Formalism.HermitianLatticesTheory.fcoord b X v x)) = WithLp.toLp 2 (Formalism.HermitianLatticesTheory.fcoord b' X' v (φ x)) := by
        rw [Formalism.HN.PlaceOperatorNorms.fcoord_map b X b' X' hX v φ x]
        rfl
      rw [h1, ← Formalism.HN.PlaceOperatorNorms.cnorm_eq, ← Formalism.HN.PlaceOperatorNorms.cnorm_eq]
      have h2 := h x
      rw [← normAt_sq_eq_majAt, ← normAt_sq_eq_majAt] at h2
      have h3 : Formalism.HermitianLatticesTheory.normAt b' X' v (φ x) ≤ Real.sqrt c * Formalism.HermitianLatticesTheory.normAt b X v x := by
        apply abs_le_of_sq_le_sq' _ (mul_nonneg (Real.sqrt_nonneg _) (normAt_nonneg _ _ _ _)) |>.2
        rw [mul_pow, Real.sq_sqrt hc]
        exact h2
      exact h3
  have hle : ‖T‖ ≤ Real.sqrt c := T.opNorm_le_bound (Real.sqrt_nonneg _) hbound
  calc Formalism.HN.opNormAt b X b' X' v φ ^ 2 = ‖T‖ ^ 2 := rfl
    _ ≤ Real.sqrt c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = c := Real.sq_sqrt hc
end Formalism.BasicNotions
