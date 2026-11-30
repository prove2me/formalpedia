-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.det_isUnit_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:33:58.791345+00:00
-- url     : https://prove2.me/submissions/b32e1fd9-d65a-48c2-942f-0f3e74b91652

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_01.hex_2d.Thm_Formalism_MainNotions_LatticeVariant_exists_common_eigenvector
import Theorems.hex_3e.hex_34.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_succ
import Theorems.hex_22.hex_fd.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_zero
import Theorems.hex_4a.hex_bf.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_succ
import Theorems.hex_b2.hex_3c.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_zero
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_zero
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open Polynomial
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAlgClosed (IsLocalRing.ResidueField O)]
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution {d : ℕ} {ι : Type} (Tm : ι → Matrix (Fin d) (Fin d) O)
    (hc : ∀ a b, Commute (Tm a) (Tm b)) (s : Finset ι) (c : ι → O)
    (h : ∀ x : Fin d → O, (∃ t, x t ∉ IsLocalRing.maximalIdeal O) → ∀ ev : ι → O,
      (∀ a t, ((Tm a).mulVec x - ev a • x) t ∈ IsLocalRing.maximalIdeal O) →
      IsUnit (1 + ∑ a ∈ s, c a * ev a)) :
    IsUnit (1 + ∑ a ∈ s, c a • Tm a).det := by
  set res := IsLocalRing.residue O with hres
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← hres, RingHom.map_det]
  intro hdet
  set Pb : Matrix (Fin d) (Fin d) (IsLocalRing.ResidueField O) :=
    res.mapMatrix (1 + ∑ a ∈ s, c a • Tm a) with hPb
  have hPb' : Pb = 1 + ∑ a ∈ s, res (c a) • res.mapMatrix (Tm a) := by
    rw [hPb, map_add, map_one, map_sum]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun a _ => ?_)
    ext x y
    simp [RingHom.mapMatrix_apply]
  obtain ⟨v0, hv0, hPv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let f : ι → Module.End (IsLocalRing.ResidueField O) (Fin d → IsLocalRing.ResidueField O) :=
    fun a => Matrix.toLin' (res.mapMatrix (Tm a))
  have hcb : ∀ a b, Commute (res.mapMatrix (Tm a)) (res.mapMatrix (Tm b)) := fun a b => (hc a b).map _
  have hfc : ∀ a b, Commute (f a) (f b) := by
    intro a b
    show Matrix.toLin' _ * Matrix.toLin' _ = Matrix.toLin' _ * Matrix.toLin' _
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, (hcb a b).eq]
  have hPc : ∀ a, Commute Pb (res.mapMatrix (Tm a)) := by
    intro a
    rw [hPb']
    refine (Commute.one_left _).add_left (Commute.sum_left _ _ _ fun b _ => ?_)
    exact (hcb b a).smul_left _
  let W : Submodule (IsLocalRing.ResidueField O) (Fin d → IsLocalRing.ResidueField O) :=
    LinearMap.ker (Matrix.toLin' Pb)
  have hW : W ≠ ⊥ := by
    intro hb
    have : v0 ∈ W := by
      show Matrix.toLin' Pb v0 = 0
      rw [Matrix.toLin'_apply]; exact hPv0
    rw [hb, Submodule.mem_bot] at this
    exact hv0 this
  have hst : ∀ a, ∀ v ∈ W, f a v ∈ W := by
    intro a v hv
    have hv' : Pb.mulVec v = 0 := by
      have : Matrix.toLin' Pb v = 0 := hv
      rwa [Matrix.toLin'_apply] at this
    show Matrix.toLin' Pb (Matrix.toLin' (res.mapMatrix (Tm a)) v) = 0
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, (hPc a).eq, ← Matrix.mulVec_mulVec, hv',
      Matrix.mulVec_zero]
  obtain ⟨v, hvW, hv, hev⟩ := exists_common_eigenvector f hfc W hW hst
  choose μ hμ using hev
  choose x hx using fun t => IsLocalRing.residue_surjective (v t)
  choose ev hevl using fun a => IsLocalRing.residue_surjective (μ a)
  have hxv : (fun t => res (x t)) = v := funext hx
  have hx0 : ∃ t, x t ∉ IsLocalRing.maximalIdeal O := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    apply hv
    funext t
    rw [← hx t]
    exact (IsLocalRing.residue_eq_zero_iff _).2 (hn t)
  have hTv : ∀ a, (res.mapMatrix (Tm a)).mulVec v = μ a • v := by
    intro a
    have := hμ a
    simpa only [f, Matrix.toLin'_apply] using this
  have heig : ∀ a t, ((Tm a).mulVec x - ev a • x) t ∈ IsLocalRing.maximalIdeal O := by
    intro a t
    rw [← IsLocalRing.residue_eq_zero_iff, Pi.sub_apply, map_sub, ← hres, RingHom.map_mulVec, Pi.smul_apply,
      smul_eq_mul, map_mul]
    have h1 : (res ∘ x) = v := hxv
    have h2 := congrFun (hTv a) t
    rw [h1]
    show ((res.mapMatrix (Tm a)).mulVec v) t - res (ev a) * res (x t) = 0
    rw [h2, hx t, hres, hevl a]
    simp
  have hunit := h x hx0 ev heig
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit] at hunit
  apply hunit
  have hPv : Pb.mulVec v = 0 := by
    have : Matrix.toLin' Pb v = 0 := hvW
    rwa [Matrix.toLin'_apply] at this
  have hsc : Pb.mulVec v = (1 + ∑ a ∈ s, res (c a) * μ a) • v := by
    rw [hPb', Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, add_smul, one_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mulVec, hTv a, smul_smul]
  rw [hPv] at hsc
  have h0 := (smul_eq_zero.1 hsc.symm).resolve_right hv
  rw [map_add, map_one, map_sum]
  rw [← h0]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hevl a]
end Formalism.MainNotions.LatticeVariant
