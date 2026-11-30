-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.Pack.det_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:20:19.11504+00:00
-- url     : https://prove2.me/submissions/88a3ca90-2b63-4d8a-9212-0c50d6a3f607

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
import Theorems.hex_85.hex_33.Thm_Formalism_MainNotions_LatticeVariant_det_isUnit_of_eigen
import Theorems.hex_cb.hex_17.Thm_Formalism_MainNotions_LatticeVariant_mem_smul_iff_repr
import Theorems.hex_55.hex_72.Thm_Formalism_MainNotions_LatticeVariant_matB_commute
import Theorems.hex_d0.hex_bc.Thm_Formalism_MainNotions_LatticeVariant_repr_matB
import Theorems.hex_1a.hex_af.Thm_Formalism_MainNotions_LatticeVariant_Pack_Tk_commute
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
open scoped TensorProduct
open Classical
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b)
variable {n : ℕ} (β : Module.Basis (Fin n) (X.O i) p.B)
namespace Formalism.MainNotions.LatticeVariant
namespace Pack
theorem _root_.solution (h13 : HeckeOperatorsCommute Y) (hi : X.NonzeroIndexPlace i) {P0 : PlE D.host} (hP0 : IsSplitPl D.host P0 ∧ P0 ∉ X.S0 i)
    (hu : ∀ s : X.Sig i, IsUnit (Pq1 X i s P0)) : IsUnit (p.Pm β (X.O i) P0 1).det := by
  have := X.resO_ac i
  let Tm : ℕ × PlE D.host → Matrix (Fin n) (Fin n) (X.O i) :=
    fun a => matB β (p.Tk a.2 a.1) (p.Tk_stable a.2 a.1)
  let s : Finset (ℕ × PlE D.host) :=
    (Finset.Icc 1 D.R.r).map ⟨fun k => (k, P0), fun a b h => (Prod.ext_iff.1 h).1⟩
  let c : ℕ × PlE D.host → X.O i := fun a => ck X i a.2 a.1
  have hPm : p.Pm β (X.O i) P0 1 = 1 + ∑ a ∈ s, c a • Tm a := by
    unfold Pack.Pm Pmat
    rw [Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply, one_pow, mul_one, Tm, c]
    congr 1
  rw [hPm]
  refine det_isUnit_of_eigen Tm (fun a a' => matB_commute β _ _ _ _ (p.Tk_commute h13 hi _ _ _ _)) s c ?_
  rintro x ⟨t0, ht0⟩ ev hev
  let xB : p.B := β.equivFun.symm x
  have hrepr : (β.repr xB : Fin n → X.O i) = x := by
    have := β.equivFun.apply_symm_apply x
    rwa [Module.Basis.equivFun_apply] at this
  have h1 : (xB : Y.Fm i j b) ∉ IsLocalRing.maximalIdeal (X.O i) • p.B := by
    rw [mem_smul_iff_repr β]
    intro h
    exact ht0 (by have := h t0; rwa [hrepr] at this)
  have h2 : ∀ k P, HkIdx i k P → hkO Y i j b k P (xB : Y.Fm i j b) - ev (k, P) • (xB : Y.Fm i j b) ∈
      IsLocalRing.maximalIdeal (X.O i) • p.B := by
    intro k P hk
    have hT : p.Tk P k = hkO Y i j b k P := if_pos hk
    have hmem : p.Tk P k (xB : Y.Fm i j b) ∈ p.B := p.Tk_stable P k ⟨xB, xB.2, rfl⟩
    have he : hkO Y i j b k P (xB : Y.Fm i j b) - ev (k, P) • (xB : Y.Fm i j b) =
        (((⟨p.Tk P k (xB : Y.Fm i j b), hmem⟩ : p.B) - ev (k, P) • xB : p.B) : Y.Fm i j b) := by
      rw [← hT]; rfl
    rw [he, mem_smul_iff_repr β]
    intro t
    have h3 := hev (k, P) t
    rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, repr_matB β (p.Tk P k) (p.Tk_stable P k) xB t,
      hrepr]
    exact h3
  obtain ⟨sg, _, _, hsg⟩ := p.t3 xB xB.2 h1 (fun k P => ev (k, P)) h2
  have hdiff : (1 + ∑ a ∈ s, c a * ev a) - Pq1 X i sg P0 ∈ IsLocalRing.maximalIdeal (X.O i) := by
    unfold Pq1
    rw [Finset.sum_map, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun k hk => ?_
    have hk' := Finset.mem_Icc.1 hk
    have h4 := hsg k P0 ⟨hk'.1, hk'.2, hP0.1, hP0.2⟩
    have : c ((⟨fun k => (k, P0), fun a b h => (Prod.ext_iff.1 h).1⟩ : ℕ ↪ ℕ × PlE D.host) k) *
        ev ((⟨fun k => (k, P0), fun a b h => (Prod.ext_iff.1 h).1⟩ : ℕ ↪ ℕ × PlE D.host) k) -
        (-1 : X.O i) ^ k * ((normV P0 : ℕ) : X.O i) ^ (k * (k - 1) / 2) * X.hEig i sg k P0 =
        ck X i P0 k * (ev (k, P0) - X.hEig i sg k P0) := by
      show ck X i P0 k * ev (k, P0) -
        (-1 : X.O i) ^ k * ((normV P0 : ℕ) : X.O i) ^ (k * (k - 1) / 2) * X.hEig i sg k P0 = _
      unfold ck
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ h4
  by_contra hnu
  have h5 : (1 + ∑ a ∈ s, c a * ev a) ∈ IsLocalRing.maximalIdeal (X.O i) :=
    (IsLocalRing.mem_maximalIdeal _).2 hnu
  have h6 : Pq1 X i sg P0 ∈ IsLocalRing.maximalIdeal (X.O i) := by
    have := (IsLocalRing.maximalIdeal (X.O i)).sub_mem h5 hdiff
    rwa [sub_sub_cancel] at this
  exact (IsLocalRing.mem_maximalIdeal _).1 h6 (hu sg)
end Pack
end Formalism.MainNotions.LatticeVariant
