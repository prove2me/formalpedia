-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.Pack.good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:47:13.539338+00:00
-- url     : https://prove2.me/submissions/c4173c1f-e1e0-43c3-9615-22802f7713d4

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
import Theorems.hex_67.hex_3e.Thm_Formalism_MainNotions_LatticeVariant_list_prod_congr
import Theorems.hex_e5.hex_a4.Thm_Formalism_MainNotions_LatticeVariant_nval_unit_mul
import Theorems.hex_87.hex_e6.Thm_Formalism_MainNotions_LatticeVariant_augA_grp
import Theorems.hex_69.hex_bf.Thm_Formalism_MainNotions_LatticeVariant_augA_comp
import Theorems.hex_b2.hex_d7.Thm_Formalism_MainNotions_LatticeVariant_det_mxB_ne_zero
import Theorems.hex_8c.hex_c8.Thm_Formalism_MainNotions_LatticeVariant_det_Pmat_map
import Theorems.hex_a8.hex_18.Thm_Formalism_MainNotions_LatticeVariant_Pack_proj_f
import Theorems.hex_9b.hex_ff.Thm_Formalism_MainNotions_LatticeVariant_Pack_x_li
import Theorems.hex_c3.hex_6b.Thm_Formalism_MainNotions_LatticeVariant_Pack_aug_f_empty
import Theorems.hex_11.hex_1d.Thm_Formalism_MainNotions_LatticeVariant_Pack_v_eq
import Theorems.hex_e8.hex_02.Thm_Formalism_MainNotions_LatticeVariant_list_prod_cancel
import Theorems.hex_d6.hex_5e.Thm_Formalism_MainNotions_LatticeVariant_length_flatMap_le
import Theorems.hex_e0.hex_c2.Thm_Formalism_MainNotions_LatticeVariant_prod_flatMap_map
import Theorems.hex_57.hex_ae.Thm_Formalism_MainNotions_LatticeVariant_Pack_factor_op
import Theorems.hex_3e.hex_34.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_succ
import Theorems.hex_22.hex_fd.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_zero
import Theorems.hex_4a.hex_bf.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_succ
import Theorems.hex_b2.hex_3c.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b) {n : ℕ} (β : Module.Basis (Fin n) (X.O i) p.B)
  (es : Fin n ≃ ↥p.S)
namespace Formalism.MainNotions.LatticeVariant
namespace Pack
theorem _root_.solution [CharZero (FractionRing (X.O i))] (hF : FrobEx N) (h12 : AugmentationCompatibility Y) (hi : X.NonzeroIndexPlace i)
    (hj : j ∈ Finset.Icc 1 D.R.m)
    (hK4 : ∀ P0 : PlE D.host, IsSplitPl D.host P0 ∧ P0 ∉ X.S0 i → (∀ s : X.Sig i, IsUnit (Pq1 X i s P0)) →
      IsUnit (p.Pm β (X.O i) P0 1).det)
    (A0 : Finset (PlE D.host)) (hA0 : ∀ a ∈ p.S, Y.lev i j b a ⊆ A0) : Good Y i A0 (p.f β es) p.v := by
  have := X.resO_ac i
  refine ⟨D.R.r * n, fun M Q'' Q hs hStep => ?_⟩
  obtain ⟨hsp, hdis, hcQ, hcQ'', hdel, hun, hcls⟩ := hStep
  have hd1 : Disjoint Q (X.S0 i) := Disjoint.mono_right Finset.subset_union_left hdis
  have hl : ∀ a ∈ p.S, Disjoint Q (Y.lev i j b a) := fun a ha =>
    Disjoint.mono_right ((hA0 a ha).trans Finset.subset_union_right) hdis
  have hQ : AdmQ Y i Q M := ⟨hsp, hd1, hcQ, hdel, hcls⟩
  obtain ⟨hA'', ops, hlen, hops, hproj⟩ := p.proj_f β es hF h12 hi hj M Q'' Q hs hQ hcQ'' hl
  have hfac := fun o (ho : o ∈ ops) => p.factor_op β Q'' M o (hops o ho).2.1
  choose! Lf Uf Uf' hL hUU hUa hcong using hfac
  have hl'' : ∀ a ∈ p.S, Disjoint Q'' (Y.lev i j b a) := fun a ha => Disjoint.mono_left hs (hl a ha)
  obtain ⟨_, ops0, _, hops0, hproj0⟩ := p.proj_f β es hF h12 hi hj M ∅ Q'' (Finset.empty_subset _) hA''
    (fun P hP => by simp at hP) hl''
  set M0 := mxB β (fun a' => p.x (es a')) (fun a' => p.x_mem h12 hi hj _ (es a').2) with hM0
  have haug : augA i Q'' M (p.f β es Q'' M) =
      (ops0.map fun o => (p.Pm β (X.O i) o.1 1).det).prod * M0.det := by
    rw [augA_comp i (Finset.empty_subset Q'') M, AlgHom.comp_apply, hproj0, map_mul,
      p.aug_f_empty β es h12 hi hj, map_list_prod, List.map_map]
    congr 2
    refine List.map_congr_left fun o _ => ?_
    show augA i ∅ M (Pmat _ _ _ _).det = (Pmat _ _ _ _).det
    rw [det_Pmat_map, augA_grp]
  have hu0 : IsUnit (ops0.map fun o => (p.Pm β (X.O i) o.1 1).det).prod := by
    refine List.prod_isUnit fun m hm => ?_
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hm
    have hoQ := (Finset.mem_sdiff.1 (hops0 o ho).1).1
    exact hK4 o.1 ⟨hA''.1 _ hoQ, fun h2 => (Finset.disjoint_left.1 hA''.2.1) hoQ h2⟩ (hun o.1 hoQ)
  have hu1 : IsUnit (ops.map fun o => augA i Q'' M (Uf o)).prod := by
    refine List.prod_isUnit fun m hm => ?_
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hm
    exact hUa o ho
  have haugg : augA i Q'' M ((ops.map Uf).prod * p.f β es Q'' M) =
      (ops.map fun o => augA i Q'' M (Uf o)).prod *
        ((ops0.map fun o => (p.Pm β (X.O i) o.1 1).det).prod * M0.det) := by
    rw [map_mul, haug, map_list_prod, List.map_map]
    rfl
  have hdet0 : M0.det ≠ 0 := det_mxB_ne_zero β _ _ (p.x_li es)
  refine ⟨(ops.map fun o => (p.Pm β (LamO X i Q'' M) o.1 (grp i Q'' M (gam Y i Q'' M o))).det * Uf' o).prod,
    (ops.map Uf).prod * p.f β es Q'' M, ?_, ?_, ?_,
    ops.flatMap fun o => (Lf o).map fun α => (α, Multiplicative.toAdd (Y.delU i Q'' M o.2.2)), ?_, ?_, ?_⟩
  · rw [hproj, ← mul_assoc, list_prod_cancel ops _ Uf Uf' hUU]
  · rw [haugg]
    exact mul_ne_zero hu1.ne_zero (mul_ne_zero hu0.ne_zero hdet0)
  · rw [haugg, nval_unit_mul _ _ hu1, nval_unit_mul _ _ hu0, p.v_eq β es h12 hi hj]
  · refine (length_flatMap_le ops _ (D.R.r * n) fun o ho => ?_).trans ?_
    · rw [List.length_map]
      exact hL o ho
    · rw [mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
  · intro q hq
    obtain ⟨o, ho, hq'⟩ := List.mem_flatMap.1 hq
    obtain ⟨α, _, rfl⟩ := List.mem_map.1 hq'
    exact ⟨o.1, (hops o ho).1, o.2.2, (hops o ho).2.2, rfl⟩
  · rw [prod_flatMap_map]
    refine list_prod_congr _ ops _ _ fun o ho => ?_
    rw [List.map_map]
    exact hcong o ho
end Pack
end Formalism.MainNotions.LatticeVariant
