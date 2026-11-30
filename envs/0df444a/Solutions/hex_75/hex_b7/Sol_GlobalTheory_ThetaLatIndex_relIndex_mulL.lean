-- Prove2me | solution 1 for GlobalTheory.ThetaLatIndex.relIndex_mulL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:44:34.467759+00:00
-- url     : https://prove2.me/submissions/1be0ed40-4916-4b71-8a0f-b6c4fe651929

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_af.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorCmDifferentIdealScaled
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_dc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeIndex
import Theorems.hex_60.hex_b4.Thm_GlobalTheory_ThetaLatIndex_exists_gen_inv
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ThetaLatIndex
variable {R K M : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower R K M]
namespace GlobalTheory.ThetaLatIndex
theorem _root_.solution (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) {n : R} (hn : n ≠ 0) (L L₀ : Submodule R M)
    (h : ∀ x ∈ L₀, n • x ∈ L) :
    (mulL (I : Submodule R K) L).toAddSubgroup.relIndex (mulL (I : Submodule R K) L₀).toAddSubgroup =
      L.toAddSubgroup.relIndex L₀.toAddSubgroup := by
  obtain ⟨t, ht, hg, t', a, hi, e⟩ := exists_gen_inv I hI hn
  let f : M →+ M := DistribSMul.toAddMonoidHom M t
  have hf : ∀ x, f x = t • x := fun _ => rfl
  set H := (mulL (I : Submodule R K) L).toAddSubgroup ⊓ (mulL (I : Submodule R K) L₀).toAddSubgroup with hH
  have h1 : (mulL (I : Submodule R K) L₀).toAddSubgroup = L₀.toAddSubgroup.map f ⊔ H := by
    apply le_antisymm
    · have key : ∀ v ∈ mulL (I : Submodule R K) L₀, ∀ o : R, o • v ∈ L₀.toAddSubgroup.map f ⊔ H := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          intro o
          obtain ⟨s, hs, y, hy, rfl⟩ := hv
          obtain ⟨b, s', hs', rfl⟩ := hg s hs
          rw [add_smul, smul_add]
          refine AddSubgroup.add_mem_sup ⟨(o * b) • y, L₀.smul_mem _ hy, ?_⟩ ⟨?_, ?_⟩
          · rw [hf, smul_comm, mul_smul, smul_assoc]
          · refine Submodule.smul_mem _ o (Submodule.subset_span ⟨s', hs', n • y, h y hy, ?_⟩)
            rw [smul_assoc, smul_comm]
          · exact Submodule.smul_mem _ o (Submodule.subset_span ⟨_, (I : Submodule R K).smul_mem n hs', y, hy, rfl⟩)
        | zero => intro o; rw [smul_zero]; exact zero_mem _
        | add x y _ _ hx hy => intro o; rw [smul_add]; exact add_mem (hx o) (hy o)
        | smul b x _ hx => intro o; rw [smul_smul]; exact hx _
      intro v hv
      simpa using key v hv 1
    · refine sup_le ?_ inf_le_right
      rintro _ ⟨y, hy, rfl⟩
      exact Submodule.subset_span ⟨t, ht, y, hy, rfl⟩
  have h2 : ∀ v ∈ mulL (I : Submodule R K) L, t' • v ∈ L := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨s, hs, y, hy, rfl⟩ := hv
      obtain ⟨b, hb⟩ := hi s hs
      rw [smul_smul, ← hb, algebraMap_smul]
      exact L.smul_mem b hy
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul b x _ hx => rw [smul_comm]; exact L.smul_mem b hx
  have h3 : H.comap f ⊓ L₀.toAddSubgroup = L.toAddSubgroup ⊓ L₀.toAddSubgroup := by
    ext x
    refine and_congr_left fun hx => ⟨fun hx' => ?_, fun hx' => ⟨?_, ?_⟩⟩
    · have e2 : x = t' • (t • x) + a • (n • x) := by
        rw [smul_smul, smul_smul, ← algebraMap_smul K (a * n) x, ← add_smul, e, one_smul]
      change x ∈ L
      rw [e2]
      exact add_mem (h2 _ hx'.1) (L.smul_mem a (h x hx))
    · exact Submodule.subset_span ⟨t, ht, x, hx', rfl⟩
    · exact Submodule.subset_span ⟨t, ht, x, hx, rfl⟩
  rw [← AddSubgroup.inf_relIndex_right, ← hH, h1, AddSubgroup.relIndex_sup_right, ← AddSubgroup.relIndex_comap,
    ← AddSubgroup.inf_relIndex_right, h3, AddSubgroup.inf_relIndex_right]
end GlobalTheory.ThetaLatIndex
