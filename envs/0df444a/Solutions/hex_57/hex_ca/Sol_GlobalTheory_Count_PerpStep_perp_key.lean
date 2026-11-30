-- Prove2me | solution 1 for GlobalTheory.Count.PerpStep.perp_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:23:16.223102+00:00
-- url     : https://prove2.me/submissions/b738e015-3b7e-495f-9af0-b75265e15238

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Theorems.hex_74.hex_99.Thm_GlobalTheory_Count_PerpStep_toDual_apply
import Theorems.hex_5e.hex_9d.Thm_GlobalTheory_Count_PerpStep_hform_swap
import Theorems.hex_85.hex_c0.Thm_GlobalTheory_Count_PerpStep_toDual_surj
import Theorems.hex_00.hex_03.Thm_GlobalTheory_Count_PerpStep_star_mem_range
import Theorems.hex_50.hex_cb.Thm_GlobalTheory_Count_PerpStep_norm_toDual
import Theorems.hex_b8.hex_42.Thm_GlobalTheory_Count_PerpStep_mem_perp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3d.hex_5f.Thm_Formalism_HN_DualPolygon_dualFrame_unit
import Theorems.hex_ca.hex_a4.Thm_Formalism_HN_DualPolygon_dualLat_fg
import Theorems.hex_cb.hex_f8.Thm_Formalism_HN_DualPolygon_ht_dual_ann
import Theorems.hex_1c.hex_d7.Thm_Formalism_HN_DualPolygon_key_lemma
import Theorems.hex_ba.hex_ad.Thm_Formalism_HN_Rerealization_covol_rk_eq
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_8a.hex_7e.Thm_Formalism_HN_satR_mem_zl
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
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.PerpStep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}
namespace GlobalTheory.Count.PerpStep
theorem _root_.solution [IsTotallyComplex K] {J : Matrix (Fin n) (Fin n) K}
    (hJ : Formalism.UG.IsHerm (starRingEnd K) J) (hdet : J.det ≠ 0)
    (hs : ∀ (φ : K →+* ℂ) (a : K), φ (star a) = starRingEnd ℂ (φ a))
    (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ v, IsUnit (X v).det)
    (hXJ : ∀ v, ∃ ε, (X v)ᴴ * J.map v.embedding * X v = Jm ε)
    (A : Submodule (𝓞 K) (Fin n → K)) (hA : A.FG) (hsp : Submodule.span K (A : Set (Fin n → K)) = ⊤)
    (hd : ∀ y, y ∈ A ↔ ∀ z ∈ A, Formalism.UG.hform (starRingEnd K) J z y ∈ (algebraMap (𝓞 K) K).range)
    (S : Submodule (𝓞 K) (Fin n → K)) (hS : IsSat (Formalism.HermitianLatticesTheory.realize (Pi.basisFun K (Fin n)) X) A S) :
    rkK (perp J A S) + rkK S = n ∧
      ht (Pi.basisFun K (Fin n)) X (perp J A S) * ht (Pi.basisFun K (Fin n)) X A =
        ht (Pi.basisFun K (Fin n)) X S := by
  set b := Pi.basisFun K (Fin n) with hb
  have hX' := DualPolygon.dualFrame_unit X hX
  have hR : (dualLat A ⊓ DualPolygon.annO S).FG :=
    Submodule.FG.of_le (DualPolygon.dualLat_fg A hsp) inf_le_left
  have hP : (perp J A S).FG := Submodule.FG.of_le hA inf_le_left
  obtain ⟨l1, r1, -⟩ := plLat K _ _ b X hX _ hP
  obtain ⟨l2, r2, -⟩ := plLat K _ _ b.dualBasis (dualFrame X) hX' _ hR
  have hmem : ∀ y, toDual J y ∈ dualLat A ⊓ DualPolygon.annO S ↔ y ∈ perp J A S := by
    intro y
    rw [mem_perp, hd y]
    refine and_congr (forall₂_congr fun z _ => ?_) (forall₂_congr fun z _ => ?_)
    · rw [toDual_apply]
      constructor
      · intro h
        rw [hform_swap hJ]
        exact star_mem_range h
      · intro h
        rw [hform_swap hJ]
        exact star_mem_range h
    · rw [toDual_apply, hform_swap hJ, star_eq_zero]
  have hzl : zl (Formalism.HermitianLatticesTheory.realize b.dualBasis (dualFrame X)) (dualLat A ⊓ DualPolygon.annO S) =
      ((perp J A S).toAddSubgroup.map
        ((Formalism.HermitianLatticesTheory.realize b.dualBasis (dualFrame X)).comp (toDual J))).toIntSubmodule := by
    ext w
    rw [satR_mem_zl]
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨y, rfl⟩ := toDual_surj hdet f
      exact ⟨y, (hmem y).1 hf, rfl⟩
    · intro hw
      obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hw
      exact ⟨_, (hmem y).2 hy, rfl⟩
  obtain ⟨c1, c2⟩ := Rerealization.covol_rk_eq (Formalism.HermitianLatticesTheory.realize b X)
    ((Formalism.HermitianLatticesTheory.realize b.dualBasis (dualFrame X)).comp (toDual J))
    (fun y => norm_toDual hs X hX hXJ y) (perp J A S).toAddSubgroup l1.2 (hzl ▸ l2.2)
  rw [← hzl] at c1 c2
  have hrk : rkK (dualLat A ⊓ DualPolygon.annO S) = rkK (perp J A S) := by
    have h : rk (Formalism.HermitianLatticesTheory.realize b.dualBasis (dualFrame X)) (dualLat A ⊓ DualPolygon.annO S) =
        rk (Formalism.HermitianLatticesTheory.realize b X) (perp J A S) := c2
    rw [r1, r2] at h
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h
  refine ⟨?_, ?_⟩
  · rw [← hrk, (DualPolygon.key_lemma b X hX A hA hsp S hS).1]
    simp
  · rw [← DualPolygon.ht_dual_ann b X hX A hA hsp S hS]
    congr 1
    unfold ht
    rw [hrk, c1]
    rfl
end GlobalTheory.Count.PerpStep
