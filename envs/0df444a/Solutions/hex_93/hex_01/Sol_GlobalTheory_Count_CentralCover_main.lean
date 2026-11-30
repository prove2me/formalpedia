-- Prove2me | solution 1 for GlobalTheory.Count.CentralCover.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:09:21.435712+00:00
-- url     : https://prove2.me/submissions/e2440972-2571-4777-bf9d-2f4f8f971d8f

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvLeSizeQAboveOrthogonalSaturatedStatement
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexSpanAtRealPlaceAutPointLatticePropertiesStatement
import Definitions.hex_04.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubquotientCoveringRadiusRealPlacesStatement
import Definitions.hex_ea.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilradicalCenterIntegralCoveringRadius
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_Count_CentralCover_hform_eq
import Theorems.hex_52.hex_52.Thm_GlobalTheory_Count_CentralCover_adj_left
import Theorems.hex_a0.hex_32.Thm_GlobalTheory_Count_CentralCover_adj_of_skew
import Theorems.hex_31.hex_5b.Thm_GlobalTheory_Count_CentralCover_range_of_inCen
import Theorems.hex_85.hex_56.Thm_GlobalTheory_Count_CentralCover_inCen_sub_adj
import Theorems.hex_ff.hex_1b.Thm_GlobalTheory_Count_CentralCover_adj_map
import Theorems.hex_2c.hex_00.Thm_GlobalTheory_Count_CentralCover_det_map_ne
import Theorems.hex_b2.hex_f9.Thm_GlobalTheory_Count_CentralCover_herm_map
import Theorems.hex_21.hex_ff.Thm_GlobalTheory_Count_CentralCover_normAt_sub_adj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5e.hex_9d.Thm_GlobalTheory_Count_PerpStep_hform_swap
import Theorems.hex_7e.hex_8c.Thm_GlobalTheory_Count_PerpStep_main
import Theorems.hex_b8.hex_42.Thm_GlobalTheory_Count_PerpStep_mem_perp
import Theorems.hex_19.hex_17.Thm_GlobalTheory_Count_PerpStep_perpIn_eq
import Theorems.hex_e4.hex_a1.Thm_GlobalTheory_FiniteSumFlagMeasures_main
import Theorems.hex_ec.hex_ef.Thm_GlobalTheory_IntegralBoundFlagMeasures_main
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual
import Theorems.hex_e4.hex_20.Thm_GlobalTheory_T_complexSpanAtRealPlace_autPointLattice_properties
import Theorems.hex_2a.hex_b7.Thm_GlobalTheory_T_inv_le_sizeQ_above_orthogonal_saturated
import Theorems.hex_13.hex_5b.Thm_GlobalTheory_T_subquotient_covering_radius_real_places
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
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.CentralCover
namespace GlobalTheory.Count.CentralCover
theorem _root_.solution : ∀ (I : AutInst) (x : I.GA) (R : Submodule (𝓞 I.E) (Fin I.n → I.E)) (hi rho : ℝ), IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) R → R ≤ perpIn I x R → 0 < hi → largestSize (bas I) (frm I x) R ≤ hi → hi ^ 2 ≤ rho / 4 → ∀ Z ∈ cenReal I R, ∃ Z₀ ∈ cenInt I x R, normAt I x (Z - diagEmb I Z₀) ≤ ((I.n : ℝ) ^ 2 * I.f) * I.rd * rho / (16 * Real.sqrt I.f) := by
  intro I x R hi rho hR hRp hhi hls hrho Z hZ
  obtain ⟨-, hA, hsp, hdual, -⟩ := GlobalTheory.PointLattice.lamX_selfDual I x
  obtain ⟨hS, hrk, -⟩ := (PerpStep.main I x).2.2.2 R R hR hR le_rfl
  obtain ⟨-, htop, hperp, -⟩ := GlobalTheory.T.complexSpanAtRealPlace_autPointLattice_properties I x R
  have hmem : ∀ y, y ∈ perpIn I x R ↔
      y ∈ lamX I x ∧ ∀ s ∈ R, Formalism.UG.hform (starRingEnd I.E) I.J s y = 0 := by
    intro y
    rw [PerpStep.perpIn_eq, PerpStep.mem_perp]
  obtain ⟨Φ, hΦS, hΦA, D, hD, hn⟩ := GlobalTheory.T.subquotient_covering_radius_real_places I x (lamX I x) (perpIn I x R) R hi⁻¹ hi hA hS
    (Submodule.FG.of_le hA hR.1) (inv_pos.2 hhi) hhi (GlobalTheory.T.inv_le_sizeQ_above_orthogonal_saturated I x R hi hR hhi hls) hls
    (fun v => (1 / 2 : ℂ) • Z v)
    (by
      intro v y hy
      have : (fun i => I.φ v (y i)) ∈ (spanAt I (perpIn I x R) v : Set (Fin I.n → ℂ)) :=
        Submodule.subset_span ⟨y, hy, rfl⟩
      rw [hperp v] at this
      rw [smul_mulVec, (hZ v).2 _ this, smul_zero])
    (by
      intro v y _
      rw [smul_mulVec]
      exact Submodule.smul_mem _ _ (range_of_inCen (herm_map I v) (det_map_ne I v) (hZ v) _))
  have hD' : ∀ v, D v = (1 / 2 : ℂ) • Z v - Φ.map (I.φ v) := fun v =>
    Matrix.ext_iff_mulVec.2 fun u => hD v u (by rw [htop v]; trivial)
  set W := Submodule.span I.E (R : Set (Fin I.n → I.E)) with hWdef
  have hpW : ∀ y, (∀ s ∈ R, Formalism.UG.hform (starRingEnd I.E) I.J s y = 0) →
      y ∈ perpSet (starRingEnd I.E) I.J W := by
    intro y hy w hw
    induction hw using Submodule.span_induction with
    | mem s hs => exact hy s hs
    | zero => simp [hform_eq]
    | add a b _ _ ha hb =>
      rw [hform_eq] at ha hb ⊢
      rw [star_add, add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha =>
      rw [hform_eq] at ha ⊢
      rw [star_smul, smul_dotProduct, ha, smul_zero]
  have hWW : ∀ w ∈ W, w ∈ perpSet (starRingEnd I.E) I.J W := by
    intro w hw
    refine hpW w fun s hs => ?_
    rw [PerpStep.hform_swap I.J_herm, hpW s ((hmem s).1 (hRp hs)).2 w hw, star_zero]
  have h1 : ∀ u, Φ *ᵥ u ∈ W := by
    intro u
    have hu : u ∈ Submodule.span I.E (lamX I x : Set (Fin I.n → I.E)) := by rw [hsp]; trivial
    induction hu using Submodule.span_induction with
    | mem s hs => exact Submodule.subset_span (hΦA s hs)
    | zero => simp
    | add a b _ _ ha hb => rw [mulVec_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mulVec_smul]; exact Submodule.smul_mem _ _ ha
  have h2 : ∀ p ∈ perpSet (starRingEnd I.E) I.J W, Φ *ᵥ p = 0 := by
    intro p hp
    obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors (𝓞 I.E)) I.E
      (lamX I x : Set (Fin I.n → I.E)) p (by rw [hsp]; trivial)
    rw [Submodule.span_eq] at ht
    have e : t • p = algebraMap (𝓞 I.E) I.E t • p := by
      rw [algebraMap_smul]; rfl
    rw [e] at ht
    have h0 : algebraMap (𝓞 I.E) I.E t ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 I.E) I.E)).2 (nonZeroDivisors.coe_ne_zero t)
    have h3 := hΦS _ ((hmem _).2 ⟨ht, fun s hs => by
      have := hp s (Submodule.subset_span hs)
      rw [hform_eq] at this ⊢
      rw [mulVec_smul, dotProduct_smul, this, smul_zero]⟩)
    rw [mulVec_smul] at h3
    exact (smul_eq_zero.1 h3).resolve_left h0
  refine ⟨Φ - adj I.J Φ, ⟨inCen_sub_adj I.J_herm I.J_det hWW h1 h2, fun u hu => ?_⟩, ?_⟩
  · rw [sub_mulVec]
    refine sub_mem (hR.1 (hΦA u hu)) ((hdual _).2 fun z hz => ?_)
    rw [← adj_left I.J_det]
    exact (hdual u).1 hu _ (hR.1 (hΦA z hz))
  · have e : Z - diagEmb I (Φ - adj I.J Φ) = fun v => D v - adj (I.J.map (I.φ v)) (D v) := by
      funext v
      have a1 := adj_of_skew (herm_map I v) (det_map_ne I v) (hZ v).1.1
      have a2 := adj_map I.J_det (I.φ v) (I.cm.cmUnram.2.1 (I.φ v)) Φ
      have a3 : adj (I.J.map (I.φ v)) (D v) = (1 / 2 : ℂ) • adj (I.J.map (I.φ v)) (Z v) -
          adj (I.J.map (I.φ v)) (Φ.map (I.φ v)) := by
        rw [hD' v]
        simp [adj, conjTranspose_sub, conjTranspose_smul, Matrix.mul_sub, Matrix.sub_mul]
      rw [a3, a1, ← a2, hD' v, Pi.sub_apply, diagEmb, Matrix.map_sub _ (map_sub (I.φ v))]
      module
    rw [e]
    refine (normAt_sub_adj I x D).trans ?_
    have hrkA : rkK (lamX I x) = I.n := by
      unfold rkK
      rw [hsp, finrank_top]
      simp
    have hle : rkK R ≤ rkK (perpIn I x R) := Submodule.finrank_mono (Submodule.span_mono hRp)
    have r1 : (rkK (lamX I x) : ℝ) - rkK (perpIn I x R) = rkK R := by
      have : (rkK (perpIn I x R) : ℝ) + rkK R = I.n := by exact_mod_cast hrk
      rw [hrkA]
      linarith
    have r2 : 2 * (rkK R : ℝ) ≤ I.n := by
      have : 2 * rkK R ≤ I.n := by omega
      exact_mod_cast this
    rw [r1] at hn
    have hrd : 0 ≤ I.rd := Real.rpow_nonneg (abs_nonneg _) _
    have hj : (0 : ℝ) ≤ rkK R := Nat.cast_nonneg _
    have r3 : (rkK R : ℝ) ^ 2 ≤ (I.n : ℝ) ^ 2 / 4 := by nlinarith
    have r4 : ((I.n : ℝ) ^ 2 * I.f) * I.rd * rho / (16 * Real.sqrt I.f) =
        (I.n : ℝ) ^ 2 / 4 * (rho / 4) * (Real.sqrt I.f * I.rd) := by
      conv_rhs => rw [← Real.div_sqrt]
      ring
    have r5 : 2 * ((rkK R : ℝ) * rkK R * Real.sqrt I.f * I.rd * hi / (2 * hi⁻¹)) =
        (rkK R : ℝ) ^ 2 * hi ^ 2 * (Real.sqrt I.f * I.rd) := by
      field_simp
    rw [r4]
    refine (mul_le_mul_of_nonneg_left hn (by norm_num)).trans ?_
    rw [r5]
    exact mul_le_mul_of_nonneg_right (mul_le_mul r3 hrho (sq_nonneg _) (by positivity))
      (mul_nonneg (Real.sqrt_nonneg _) hrd)
end GlobalTheory.Count.CentralCover
