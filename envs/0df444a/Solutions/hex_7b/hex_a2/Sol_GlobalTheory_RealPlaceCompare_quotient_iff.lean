-- Prove2me | solution 1 for GlobalTheory.RealPlaceCompare.quotient_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:38:58.529152+00:00
-- url     : https://prove2.me/submissions/8c82793c-daae-463d-8229-2abc16cbad0a

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExpStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPointStatement
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadricStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmFormStatement
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Theorems.hex_95.hex_47.Thm_GlobalTheory_RealPlaceCompare_qf_eq
import Theorems.hex_e1.hex_92.Thm_GlobalTheory_RealPlaceCompare_isPerpEmb_iff
import Theorems.hex_17.hex_ab.Thm_GlobalTheory_RealPlaceCompare_signature_perp
import Theorems.hex_e8.hex_9d.Thm_GlobalTheory_RealPlaceCompare_quotFormula_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_91.Thm_GlobalTheory_CompactDualExists_nonempty_cdHaar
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
noncomputable section
open GlobalTheory GlobalTheory.RealPlaceCompare
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.RealPlaceCompare
theorem _root_.solution : PerpendicularEmbedding.CompactDualQuotient ↔ ActionCoordinates.QuotientMeasure := by
  constructor
  · intro h P Q β hβ x₀ h0
    obtain ⟨c₀⟩ := GlobalTheory.CompactDualExists.nonempty_cdHaar
    have hq0 : PerpendicularEmbedding.qf x₀ = β := by rw [← qf_eq]; exact h0
    have nn : ∀ {n : ℕ} (u : Fin n → ℂ), 0 ≤ ∑ i, Complex.normSq (u i) := fun u =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    rcases hβ with rfl | rfl
    · obtain _ | P := P
      · have := nn fun i => x₀ (Sum.inr i)
        simp only [PerpendicularEmbedding.qf, Finset.univ_eq_empty, Finset.sum_empty] at hq0
        linarith
      have H := fun c => (quotFormula_iff c _ _ _ _ one_ne_zero).1 (h c P Q).1 x₀ h0
      obtain ⟨h1, ⟨j, ι, h2⟩, h3⟩ := H c₀
      refine ⟨h1, ⟨P, Q, j, ι, fun _ => ⟨rfl, rfl⟩, fun e => by norm_num at e, h2⟩, ?_⟩
      intro P' Q' j ι hι
      obtain ⟨e1, e2⟩ := (signature_perp ((isPerpEmb_iff x₀ j ι).2 hι)).1 hq0
      obtain rfl : P = P' := by omega
      subst e2
      exact ⟨(h3 j ι hι).1, fun c => ((H c).2.2 j ι hι).2⟩
    · obtain _ | Q := Q
      · have := nn fun i => x₀ (Sum.inl i)
        simp only [PerpendicularEmbedding.qf, Finset.univ_eq_empty, Finset.sum_empty] at hq0
        linarith
      have H := fun c => (quotFormula_iff c _ _ _ _ (by norm_num)).1 (h c P Q).2 x₀ h0
      obtain ⟨h1, ⟨j, ι, h2⟩, h3⟩ := H c₀
      refine ⟨h1, ⟨P, Q, j, ι, fun e => by norm_num at e, fun _ => ⟨rfl, rfl⟩, h2⟩, ?_⟩
      intro P' Q' j ι hι
      obtain ⟨e1, e2⟩ := (signature_perp ((isPerpEmb_iff x₀ j ι).2 hι)).2 hq0
      obtain rfl : Q = Q' := by omega
      subst e1
      exact ⟨(h3 j ι hι).1, fun c => ((H c).2.2 j ι hι).2⟩
  · intro h c P Q
    constructor
    · refine (quotFormula_iff c _ _ _ _ one_ne_zero).2 fun x₀ h0 => ?_
      obtain ⟨h1, ⟨P', Q', j, ι, e, -, h2⟩, h3⟩ := h _ _ 1 (Or.inl rfl) x₀ h0
      obtain ⟨e1, rfl⟩ := e rfl
      obtain rfl : P' = P := by omega
      exact ⟨h1, ⟨j, ι, h2⟩, fun j ι hι => ⟨(h3 _ _ j ι hι).1, (h3 _ _ j ι hι).2 c⟩⟩
    · refine (quotFormula_iff c _ _ _ _ (by norm_num)).2 fun x₀ h0 => ?_
      obtain ⟨h1, ⟨P', Q', j, ι, -, e, h2⟩, h3⟩ := h _ _ (-1) (Or.inr rfl) x₀ h0
      obtain ⟨rfl, e1⟩ := e rfl
      obtain rfl : Q' = Q := by omega
      exact ⟨h1, ⟨j, ι, h2⟩, fun j ι hι => ⟨(h3 _ _ j ι hι).1, (h3 _ _ j ι hι).2 c⟩⟩
end GlobalTheory.RealPlaceCompare
