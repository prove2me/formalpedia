-- Prove2me | solution 1 for GlobalTheory.SeriesCompare.typings_compare
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:19:44.871626+00:00
-- url     : https://prove2.me/submissions/80448663-d886-41f1-bb8b-2eee243db7fb

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
import Definitions.hex_bc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesTorsionPairingSeparationIntegra
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralGauge
import Definitions.hex_ff.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumDHomDegenerationValuesFieldExtension
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosed
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfUniformisationOverDvr
import Definitions.hex_02.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevel
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesOfExpansionLawsStatement
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_f0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterionStatement
import Definitions.hex_0a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueDescentAutomorphismInvariantMorphismStatement
import Definitions.hex_35.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarisedIsoCommutesFieldAutomorphismOfTorsionStatement
import Definitions.hex_5b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoPolarisedAbelianSchemesDvrOfFieldExtensStatement
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPullbackDegenerationOfValuesIsoDvrStatement
import Definitions.hex_cc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGeometricValuesIsoOfIdentificationDvrStatement
import Definitions.hex_9f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdmissibleBaseOfCompleteDvr
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_Ex_QStr_qStructure
import Theorems.hex_76.hex_87.Thm_GlobalTheory_SeriesCompare_SameMatch_proportional
import Theorems.hex_b8.hex_66.Thm_GlobalTheory_SeriesCompare_SameMatch_rational_iff
import Theorems.hex_d5.hex_a8.Thm_GlobalTheory_SeriesCompare_exists_integral
import Theorems.hex_77.hex_28.Thm_GlobalTheory_SeriesCompare_exists_match
import Theorems.hex_4c.hex_4f.Thm_GlobalTheory_SeriesCompare_exists_move
import Theorems.hex_85.hex_58.Thm_GlobalTheory_SeriesCompare_exists_one_lt_norm
import Theorems.hex_89.hex_84.Thm_GlobalTheory_SeriesCompare_exists_tower
import Theorems.hex_f0.hex_76.Thm_GlobalTheory_SeriesCompare_hasSum_qMap
import Theorems.hex_c5.hex_90.Thm_GlobalTheory_SeriesCompare_inducedBy_of_onQ
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_SeriesCompare_io_injective
import Theorems.hex_91.hex_d5.Thm_GlobalTheory_SeriesCompare_isUnit_iff_norm
import Theorems.hex_da.hex_d1.Thm_GlobalTheory_SeriesCompare_onQ_of_inducedBy
import Theorems.hex_2f.hex_07.Thm_GlobalTheory_SeriesCompare_qEq_qMap
import Theorems.hex_7f.hex_b6.Thm_GlobalTheory_SeriesCompare_summable_txT
import Theorems.hex_f4.hex_8b.Thm_GlobalTheory_SeriesCompare_thetaSeries_iff
import Theorems.hex_bf.hex_51.Thm_GlobalTheory_SeriesCompare_uRecDvr_of_uRec
import Theorems.hex_6b.hex_f4.Thm_GlobalTheory_T_abelianPartValues_of_expansionLaws
import Theorems.hex_14.hex_ac.Thm_GlobalTheory_T_thetaConstantTerm_representative_dependence
import Theorems.hex_f9.hex_b2.Thm_GlobalTheory_T_tx_coset_norm_one_and_ne_zero
import Theorems.hex_1b.hex_ba.Thm_GlobalTheory_ValuesTorsion_tors_of_integral
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
noncomputable section
namespace GlobalTheory.SeriesCompare
theorem recognition_iff : RecognitionSt ↔ URecDvrSt := by
  constructor
  · rintro h V _ _ _ hV D D' C _ _ _ _ _ hC N N' ν ν' q q' n hn ho h1 hq hq' - - mt ⟨j, hj, hr⟩
    obtain ⟨w, hw⟩ := exists_tower hn.ne_zero mt
    exact onQ_of_inducedBy hV ν ν' hn.ne_zero hw (h V hV D D' n hn ho ((isUnit_iff_norm hC n).2 h1) C hC N N' ν ν' w mt.c₀
      (hw.proportional (fun j p => summable_txT hq (pow_ne_zero _ hn.ne_zero) p)
        fun j p => summable_txT hq' (pow_ne_zero _ hn.ne_zero) p) ⟨j, hj, (hw.rational_iff ν ν' j).1 hr⟩)
  · rintro h V _ _ _ hV D D' n hn ho hu C _ _ _ _ _ hC N N' ν ν' w c₀ hw ⟨j, hj, hr⟩
    letI : NontriviallyNormedField C := ⟨exists_one_lt_norm hV hC⟩
    haveI := hV.1
    have hL := firstFiveLaws.1
    have h1 := (isUnit_iff_norm hC n).1 hu
    have hnC : (n : C) ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
    have hO : CExt V ⊥ C := ⟨hC.1, fun r hr => hC.2 r (bot_le (a := IsLocalRing.maximalIdeal V) hr)⟩
    obtain ⟨M, ν₀, q, I, hI, hq, hl, hB, hP⟩ := exists_integral hV D hC ν
    obtain ⟨M', ν₀', q', I', hI', hq', hl', hB', hP'⟩ := exists_integral hV D' hC ν'
    have hT := ValuesTorsion.tors_of_integral hL firstFiveLaws.2.1 (GlobalTheory.T.abelianPartValues_of_expansionLaws hL) V _ D.psi_even D.tau_bimult C hO M ν₀
      hI n hn ho h1
    have hT' := ValuesTorsion.tors_of_integral hL firstFiveLaws.2.1 (GlobalTheory.T.abelianPartValues_of_expansionLaws hL) V _ D'.psi_even D'.tau_bimult C hO M'
      ν₀' hI' n hn ho h1
    obtain ⟨w₀, hw₀⟩ := exists_move I I' hB hB' w
    have hp₀ : w₀.Proportional c₀ := fun i p => by
      obtain ⟨p, rfl⟩ := (hB _).2 p
      obtain ⟨v, a, b⟩ := hw i p
      exact ⟨v, (hasSum_qMap I hl ho.pow p v).2 a, by rw [hw₀]; exact (hasSum_qMap I' hl' ho.pow _ _).2 b⟩
    have hc : ∀ i (p p' : M'.QT ((n ^ i) ^ 2)), M'.QEq p p' → M'.tx (n ^ i) p' = M'.tx (n ^ i) p := by
      rintro i p p' ⟨z, a, b⟩
      exact (tsum_congr fun χ => (GlobalTheory.T.thetaConstantTerm_representative_dependence C M' _ ho.pow p p' χ).1 z a b).trans
        ((Equiv.addRight (n ^ i • z)).tsum_eq fun χ => M'.txT (n ^ i) p χ)
    have h0 : c₀ ≠ 0 := by
      rintro rfl
      obtain ⟨t, -, -, ht⟩ := (GlobalTheory.T.tx_coset_norm_one_and_ne_zero C M' q' hq' n _ hn ho h1 hT' 1 le_rfl).2.2 1
      obtain ⟨p, hp⟩ := w₀.onto 1 (1 * t)
      obtain ⟨v, -, b⟩ := hp₀ 1 p
      exact ht ((hc 1 _ _ hp).trans (b.tsum_eq.trans (zero_mul v)))
    obtain ⟨mt, -, hm⟩ := exists_match (io_injective hq) (io_injective hq') hn.ne_zero
      (fun i => (QStr.qStructure C M n _ hnC hT i).2.1) hc w₀ h0 hp₀
    have hr₀ : w₀.RationalAt ν₀ ν₀' j := fun σ p pσ p' pσ' a aσ a' aσ' e₁ e₂ e₃ e₄ e₅ e₆ e₇ => by
      obtain ⟨a, rfl⟩ := (hB _).2 a
      obtain ⟨aσ, rfl⟩ := (hB _).2 aσ
      obtain ⟨a', rfl⟩ := (hB' _).2 a'
      obtain ⟨aσ', rfl⟩ := (hB' _).2 aσ'
      rw [hw₀, qEq_qMap I' (hB' _).1] at e₇ ⊢
      exact hr σ p pσ p' pσ' a aσ a' aσ' e₁ e₂ ((hP _ _ _).2 e₃) ((hP _ _ _).2 e₄) ((hP' _ _ _).2 e₅) ((hP' _ _ _).2 e₆) e₇
    obtain ⟨e, he⟩ := inducedBy_of_onQ hV D.psi_even D.tau_bimult D'.psi_even D'.tau_bimult ν₀ ν₀' hn.two_le hm hj hr₀
      (h V hV D D' C hC M M' ν₀ ν₀' q q' n hn ho h1 hq hq' hT hT' mt ⟨j, hj, (hm.rational_iff ν₀ ν₀' j).2 hr₀⟩)
    refine ⟨e, fun i a => ?_⟩
    obtain ⟨p, p', a', b₁, b₂, b₃, b₄⟩ := he i (qMap I _ a)
    obtain ⟨a', rfl⟩ := (hB' _).2 a'
    rw [hw₀, qEq_qMap I' (hB' _).1] at b₄
    exact ⟨p, p', a', (hP _ _ _).2 b₁, (hP' _ _ _).2 b₂, b₃, b₄⟩
end GlobalTheory.SeriesCompare
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
noncomputable section
open GlobalTheory GlobalTheory.SeriesCompare
theorem solution :
    (ThetaSeriesSt ↔ TXSt ∧ EVSt) ∧ (RecognitionSt ↔ URecDvrSt) ∧ (URecSt → URecDvrSt) ∧
      (SeriesAndRecognition ↔ TXSt ∧ EVSt ∧ URecDvrSt) ∧ (TXSt ∧ EVSt ∧ URecSt → SeriesAndRecognition) := by
  exact ⟨thetaSeries_iff, recognition_iff, uRecDvr_of_uRec,
    (and_congr thetaSeries_iff recognition_iff).trans and_assoc,
    fun h => ⟨thetaSeries_iff.2 ⟨h.1, h.2.1⟩, recognition_iff.2 (uRecDvr_of_uRec h.2.2)⟩⟩
