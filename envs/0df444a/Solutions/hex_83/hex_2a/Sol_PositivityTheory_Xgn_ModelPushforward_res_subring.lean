-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.res_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:31:09.066889+00:00
-- url     : https://prove2.me/submissions/3ff54de1-7f3f-4fa8-aeb7-0072b6cfb01f

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
import Theorems.hex_9f.hex_5d.Thm_PositivityTheory_Xgn_ModelPushforward_finrank_eq_relfinrank
import Theorems.hex_e0.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiniteBirationalLength_length_quot_maximal_eq_inertiaDeg_25d10f246ff4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelPushforward
noncomputable section
variable {L : Type} [Field L]
namespace PositivityTheory.Xgn.ModelPushforward
theorem _root_.solution {A B : Subring L} (h : A ≤ B) [IsLocalRing A]
    (hfin : letI := inclAlg h; Module.Finite A B) {E : Type} [Field E] (e : B →+* E)
    (hmax : (RingHom.ker e).IsMaximal) {K₀ E₀ : Subfield E} (hKE : K₀ ≤ E₀)
    (hA : ∀ a (ha : a ∈ A), e ⟨a, h ha⟩ ∈ K₀) (hB : ∀ b, e b ∈ E₀)
    (fracA : ∀ x ∈ K₀, ∃ a, ∃ ha : a ∈ A, x = e ⟨a, h ha⟩)
    (fracB : ∀ x ∈ E₀, ∃ b b', x = e b / e b') :
    letI := inclAlg h
    Module.length A (B ⧸ RingHom.ker e) = (K₀.relfinrank E₀ : ℕ∞) := by
  let _ := inclAlg h
  rw [FiniteBirationalLength.length_quot_maximal_eq_inertiaDeg]
  have hm : (RingHom.ker e).under A = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  have : (RingHom.ker e).LiesOver (IsLocalRing.maximalIdeal A) := ⟨hm.symm⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal A)]
  congr 1
  refine finrank_eq_relfinrank (RingHom.kerLift e) (RingHom.kerLift_injective e)
    (FaithfulSMul.algebraMap_injective _ _) hKE (fun a => ?_) (fun b => ?_) (fun x hx => ?_)
    (fun x hx => ?_)
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hA a a.2
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact hB b
  · obtain ⟨a, ha, rfl⟩ := fracA x hx
    refine ⟨Ideal.Quotient.mk _ ⟨a, ha⟩, 1, ?_⟩
    rw [map_one, map_one, div_one]
    rfl
  · obtain ⟨b, b', rfl⟩ := fracB x hx
    exact ⟨Ideal.Quotient.mk _ b, Ideal.Quotient.mk _ b', rfl⟩
end PositivityTheory.Xgn.ModelPushforward
