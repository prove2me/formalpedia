-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.Setup.integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:41:38.185887+00:00
-- url     : https://prove2.me/submissions/f994d992-a6d7-4b62-b6f2-d1d1466cf180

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
import Theorems.hex_17.hex_be.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_prime
import Theorems.hex_98.hex_4f.Thm_PositivityTheory_Xgn_ModelPushforward_isIntegral_of_valuation
import Theorems.hex_c3.hex_b9.Thm_PositivityTheory_Xgn_ModelPushforward_le_of_forms
import Theorems.hex_33.hex_25.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_exists_centre
import Theorems.hex_e9.hex_46.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_proj
import Theorems.hex_d6.hex_80.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_powMonomial_71414389f897
import Theorems.hex_f7.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_powMonomial_not_mem_390e62bd3aa2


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
variable {R : Type} [CommRing R] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {L : Type} [Field L]
  {φ : MRing ι R →+* L} {𝒲 : Set (Ideal (MRing ι R))} {P : Ideal (MRing ι R)}
variable {K₀ : Type} [Fintype K₀] [DecidableEq K₀] {ι₀ : K₀ → Type} [∀ k, Fintype (ι₀ k)]
variable {r : MRing ι₀ R →+* MRing ι R}
omit [∀ k, Fintype (ι₀ k)]
namespace PositivityTheory.Xgn.ModelPushforward
namespace Setup
theorem _root_.solution (S : Setup φ P 𝒲) (hr : Proj r) {W : Ideal (MRing ι₀ R)}
    (hW : IsMultiProjPrime W) (hPW : P.comap r ≤ W) (hfib : ∀ W' ∈ 𝒲, W'.comap r ∈ ({W} : Set _))
    (hy : ∀ y, IsMultiProjPrime y → P ≤ y → y.comap r ≤ W → y = P ∨ y ∈ 𝒲) :
    letI := inclAlg (hr.loc_le (φ := φ) hfib)
    Algebra.IsIntegral (loc (φ.comp r) {W}) (loc φ 𝒲) := by
  refine isIntegral_of_valuation _ fun V hV => ?_
  have S₀ := S.proj hr hW hPW
  obtain ⟨τ, hτ⟩ := hr.hom
  obtain ⟨y, hmp, hPy, hcen⟩ := S.exists_centre V fun a => by
    rw [← hr.map_C]
    exact hV (rep_C (φ := φ.comp r) S₀.prime a).mem
  have hy₀ := hr.comap y hmp
  have hle : y.comap r ≤ W := by
    refine le_of_forms hy₀.multiHomog fun F b hF hFy => ?_
    by_contra hFW
    obtain ⟨i, hi⟩ := powMonomial_not_mem hy₀.isPrime hy₀.relevant b
    have hm := isMultiHomog_powMonomial (R := R) b i
    have hF0 : φ (r F) ≠ 0 := S₀.ne (Set.mem_singleton W) hF hFW
    have hm0 : φ (r (powMonomial b i)) ≠ 0 := fun h => hi (hPy ((S.ker _ _ (hτ _ _ hm)).mp h))
    have h1 : φ (r (powMonomial b i)) / φ (r F) ∈ V :=
      hV (Rep.mem (φ := φ.comp r) (F := powMonomial b i) (G := F)
        ⟨⟨b, hm, hF⟩, hF0, fun _ h => h ▸ hFW, rfl⟩)
    have h2 := (hcen _ _ _ (hτ _ _ hF) (hτ _ _ hm) hi).2.mp hFy
    rw [ValuationSubring.mem_nonunits_iff] at h2
    have h3 := (V.valuation_le_one_iff _).mpr h1
    have h4 := mul_lt_one_of_lt_of_le h2 h3
    rw [← map_mul, div_mul_div_cancel₀ hm0, div_self hF0, map_one] at h4
    exact lt_irrefl _ h4
  intro z hz
  obtain ⟨F, G, h⟩ := (mem_loc S.prime).mp hz
  obtain ⟨b, hF, hG⟩ := h.hom
  rw [h.eq]
  refine (hcen F G b hF hG ?_).1
  rcases hy y hmp hPy hle with rfl | h'
  · exact fun hm => h.ne ((S.ker G b hG).mpr hm)
  · exact h.avoid y h'
end Setup
end PositivityTheory.Xgn.ModelPushforward
