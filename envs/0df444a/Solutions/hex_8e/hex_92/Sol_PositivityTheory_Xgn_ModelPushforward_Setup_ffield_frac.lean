-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.Setup.ffield_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:31:16.328126+00:00
-- url     : https://prove2.me/submissions/95db0189-08fb-4db3-8c59-aaeeabf20920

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
import Theorems.hex_25.hex_5d.Thm_PositivityTheory_Xgn_ModelPushforward_mem_ffield
import Theorems.hex_5c.hex_2d.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_clear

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
omit [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgn.ModelPushforward
namespace Setup
theorem _root_.solution (S : Setup φ P 𝒲) (x : L) (hx : x ∈ ffield φ) :
    ∃ a ∈ loc φ 𝒲, ∃ a' ∈ loc φ 𝒲, x = a / a' := by
  obtain ⟨F, G, hr⟩ := mem_ffield.mp hx
  obtain ⟨b, hF, hG⟩ := hr.hom
  obtain ⟨u, H, hu, ⟨e, hue⟩, hc⟩ := S.clear b S.mp
  refine ⟨_, (hc F hF).mem, _, (hc G hG).mem, ?_⟩
  have hu0 : φ u ≠ 0 := fun h => hu ((S.ker u e hue).mp h)
  rw [hr.eq, div_div_div_cancel_right₀ (hc F hF).ne, map_mul, map_mul, mul_div_mul_right _ _ hu0]
end Setup
end PositivityTheory.Xgn.ModelPushforward
