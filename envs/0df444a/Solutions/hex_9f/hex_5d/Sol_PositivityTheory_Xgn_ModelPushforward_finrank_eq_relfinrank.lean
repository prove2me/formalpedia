-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.finrank_eq_relfinrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:40:22.44813+00:00
-- url     : https://prove2.me/submissions/65ecda48-712f-45aa-a320-6adc4190ae0e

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
import Theorems.hex_9b.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_finrank_eq_beef6e4ea699
import Theorems.hex_34.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isFractionRing_of_div_9823530e3be1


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
namespace PositivityTheory.Xgn.ModelPushforward
theorem _root_.solution {A B L : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Field L] (ρ : B →+* L) (hρ : Function.Injective ρ)
    (hinj : Function.Injective (algebraMap A B)) {K₀ E : Subfield L} (hKE : K₀ ≤ E)
    (hA : ∀ a, ρ (algebraMap A B a) ∈ K₀) (hB : ∀ b, ρ b ∈ E)
    (fracA : ∀ x ∈ K₀, ∃ a a', x = ρ (algebraMap A B a) / ρ (algebraMap A B a'))
    (fracB : ∀ x ∈ E, ∃ b b', x = ρ b / ρ b') :
    Module.finrank A B = K₀.relfinrank E := by
  rw [Subfield.relfinrank_eq_finrank_of_le hKE]
  set Lf := Subfield.extendScalars hKE
  let _ : Algebra A K₀ := ((ρ.comp (algebraMap A B)).codRestrict K₀ hA).toAlgebra
  let _ : Algebra B Lf := (ρ.codRestrict Lf (fun b => hB b)).toAlgebra
  let _ : Algebra A Lf := ((algebraMap B Lf).comp (algebraMap A B)).toAlgebra
  have _ : IsScalarTower A B Lf := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower A K₀ Lf := IsScalarTower.of_algebraMap_eq (fun a => Subtype.ext rfl)
  have _ : IsFractionRing A K₀ := by
    refine GroundTheory.Heights₂.Heights.FieldNumbers.isFractionRing_of_div
      (fun a b h => hinj (hρ (congrArg Subtype.val h :))) ?_
    rintro ⟨x, hx⟩
    obtain ⟨a, a', rfl⟩ := fracA x hx
    exact ⟨a, a', Subtype.ext rfl⟩
  have _ : IsFractionRing B Lf := by
    refine GroundTheory.Heights₂.Heights.FieldNumbers.isFractionRing_of_div
      (fun a b h => hρ (congrArg Subtype.val h :)) ?_
    rintro ⟨x, hx⟩
    obtain ⟨a, a', rfl⟩ := fracB x hx
    exact ⟨a, a', Subtype.ext rfl⟩
  exact (IsFractionRing.finrank_eq A K₀ B Lf).symm
end PositivityTheory.Xgn.ModelPushforward
