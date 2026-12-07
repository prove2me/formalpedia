-- Prove2me | solution 1 for GlobalTheory.ArchRec.exists_ktie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:14:04.022265+00:00
-- url     : https://prove2.me/submissions/4415777b-58e1-4685-bb33-93e66d04b1c1

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealPlaceThetaObjectsTheoremARPartsStatement
import Definitions.hex_08.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaModelsAreCoverDiscreteSeriesOfHarishChandraStatement
import Definitions.hex_ad.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniformRealThetaIntertwinerChainStepStatement
import Definitions.hex_c2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjectorStatement
import Definitions.hex_69.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestTypePositiveAndDecays
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarCoordinatesUnitaryPQDoubleCoverStatement
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationInjective
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetry
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
import Definitions.hex_dc.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAdaptedBasisUnitarySubstitutionStatement
import Definitions.hex_cd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoGradedIsometryStatement
import Definitions.hex_16.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAtOneRealPlaceOverVacuumStatement
import Definitions.hex_93.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperatorsStatement
import Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsRealPlaceActAsFockPolynomialsStatement
import Definitions.hex_f0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceGroupsActUnitarilyWeaklyOnThetaStatement
import Definitions.hex_2a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSignCompatibleNumberingDecreasingEnumeratiStatement
import Definitions.hex_e0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelParamShiftedWeightOfCoverDiscStatement
import Definitions.hex_38.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKFiniteIsometryDiscreteSeriesModelDetCoverStatement
import Definitions.hex_fc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelIsometryUnitHighestVectorIffStatement
import Definitions.hex_06.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceModelsOfCoversRealPlaceStatement
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockJointHarmonicVectorsIffPolynomialsStatement
import Definitions.hex_1b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondencePairingLawOfTensorLawStatement
import Definitions.hex_d7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceTensorLawBothOrdersOfCoversStatement
import Definitions.hex_84.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIntegralModelOfCoverStatement
import Definitions.hex_84.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsMatrixCoefficientsEqFockRepresentatioStatement
import Definitions.hex_f1.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignCompatibleNumberingOfWittTowerLowerStatement
import Definitions.hex_01.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplittingHeckeCharExistsArchimedeanExponentStatement
import Definitions.hex_a6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoThetaMapModelsOfNoPairingCoversStatement
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantThetaPairingOfNoTensorIntertwinerStatement
import Definitions.hex_fa.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoThetaTensorIntertwinerLowerTowerMembersStatement
import Definitions.hex_4d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaChainStepCentredBlockParametersStatement
import Definitions.hex_b4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteSourcePairCentredBlockParametersStatement
import Definitions.hex_39.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinersProportionalOfHarishChandraStatement
import Definitions.hex_f9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFockMapExistsOfDiscreteSeriesStatement
import Definitions.hex_a8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSumWordCombinationCoefficientsLeStatement
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFockMapHarmonicOfDiscreteSeriesStatement
import Definitions.hex_bc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesHarishChandraModuleAdmissible
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5d.hex_ea.Thm_GlobalTheory_Chain_RealLineKFin_kfin
import Theorems.hex_25.hex_09.Thm_GlobalTheory_InfAdeleCM_bijective
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_IsSymplecticBasis_bijective
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_f8.hex_ce.Thm_GlobalTheory_T_discreteSeriesModelIsometry_unit_highestVector_iff
import Theorems.hex_1b.hex_fe.Thm_GlobalTheory_T_discreteSeriesModelParamShiftedWeight_of_coverDiscreteSeries
import Theorems.hex_5f.hex_ec.Thm_GlobalTheory_T_exists_kFiniteIsometry_discreteSeriesModel_detCover
import Theorems.hex_2e.hex_cb.Thm_GlobalTheory_T_exists_signCompatible_numbering_decreasing_enumeration
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ArchRec
variable {D : D7}
namespace GlobalTheory.ArchRec
theorem _root_.solution {X : ProvA} (h : Good D X) {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)
    {p q : ℕ} {l₁ l₂ : List ℚ} {c : ℚ} (br cj : Bool) (hn : 1 ≤ p + q) (h₁ : l₁.length = p) (h₂ : l₂.length = q)
    (hp : IsParam (ofBlocks l₁ l₂ : Ix p q → ℚ)) (hS : S τ = parOf br cj l₁ l₂ c) :
    (∃ m : ℤ, (m : ℚ) = 2 * c) ∧
      ∃ e u, KTie (X.ds p q (ofBlocks l₁ l₂)) M τ (ofBlocks l₁ l₂) c br cj e u := by
  have hpar := h.par p q _ hp
  have hfin := (h.ds p q _ hp).1
  obtain ⟨e, he⟩ := GlobalTheory.T.exists_signCompatible_numbering_decreasing_enumeration V.rank p q l₁ l₂ c br cj (M.ε τ) (M.lam τ) h₁ h₂ hp (by rw [← hS]; exact M.enum τ)
  obtain ⟨m, hm, U, hU⟩ : ∃ m : ℤ, (m : ℚ) = 2 * c ∧ ∃ U, Comparison₂ (X.ds p q (ofBlocks l₁ l₂)) M τ br cj e m U := by
    cases br <;> cases cj
    · obtain ⟨m, hm, hU⟩ := GlobalTheory.T.discreteSeriesModelParamShiftedWeight_of_coverDiscreteSeries D h.br X V S M τ p q l₁ l₂ c hn h₁ h₂ hp hpar (by rw [hS]; rfl)
      exact ⟨m, hm, hU e he.1 false⟩
    · obtain ⟨-, m, hm, hU⟩ := h.br.2 X V S M τ p q l₁ l₂ c ⟨hn, h₁, h₂, hp, hpar, by rw [hS]; rfl⟩
      obtain ⟨U, hU⟩ := hU e he.1
      exact ⟨m, hm, U, fun x y => U.map_add x y, fun z x => U.map_smulₛₗ z x, U.bijective, fun x => U.norm_map x,
        hU.grp, hU.kfin⟩
    · obtain ⟨-, m, hm, hU⟩ := h.br.1 X V S M τ p q l₁ l₂ c ⟨hn, h₁, h₂, hp, hpar, by rw [hS]; rfl⟩
      obtain ⟨U, hU⟩ := hU e he.1
      exact ⟨m, hm, U, fun x y => U.map_add x y, fun z x => U.map_smul z x, U.bijective, fun x => U.norm_map x,
        hU.grp, hU.kfin⟩
    · obtain ⟨m, hm, hU⟩ := GlobalTheory.T.discreteSeriesModelParamShiftedWeight_of_coverDiscreteSeries D h.br X V S M τ p q l₁ l₂ c hn h₁ h₂ hp hpar (by rw [hS]; rfl)
      exact ⟨m, hm, hU e he.1 true⟩
  have hhi := GlobalTheory.T.discreteSeriesModelIsometry_unit_highestVector_iff D V S M τ p q _ (X.ds p q (ofBlocks l₁ l₂)) _ c br cj e m U hp he hm hU hfin
  obtain ⟨u, hu⟩ := GlobalTheory.T.exists_kFiniteIsometry_discreteSeriesModel_detCover D V S M τ p q _ (X.ds p q (ofBlocks l₁ l₂)) _ c br cj e m U hp he hm hU hhi
  exact ⟨⟨m, hm⟩, e, u, hu⟩
end GlobalTheory.ArchRec
