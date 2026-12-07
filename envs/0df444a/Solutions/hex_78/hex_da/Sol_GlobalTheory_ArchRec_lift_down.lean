-- Prove2me | solution 1 for GlobalTheory.ArchRec.lift_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:44:58.41667+00:00
-- url     : https://prove2.me/submissions/1f78907a-684a-48da-aa60-3c07b0b1b577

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
import Theorems.hex_87.hex_9e.Thm_GlobalTheory_ArchRec_isGK_fock
import Theorems.hex_0b.hex_b9.Thm_GlobalTheory_ArchRec_discreteSeries_harishChandraModule_admissible
import Theorems.hex_7e.hex_cd.Thm_GlobalTheory_ArchRec_CJoint_symm
import Theorems.hex_65.hex_06.Thm_GlobalTheory_ArchRec_rank_pos
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_65.hex_9d.Thm_GlobalTheory_FockHol_CoeffDiff_fock
import Theorems.hex_fd.hex_12.Thm_GlobalTheory_ForcedWeights_be
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_bc.hex_0c.Thm_GlobalTheory_InducedPBW_pbw_induced
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_26.hex_68.Thm_GlobalTheory_SphJet_lowest_type_positive_and_decays
import Theorems.hex_77.hex_0d.Thm_GlobalTheory_T_discreteSeries_integrableCoefficient_projector
import Theorems.hex_73.hex_f6.Thm_GlobalTheory_T_fockJointHarmonic_vectors_iff_polynomials
import Theorems.hex_00.hex_09.Thm_GlobalTheory_T_fockVectors_matrixCoefficients_eq_fockRepresentation
import Theorems.hex_f2.hex_e5.Thm_GlobalTheory_T_polarCoordinates_unitaryPQ_doubleCover
import Theorems.hex_a1.hex_b9.Thm_GlobalTheory_T_thetaCorrespondenceTensorLaw_both_orders_of_covers
import Theorems.hex_16.hex_93.Thm_GlobalTheory_T_thetaCorrespondence_models_of_covers_realPlace
import Theorems.hex_8e.hex_e1.Thm_GlobalTheory_T_thetaCorrespondence_pairingLaw_of_tensorLaw
import Theorems.hex_37.hex_6e.Thm_GlobalTheory_T_zetaIntegral_model_of_cover
import Theorems.hex_49.hex_46.Thm_GlobalTheory_TensorHW_highestWeight_tensor
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
variable {X : ProvA} {V W : HSp D} {S S' : D.what₂.Tau → SPar} {M : DSModel V S} {N : DSModel W S'} {τ : D.what₂.Tau}
  {ι Z : Type} {A : Mn V.rank → (Z → ℂ) → (Z → ℂ)} {B : Mn W.rank → (Z → ℂ) → (Z → ℂ)} {pt : MvPolynomial ι ℂ → (Z → ℂ)}
  {IP : ((Z → ℂ) → (Z → ℂ) → ℂ) → Prop} {t : ℕ} {al be ga de : List ℚ} {c c' : ℚ} {b b' : Bool}
  {e : Ix (al.length + be.length) (ga.length + de.length) ≃ Fin V.rank}
  {e' : Ix (al.length + de.length + t) (ga.length + be.length) ≃ Fin W.rank} {κ}
namespace GlobalTheory.ArchRec
theorem _root_.solution (h : Good D X) (h1 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFirst X) (h3 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisUpDownLine X)
    (hd : Formalism.MainNotions.SchurIrreducible.DataAR t al be ga de) {u u'} (hm : ∃ m : ℤ, (m : ℚ) = 2 * c)
    (hM : KTie (X.ds _ _ (lamA al be ga de)) M τ (lamA al be ga de) c b false e u)
    (hN : KTie (X.ds _ _ (lamA' t al be ga de)) N τ (lamA' t al be ga de) c' b' true e' u')
    (hR : Reads (gramAt D V τ) (gramAt D W τ) A B pt IP (phiFr (M.fr τ) b e) (phiFr (N.fr τ) b' e') c c' κ) :
    LiftLaw N τ B pt M A ∧ ∀ ip, IP ip → ZetaLaw N τ B pt M A ip := by
  have hJ := GlobalTheory.T.fockJointHarmonic_vectors_iff_polynomials _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN hM hR.s₂ hR.s₁ hR.gr
  obtain ⟨hU, hD, hLn⟩ := h3.1 t al be ga de hd
  have hT := (GlobalTheory.T.thetaCorrespondenceTensorLaw_both_orders_of_covers X _ _ _ _ _ _ (h1.1 t al be ga de hd) hU hD hLn).2
  have hPL := GlobalTheory.T.thetaCorrespondence_pairingLaw_of_tensorLaw _ _ _ _ _ _ _ _ _ _ _ _ _ (isGK_fock _ _ _ _).2 (isGK_fock _ _ _ _).1 (discreteSeries_harishChandraModule_admissible h.hc (rank_pos hd.1).2 _)
    (h.ds _ _ _ hN.par).1 hT
  refine ⟨GlobalTheory.T.thetaCorrespondence_models_of_covers_realPlace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN hM hR.s₂ hR.s₁ hJ hPL, fun ip hip => ?_⟩
  obtain ⟨m, hm⟩ := hm
  obtain ⟨K, Θ, hF, hL1, -⟩ := hR.l2 ip hip
  have hC : Coef (X.fock _ _ _ _) A pt ip κ (phiFr (M.fr τ) b e) m K := GlobalTheory.T.fockVectors_matrixCoefficients_eq_fockRepresentation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rank_pos hd.1).1 (M.fr_unit τ) (M.fr_gram τ) hM.ord.1 hm hR.s₁ hL1 hF
  refine GlobalTheory.T.zetaIntegral_model_of_cover _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h1.1 t al be ga de hd) ?_ hM hN.ord.1 hm hC fun Φ hΦ => ((hJ Φ).1 hΦ).symm
  intro v hv
  obtain ⟨-, -, hgap⟩ := hd.2
  have hq7 : Formalism.MainNotions.SchurIrreducible.admQ7 := GlobalTheory.TensorHW.highestWeight_tensor
  have hds2 := GlobalTheory.SphJet.lowest_type_positive_and_decays X h.ds h.hc hq7 GlobalTheory.InducedPBW.pbw_induced
  have hds3 := GlobalTheory.T.discreteSeries_integrableCoefficient_projector X hds2 (GlobalTheory.T.polarCoordinates_unitaryPQ_doubleCover X)
  refine (hds3 _ _ _ hM.par _ hgap ?_ v hv).1
  unfold Formalism.MainNotions.SchurIrreducible.rangeOfSeventhSum
  rw [show al.length + be.length + (ga.length + de.length) = al.length + be.length + ga.length + de.length by omega]
end GlobalTheory.ArchRec
