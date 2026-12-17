-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rig.CuspidalConjugateSelfDual.isAbsPow_muT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:45.445914+00:00
-- url     : https://prove2.me/submissions/5ab28c3c-56cc-4083-b258-7d1c91bdaa0b

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_ThetaOfCsdR
import Definitions.hex_bb.hex_4c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_AllPlaceRigidityResidual
import Definitions.hex_1b.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PInfAsc
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_93.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfinitesimalCharacterConjugateStatement
import Definitions.hex_f4.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantHermitianFormStatement
import Definitions.hex_77.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightHaarMeasureStatement
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_89.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfNodupSumMultisetOfEq
import Definitions.hex_6c.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LRCuspCsd
import Theorems.hex_e4.hex_4a.Thm_GlobalTheory_HeckeGal_Model_absPow_isAbsPow
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_3e.hex_4c.Thm_PositivityTheory_Rg_Rs_InfinitesimalCharacterAscent_spehExp_rev
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rig
open PositivityTheory.Rg.BcB.F.Rig.CuspidalConjugateSelfDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
omit [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Rig.CuspidalConjugateSelfDual
theorem _root_.solution (d : ℕ) (k : Fin d) : (muT E d k).IsAbsPow (spehExp d k) := by
  have e : -spehExp d k.rev = spehExp d k := by rw [InfinitesimalCharacterAscent.spehExp_rev, neg_neg]
  show (GlobalTheory.HeckeGal.Model.absPow E (-spehExp d k.rev)).IsAbsPow (spehExp d k)
  rw [e]
  exact GlobalTheory.HeckeGal.Model.absPow_isAbsPow E _
end PositivityTheory.Rg.BcB.F.Rig.CuspidalConjugateSelfDual
