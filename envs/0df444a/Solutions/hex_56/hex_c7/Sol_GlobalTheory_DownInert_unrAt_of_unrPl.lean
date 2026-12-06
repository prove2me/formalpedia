-- Prove2me | solution 1 for GlobalTheory.DownInert.unrAt_of_unrPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:07:42.207718+00:00
-- url     : https://prove2.me/submissions/cc860786-7674-496d-a4fb-d6029d2fe230

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_ac.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedHeckeVacuumLargerEqSmallerStatement
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeOperatorMoveAcrossInvariantBilinear
import Definitions.hex_be.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumInertPlaceStandardCayleyPairStatement
import Definitions.hex_44.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InertUnitaryCosetSymmetryHeckeEvenStatement
import Definitions.hex_91.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitarySatakeTransformEqOfBaseChangeSatakeParame
import Definitions.hex_51.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralFundamentalDomainRightTranslateInvari
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHyperspecialSubgroupAtPlaceIffLocalStabilizer
import Definitions.hex_e1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseChangeThetaLiftSatakeParameterEqAddSegmentStatement
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeTransformEqAtThetaLiftOfVacuumEqStatement
import Definitions.hex_68.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalDualPairSwapHermitianAdjoint
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsParamFunVIffIsSysParamDOfLevel
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_fb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationOfMemNotMemSq
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminedByLowTypes
import Definitions.hex_dc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsParamDefinite
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaIntegralConjCuspFormParameterTransfer
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_1a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeConjPlaceEqDualLabel
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharValueInertPlaceAndSegment
import Definitions.hex_3f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableContAut
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_2c.hex_99.Thm_GlobalTheory_IdemSupport_of_isPrimeIdem
import Theorems.hex_dd.hex_f1.Thm_GlobalTheory_LFun_EulerTie_comp_finComp
import Theorems.hex_8a.hex_a3.Thm_GlobalTheory_LFun_EulerTie_finComp_locIdele_self
import Theorems.hex_30.hex_74.Thm_GlobalTheory_LFun_EulerTie_glue_eq_locIdele
import Theorems.hex_7d.hex_b0.Thm_GlobalTheory_LFun_EulerTie_isUnitAt_iff
import Theorems.hex_bb.hex_b5.Thm_GlobalTheory_LFun_EulerTie_locIdele_int_iff
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_supported_subgroup_split_commute_primeIdempotents
import Theorems.hex_51.hex_eb.Thm_GlobalTheory_VacFixInert_inert_data
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace ComplexOrder
open GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar antiG)
open GlobalTheory.LGrp (bcParam)
open Formalism.UG (qV IsUnramInv GU KU IsInertAt Hecke SatU antiJ)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DownInert
variable {D : D7}
namespace GlobalTheory.DownInert
theorem _root_.solution {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : Formalism.DivisionValues.conjPl w = w) {χ : (AE D)ˣ →* Circle}
    (h : GlobalTheory.Hk3.UnrPl w χ) : UnrAt χ w := by
  intro x hx
  obtain ⟨e0, f0, h0⟩ := (GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents (D.sp.V 0)).2.1 w
  obtain ⟨ε, -, -, -, hpi⟩ := GlobalTheory.VacFixInert.inert_data hw
  obtain ⟨he0, hf0⟩ := hpi e0 f0 h0
  have hΦ : GlobalTheory.IdemSupport.Comp D (GlobalTheory.LFun.EulerTie.finComp D.host.F D.host.E) := by
    obtain ⟨a, b, c, d, e⟩ := (GlobalTheory.LFun.EulerTie.comp_finComp (F := D.host.F) (E := D.host.E))
    exact ⟨a, b, c, d, e⟩
  have hd := (GlobalTheory.IdemSupport.of_isPrimeIdem hΦ h0).1
  have hg := GlobalTheory.LFun.EulerTie.glue_eq_locIdele hd (GlobalTheory.LFun.EulerTie.finComp_locIdele_self (F := D.host.F) w x)
  obtain ⟨h1, h2⟩ := (GlobalTheory.LFun.EulerTie.isUnitAt_iff w x).1 hx
  have k := h e0 f0 h0 (locIdele D.host.F w x) (by
      rw [hf0, ← he0]
      linear_combination hg)
    ((GlobalTheory.LFun.EulerTie.locIdele_int_iff w x).2 h1) (by rw [← map_inv]; exact (GlobalTheory.LFun.EulerTie.locIdele_int_iff w x⁻¹).2 h2)
  show Circle.toUnits (χ (locIdele D.host.F w x)) = 1
  rw [k, map_one]
end GlobalTheory.DownInert
