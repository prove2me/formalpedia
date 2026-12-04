-- Prove2me | solution 1 for GlobalTheory.RealPlaceTheta.exists_record_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:32:15.708812+00:00
-- url     : https://prove2.me/submissions/ca815f3c-5a45-4219-999c-bd0e8733adac

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_a5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceStdParamIsParam
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_3d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockStructure
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationInjective
import Definitions.hex_69.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestTypePositiveAndDecays
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarCoordinatesUnitaryPQDoubleCoverStatement
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoIntertwinerSmallerFockToDiscreteSeriesStatement
import Definitions.hex_48.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceFockDsUniquenessStatement
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingIntegralJointHarmonicPosStatement
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSpaceContainsDiscreteSeriesTensorStatement
import Definitions.hex_36.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealPlaceThetaObjectsTheoremARParts
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_60.hex_d5.Thm_GlobalTheory_CoverDS_admissibleDiscreteSeries_of_hasParam
import Theorems.hex_90.hex_83.Thm_GlobalTheory_CoverDS_exists_hasParam
import Theorems.hex_60.hex_8d.Thm_GlobalTheory_FockAlg_fock_structure
import Theorems.hex_a4.hex_c9.Thm_GlobalTheory_FockDeg_degrees_and_adjoints
import Theorems.hex_bc.hex_0c.Thm_GlobalTheory_InducedPBW_pbw_induced
import Theorems.hex_07.hex_ee.Thm_GlobalTheory_Published_HarishChandraModules_admQ5_of_harishChandraModules
import Theorems.hex_26.hex_68.Thm_GlobalTheory_SphJet_lowest_type_positive_and_decays
import Theorems.hex_96.hex_9e.Thm_GlobalTheory_T_doublingIntegral_jointHarmonic_pos
import Theorems.hex_13.hex_c9.Thm_GlobalTheory_T_fockSpace_contains_discreteSeriesTensor
import Theorems.hex_57.hex_30.Thm_GlobalTheory_T_no_intertwiner_smaller_fock_to_discrete_series
import Theorems.hex_f2.hex_e5.Thm_GlobalTheory_T_polarCoordinates_unitaryPQ_doubleCover
import Theorems.hex_10.hex_0e.Thm_GlobalTheory_T_theta_correspondence_fock_ds_uniqueness
import Theorems.hex_49.hex_46.Thm_GlobalTheory_TensorHW_highestWeight_tensor
import Theorems.hex_9f.hex_03.Thm_GlobalTheory_exists_provA_of_forall_exists_hasParam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta
open GlobalTheory GlobalTheory.RealPlaceTheta
namespace GlobalTheory.RealPlaceTheta
theorem _root_.solution :
    GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules →
    ∃ X : ProvA, (∀ (p q : ℕ) (lam : Ix p q → ℚ), IsParam lam → HasParam (X.ds p q lam) lam) ∧
      DiscreteSeriesBlattner X ∧ admQ5 X ∧ ArchimedeanRallisFirst X ∧ ArchimedeanRallisSecond X ∧ ArchimedeanRallisUpDownLine X ∧ ArchimedeanRallisFifth X := by
  intro hDS hHC

  obtain ⟨X, hX⟩ := GlobalTheory.exists_provA_of_forall_exists_hasParam fun p q T lam hl =>
    GlobalTheory.CoverDS.exists_hasParam hDS p q T lam hl
  have hH1 : admH1 X := GlobalTheory.FockDeg.degrees_and_adjoints X
  have hH2 : admH2 X := GlobalTheory.FockAlg.fock_structure X
  have hD1 : DiscreteSeriesBlattner X := GlobalTheory.CoverDS.admissibleDiscreteSeries_of_hasParam hDS X hX
  have hQ5 : admQ5 X := GlobalTheory.Published.HarishChandraModules.admQ5_of_harishChandraModules hHC X
  have hQ6 : CoverHaarIntegration X := GlobalTheory.T.polarCoordinates_unitaryPQ_doubleCover X
  have hQ7 : admQ7 := TensorHW.highestWeight_tensor
  have hQ8 : admQ8 := GlobalTheory.InducedPBW.pbw_induced
  have hD2 : DiscreteSeriesPositivity X := GlobalTheory.SphJet.lowest_type_positive_and_decays X hD1 hQ5 hQ7 hQ8
  have hA1 : ArchimedeanRallisFirst X := GlobalTheory.T.doublingIntegral_jointHarmonic_pos X hH1 hH2 hD1 hD2 hQ5 hQ6 hQ7 hQ8
  have hA2 : ArchimedeanRallisSecond X := GlobalTheory.T.fockSpace_contains_discreteSeriesTensor X hH1 hH2 hD1 hD2 hQ5 hQ6 hQ7 hQ8 hA1
  have hA3 : ArchimedeanRallisUpDownLine X := GlobalTheory.T.theta_correspondence_fock_ds_uniqueness X hH1 hH2 hD1 hQ5 hQ7 hQ8 hA1 hA2
  have hA5 : ArchimedeanRallisFifth X := GlobalTheory.T.no_intertwiner_smaller_fock_to_discrete_series X hH1 hH2 hD1 hQ5
  exact ⟨X, hX, hD1, hQ5, hA1, hA2, hA3, hA5⟩
end GlobalTheory.RealPlaceTheta
