-- Prove2me | solution 1 for GlobalTheory.SeeSaw.mainX_of_lawsX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:19:53.060607+00:00
-- url     : https://prove2.me/submissions/adfd68d6-d1f8-40ff-9b3a-099af8557941

import Mathlib
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLastX
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumDescendsToWittCore
import Definitions.hex_dc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmZeroRat
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSumHolds
import Definitions.hex_37.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RapidValOfCuspRapidDecay
import Definitions.hex_fd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevOfMem
import Definitions.hex_6b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MainXOfStepXLastX
import Definitions.hex_1d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodDoubleStepUnfoldingOfDescentStatement
import Definitions.hex_24.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutesStatement
import Definitions.hex_ac.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CentralEigenThetaIsFockVectorBoundedDegreeStatement
import Definitions.hex_64.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsTransportLinearRelationsStatement
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawDoubleStepLinearRelationsPeriodsStatement
import Definitions.hex_f6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawDoubleLiftCombinationOfLawsStatement
import Definitions.hex_d7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawTransportRelationsOfFamilyLaws
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_fc.hex_5b.Thm_GlobalTheory_Desc_weil_data_descend
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_ff.hex_e2.Thm_GlobalTheory_SeeSaw_LiftSumProof_liftSum
import Theorems.hex_40.hex_0a.Thm_GlobalTheory_SeeSaw_mainX_of_stepX_lastX
import Theorems.hex_ca.hex_20.Thm_GlobalTheory_SeeSaw_perSum_all
import Theorems.hex_e4.hex_0a.Thm_GlobalTheory_SeeSaw_rapidVal_of_cuspRapidDecay
import Theorems.hex_c7.hex_ac.Thm_GlobalTheory_T_besselPeriod_double_step_unfolding_of_descent
import Theorems.hex_10.hex_ba.Thm_GlobalTheory_T_centralEigenTheta_isFockVector_bounded_degree
import Theorems.hex_9f.hex_8d.Thm_GlobalTheory_T_seeSawDoubleLiftCombination_of_laws
import Theorems.hex_f0.hex_59.Thm_GlobalTheory_T_seeSawWeilBiAction_commutes
import Theorems.hex_dd.hex_b4.Thm_GlobalTheory_T_seeSaw_doubleStep_linearRelations_periods
import Theorems.hex_26.hex_b4.Thm_GlobalTheory_T_seeSaw_lastTwoSteps_transport_linear_relations
import Theorems.hex_2b.hex_12.Thm_GlobalTheory_ValMoveProof_valMove
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw
namespace GlobalTheory.SeeSaw
theorem _root_.solution (hR : GlobalTheory.Published.CuspRapidDecay) (hH : GlobalTheory.Published.HarishChandraModules) :
    ∀ (D : D7) (c : Comm D) (𝒯 : Type) (t : 𝒯 → Tup c), LawsX t → MainX t := by
  intro D c 𝒯 t L
  have hTwo : TwoX t :=
    GlobalTheory.T.seeSawDoubleLiftCombination_of_laws D c 𝒯 t (GlobalTheory.T.seeSawWeilBiAction_commutes D) (GlobalTheory.T.centralEigenTheta_isFockVector_bounded_degree D) (GlobalTheory.SeeSaw.LiftSumProof.liftSum D)
      L.com L.tup L.real L.ker L.rd
  have hRap : RapidVal D := GlobalTheory.SeeSaw.rapidVal_of_cuspRapidDecay hR D
  have hStep : StepX t :=
    GlobalTheory.T.seeSaw_doubleStep_linearRelations_periods hH D c 𝒯 t (GlobalTheory.T.besselPeriod_double_step_unfolding_of_descent D (GlobalTheory.Desc.weil_data_descend D)) hRap
      (GlobalTheory.ValMoveProof.valMove D) (GlobalTheory.SeeSaw.perSum_all D) L.com L.tup L.loc L.val hTwo L.rd
  have hLast : LastX t :=
    GlobalTheory.T.seeSaw_lastTwoSteps_transport_linear_relations hH D c 𝒯 t hRap L.com L.tup L.last hTwo L.per L.rd
  exact GlobalTheory.SeeSaw.mainX_of_stepX_lastX D c 𝒯 t L.tup hStep hLast
end GlobalTheory.SeeSaw
