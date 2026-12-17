-- Prove2me | solution 1 for GlobalTheory.SeeSaw.placeLaws_finiteIntegrals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:45:14.749662+00:00
-- url     : https://prove2.me/submissions/4af0ee41-429f-4df5-add9-bca82d1156bc

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepEqTwoThetaColumnLiftsStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_e2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftPeriodRankZeroFubiniCompactQuotient
import Definitions.hex_9f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawThetaIdentityStatement
import Definitions.hex_24.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutesStatement
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocallyFiniteOfTupleConditionsStatement
import Definitions.hex_dc.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsDoubleLiftPeriodValueStatement
import Definitions.hex_72.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawFiniteIntegralsDoubleStepValueStatement
import Definitions.hex_15.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawPlaceLawsGiveFiniteIntegralLaws
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_3a.hex_e8.Thm_GlobalTheory_T_doubleStep_eq_two_thetaColumnLifts
import Theorems.hex_28.hex_60.Thm_GlobalTheory_T_flatThetaMaps_converge_thetaFunctions
import Theorems.hex_7e.hex_05.Thm_GlobalTheory_T_lastSeeSaw_thetaIdentity
import Theorems.hex_2f.hex_05.Thm_GlobalTheory_T_locally_finite_of_tuple_conditions
import Theorems.hex_64.hex_44.Thm_GlobalTheory_T_seeSawLastTwoSteps_doubleLiftPeriod_value
import Theorems.hex_f0.hex_59.Thm_GlobalTheory_T_seeSawWeilBiAction_commutes
import Theorems.hex_1c.hex_f1.Thm_GlobalTheory_T_seeSaw_finiteIntegrals_doubleStep_value
import Theorems.hex_69.hex_7a.Thm_GlobalTheory_Unf_LastSteps_lastLaw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw
namespace GlobalTheory.SeeSaw
theorem _root_.solution : ∀ (D : D7) (c : Comm D) (v : VCom c) (𝒯 : Type) (t : 𝒯 → Tup c)
    (w : ∀ s, VTup (t s)), c.Is → c.VolLast → v.Is → (∀ s, (t s).Is) → (∀ s, PlaceLaws v (w s)) →
    (∀ s, (t s).LocFin) ∧ ValX t ∧ ValLastX t := by
  intro D c v 𝒯 t w hc hvl hv ht hp
  refine ⟨fun s => ?_, ?_, ?_⟩
  · exact GlobalTheory.T.locally_finite_of_tuple_conditions D c v (t s) (w s) hc hv (ht s) (hp s).form (hp s).off (hp s).gs (hp s).qfin
  · exact GlobalTheory.T.seeSaw_finiteIntegrals_doubleStep_value D c v 𝒯 t w hc hv ht hp (GlobalTheory.T.doubleStep_eq_two_thetaColumnLifts D) (GlobalTheory.T.flatThetaMaps_converge_thetaFunctions D) (GlobalTheory.T.seeSawWeilBiAction_commutes D)
  · exact GlobalTheory.T.seeSawLastTwoSteps_doubleLiftPeriod_value D c v 𝒯 t w hc hvl hv ht hp (GlobalTheory.Unf.LastSteps.lastLaw D) (GlobalTheory.T.lastSeeSaw_thetaIdentity D)
      (GlobalTheory.T.flatThetaMaps_converge_thetaFunctions D) (GlobalTheory.T.seeSawWeilBiAction_commutes D)
end GlobalTheory.SeeSaw
