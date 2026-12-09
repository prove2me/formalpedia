-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:42:00.387798+00:00
-- url     : https://prove2.me/submissions/33e041b4-125a-4498-bfd6-d916420e7f73

import Mathlib
import Definitions.hex_64.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinVanishing
import Definitions.hex_cf.hex_52.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_HeisSch
import Definitions.hex_a4.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinVanishingStatement
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_CompanionTheory_EisZero_zero
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_fe.hex_f4.Thm_GlobalTheory_SchwartzMaj_HasMaj_zero
import Theorems.hex_1c.hex_7d.Thm_GlobalTheory_SchwartzPure_zero
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.GramSchwartzFunctions.EC.Zero := by
  first | exact @GlobalTheory.CompanionTheory.EisZero.zero | exact GlobalTheory.CompanionTheory.EisZero.zero | (intros; apply GlobalTheory.CompanionTheory.EisZero.zero <;> assumption)
end _root_.GlobalTheory.T
