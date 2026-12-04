-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_siegel_parabolic_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:26:41.390532+00:00
-- url     : https://prove2.me/submissions/9c91041b-d21d-4576-8ef9-c7dd36b6899c

import Mathlib
import Definitions.hex_19.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSiegelParabolicInvariance
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_fe.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSiegelParabolicInvarianceStatement
import Theorems.hex_97.hex_0a.Thm_GlobalTheory_CompanionTheory_EisCellsPInv_pInv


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
theorem _root_.solution : PositivityTheory.GramSchwartzFunctions.EC.PInv := by
  first | exact @GlobalTheory.CompanionTheory.EisCellsPInv.pInv | exact GlobalTheory.CompanionTheory.EisCellsPInv.pInv | (intros; apply GlobalTheory.CompanionTheory.EisCellsPInv.pInv <;> assumption)
end _root_.GlobalTheory.T
