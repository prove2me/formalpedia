-- Prove2me | solution 1 for GlobalTheory.T.thetaLift_constantTerm_compatibleWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:42:32.109373+00:00
-- url     : https://prove2.me/submissions/f0565b94-f328-4f68-afdb-2afd8a845131

import Mathlib
import Definitions.hex_f9.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftConstantTermCompatibleWeil
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_ac.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftConstantTermCompatibleWeilStatement
import Theorems.hex_30.hex_b6.Thm_GlobalTheory_TowerCT_towerConstTermOfCompatible_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.TowerConstTermOfCompatible D := by
  first | exact @GlobalTheory.TowerCT.towerConstTermOfCompatible_holds | exact GlobalTheory.TowerCT.towerConstTermOfCompatible_holds | (intros; apply GlobalTheory.TowerCT.towerConstTermOfCompatible_holds <;> assumption)
end _root_.GlobalTheory.T
