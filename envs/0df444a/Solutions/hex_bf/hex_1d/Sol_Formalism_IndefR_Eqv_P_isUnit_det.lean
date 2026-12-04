-- Prove2me | solution 1 for Formalism.IndefR.Eqv.P_isUnit_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:12:24.375574+00:00
-- url     : https://prove2.me/submissions/05aa3eb7-d14d-4485-9ab8-0eb2bc12bef0

import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_af.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasBrg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (fr : UI.Frames D V)
namespace Formalism.IndefR.Eqv
theorem _root_.solution (v : InfinitePlace D.host.F) : IsUnit (fr.P v).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (fr.unit v)
end Formalism.IndefR.Eqv
