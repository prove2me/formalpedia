-- Prove2me | solution 1 for Formalism.IndefR.Eqv.continuous_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:19:43.83515+00:00
-- url     : https://prove2.me/submissions/95408ae1-ca22-4e71-ab04-5c3c323ac16f

import Definitions.hex_3a.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHSmulRight
import Definitions.hex_9a.hex_af.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSympl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
namespace Formalism.IndefR.Eqv
theorem _root_.solution : Continuous (Algebra.trace (AF D.host.F) (AE D)) :=
  IsModuleTopology.continuous_of_linearMap (Algebra.trace (AF D.host.F) (AE D))
end Formalism.IndefR.Eqv
