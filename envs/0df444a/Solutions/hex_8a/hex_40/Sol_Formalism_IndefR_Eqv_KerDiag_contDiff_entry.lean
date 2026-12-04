-- Prove2me | solution 1 for Formalism.IndefR.Eqv.KerDiag.contDiff_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:56:57.287543+00:00
-- url     : https://prove2.me/submissions/18e16c7f-e109-4cee-b2b0-a89558f2db38

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Metric Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace Formalism.IndefR.Eqv.KerDiag
theorem _root_.solution (i j : Fin n) : ContDiff ℝ ∞ (fun m : Matrix (Fin n) (Fin n) ℂ => m i j) := by
  fun_prop
end Formalism.IndefR.Eqv.KerDiag
