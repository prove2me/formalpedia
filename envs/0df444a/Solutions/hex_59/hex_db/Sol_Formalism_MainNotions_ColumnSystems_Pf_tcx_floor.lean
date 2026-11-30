-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tcx_floor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:50:43.934243+00:00
-- url     : https://prove2.me/submissions/1826a8ef-f0a0-44c1-8769-32f543a17909

import Definitions.hex_77.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCNumDef
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_00.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCXNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {x y : ℝ} {z : ℤ} (h : x + z ≤ y) : ⌊x⌋ + z ≤ ⌊y⌋ := by
  apply Int.le_floor.2
  push_cast
  linarith [Int.floor_le x]
end Formalism.MainNotions.ColumnSystems.Pf
