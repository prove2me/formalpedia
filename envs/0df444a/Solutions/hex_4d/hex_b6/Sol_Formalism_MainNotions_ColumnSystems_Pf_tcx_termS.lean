-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tcx_termS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:47:02.399769+00:00
-- url     : https://prove2.me/submissions/642f6aa6-eb16-466b-9527-58a884f5decd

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
theorem _root_.solution {A A' w w' g g' K q : ℕ} (hA : A ≤ A' + K) (hw : w' ≤ w + (K + q)) (hg : g' ≤ g + (K + q)) :
    ((A : ℤ) - ((w + g : ℕ) : ℤ)) - ((A' : ℤ) - ((w' + g' : ℕ) : ℤ)) ≤ ((3 * K + 2 * q : ℕ) : ℤ) := by
  push_cast
  omega
end Formalism.MainNotions.ColumnSystems.Pf
