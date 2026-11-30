-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.dimPol_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:19:43.858109+00:00
-- url     : https://prove2.me/submissions/a4496996-8869-4637-9fca-3b85e477a4a3

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (m A : ℕ) : 0 < dimPol m A := Nat.choose_pos (Nat.le_add_left _ _)
end Formalism.MainNotions.flipOneThree.Pf
