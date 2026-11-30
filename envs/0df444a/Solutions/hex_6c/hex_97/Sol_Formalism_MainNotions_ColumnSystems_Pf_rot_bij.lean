-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.rot_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:11:34.987305+00:00
-- url     : https://prove2.me/submissions/2860e794-0ff6-47fc-b210-40196954a3dd

import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Theorems.hex_24.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_rot_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (n : ℕ) : Function.Bijective (rot n) := Finite.injective_iff_bijective.mp (rot_inj n)
end Formalism.MainNotions.ColumnSystems.Pf
