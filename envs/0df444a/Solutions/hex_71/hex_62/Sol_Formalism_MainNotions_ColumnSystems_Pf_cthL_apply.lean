-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.cthL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:38:38.901524+00:00
-- url     : https://prove2.me/submissions/b01c75e5-ebdf-4ea1-ab62-8bb5a37cfaec

import Definitions.hex_19.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TopOddNeEnd
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_6c.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CthMonomial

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
open Formalism.MainNotions.G MvPolynomial
variable {K : Type} [Field K] {σ : Type}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (v : σ) (n : ℕ) (F : MvPolynomial σ K) : cthL v n F = cth v n F := rfl
end Formalism.MainNotions.ColumnSystems.Pf
