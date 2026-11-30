-- Prove2me | solution 1 for LateralTheory.DivDb.TangentIndexDvd.ev_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:50:15.417222+00:00
-- url     : https://prove2.me/submissions/f356df61-ba31-4d02-b213-e1f87050fa23

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_31.hex_37.Def_Development_EtaleCohomology_DivisorCycles_TangentIndexDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb
open LateralTheory.DivDb.TangentIndexDvd
variable {C : Type} [Field C] {N : ℕ}
namespace LateralTheory.DivDb.TangentIndexDvd
theorem _root_.solution (x : Mat C N) (f g : MP C N) : ev x (f * g) = ev x f * ev x g := by
  simp only [ev, map_mul]
end LateralTheory.DivDb.TangentIndexDvd
