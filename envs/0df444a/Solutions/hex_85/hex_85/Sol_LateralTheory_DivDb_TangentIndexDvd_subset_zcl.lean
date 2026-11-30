-- Prove2me | solution 1 for LateralTheory.DivDb.TangentIndexDvd.subset_zcl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:50:27.977241+00:00
-- url     : https://prove2.me/submissions/8a6fa142-8fed-4aa3-a81a-6bf57a0dbd4f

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
theorem _root_.solution (S : Set (Mat C N)) : S ⊆ Zcl S := fun _ hx _ hf => hf _ hx
end LateralTheory.DivDb.TangentIndexDvd
