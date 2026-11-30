-- Prove2me | solution 1 for LateralTheory.DivDb.KeyPf.zcl_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:41.211162+00:00
-- url     : https://prove2.me/submissions/f78a7b9a-2874-4a30-8955-b9ba3f6bc2ca

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_1e.hex_df.Def_Development_EtaleCohomology_DivisorCycles_SumMulSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.KeyPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.KeyPf
theorem _root_.solution (S : Set (Mat C N)) : S ⊆ Zcl S := fun x hx _ hf => hf x hx
end LateralTheory.DivDb.KeyPf
