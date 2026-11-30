-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.K_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:48:11.507068+00:00
-- url     : https://prove2.me/submissions/9db4a668-4f85-4fc8-8c55-806d6a8dc6f0

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts
open Formalism.MainNotions.DIV.HookProducts.HookLengthProduct
open Finset
namespace Formalism.MainNotions.DIV.HookProducts.HookLengthProduct
theorem _root_.solution (n : ℕ) (a : ℕ → ℕ) (h1 : ∀ i < n, 1 ≤ a i) (c : ℕ) :
    K n a (c + 1) = K n (fun i => a i - 1) c := by
  unfold K
  congr 1
  apply Finset.filter_congr
  intro l hl
  have := h1 l (Finset.mem_range.mp hl)
  show c + 1 < a l ↔ c < a l - 1
  omega
end Formalism.MainNotions.DIV.HookProducts.HookLengthProduct
