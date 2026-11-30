-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.prod_range_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:55:09.531797+00:00
-- url     : https://prove2.me/submissions/f5db8af9-eecb-4132-81f9-4fb20e6f4fc8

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
theorem _root_.solution (m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℕ) :
    ∏ c ∈ range m, f c = f 0 * ∏ c ∈ range (m - 1), f (c + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.prod_range_succ', mul_comm, Nat.add_sub_cancel]
end Formalism.MainNotions.DIV.HookProducts.HookLengthProduct
