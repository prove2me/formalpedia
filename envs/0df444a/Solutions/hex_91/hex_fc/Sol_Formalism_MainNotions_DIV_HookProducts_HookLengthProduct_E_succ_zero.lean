-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.E_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:43:44.25747+00:00
-- url     : https://prove2.me/submissions/df179803-4974-4d78-8af6-c733d4cc91d1

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Theorems.hex_24.hex_c6.Thm_Formalism_MainNotions_DIV_HookProducts_HookLengthProduct_K_succ_of_zero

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
theorem _root_.solution (m : ℕ) (a : ℕ → ℕ) (h : a m = 0) : E (m + 1) a = E m a := by
  unfold E
  rw [Finset.prod_range_succ, h, Finset.range_zero, Finset.prod_empty, mul_one]
  refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun c _ => ?_))
  rw [K_succ_of_zero m a h c]
end Formalism.MainNotions.DIV.HookProducts.HookLengthProduct
