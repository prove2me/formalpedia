-- Prove2me | solution 1 for GlobalTheory.ValCount.vord_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:46:28.4228+00:00
-- url     : https://prove2.me/submissions/501aaa99-997d-43c3-9ad8-473793a53817

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Theorems.hex_44.hex_98.Thm_GlobalTheory_ValCount_coe_vres
import Theorems.hex_d2.hex_b8.Thm_GlobalTheory_ValCount_vord_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ValCount.coe_vres

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]
namespace GlobalTheory.ValCount
theorem _root_.solution (V : ValuationSubring L) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    vord V (x * y) = vord V x + vord V y := by
  by_cases h : IsDiscreteValuationRing V
  · rw [vord_eq, vord_eq, vord_eq, map_mul,
      WithZero.log_mul ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]
  · simp [vord, h]
end GlobalTheory.ValCount
