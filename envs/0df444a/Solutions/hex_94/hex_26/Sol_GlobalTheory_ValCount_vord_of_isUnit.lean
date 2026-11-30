-- Prove2me | solution 1 for GlobalTheory.ValCount.vord_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:52.87568+00:00
-- url     : https://prove2.me/submissions/d77bed66-8196-4373-9b5a-7e6a5781bd4b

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
theorem _root_.solution (V : ValuationSubring L) {a : V} (ha : IsUnit a) : vord V (a : L) = 0 := by
  by_cases h : IsDiscreteValuationRing V
  · rw [vord_eq]
    exact (congrArg WithZero.log (Ring.ordFrac_of_isUnit (K := L) ha)).trans WithZero.log_one
  · simp [vord, h]
end GlobalTheory.ValCount
