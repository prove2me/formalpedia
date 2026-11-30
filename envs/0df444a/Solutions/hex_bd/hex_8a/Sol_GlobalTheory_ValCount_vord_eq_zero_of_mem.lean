-- Prove2me | solution 1 for GlobalTheory.ValCount.vord_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:23.767475+00:00
-- url     : https://prove2.me/submissions/f89f2b2c-0cf1-4ebc-a78b-e15aac0f3640

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Theorems.hex_44.hex_98.Thm_GlobalTheory_ValCount_coe_vres
import Theorems.hex_94.hex_26.Thm_GlobalTheory_ValCount_vord_of_isUnit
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
theorem _root_.solution (V : ValuationSubring L) {x : L} (h0 : x ≠ 0) (hx : x ∈ V) (hx' : x⁻¹ ∈ V) :
    vord V x = 0 :=
  vord_of_isUnit V (a := ⟨x, hx⟩) (isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hx'⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩)
end GlobalTheory.ValCount
