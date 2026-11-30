-- Prove2me | solution 1 for LateralTheory.E.IdemPartPf.prod_erase_mul_prod_erase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:28.577215+00:00
-- url     : https://prove2.me/submissions/3d56c8dd-b2f3-4a84-b6e9-b3430fda419f

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_13.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_IdemPartPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.IdemPartPf
open Finset
namespace LateralTheory.E.IdemPartPf
theorem _root_.solution {A : Type} [CommRing A] {n : ℕ} (y : Fin n → A)
    (h0 : ∏ l, y l = 0) {l m : Fin n} (hlm : l ≠ m) :
    (∏ k ∈ univ.erase l, y k) * (∏ k ∈ univ.erase m, y k) = 0 := by
  have hl : l ∈ (univ : Finset (Fin n)).erase m := mem_erase.2 ⟨hlm, mem_univ l⟩
  rw [← mul_prod_erase _ y hl, ← mul_assoc, mul_comm (∏ k ∈ univ.erase l, y k) (y l),
    mul_prod_erase _ y (mem_univ l), h0, zero_mul]
end LateralTheory.E.IdemPartPf
