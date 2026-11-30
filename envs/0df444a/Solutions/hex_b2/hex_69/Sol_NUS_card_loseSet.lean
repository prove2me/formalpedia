-- Prove2me | solution 1 for NUS.card_loseSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:15:23.047322+00:00
-- url     : https://prove2.me/submissions/51b5a5f9-caf4-4f46-9aae-c997653a32a8

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_fb.hex_b1.Thm_NUS_coveredSet_update_subset

set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace NUS
theorem _root_.solution (R : Finset (Configuration V)) (σ ω : V → Bool) (u : V) :
    (loseSet R σ ω u).card
      = (coveredSet R σ ω).card - (coveredSet R σ (Function.update ω u false)).card :=
  Finset.card_sdiff_of_subset (coveredSet_update_subset R σ ω u)
end NUS
