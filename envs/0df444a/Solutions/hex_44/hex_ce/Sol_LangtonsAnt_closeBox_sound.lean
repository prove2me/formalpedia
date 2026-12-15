-- Prove2me | solution 1 for LangtonsAnt.closeBox_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:53.643533+00:00
-- url     : https://prove2.me/submissions/965cd4d6-9604-47fe-b3eb-4b96083f3753

import Definitions.hex_5c.hex_8c.Def_LangtonsAnt_CloseState
import Theorems.hex_b6.hex_4b.Thm_LangtonsAnt_closeT_sound

open LangtonsAnt in
theorem solution {Q : List Cell → Prop} {single : Nat → List Cell → Bool}
    {leaf : Nat → Box → Line → List Use → Bool} {oracle : Box → List Int} {B : Box}
    (hsingle : ∀ f ζ, single f ζ = true → Q ζ)
    (hleaf : ∀ k B l us, leafFits k B l us = true → leaf k B l us = true → ∀ ν, Q (boxAt B ν))
    (h : closeBox single leaf oracle B = true) : ∀ ν, Q (boxAt B ν) := by
  unfold closeBox at h
  cases hc : closeT (kOf B) single (leaf (kOf B)) ((oracle B).length + 1) B (oracle B) with
  | none => rw [hc] at h; exact absurd h (by simp)
  | some rest => exact closeT_sound hsingle (hleaf (kOf B)) _ B _ rest hc
