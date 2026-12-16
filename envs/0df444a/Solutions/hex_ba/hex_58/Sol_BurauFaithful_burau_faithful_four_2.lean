-- Prove2me | solution 2 for BurauFaithful.burau_faithful_four
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:42:33.152036+00:00
-- url     : https://prove2.me/submissions/958daa89-cc42-44b0-8e76-83b8bd2b17b4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau
import Definitions.hex_12.hex_3a.Def_BurauFaithful_Brunnian4
import Theorems.hex_90.hex_6a.Thm_BurauFaithful_burau_faithful_of_faithful_on_normal
import Theorems.hex_14.hex_ee.Thm_BurauFaithful_burau_injective_on_brun4
import Theorems.hex_3f.hex_54.Thm_BurauFaithful_brun4_not_le_center

set_option autoImplicit false

open BurauFaithful

theorem solution : Function.Injective (burauRep 4) := by
  have hnontrivial : brun4 ≠ ⊥ := by
    intro hb
    apply brun4_not_le_center
    rw [hb]
    exact bot_le
  exact burau_faithful_of_faithful_on_normal 4 brun4 hnontrivial brun4_not_le_center
    burau_injective_on_brun4
