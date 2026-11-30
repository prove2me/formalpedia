-- Prove2me | solution 4 for IntMul.Kappa.R8.Bit.Oppbank.Dm_idem_interior
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-28T21:42:38.717968+00:00
-- url     : https://prove2.me/submissions/1740de32-3063-4e7a-8db3-f47ee7f2c386
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_13.hex_51.Def_IntMul_Kappa_R8_Data_BitOppbankPnd
import Definitions.hex_b4.hex_3b.Def_IntMul_Kappa_R8_Data_BitOppbankMoveFacts2
import Definitions.hex_02.hex_99.Def_IntMul_Kappa_R8_Data_BitOppbankMoveFacts3
import Definitions.hex_39.hex_52.Def_IntMul_Kappa_R8_Data_BitOppbankSupG
import Theorems.hex_60.hex_e9.Thm_IntMul_Kappa_R8_Bit_Oppbank_nestOK_symm
import Theorems.hex_fc.hex_c1.Thm_IntMul_Kappa_R8_Bit_Oppbank_nest_Le_of_dim
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open IntMul.Kappa.R8.Bit.Oppbank
open IntMul.Kappa.R8.Bit.Oppbank.Pnd
open IntMul.Kappa.R8.Bit.Oppbank.MoveFacts2
open IntMul.Kappa.R8.Bit.Oppbank.MoveFacts3
open IntMul.Kappa.R8.Bit.Oppbank.SupG

theorem solution :
    ∀ o c, o < SupG.codeBound → c < SupG.codeBound → nestOK o c = true →
      ¬ o ≤ 1 → ¬ c ≤ 1 → Dm o c * Dm o c = Dm o c := by
  intro o c ho hc hn _ _
  have ho' : o < codeBound := ho
  have hc' : c < codeBound := hc
  by_cases hdim : dimCF o ≤ dimCF c
  · exact Dm_idem_le ho' hc' (nest_Le_of_dim o c ho' hc' hn hdim) hdim
  · have hdim' : dimCF c ≤ dimCF o := Nat.le_of_not_ge hdim
    have hnest' : nestOK c o = true := by
      rw [← nestOK_symm o c]; exact hn
    exact Dm_idem_ge ho' hc' (nest_Le_of_dim c o hc' ho' hnest' hdim') hdim
