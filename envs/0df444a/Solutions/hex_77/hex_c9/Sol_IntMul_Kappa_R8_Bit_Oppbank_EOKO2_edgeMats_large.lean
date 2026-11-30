-- Prove2me | solution 1 for IntMul.Kappa.R8.Bit.Oppbank.EOKO2_edgeMats_large
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-28T18:59:49.406301+00:00
-- url     : https://prove2.me/submissions/6d84d364-0c86-47c2-9c85-037fdc1442e0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_3f.hex_44.Def_IntMul_Kappa_R8_Data_BitOppbankEOKOPack2
import Definitions.hex_e0.hex_d4.Def_IntMul_Kappa_R8_Data_BitOppbankOneRun2
import Definitions.hex_13.hex_51.Def_IntMul_Kappa_R8_Data_BitOppbankPnd
import Definitions.hex_39.hex_52.Def_IntMul_Kappa_R8_Data_BitOppbankSupG
import Theorems.hex_4d.hex_b3.Thm_IntMul_Kappa_R8_Bit_Oppbank_EOKO2_oneRun_PE_families
import Theorems.hex_5e.hex_7a.Thm_IntMul_Kappa_R8_Bit_Oppbank_EOKO2_edgeMats_of_PE
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open IntMul.Kappa.R6.Bit
open IntMul.Kappa.R6.Bit.NB
open IntMul.Kappa.R8.Bit.Oppbank
open IntMul.Kappa.R8.Bit.Oppbank.EOKO2
open IntMul.Kappa.R8.Bit.Oppbank.Pnd
open IntMul.Kappa.R8.Bit.Oppbank.SupG

theorem solution :
    ∃ q₀ : ℕ, ∀ q, q.Prime → q₀ < q → ∀ f,
      let N := q ^ f
      (∀ b < 1771, ∀ o < codeBound, ∀ c < codeBound, nestOK o c = true →
        edgeMat N (ch0NB.e1 b o c) = redM N (pswQ (K ch0NB.S ch0NB.Si (Dm o c) (Pl b)))) ∧
      (∀ a < 1771, ∀ o < codeBound, ∀ c < codeBound, nestOK o c = true →
        edgeMat N (ch0NB.e2 a o c) = redM N (pswQ (K ch0NB.S ch0NB.Si (Pl a) (Dm o c)))) ∧
      (∀ b < 1771, edgeMat N (ch0NB.ex b) = redM N (pswQ (K ch0NB.S ch0NB.Si 1 (1 - Pl b)))) ∧
      (∀ a < 1771, ∀ t < 1771, edgeMat N (ch0NB.en a t) =
        redM N (pswQ (K ch0NB.S ch0NB.Si (1 - Pl a) (1 - Pl t)))) ∧
      (∀ a < 1771, edgeMat N (ch0NB.ei a) = redM N (pswQ (K ch0NB.S ch0NB.Si (1 - Pl a) 1))) ∧
      (∀ a < 1771, ∀ s < 1771, edgeMat N (ch0NB.ec a s) =
        redM N (pswQ (K ch0NB.S ch0NB.Si (Pl a) (Pl s)))) :=
  EOKO2_edgeMats_of_PE EOKO2_oneRun_PE_families
