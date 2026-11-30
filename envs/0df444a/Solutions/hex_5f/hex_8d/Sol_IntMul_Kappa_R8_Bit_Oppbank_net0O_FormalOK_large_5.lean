-- Prove2me | solution 5 for IntMul.Kappa.R8.Bit.Oppbank.net0O_FormalOK_large
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-28T18:25:07.169549+00:00
-- url     : https://prove2.me/submissions/10231e3f-8077-473f-b8dc-c3af870acd6e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_b6.hex_52.Def_IntMul_Kappa_R8_Data_BitOppbankOneRun
import Definitions.hex_76.hex_60.Def_IntMul_Kappa_R8_Data_BitOppbankEOKOPack
import Theorems.hex_e1.hex_bd.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O_EOK_large2
import Theorems.hex_85.hex_05.Thm_IntMul_Kappa_R8_Bit_Oppbank_formalOK_of_EOKO3
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open IntMul.Kappa.R6.Bit
open IntMul.Kappa.R6.Bit.QHNet (FormalOK)
open IntMul.Kappa.R8.Bit.Oppbank.OneRunNet
open IntMul.Kappa.R8.Bit.Oppbank.EOKO
open IntMul.Kappa.R8.Bit.Oppbank

theorem solution :
    ∃ q₀ : ℕ, ∀ q, q.Prime → q₀ < q → ∀ f, FormalOK (m := 529) net0O (q ^ f) := by
  obtain ⟨q₀, hE⟩ := net0O_EOK_large2
  refine ⟨q₀, fun q hq hlt f => formalOK_of_EOKO3 (q ^ f) (hE q hq hlt f)⟩
