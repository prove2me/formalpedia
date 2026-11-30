-- Prove2me | solution 1 for IntMul.Kappa.R8.Bit.Oppbank.net0O_hist_eq_oppbank
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-28T17:27:57.867269+00:00
-- url     : https://prove2.me/submissions/eedf6379-3ac8-4c7d-adc0-4d0a1d7dd788
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ef.hex_f2.Def_IntMul_KappaFramework
import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_b6.hex_52.Def_IntMul_Kappa_R8_Data_BitOppbankOneRun
import Definitions.hex_3b.hex_1a.Def_IntMul_Kappa_R8_Data_BitOppbankOneRunMom
import Definitions.hex_cb.hex_4b.Def_IntMul_Kappa_R8_Data_BitOppbankHist
import Theorems.hex_ad.hex_2b.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O_net_mom
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open IntMul.Kappa
open IntMul.Kappa.R6.Bit
open IntMul.Kappa.R8.Bit.Oppbank.OneRunNet
open IntMul.Kappa.R8.Bit.Oppbank.OneRunMom
open IntMul.Kappa.R8.Bit.Oppbank

theorem solution :
    ∀ τ : ℝ, histMoment net0O.hist 529 τ = histMoment oppbankHist 529 τ :=
  fun τ => (hist_mom_net0O τ).trans (net0O_net_mom τ)
