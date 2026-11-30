-- Prove2me | solution 1 for IntMul.Kappa.R8.Bit.Oppbank.net0O2_headW_en_width484
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-28T20:53:59.361543+00:00
-- url     : https://prove2.me/submissions/07f52abb-f2fc-450f-9b10-89f2e9d3c080
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_e0.hex_d4.Def_IntMul_Kappa_R8_Data_BitOppbankOneRun2
import Definitions.hex_cb.hex_4b.Def_IntMul_Kappa_R8_Data_BitOppbankHist
import Theorems.hex_80.hex_3e.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O2_en_edge_count_eq_hist484
import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
open IntMul.Kappa.R6.Bit
open IntMul.Kappa.R8.Bit.Oppbank
open IntMul.Kappa.R8.Bit.Oppbank.OneRunNet2
private theorem hist_mult_484 :
    ((oppbankHist.filter (fun p : ℕ × ℕ => decide (p.1 = 484))).map (fun p => p.2)).sum = 6272882 := by
  decide
theorem solution :
    (net0O.edges.filter
        (fun e : Edge 529 =>
          decide ((Option.map (fun ρ : ℕ × ℕ × ℕ => ρ.2.2) e.runs.head?).getD 0 = 484))).length =
      ((oppbankHist.filter (fun p : ℕ × ℕ => decide (p.1 = 484))).map (fun p => p.2)).sum := by
  rw [hist_mult_484]; exact net0O2_en_edge_count_eq_hist484
