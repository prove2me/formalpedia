-- Prove2me | solution 1 for IntMul.Kappa.R8.Bit.Oppbank.net0O2_en_slots_count
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-28T21:39:13.971976+00:00
-- url     : https://prove2.me/submissions/9fadbd27-94f8-4686-aa72-39514b4bec26
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_e0.hex_d4.Def_IntMul_Kappa_R8_Data_BitOppbankOneRun2
import Theorems.hex_bd.hex_42.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O2_en_slots_eq_range_card
import Theorems.hex_10.hex_91.Thm_IntMul_Kappa_R8_Bit_Oppbank_net0O2_range_v_wEnt_card
import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
open IntMul.Kappa.R6.Bit
open IntMul.Kappa.R8.Bit.Oppbank
open IntMul.Kappa.R8.Bit.Oppbank.OneRunNet2
theorem solution :
    (net0O.edges.filter
        (fun e : Edge 529 =>
          decide ((Option.map (fun ρ : ℕ × ℕ × ℕ => ρ.2.2) e.runs.head?).getD 0 = 484))).length =
      1771 * 3542 := by
  calc
    (net0O.edges.filter
        (fun e : Edge 529 =>
          decide ((Option.map (fun ρ : ℕ × ℕ × ℕ => ρ.2.2) e.runs.head?).getD 0 = 484))).length
        = ((List.range 1771).flatMap fun _ => List.range 3542).length := net0O2_en_slots_eq_range_card
    _ = 1771 * 3542 := net0O2_range_v_wEnt_card
