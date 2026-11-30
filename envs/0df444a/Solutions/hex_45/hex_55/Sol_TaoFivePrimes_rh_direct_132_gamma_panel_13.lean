-- Prove2me | solution 1 for TaoFivePrimes.rh_direct_132_gamma_panel_13
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T00:32:42.491949+00:00
-- url     : https://prove2.me/submissions/d9e3f635-a350-4026-b806-b205de66c3f2

import Theorems.hex_94.hex_5f.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_13_chunk_0
import Theorems.hex_b1.hex_90.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_13_chunk_1
import Theorems.hex_f5.hex_37.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_13_chunk_2
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
theorem solution : ∀ m : Fin 60,
    (RHDirect132Integer.gammaRe 13 m.val, RHDirect132Integer.gammaIm 13 m.val) =
      ((TaoFivePrimes_RHDirect132GammaData3.getD 1 []).getD m.val (0,0)) := by
  intro m
  by_cases h0 : m.val<20
  · have h := TaoFivePrimes.rh_direct_132_gamma_panel_13_chunk_0 ⟨m.val,h0⟩
    simpa only [Fin.val_mk, Nat.zero_add] using h
  by_cases h1 : m.val<40
  · have hm : 20 ≤ m.val := by omega
    have h := TaoFivePrimes.rh_direct_132_gamma_panel_13_chunk_1 ⟨m.val-20,by omega⟩
    simpa only [Fin.val_mk, Nat.add_sub_of_le hm] using h
  · have hm : 40 ≤ m.val := by omega
    have h := TaoFivePrimes.rh_direct_132_gamma_panel_13_chunk_2 ⟨m.val-40,by omega⟩
    simpa only [Fin.val_mk, Nat.add_sub_of_le hm] using h
