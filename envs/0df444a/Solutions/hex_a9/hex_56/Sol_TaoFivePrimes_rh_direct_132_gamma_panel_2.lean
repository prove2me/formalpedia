-- Prove2me | solution 1 for TaoFivePrimes.rh_direct_132_gamma_panel_2
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T00:32:30.981533+00:00
-- url     : https://prove2.me/submissions/6b0dc96d-027c-477f-bc5b-cab30187fc89

import Theorems.hex_78.hex_e3.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_2_chunk_0
import Theorems.hex_8b.hex_82.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_2_chunk_1
import Theorems.hex_ca.hex_57.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_2_chunk_2
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
theorem solution : ∀ m : Fin 60,
    (RHDirect132Integer.gammaRe 2 m.val, RHDirect132Integer.gammaIm 2 m.val) =
      ((TaoFivePrimes_RHDirect132GammaData0.getD 2 []).getD m.val (0,0)) := by
  intro m
  by_cases h0 : m.val<20
  · have h := TaoFivePrimes.rh_direct_132_gamma_panel_2_chunk_0 ⟨m.val,h0⟩
    simpa only [Fin.val_mk, Nat.zero_add] using h
  by_cases h1 : m.val<40
  · have hm : 20 ≤ m.val := by omega
    have h := TaoFivePrimes.rh_direct_132_gamma_panel_2_chunk_1 ⟨m.val-20,by omega⟩
    simpa only [Fin.val_mk, Nat.add_sub_of_le hm] using h
  · have hm : 40 ≤ m.val := by omega
    have h := TaoFivePrimes.rh_direct_132_gamma_panel_2_chunk_2 ⟨m.val-40,by omega⟩
    simpa only [Fin.val_mk, Nat.add_sub_of_le hm] using h
