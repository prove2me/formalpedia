-- Prove2me | solution 2 for QuantumKExtendibility.werner_holevo_channel_bose_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:35:57.914297+00:00
-- url     : https://prove2.me/submissions/1b8b0804-73c1-4de2-ab69-d2bb769fad1c

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0
import Theorems.hex_5f.hex_8a.Thm_QuantumKExtendibility_werner_bose_gap_peak_at_d_minus_1

open QuantumKExtendibility

theorem solution (d k : Nat) (hk_lo : 2 ≤ k) (hk_hi : k ≤ d - 1) :
    0 < k - 1 ∧ (d - 1) * (k - 1) ≤ k * (d - 2) := by
  refine ⟨by omega, ?_⟩
  have hd3 : 3 ≤ d := by omega
  have hpeak := werner_bose_gap_peak_at_d_minus_1 d k hd3 (by omega)
  have hmin : Nat.min k (d - 1) = k := Nat.min_eq_left hk_hi
  rw [hmin] at hpeak
  exact hpeak
