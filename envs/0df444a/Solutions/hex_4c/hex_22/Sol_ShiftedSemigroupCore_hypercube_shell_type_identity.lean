-- Prove2me | solution 1 for ShiftedSemigroupCore.hypercube_shell_type_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:04:46.373214+00:00
-- url     : https://prove2.me/submissions/9e2ed79e-6a5c-4ebb-9f16-ddbd09a9b10b

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
import Theorems.hex_c2.hex_b3.Thm_ShiftedSemigroupCore_geomSpan_identity
import Theorems.hex_d8.hex_c0.Thm_ShiftedSemigroupCore_peak_count_nonneg_aux

open ShiftedSemigroupCore

theorem solution (m d : Nat) (hd : 2 ≤ d) :
    let c := geomSpan d m
    ((d - 2) * c + 1 - (d - 1) ^ m) + c = d ^ m - (d - 1) ^ m := by
  intro c
  have hid : (d - 1) * c + 1 = d ^ m := geomSpan_identity d (by omega) m
  have hle_peak : (d - 1) ^ m ≤ (d - 2) * c + 1 := peak_count_nonneg_aux d hd m
  have hadd : (d - 2) * c + c = (d - 1) * c := by
    have h := Nat.add_mul (d - 2) 1 c
    have hd1 : d - 2 + 1 = d - 1 := by omega
    rw [hd1, Nat.one_mul] at h
    exact h.symm
  omega
