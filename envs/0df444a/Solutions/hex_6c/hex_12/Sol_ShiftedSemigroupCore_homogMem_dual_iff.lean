-- Prove2me | solution 1 for ShiftedSemigroupCore.homogMem_dual_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:59:46.32837+00:00
-- url     : https://prove2.me/submissions/aeabfb28-849a-41e9-bd0b-2046ea0b5c7d

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
import Theorems.hex_2b.hex_af.Thm_ShiftedSemigroupCore_dualPred_involutive
import Theorems.hex_fb.hex_8e.Thm_ShiftedSemigroupCore_homogMem_congr
import Theorems.hex_d7.hex_45.Thm_ShiftedSemigroupCore_homogMem_dual_forward
import Theorems.hex_b1.hex_68.Thm_ShiftedSemigroupCore_validShift_dual

open ShiftedSemigroupCore

theorem solution {A : Nat → Prop} {c p x : Nat}
    (hV : ValidShift A c) (hle : x ≤ p * c) :
    HomogMem A c p x ↔ HomogMem (dualPred A c) c p (p * c - x) := by
  constructor
  · exact homogMem_dual_forward hV
  · intro hdual
    have hback := homogMem_dual_forward (validShift_dual hV) hdual
    have hsub : p * c - (p * c - x) = x := by omega
    rw [hsub] at hback
    exact homogMem_congr (dualPred_involutive hV) hback
