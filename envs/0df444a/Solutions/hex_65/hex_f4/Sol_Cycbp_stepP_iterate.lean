-- Prove2me | solution 1 for Cycbp.stepP_iterate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:53:43.286064+00:00
-- url     : https://prove2.me/submissions/feace537-8d6d-4695-bc35-e3af1fb44aaf

import Definitions.hex_dc.hex_40.Def_Cycbp_ChordP
import Theorems.hex_dc.hex_4d.Thm_Cycbp_stepP

open Cycbp SimpleGraph

theorem solution {k j i t : Nat} (hk5 : 5 ≤ k) (hi : 1 ≤ i)
    (hjh : 2 * j + 1 ≤ k) (ht : 2 * (i + t) + 2 ≤ j) (H : HoldsBip k j i (by omega)) :
    HoldsBip k j (i + t) (by omega) := by
  induction t with
  | zero => exact H
  | succ n ih =>
    have H' := ih (by omega) (by omega)
    have := Cycbp.stepP (k := k) (j := j) (i := i + n) hk5 (by omega) (by omega) hjh H' (by omega)
    simpa [Nat.add_assoc] using this
