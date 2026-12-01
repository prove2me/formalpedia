-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshPointwiseVZBSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:12:12.75985+00:00
-- url     : https://prove2.me/submissions/0439cf29-1b20-409a-82de-5f91ac97f5ca

import Mathlib
import Theorems.hex_5f.hex_54.Thm_Kyprianou_Ch06_WorkerC1_meshContactTimeTruncationSplit
open Filter Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (D : Nat → Nat → Omega → Real)
    (T : Nat → Nat → Omega → WithTop NNReal)
    (c : Nat → Real) (n : Nat) (t : NNReal)
    (hsumm : ∀ w, Summable (fun i => D n i w))
    (hdec : ∀ w, DecidablePred (fun i => T n i w ≤ (t : WithTop NNReal))) :
    ∀ w, (c n * ∑' i, D n i w) = (c n * ∑' i, if T n i w ≤ (t : WithTop NNReal) then D n i w else 0) + (c n * ∑' i, if T n i w ≤ (t : WithTop NNReal) then (0:Real) else D n i w) := by
  intro w
  have h := Kyprianou.Ch06.WorkerC1.meshContactTimeTruncationSplit (fun i => D n i w) (fun i => T n i w) (c n) t (hsumm w)
  simpa using h
