-- Prove2me | solution 1 for Ning2026AFK.zeroSumFree_unit_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:41:26.752278+00:00
-- url     : https://prove2.me/submissions/a88663d3-ce1e-41d7-8714-fad6cc501cd8

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib
open Ning2026AFK
theorem solution (k r : ℕ) (u : (ZMod k)ˣ) {ι : Type*}
    {s : ι → (Fin r → ZMod k)} (hs : ZeroSumFree s) :
    ZeroSumFree (fun i j => (u : ZMod k) * s i j) := by
  intro T hT h
  apply hs T hT
  funext j
  have h2 := congrFun h j
  simp only [Finset.sum_apply, Pi.zero_apply, ← Finset.mul_sum] at h2
  simpa using (Units.mul_right_eq_zero u).mp h2
