-- Prove2me | solution 1 for AgnosticTNS.Aux.LCB.resource_le_lc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:23.056343+00:00
-- url     : https://prove2.me/submissions/4144726d-3a5c-4458-bf5b-b74fc7dc9be8

import Mathlib
import Definitions.hex_6d.hex_05.Def_AgnosticTNS_Supplement_lcSeq

open AgnosticTNS AgnosticTNS.Supplement in
theorem solution {n : ℕ} (d : ℕ) (hd : 2 ≤ d) (Ls : LearningSequence n) (r : Fin Ls.L → ℕ)
    (i : Fin Ls.L) :
    r i * d ^ aR d Ls r i ≤ d ^ lcSeq d Ls r := by
  have h1 : r i ≤ d ^ Nat.clog d (r i) := Nat.le_pow_clog (by omega) _
  have h2 : aR d Ls r i + Nat.clog d (r i) ≤ lcSeq d Ls r := by
    unfold lcSeq
    exact Finset.le_sup (f := fun i => aR d Ls r i + Nat.clog d (r i)) (Finset.mem_univ i)
  calc r i * d ^ aR d Ls r i ≤ d ^ Nat.clog d (r i) * d ^ aR d Ls r i :=
        Nat.mul_le_mul_right _ h1
    _ = d ^ (aR d Ls r i + Nat.clog d (r i)) := by rw [← pow_add, add_comm]
    _ ≤ d ^ lcSeq d Ls r := Nat.pow_le_pow_right (by omega) h2
