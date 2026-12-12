-- Prove2me | solution 1 for SandpileSharpHessianExt.sumFin_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:16:25.539578+00:00
-- url     : https://prove2.me/submissions/ea4bfa6c-3810-4ab3-aee4-a2d5ae16a820

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {n : Nat} {f : Fin n → Int} (hf : ∀ k, 0 ≤ f k) : 0 ≤ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have := ih (f := fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (fun k => hf _)
    have := hf ⟨n, Nat.lt_succ_self n⟩
    omega
