-- Prove2me | solution 2 for SandpileSharpHessianExt.sumFin_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:20:38.426613+00:00
-- url     : https://prove2.me/submissions/0ef8cbff-b71f-400a-99a5-d87aef5721b5

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {n : Nat} {f : Fin n → Int} (hf : ∀ k, 0 ≤ f k) : 0 ≤ sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumFin]
    have h1 : 0 ≤ sumFin m (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) :=
      ih (fun k => hf ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    have h2 : 0 ≤ f ⟨m, Nat.lt_succ_self m⟩ := hf ⟨m, Nat.lt_succ_self m⟩
    omega
