-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.Found.borderRank_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:05:47.464926+00:00
-- url     : https://prove2.me/submissions/68a0f4ab-38e6-4f44-81f7-4f02ad63cfb0

import Mathlib
import Definitions.hex_d3.hex_a6.Def_ExplicitTensorBarrier694_Explicit_Tensors

open ExplicitTensorBarrier694.Explicit

theorem solution {a b c : ℕ} (T : Tensor a b c) (r : ℕ) :
    borderRank T ≤ r ↔ T ∈ closure {S : Tensor a b c | ordinaryRank S ≤ r} := by
  have hne : {r : ℕ | T ∈ closure {S : Tensor a b c | ordinaryRank S ≤ r}}.Nonempty :=
    ⟨ordinaryRank T, subset_closure (le_refl (ordinaryRank T))⟩
  constructor
  · intro h
    have hm := Nat.sInf_mem hne
    exact closure_mono (fun S (hS : ordinaryRank S ≤ _) => (le_trans hS h : ordinaryRank S ≤ r)) hm
  · intro h
    exact Nat.sInf_le h
