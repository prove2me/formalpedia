-- Prove2me | solution 1 for ChoresWMMS.wmms_partition_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:08:10.344645+00:00
-- url     : https://prove2.me/submissions/4e39d376-9272-4d46-965f-75130cc0bb3b

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset in
theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (hn : I.Normalized) (i : N)
    (hc : I.cost i univ = 1) (hw : WMMS I i = I.w i) (B : M → N)
    (hB : IsWMMSDefining I i B) :
    (∀ j, I.cost i (bundle B j) = I.w j) ∧
    ∀ S : Finset N, ∑ j ∈ S, I.cost i (bundle B j) = ∑ j ∈ S, I.w j := by
  have hle : ∀ j, I.cost i (bundle B j) ≤ I.w j := by
    intro j
    have := hB j
    rw [hw, div_self (hI.1 i).ne', div_le_iff₀ (hI.1 j), one_mul] at this
    exact this
  have hsum : ∑ j, I.cost i (bundle B j) = ∑ j, I.w j := by
    rw [show ∑ j, I.w j = 1 from hn, ← hc]
    unfold Instance.cost bundle
    exact Finset.sum_fiberwise univ B (fun e => I.v i e)
  have heq : ∀ j, I.cost i (bundle B j) = I.w j := by
    intro j
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum j (mem_univ j)
  exact ⟨heq, fun S => Finset.sum_congr rfl (fun j _ => heq j)⟩
