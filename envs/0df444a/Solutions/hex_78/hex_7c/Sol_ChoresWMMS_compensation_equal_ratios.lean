-- Prove2me | solution 1 for ChoresWMMS.compensation_equal_ratios
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:28:14.132797+00:00
-- url     : https://prove2.me/submissions/fa3663ae-f92e-4b19-8926-cbe2b772ef7c

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining I i (B i)) (i : N) (C : M ⊕ (N × N) → N)
    (hC1 : ∀ e, C (Sum.inl e) = B i e) (hC2 : ∀ j, C (Sum.inr (i, j)) = j) :
    (∀ j, 0 ≤ (addWMMSCompensation I B).v i (Sum.inr (i, j))) ∧
    (∀ j, (addWMMSCompensation I B).cost i (bundle C j) = WMMS I i / I.w i * I.w j) ∧
    (∀ j, (addWMMSCompensation I B).cost i (bundle C j) / I.w j = WMMS I i / I.w i) := by
  have key : ∀ j, (addWMMSCompensation I B).cost i (bundle C j) = WMMS I i / I.w i * I.w j := by
    intro j
    unfold Instance.cost bundle
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have h1 : ∑ e : M, (if C (Sum.inl e) = j then (addWMMSCompensation I B).v i (Sum.inl e) else 0)
        = I.cost i (bundle (B i) j) := by
      unfold Instance.cost bundle
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hC1]; rfl
    have h2 : ∑ x : N × N, (if C (Sum.inr x) = j then (addWMMSCompensation I B).v i (Sum.inr x)
        else 0) = WMMS I i / I.w i * I.w j - I.cost i (bundle (B i) j) := by
      rw [Fintype.sum_eq_single (i, j)]
      · rw [if_pos (hC2 j)]
        show (if i = i then _ else _) = _
        rw [if_pos rfl]
      · rintro ⟨i', j'⟩ hne
        split_ifs with hc
        · show (if i' = i then _ else (0:ℝ)) = 0
          split_ifs with hi
          · subst hi
            rw [hC2] at hc
            exact absurd (by rw [hc]) hne
          · rfl
        · rfl
    rw [h1, h2]; ring
  refine ⟨fun j => ?_, key, fun j => ?_⟩
  · show (if i = i then _ else _) ≥ (0:ℝ)
    rw [if_pos rfl]
    have h := hB i j
    rw [div_le_iff₀ (hI.1 j)] at h
    linarith
  · rw [key j, mul_div_assoc, div_self (hI.1 j).ne', mul_one]
