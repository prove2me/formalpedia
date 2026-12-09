-- Prove2me | solution 1 for DynApproxIdx.Main.balanced_refinement_visits
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:04:18.771527+00:00
-- url     : https://prove2.me/submissions/47701ca9-2eed-4fa8-9e6b-6dbb5e41a41e

import Definitions.hex_73.hex_c6.Def_DynApproxIdx_Main_BalancedRefinement

open DynApproxIdx.Main.BalancedRefinement

private theorem scan_bound (k m : ℕ) (f : ℕ → ℕ → ℕ) (todo held : List Seg) (n : ℕ) :
    (scan k m f todo held n).2 ≤ n := by
  induction n generalizing todo held with
  | zero => simp [scan]
  | succ n ih =>
    cases todo with
    | nil => simp [scan]
    | cons I rest =>
      by_cases big : k < (I :: rest).length + held.length
      · simp only [scan, if_pos big, Nat.zero_le]
      · by_cases split : canSplit m f I
        · simpa only [scan, if_neg big, if_pos split] using Nat.succ_le_succ
            (ih ((pivot m f I, I.2) :: rest) ((I.1, pivot m f I) :: held))
        · simpa only [scan, if_neg big, if_neg split] using Nat.succ_le_succ (ih rest (I :: held))

theorem solution (k m w : ℕ) (f : ℕ → ℕ → ℕ) (L : List Seg) :
    (refineLevels k m f w L).2 ≤ (2 * k + 1) * (w + 1) := by
  induction w generalizing L with
  | zero =>
    rw [refineLevels.eq_def]
    dsimp only
    split <;> dsimp only <;> have := scan_bound k m f (L.filter (fun I => decide (wt f I = 0))) [] (k+1) <;> omega
  | succ w ih =>
    let top := L.filter (fun I => decide (wt f I = w+1))
    let rest := L.filter (fun I => !decide (wt f I = w+1))
    let F := grow k m f top [] (k+1)
    have visits := scan_bound k m f top [] (k+1)
    have next := ih (F.flatMap (smaller m f) ++ rest)
    rw [refineLevels.eq_def]
    dsimp only
    rw [Nat.mul_succ (2*k+1) (w+1)]
    split
    · change (scan k m f top [] (k+1)).2 ≤ _
      omega
    · rename_i h
      change ¬ k < F.length at h
      change (scan k m f top [] (k+1)).2 + F.length + (refineLevels k m f w (F.flatMap (smaller m f) ++ rest)).2 ≤ _
      omega
