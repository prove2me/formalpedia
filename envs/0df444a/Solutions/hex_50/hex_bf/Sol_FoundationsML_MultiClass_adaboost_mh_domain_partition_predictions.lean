-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mh_domain_partition_predictions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:04:30.511553+00:00
-- url     : https://prove2.me/submissions/956f2c5a-26f7-4529-96a1-f63f4a08f077

import Theorems.hex_a2.hex_1e.Thm_FoundationsML_MultiClass_confidence_rated_domain_partition_predictions

open Finset in
theorem solution (m N k : ℕ) (D : Fin m → Fin k → ℝ) (Y : Fin m → Finset (Fin k))
    (blk : Fin m → Fin N) (Wp Wm : Fin N → Fin k → ℝ)
    (hWp : ∀ j l, Wp j l = ∑ i ∈ univ.filter (fun i => blk i = j ∧ l ∈ Y i), D i l)
    (hWm : ∀ j l, Wm j l = ∑ i ∈ univ.filter (fun i => blk i = j ∧ l ∉ Y i), D i l)
    (hpos : ∀ j l, 0 < Wp j l ∧ 0 < Wm j l) :
    (∀ c : Fin N → Fin k → ℝ, 2 * ∑ j, ∑ l, Real.sqrt (Wp j l * Wm j l) ≤
      ∑ i, ∑ l, D i l * Real.exp (-((if l ∈ Y i then 1 else -1) * c (blk i) l))) ∧
    ∑ i, ∑ l, D i l * Real.exp (-((if l ∈ Y i then 1 else -1) *
        (1 / 2 * Real.log (Wp (blk i) l / Wm (blk i) l)))) =
      2 * ∑ j, ∑ l, Real.sqrt (Wp j l * Wm j l) := by
  have inst : ∀ l, _ := fun l =>
    FoundationsML.MultiClass.confidence_rated_domain_partition_predictions m N
      (fun i => D i l) (fun i => if l ∈ Y i then 1 else -1) blk
      (fun i => by split_ifs <;> simp)
      (fun j => Wp j l) (fun j => Wm j l)
      (fun j => by
        rw [hWp j l]
        refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
        by_cases h : l ∈ Y i <;> simp [h] <;> norm_num)
      (fun j => by
        rw [hWm j l]
        refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
        by_cases h : l ∈ Y i <;> simp [h] <;> norm_num)
      (fun j => hpos j l)
  refine ⟨fun c => ?_, ?_⟩
  · calc 2 * ∑ j, ∑ l, Real.sqrt (Wp j l * Wm j l)
        = ∑ l, 2 * ∑ j, Real.sqrt (Wp j l * Wm j l) := by rw [sum_comm, mul_sum]
      _ ≤ ∑ l, ∑ i, D i l * Real.exp (-((if l ∈ Y i then 1 else -1) * c (blk i) l)) :=
          sum_le_sum fun l _ => (inst l).2.1 (fun j => c j l)
      _ = _ := sum_comm
  · calc ∑ i, ∑ l, D i l * Real.exp (-((if l ∈ Y i then 1 else -1) *
          (1 / 2 * Real.log (Wp (blk i) l / Wm (blk i) l))))
        = ∑ l, ∑ i, D i l * Real.exp (-((if l ∈ Y i then 1 else -1) *
          (1 / 2 * Real.log (Wp (blk i) l / Wm (blk i) l)))) := sum_comm
      _ = ∑ l, 2 * ∑ j, Real.sqrt (Wp j l * Wm j l) := sum_congr rfl fun l _ => (inst l).2.2
      _ = _ := by rw [← mul_sum, sum_comm]
