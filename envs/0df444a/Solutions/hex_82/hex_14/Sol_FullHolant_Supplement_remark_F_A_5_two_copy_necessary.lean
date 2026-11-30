-- Prove2me | solution 1 for FullHolant.Supplement.remark_F_A_5_two_copy_necessary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:41.652127+00:00
-- url     : https://prove2.me/submissions/ab3feedc-16e4-4905-bca6-adbd38ec2228

import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.Sublists

theorem solution :
    let tri : List (List ℕ) :=
      [[1,2,3],[1,2,4],[1,2,5],[1,2,6],[1,3,4],[1,3,5],[1,3,6],[1,4,5],[1,4,6],[1,5,6],
       [2,3,4],[2,3,5],[2,3,6],[2,4,5],[2,4,6],[2,5,6],[3,4,5],[3,4,6],[3,5,6],[4,5,6]]
    let I : GaussianInt := ⟨0, 1⟩
    let val : List GaussianInt :=
      [1, -1, -1, 1, I, -I, -1, 1, -I, -I, -I, -I, -1, 1, -I, I, -1, 1, 1, -1]
    let q : Finset ℕ → GaussianInt := fun S =>
      ((tri.zip val).find? (fun p => decide (p.1.toFinset = S))).elim 0 Prod.snd
    let W4 : List (List ℕ) :=
      [[0,0,1,1],[0,1,0,1],[0,1,1,0],[1,0,0,1],[1,0,1,0],[1,1,0,0]]
    let sel : List ℕ → List ℕ → Finset ℕ := fun vs w =>
      (((vs.zip w).filter (fun p => p.2 = 1)).map Prod.fst).toFinset
    let loop : ℕ → ℕ → List GaussianInt := fun i j =>
      W4.map (fun w =>
        let R := sel ((List.range' 1 6).filter (fun v => v ≠ i ∧ v ≠ j)) w
        q (insert i R) + q (insert j R))
    let good : List GaussianInt → Prop := fun z =>
      (z.getD 0 0 = 0 ↔ z.getD 5 0 = 0) ∧ (z.getD 1 0 = 0 ↔ z.getD 4 0 = 0) ∧
      (z.getD 2 0 = 0 ↔ z.getD 3 0 = 0) ∧
      (let P : ℕ → GaussianInt := fun k => z.getD k 0 * z.getD (5 - k) 0
       P 0 * P 1 * P 2 = 0 ∧ P 0 * P 1 * (P 0 ^ 2 - P 1 ^ 2) = 0 ∧
       P 0 * P 2 * (P 0 ^ 2 - P 2 ^ 2) = 0 ∧ P 1 * P 2 * (P 1 ^ 2 - P 2 ^ 2) = 0)
    let π : ℕ → ℕ := fun u => if u = 5 then 6 else if u = 6 then 5 else u
    let twoCopySum : List GaussianInt :=
      W4.map (fun w =>
        let x := w.take 2
        let y := w.drop 2
        (([3,4,5,6].sublists.filter (fun T => T.length + x.sum = 3)).map (fun T =>
          q (sel [1,2] x ∪ T.toFinset) *
            q (sel [1,2] y ∪ ([3,4,5,6].toFinset \ (T.map π).toFinset)))).sum)
    (∀ v ∈ val, v ≠ 0) ∧
    (∀ i ∈ List.range' 1 6, ∀ j ∈ List.range' 1 6, i < j → good (loop i j)) ∧
    twoCopySum = [0, 2, -2, -2, 2, 0] ∧
    (∀ t : ℂ, t ≠ 0 → (t * t) * (2 * 2) * ((-2) * (-2)) ≠ 0) := by
  intro tri I val q W4 sel loop good π twoCopySum
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro t ht
  have : (t * t) * (2 * 2) * ((-2) * (-2)) = 16 * t ^ 2 := by ring
  rw [this]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ht)
