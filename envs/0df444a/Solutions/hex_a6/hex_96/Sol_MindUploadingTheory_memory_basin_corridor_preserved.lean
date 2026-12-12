-- Prove2me | solution 1 for MindUploadingTheory.memory_basin_corridor_preserved
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:37:20.249894+00:00
-- url     : https://prove2.me/submissions/434edca6-5c38-4ecc-9b87-4937f766df8c

import Definitions.hex_1d.hex_cd.Def_MUT_AssociativeMemory
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open MindUploadingTheory

private theorem field_error {n : ℕ} (W V : Fin n → Fin n → ℝ)
    (theta phi : Fin n → ℝ) (x : Fin n → Bool) (i : Fin n) :
    |memoryField V phi x i - memoryField W theta x i| ≤
      (∑ j, |V i j - W i j|) + |phi i - theta i| := by
  let f := fun j => V i j * memorySpin (x j) - W i j * memorySpin (x j)
  have e : memoryField V phi x i - memoryField W theta x i =
      (∑ j, f j) + -(phi i - theta i) := by
    unfold memoryField f
    rw [Finset.sum_sub_distrib, sub_sub_sub_comm, sub_eq_add_neg]
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_neg _).le)
  refine (Finset.abs_sum_le_sum_abs f Finset.univ).trans (Finset.sum_le_sum ?_)
  intro j _
  unfold f
  rw [← sub_mul, abs_mul]
  cases h : x j <;> simp [memorySpin]

theorem solution (n : ℕ)
    (W V : Fin n → Fin n → ℝ) (theta phi : Fin n → ℝ)
    (S : Set (Fin n → Bool)) (gamma : ℝ) (hg : 0 < gamma)
    (hclosed : ∀ x ∈ S, ∀ i, memoryUpdate W theta i x ∈ S)
    (hmargin : ∀ x ∈ S, ∀ i, gamma ≤ |memoryField W theta x i|)
    (hpert : ∀ i, (∑ j, |V i j - W i j|) + |phi i - theta i| < gamma)
    (schedule : ℕ → Fin n) (x0 : Fin n → Bool) (hx0 : x0 ∈ S) :
    ∀ t, memoryRun V phi schedule x0 t = memoryRun W theta schedule x0 t := by
  have step (x : Fin n → Bool) (hx : x ∈ S) (i : Fin n) :
      memoryUpdate V phi i x = memoryUpdate W theta i x := by
    have err := abs_lt.mp ((field_error W V theta phi x i).trans_lt (hpert i))
    have hm := hmargin x hx i
    unfold memoryUpdate
    rcases le_total 0 (memoryField W theta x i) with h | h
    · rw [abs_of_nonneg h] at hm
      have hw : 0 < memoryField W theta x i := hg.trans_le hm
      have hv : 0 < memoryField V phi x i := by linarith
      simp [hw, hv]
    · rw [abs_of_nonpos h] at hm
      have hw : memoryField W theta x i < 0 := by linarith
      have hv : memoryField V phi x i < 0 := by linarith
      simp [hw, hv, not_lt.mpr hw.le, not_lt.mpr hv.le]
  have stays (t : ℕ) : memoryRun W theta schedule x0 t ∈ S := by
    induction t with
    | zero => exact hx0
    | succ t ih => exact hclosed _ ih (schedule t)
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [memoryRun, memoryRun, ih]
    exact step _ (stays t) (schedule t)
