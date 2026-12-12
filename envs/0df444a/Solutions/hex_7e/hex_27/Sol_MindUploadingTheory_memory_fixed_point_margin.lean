-- Prove2me | solution 1 for MindUploadingTheory.memory_fixed_point_margin
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:38:44.765439+00:00
-- url     : https://prove2.me/submissions/2c91f42f-557e-43e5-a319-1934cd19b8fb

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
    (x : Fin n → Bool) (gamma : ℝ) (hg : 0 < gamma)
    (hmargin : ∀ i, gamma ≤ memorySpin (x i) * memoryField W theta x i)
    (hpert : ∀ i, (∑ j, |V i j - W i j|) + |phi i - theta i| < gamma) :
    ∀ i, memoryUpdate V phi i x = x := by
  intro i
  have err := abs_lt.mp ((field_error W V theta phi x i).trans_lt (hpert i))
  have hm := hmargin i
  have same : (if 0 < memoryField V phi x i then true
      else if memoryField V phi x i < 0 then false else x i) = x i := by
    cases h : x i
    · simp [h, memorySpin] at hm
      have hv : memoryField V phi x i < 0 := by linarith
      simp [not_lt.mpr hv.le]
    · simp [h, memorySpin] at hm
      have hv : 0 < memoryField V phi x i := by linarith
      simp [hv]
  unfold memoryUpdate
  rw [same]
  simp
