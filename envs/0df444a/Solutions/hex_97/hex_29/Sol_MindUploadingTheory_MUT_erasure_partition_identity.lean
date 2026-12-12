-- Prove2me | solution 1 for MindUploadingTheory.MUT_erasure_partition_identity
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:06:15.074563+00:00
-- url     : https://prove2.me/submissions/e3f5bf6d-e47e-4056-b82b-5992a558b232

import Definitions.hex_f2.hex_61.Def_MUT_ThermalAccounting
import Mathlib.Tactic.Ring

open MindUploadingTheory

theorem solution {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (_hn : ∑ x, p x = 1) (f : X → Y) :
    0 ≤ MUT_erasedBits p f ∧
    MUT_erasedBits p f =
      -(∑ x, p x * Real.log (p x / MUT_pushLaw p f (f x))) / Real.log 2 := by
  have hle (x : X) : p x ≤ MUT_pushLaw p f (f x) := by
    have h := Finset.single_le_sum (f := fun z => if f z = f x then p z else 0)
      (fun z _ => by split <;> [exact hp z; exact le_rfl]) (Finset.mem_univ x)
    rw [if_pos rfl] at h
    exact h
  have group : ∑ y, MUT_pushLaw p f y * Real.log (MUT_pushLaw p f y) =
      ∑ x, p x * Real.log (MUT_pushLaw p f (f x)) := by
    change ∑ y, (∑ x, if f x = y then p x else 0) * Real.log (MUT_pushLaw p f y) = _
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have ent (x : X) : p x * Real.log (p x / MUT_pushLaw p f (f x)) =
      p x * Real.log (p x) - p x * Real.log (MUT_pushLaw p f (f x)) := by
    rcases (hp x).eq_or_lt with hx | hx
    · simp [← hx]
    · rw [Real.log_div hx.ne' (hx.trans_le (hle x)).ne', mul_sub]
  have heq : MUT_erasedBits p f =
      -(∑ x, p x * Real.log (p x / MUT_pushLaw p f (f x))) / Real.log 2 := by
    unfold MUT_erasedBits MUT_entropyBits
    simp_rw [ent]
    rw [group, Finset.sum_sub_distrib]
    ring
  refine ⟨?_, heq⟩
  rw [heq]
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro x _
  apply mul_nonpos_of_nonneg_of_nonpos (hp x)
  rcases (hp x).eq_or_lt with hx | hx
  · simp [← hx]
  · exact Real.log_nonpos (div_nonneg hx.le (hx.le.trans (hle x)))
      ((div_le_one (hx.trans_le (hle x))).mpr (hle x))
