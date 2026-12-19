-- Prove2me | solution 1 for AutobidInapprox.opt_alloc_welfare_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:11:00.203333+00:00
-- url     : https://prove2.me/submissions/baa2469c-5739-4dcc-b769-50ee092c5e0d

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) :
    I.optAllocWelfare = ∑ j, Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j) := by
  set vmax : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j)
    with hvmax
  have hle_vmax : ∀ i j, I.val i j ≤ vmax j := fun i j =>
    Finset.le_sup' (fun i => I.val i j) (Finset.mem_univ i)
  have hex : ∀ j, ∃ i, vmax j = I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => I.val i j)
    exact ⟨i', hi'⟩
  choose istar hstar using hex
  unfold Instance.optAllocWelfare
  apply IsGreatest.csSup_eq
  refine ⟨⟨fun i j => if i = istar j then 1 else 0, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j; dsimp only; split_ifs <;> norm_num
  · intro j; simp
  · unfold Instance.welfare
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hstar j]
  · rintro w ⟨y, hy, rfl⟩
    unfold Instance.welfare
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * vmax j :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle_vmax i j) (hy.1 i j).1
      _ = vmax j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
