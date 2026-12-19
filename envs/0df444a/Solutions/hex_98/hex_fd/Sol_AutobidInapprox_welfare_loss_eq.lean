-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:11:29.869025+00:00
-- url     : https://prove2.me/submissions/8c0c2deb-3982-411a-876e-a2be716d3c78

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_58.hex_67.Thm_AutobidInapprox_opt_alloc_welfare_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (x : N → S → ℝ) (hx : IsAllocation x) :
    I.optAllocWelfare - I.welfare x =
      ∑ j, ∑ i, x i j * (Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) - I.val i j) := by
  rw [opt_alloc_welfare_eq I]
  unfold Instance.welfare
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => x i j * I.val i j)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hx.2 j, one_mul]
