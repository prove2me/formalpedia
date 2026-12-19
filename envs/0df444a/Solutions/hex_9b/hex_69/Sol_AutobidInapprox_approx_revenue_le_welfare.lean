-- Prove2me | solution 1 for AutobidInapprox.approx_revenue_le_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:45:20.842737+00:00
-- url     : https://prove2.me/submissions/b65c4dd4-fb50-48b9-8183-09a7dc052358

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hNR : I.NoReserve) (β : ℝ) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsApproxEquilibrium β m x) :
    0 ≤ I.revenue m x ∧ (1 - β) * I.revenue m x ≤ I.welfare x := by
  obtain ⟨-, hx, -, -, hros, -⟩ := heq
  have hO0 : ∀ i j, 0 ≤ I.highestOther m i j := by
    intro i j
    unfold Instance.highestOther
    rw [Finset.le_fold_max]; exact Or.inl le_rfl
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := by
    intro i j
    have hR : I.effReserve i j = 0 := by
      simp [Instance.effReserve, hNR.1 j, hNR.2 i j]
    unfold Instance.price; rw [hR]; exact max_eq_right (hO0 i j)
  have hrev : I.revenue m x = ∑ i, ∑ j, x i j * I.highestOther m i j := by
    unfold Instance.revenue
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hprice]
  rw [hrev]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hx i j).1 (hO0 i j), ?_⟩
  rw [Finset.mul_sum]
  unfold Instance.welfare
  exact Finset.sum_le_sum fun i _ => hros i
