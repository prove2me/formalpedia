-- Prove2me | solution 1 for AutobidInapprox.poa_value_ratio_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:47:01.651436+00:00
-- url     : https://prove2.me/submissions/a6d984ab-7d2b-4b1d-b662-3bc49ecc38a3

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_95.hex_1a.Thm_AutobidInapprox_welfare_loss_le_inefficient_revenue_value_ratio_reserves

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.welfare x) ≤ (ρ - 1) * I.revenue m x ∧
      ρ * I.optAllocWelfare ≤ (2 * ρ - 1) * I.welfare x := by
  have h := welfare_loss_le_inefficient_revenue_value_ratio_reserves I hv m x heq hfull ρ hρ1 hρ
  have hx : ∀ i j, 0 ≤ x i j := fun i j => (heq.2.1 i j).1
  have hp0 : ∀ i j, 0 ≤ I.price m i j := fun i j =>
    le_trans ((Finset.le_fold_max _).2 (Or.inl le_rfl)) (le_max_right _ _)
  have hle : ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
      then x i j * I.price m i j else 0) ≤ I.revenue m x := by
    unfold Instance.revenue
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hx i j) (hp0 i j)
  have hRW : I.revenue m x ≤ I.welfare x := by
    unfold Instance.revenue Instance.welfare
    exact Finset.sum_le_sum fun i _ => heq.2.2.2.2.1 i
  have hρ0 : 0 ≤ ρ - 1 := by linarith
  have h1 : ρ * (I.optAllocWelfare - I.welfare x) ≤ (ρ - 1) * I.revenue m x :=
    h.trans (mul_le_mul_of_nonneg_left hle hρ0)
  refine ⟨h1, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left hRW hρ0
  nlinarith
