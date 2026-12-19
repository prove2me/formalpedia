-- Prove2me | solution 1 for AutobidInapprox.opt_le_welfare_add_revenue_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:04:18.405363+00:00
-- url     : https://prove2.me/submissions/4fc45310-ec4b-488e-bc2c-5955b670c142

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_36.hex_e1.Thm_AutobidInapprox_welfare_loss_le_inefficient_payments_reserves

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (hm : ∀ i, 1 ≤ m i)
    (x : N → S → ℝ) (hx : ∀ i j, 0 ≤ x i j) (hfull : ∀ j, ∑ i, x i j = 1) :
    I.optAllocWelfare ≤ I.welfare x + I.revenue m x ∧
      (I.IsEquilibrium m x → I.optAllocWelfare ≤ 2 * I.welfare x) := by
  have h := welfare_loss_le_inefficient_payments_reserves I hv m hm x hx hfull
  have hp0 : ∀ i j, 0 ≤ I.price m i j := fun i j =>
    le_trans ((Finset.le_fold_max _).2 (Or.inl le_rfl)) (le_max_right _ _)
  have hle : ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
      then x i j * I.price m i j else 0) ≤ I.revenue m x := by
    unfold Instance.revenue
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hx i j) (hp0 i j)
  have h1 : I.optAllocWelfare ≤ I.welfare x + I.revenue m x := by linarith
  refine ⟨h1, fun heq => ?_⟩
  have hRW : I.revenue m x ≤ I.welfare x := by
    unfold Instance.revenue Instance.welfare
    exact Finset.sum_le_sum fun i _ => heq.2.2.2.2.1 i
  linarith
