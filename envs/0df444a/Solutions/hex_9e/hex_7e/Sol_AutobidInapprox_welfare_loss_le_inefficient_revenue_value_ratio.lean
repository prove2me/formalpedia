-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_inefficient_revenue_value_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:42:54.738539+00:00
-- url     : https://prove2.me/submissions/0ae820c5-319d-4799-bd9d-c9eab7dd4f88

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_7d.hex_16.Thm_AutobidInapprox_exact_is_approx_equilibrium
import Theorems.hex_4b.hex_8c.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_revenue_value_ratio

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.welfare x) ≤
      (ρ - 1) * ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.price m i j else 0) := by
  have happ := exact_is_approx_equilibrium I hV hNR 0 le_rfl m x heq
  have h := approx_welfare_loss_le_inefficient_revenue_value_ratio I hV.1 0 one_pos m x happ ρ hρ1 hρ
  have hp : ∀ i j, I.price m i j = I.highestOther m i j := by
    intro i j
    have he : I.effReserve i j = 0 := by
      simp [Instance.effReserve, hNR.1 j, hNR.2 i j]
    have hh : 0 ≤ I.highestOther m i j :=
      (Finset.le_fold_max _).2 (Or.inl le_rfl)
    unfold Instance.price
    rw [he, max_eq_right hh]
  simp only [hp]
  exact h
