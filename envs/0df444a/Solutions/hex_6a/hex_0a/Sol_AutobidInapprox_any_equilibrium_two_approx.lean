-- Prove2me | solution 1 for AutobidInapprox.any_equilibrium_two_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:33:41.781766+00:00
-- url     : https://prove2.me/submissions/4b949ea0-fa06-47c7-85e0-677767b28c35

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_a8.hex_6e.Thm_AutobidInapprox_proposition_2_6

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (m' : N → ℝ) (x' : N → S → ℝ) (heq' : I.IsEquilibrium m' x') :
    I.welfare x' ≤ I.optAllocWelfare ∧ I.welfare x' ≤ 2 * I.welfare x := by
  have hpoa := proposition_2_6 I hv hNR m x heq
  obtain ⟨-, hx, -, hfull, -, -⟩ := heq'
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hfull1 : ∀ j, ∑ i, x' i j = 1 := by
    intro j
    rcases (hfull j).1.lt_or_eq with hlt | h1
    · exfalso
      obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m' i j)
        Finset.univ_nonempty
      have := ((hfull j).2 hlt i0 (fun i' => hi0 i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl _ this
    · exact h1
  have hbdd : BddAbove {w | ∃ y, IsAllocation y ∧ w = I.welfare y} := by
    refine ⟨∑ i, ∑ j, I.val i j, ?_⟩
    rintro w ⟨y, hy, rfl⟩
    unfold Instance.welfare
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith [(hy.1 i j).1, (hy.1 i j).2, hv i j]
  have h1 : I.welfare x' ≤ I.optAllocWelfare :=
    le_csSup hbdd ⟨x', ⟨hx, hfull1⟩, rfl⟩
  exact ⟨h1, h1.trans hpoa⟩
