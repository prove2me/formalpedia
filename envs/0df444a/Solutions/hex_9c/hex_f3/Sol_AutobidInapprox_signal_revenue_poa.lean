-- Prove2me | solution 1 for AutobidInapprox.signal_revenue_poa
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:55:22.528512+00:00
-- url     : https://prove2.me/submissions/d1ef1e8c-362a-4e20-a127-fb56be6b3bbb

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) :
    γ * I.optAllocWelfare ≤ I.revenue m x ∧
      ∀ m' x', I.IsEquilibrium m' x' → (∀ j, ∑ i, x' i j = 1) →
        γ * I.revenue m' x' ≤ I.revenue m x := by
  obtain ⟨hm, hx, -, -, -, -⟩ := heq
  have hex : ∀ j, ∃ i, ∀ i', I.val i' j ≤ I.val i j := fun j => by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => I.val i j)
      Finset.univ_nonempty
    exact ⟨i, fun i' => hi i' (Finset.mem_univ _)⟩
  choose istar hstar using hex
  set v : S → ℝ := fun j => I.val (istar j) j with hvdef
  have hv0 : ∀ j, 0 ≤ v j := fun j => hv _ _
  -- welfare of any allocation ≤ Σ v
  have hbd : ∀ y : N → S → ℝ, IsAllocation y → I.welfare y ≤ ∑ j, v j := by
    intro y hy
    unfold Instance.welfare
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * v j :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstar j i) (hy.1 i j).1
      _ = v j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
  have hopt : I.optAllocWelfare ≤ ∑ j, v j := by
    apply csSup_le
    · exact ⟨_, ⟨fun i j => if i = Classical.arbitrary N then 1 else 0,
        ⟨fun i j => by dsimp only; split_ifs <;> norm_num, fun j => by simp⟩, rfl⟩⟩
    · rintro w ⟨y, hy, rfl⟩; exact hbd y hy
  have hprice_other : ∀ j w, w ≠ istar j → v j ≤ I.price m w j := by
    intro j w hw
    have hb : I.bid m (istar j) j ≤ I.highestOther m w j :=
      (Finset.le_fold_max _).2 (Or.inr ⟨istar j, Finset.mem_erase.2 ⟨fun h => hw h.symm,
        Finset.mem_univ _⟩, le_rfl⟩)
    have hbv : v j ≤ I.bid m (istar j) j := by
      simp only [hvdef, Instance.bid]
      nlinarith [(hm (istar j)).1, hv (istar j) j]
    unfold Instance.price
    exact (hbv.trans hb).trans (le_max_right _ _)
  have hprice_star : ∀ j, γ * v j ≤ I.price m (istar j) j := by
    intro j
    unfold Instance.price Instance.effReserve
    exact (hsig (istar j) j).1.trans ((le_max_right _ _).trans (le_max_left _ _))
  -- per item: γ v_j ≤ Σ_w x_wj p_wj
  have hrev : γ * ∑ j, v j ≤ I.revenue m x := by
    unfold Instance.revenue
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (istar j))]
    have hs : ∑ w ∈ Finset.univ.erase (istar j), x w j = 1 - x (istar j) j := by
      have := Finset.add_sum_erase Finset.univ (fun w => x w j) (Finset.mem_univ (istar j))
      rw [hfull j] at this; linarith
    have hrest : (1 - x (istar j) j) * v j ≤
        ∑ w ∈ Finset.univ.erase (istar j), x w j * I.price m w j := by
      rw [← hs, Finset.sum_mul]
      refine Finset.sum_le_sum fun w hw => ?_
      exact mul_le_mul_of_nonneg_left (hprice_other j w (Finset.mem_erase.1 hw).1) (hx w j).1
    have hst : γ * (x (istar j) j * v j) ≤ x (istar j) j * I.price m (istar j) j := by
      have := mul_le_mul_of_nonneg_left (hprice_star j) (hx (istar j) j).1
      linarith
    have h1x : 0 ≤ 1 - x (istar j) j := by linarith [(hx (istar j) j).2]
    have : γ * ((1 - x (istar j) j) * v j) ≤ (1 - x (istar j) j) * v j := by
      have := mul_nonneg h1x (hv0 j)
      nlinarith
    nlinarith
  have hmain : γ * I.optAllocWelfare ≤ I.revenue m x :=
    (mul_le_mul_of_nonneg_left hopt hγ0).trans hrev
  refine ⟨hmain, fun m' x' heq' hfull' => ?_⟩
  obtain ⟨-, hx', -, -, hros', -⟩ := heq'
  have hRW : I.revenue m' x' ≤ I.welfare x' := by
    unfold Instance.revenue Instance.welfare
    exact Finset.sum_le_sum fun i _ => hros' i
  have hWO : I.welfare x' ≤ I.optAllocWelfare :=
    le_csSup ⟨∑ j, v j, by rintro w ⟨y, hy, rfl⟩; exact hbd y hy⟩ ⟨x', ⟨hx', hfull'⟩, rfl⟩
  exact (mul_le_mul_of_nonneg_left (hRW.trans hWO) hγ0).trans hmain
