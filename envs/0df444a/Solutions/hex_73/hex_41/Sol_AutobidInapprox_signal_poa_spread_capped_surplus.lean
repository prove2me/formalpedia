-- Prove2me | solution 1 for AutobidInapprox.signal_poa_spread_capped_surplus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:36:24.386148+00:00
-- url     : https://prove2.me/submissions/800c37eb-1408-44a7-8d22-af31e46d7559

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    (κ - γ) * I.optAllocWelfare +
      (κ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * κ - 1 - γ * κ) * I.welfare x := by
  obtain ⟨hm, hx, htop, -, hros, hbind⟩ := heq
  -- a top-value autobidder for every item
  have hex : ∀ j, ∃ i, ∀ i', I.val i' j ≤ I.val i j := fun j => by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => I.val i j)
      Finset.univ_nonempty
    exact ⟨i, fun i' => hi i' (Finset.mem_univ _)⟩
  choose istar hstar using hex
  set v : S → ℝ := fun j => I.val (istar j) j with hvdef
  -- (1) optimal welfare ≤ Σ_j v j
  have hopt : I.optAllocWelfare ≤ ∑ j, v j := by
    apply csSup_le
    · exact ⟨_, ⟨fun i j => if i = Classical.arbitrary N then 1 else 0,
        ⟨fun i j => by dsimp only; split_ifs <;> norm_num, fun j => by simp⟩, rfl⟩⟩
    · rintro w ⟨y, hy, rfl⟩
      unfold Instance.welfare
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * v j :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstar j i) (hy.1 i j).1
        _ = v j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
  -- (2) welfare ≥ a := Σ_j x_{i*j} v_j
  set a : ℝ := ∑ j, x (istar j) j * v j with ha
  have hWa : a ≤ I.welfare x := by
    unfold Instance.welfare
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    exact Finset.single_le_sum (f := fun i => x i j * I.val i j)
      (fun i _ => mul_nonneg (hx i j).1 (hv i j)) (Finset.mem_univ (istar j))
  -- (3) revenue ≥ Σ_j ((1 - x_{i*j}) v_j + γ x_{i*j} v_j)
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
  have hrev : ∑ j, ((1 - x (istar j) j) * v j + γ * (x (istar j) j * v j)) ≤ I.revenue m x := by
    unfold Instance.revenue
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (istar j))]
    have hrest : (1 - x (istar j) j) * v j ≤
        ∑ w ∈ Finset.univ.erase (istar j), x w j * I.price m w j := by
      have hs : ∑ w ∈ Finset.univ.erase (istar j), x w j = 1 - x (istar j) j := by
        have := Finset.add_sum_erase Finset.univ (fun w => x w j) (Finset.mem_univ (istar j))
        rw [hfull j] at this; linarith
      rw [← hs, Finset.sum_mul]
      refine Finset.sum_le_sum fun w hw => ?_
      exact mul_le_mul_of_nonneg_left (hprice_other j w (Finset.mem_erase.1 hw).1) (hx w j).1
    have hst : γ * (x (istar j) j * v j) ≤ x (istar j) j * I.price m (istar j) j := by
      have := mul_le_mul_of_nonneg_left (hprice_star j) (hx (istar j) j).1
      linarith
    linarith
  -- (4) revenue ≤ welfare
  have hRW : I.welfare x - I.revenue m x =
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
    unfold Instance.welfare Instance.revenue
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hmi
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · rw [hbind i hmi, sub_self]
  -- combine
  have hsplit : ∑ j, ((1 - x (istar j) j) * v j + γ * (x (istar j) j * v j)) =
      ∑ j, v j - (1 - γ) * a := by
    rw [ha, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h1g : 0 ≤ 1 - γ := by linarith
  have hM1 : 1 ≤ κ := by
    have h := hκ (Classical.arbitrary N) (Classical.arbitrary N)
    have hm1 := (hm (Classical.arbitrary N)).1
    nlinarith
  -- (5) cap accounting: Σ_j v j - a ≤ M (Wel - a)
  have hcap : ∀ j, (1 - x (istar j) j) * v j ≤
      κ * ∑ w ∈ Finset.univ.erase (istar j), x w j * I.val w j := by
    intro j
    have hs : ∑ w ∈ Finset.univ.erase (istar j), x w j = 1 - x (istar j) j := by
      have := Finset.add_sum_erase Finset.univ (fun w => x w j) (Finset.mem_univ (istar j))
      rw [hfull j] at this; linarith
    rw [← hs, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rcases (hx w j).1.lt_or_eq with hpos | h0
    · have ht := (htop w j hpos).1 (istar j)
      unfold Instance.bid at ht
      have hv' : v j ≤ κ * I.val w j := by
        simp only [hvdef]
        have hk := hκ w (istar j)
        have hmi := (hm (istar j)).1
        have h2 : m (istar j) * I.val (istar j) j ≤ κ * m (istar j) * I.val w j :=
          le_trans ht (mul_le_mul_of_nonneg_right hk (hv w j))
        have h3 : m (istar j) * I.val (istar j) j ≤ m (istar j) * (κ * I.val w j) := by
          linarith
        exact le_of_mul_le_mul_left h3 (by linarith)
      nlinarith [(hx w j).1]
    · rw [← h0]; simp
  have hWsplit : I.welfare x = a + ∑ j, ∑ w ∈ Finset.univ.erase (istar j), x w j * I.val w j := by
    unfold Instance.welfare
    rw [Finset.sum_comm, ha, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (istar j))]
  have h2 : ∑ j, v j - a ≤ κ * (I.welfare x - a) := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcap j
    rw [← Finset.mul_sum] at this
    have e : ∑ j, (1 - x (istar j) j) * v j = ∑ j, v j - a := by
      rw [ha, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e] at this
    rw [hWsplit]; linarith
  have h1 : ∑ j, v j - (1 - γ) * a ≤ I.welfare x -
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by linarith
  have hc : 0 ≤ κ - 1 := by linarith
  have k1 := mul_le_mul_of_nonneg_left h1 hc
  have k2 := mul_le_mul_of_nonneg_left h2 h1g
  have hMg : 0 ≤ κ - γ := by linarith
  have k3 := mul_le_mul_of_nonneg_left hopt hMg
  nlinarith [k1, k2, k3]
