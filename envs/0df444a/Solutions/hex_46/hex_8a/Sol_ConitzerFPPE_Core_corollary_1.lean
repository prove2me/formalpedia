-- Prove2me | solution 1 for ConitzerFPPE.Core.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:27:49.579768+00:00
-- url     : https://prove2.me/submissions/23170785-7c2f-4dbf-bd6a-c53db8d31eef

import Definitions.hex_8a.hex_59.Def_ConitzerFPPE_Core_IsFPPE
import Definitions.hex_dd.hex_23.Def_ConitzerFPPE_Core_IsParetoDominant

open scoped BigOperators
open ConitzerFPPE.Core

private theorem bid_le_price {N M : Type*} [Fintype N] [Fintype M]
    (P : MultPacing.Existence.PacingGame N M) (γ : N → ℝ) (i : N) (j : M) :
    γ i * P.v i j ≤ price P γ j := by
  classical
  unfold price
  exact Finset.le_sup' (f := fun k : Option N =>
    match k with
    | none => 0
    | some k => γ k * P.v k j) (Finset.mem_univ (some i))

private theorem price_nonneg {N M : Type*} [Fintype N] [Fintype M]
    (P : MultPacing.Existence.PacingGame N M) (γ : N → ℝ) (j : M) :
    0 ≤ price P γ j := by
  classical
  unfold price
  exact Finset.le_sup' (f := fun k : Option N =>
    match k with
    | none => 0
    | some k => γ k * P.v k j) (Finset.mem_univ none)

private theorem fppe_isParetoDominant {N M : Type*} [Fintype N] [Fintype M]
    {P : MultPacing.Existence.PacingGame N M} {α : N → ℝ} {x : N → M → ℝ}
    (h : IsFPPE P α x) : IsParetoDominant P α x := by
  classical
  rcases h with ⟨hα, no_slack⟩
  refine ⟨hα, ?_⟩
  intro β y hβ i
  by_contra! hlt
  let raised := Finset.univ.filter fun k => α k < β k
  let groupSpend (γ : N → ℝ) (z : N → M → ℝ) (j : M) :=
    ∑ k ∈ raised, z k j * price P γ j
  have spends_budget (k : N) (hk : k ∈ raised) : spend P α x k = P.B k := by
    have hlt_one := (Finset.mem_filter.mp hk).2.trans_le (hβ.multiplier_bounds k).2
    exact le_antisymm (hα.budget_feasible k) (le_of_not_gt fun hs => hlt_one.ne (no_slack k hs))
  have total_group : (∑ j, groupSpend β y j) ≤ ∑ j, groupSpend α x j := by
    have group_budget : (∑ k ∈ raised, spend P β y k) ≤ ∑ k ∈ raised, spend P α x k := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [spends_budget k hk]
      exact hβ.budget_feasible k
    simpa only [groupSpend, spend, Finset.sum_comm (s := Finset.univ) (t := raised)] using
      group_budget
  have price_rises (k : N) (j : M) (hk : k ∈ raised)
      (hpay : 0 < x k j * price P α j) : price P α j < price P β j := by
    rcases mul_pos_iff.mp hpay with ⟨hx, hp⟩ | ⟨hx, _⟩
    · have hval : 0 < P.v k j := by
        refine lt_of_not_ge fun hv => (not_lt_of_ge ?_) hp
        rw [← hα.highest_bidder k j hx]
        exact mul_nonpos_of_nonneg_of_nonpos (hα.multiplier_bounds k).1 hv
      calc
        price P α j = α k * P.v k j := (hα.highest_bidder k j hx).symm
        _ < β k * P.v k j := mul_lt_mul_of_pos_right (Finset.mem_filter.mp hk).2 hval
        _ ≤ price P β j := bid_le_price P β k j
    · exact ((not_lt_of_ge (hα.allocation_bounds k j).1) hx).elim
  -- At a higher price, the raised bidders buy the entire good under β.
  have group_comparison (j : M) :
      groupSpend α x j ≤ groupSpend β y j ∧
        (price P α j < price P β j → groupSpend α x j < groupSpend β y j) := by
    by_cases hprice : price P α j < price P β j
    · have hallocation : (∑ k ∈ raised, y k j) = 1 := by
        calc
          (∑ k ∈ raised, y k j) = ∑ k, y k j := by
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
            have hmult : β k ≤ α k := le_of_not_gt fun hlt' =>
              hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt'⟩)
            refine le_antisymm (le_of_not_gt fun hy => hprice.not_ge ?_)
              (hβ.allocation_bounds k j).1
            calc
              price P β j = β k * P.v k j := (hβ.highest_bidder k j hy).symm
              _ ≤ α k * P.v k j := mul_le_mul_of_nonneg_right hmult (P.v_nonneg k j)
              _ ≤ price P α j := bid_le_price P α k j
          _ = 1 := hβ.positive_price_clearance j ((price_nonneg P α j).trans_lt hprice)
      have hpayment : groupSpend β y j = price P β j := by
        dsimp only [groupSpend]
        rw [← Finset.sum_mul, hallocation, one_mul]
      have hbound : groupSpend α x j ≤ price P α j := by
        have hshare : (∑ k ∈ raised, x k j) ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ raised)
            fun k _ _ => (hα.allocation_bounds k j).1).trans (hα.no_overselling j)
        dsimp only [groupSpend]
        rw [← Finset.sum_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hshare (price_nonneg P α j)
      have hstrict : groupSpend α x j < groupSpend β y j := by
        rw [hpayment]
        exact hbound.trans_lt hprice
      exact ⟨hstrict.le, fun _ => hstrict⟩
    · have hnonpos : groupSpend α x j ≤ 0 :=
        Finset.sum_nonpos fun k hk => le_of_not_gt fun hpay => hprice (price_rises k j hk hpay)
      have hnonneg : 0 ≤ groupSpend β y j :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hβ.allocation_bounds k j).1 (price_nonneg P β j)
      exact ⟨hnonpos.trans hnonneg, fun hlt' => (hprice hlt').elim⟩
  have price_le (j : M) : price P β j ≤ price P α j := by
    refine le_of_not_gt fun hj => ?_
    have hstrict : (∑ k, groupSpend α x k) < ∑ k, groupSpend β y k :=
      Finset.sum_lt_sum (fun k _ => (group_comparison k).1)
        ⟨j, Finset.mem_univ j, (group_comparison j).2 hj⟩
    exact (not_lt_of_ge total_group) hstrict
  have hi : i ∈ raised := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
  have hnonpos : spend P α x i ≤ 0 :=
    Finset.sum_nonpos fun j _ => le_of_not_gt fun hpay => (price_le j).not_gt (price_rises i j hi hpay)
  rw [spends_budget i hi] at hnonpos
  exact (P.B_pos i).not_ge hnonpos

theorem solution {N M : Type*} [Fintype N] [Fintype M]
    (P : MultPacing.Existence.PacingGame N M) (α : N → ℝ) (x : N → M → ℝ)
    (h : IsFPPE P α x) :
    IsParetoDominant P α x ∧
    (∀ (β : N → ℝ) (y : N → M → ℝ), IsParetoDominant P β y → β = α) ∧
    (∀ (β : N → ℝ) (y : N → M → ℝ), IsFPPE P β y → β = α) := by
  have hα := fppe_isParetoDominant h
  have unique (β : N → ℝ) (y : N → M → ℝ) (hβ : IsParetoDominant P β y) : β = α := by
    funext i
    exact le_antisymm (hα.2 β y hβ.1 i) (hβ.2 α x hα.1 i)
  exact ⟨hα, unique, fun β y hβ => unique β y (fppe_isParetoDominant hβ)⟩
