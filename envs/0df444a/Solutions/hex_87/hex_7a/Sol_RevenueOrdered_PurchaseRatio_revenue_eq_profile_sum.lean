-- Prove2me | solution 1 for RevenueOrdered.PurchaseRatio.revenue_eq_profile_sum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:47.289536+00:00
-- url     : https://prove2.me/submissions/8387f629-3f5f-4ae9-af2f-1657c6b99581

import Mathlib
import Definitions.hex_c2.hex_1b.Def_RevenueOrdered_Ratio_Model
import Definitions.hex_9f.hex_01.Def_RevenueOrdered_Ratio_RevenueOrdered
import Definitions.hex_e0.hex_53.Def_RevenueOrdered_PurchaseRatio_PurchaseProfile
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section

namespace FD2F4BF9Aux

lemma abel (f g : ℕ → ℝ) : ∀ m : ℕ,
    ∑ l ∈ Finset.Icc 1 m, (f l - f (l - 1)) * g l =
      ∑ l ∈ Finset.Icc 1 m, f l * (g l - g (l + 1)) + f m * g (m + 1) - f 0 * g 1
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), abel f g m]
    simp only [Nat.add_sub_cancel]
    ring

lemma level_zero {C : Type*} [Fintype C] (r : C → ℝ) :
    RevenueOrdered.Ratio.level r 0 = 0 := by
  simp [RevenueOrdered.Ratio.level]

lemma level_mono {C : Type*} [Fintype C] (r : C → ℝ) (i : ℕ) (hi : 1 ≤ i)
    (hik : i + 1 ≤ RevenueOrdered.Ratio.numVals r) :
    RevenueOrdered.Ratio.level r i ≤ RevenueOrdered.Ratio.level r (i + 1) := by
  unfold RevenueOrdered.Ratio.level
  rw [dif_pos ⟨hi, by omega⟩, dif_pos ⟨by omega, hik⟩]
  rw [OrderEmbedding.le_iff_le, Fin.le_def]
  simp only
  omega

lemma level_nonneg {C : Type*} [Fintype C] (r : C → ℝ) (hr : ∀ x, 0 < r x) (i : ℕ) :
    0 ≤ RevenueOrdered.Ratio.level r i := by
  unfold RevenueOrdered.Ratio.level
  split_ifs with h
  · have hmem : RevenueOrdered.Ratio.sortedVals r ⟨i - 1, by omega⟩ ∈
        RevenueOrdered.Ratio.revVals r := by
      unfold RevenueOrdered.Ratio.sortedVals
      exact Finset.orderEmbOfFin_mem _ _ _
    unfold RevenueOrdered.Ratio.revVals at hmem
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
    rw [← hx]
    exact (hr x).le
  · exact le_rfl

open RevenueOrdered.PurchaseRatio in
lemma N_nonneg {C : Type*} [Fintype C] (P : C → Finset C → ℝ)
    (hP : RevenueOrdered.Ratio.IsRegular P) (r : C → ℝ) (S : Finset C) (i : ℕ) :
    0 ≤ purchaseProfile P r S i := by
  unfold purchaseProfile
  split_ifs
  · exact Finset.sum_nonneg (fun x _ => hP.nonneg x S)
  · exact le_rfl

open RevenueOrdered.PurchaseRatio in
lemma N_succ_le {C : Type*} [Fintype C] (P : C → Finset C → ℝ)
    (hP : RevenueOrdered.Ratio.IsRegular P) (r : C → ℝ) (S : Finset C) (i : ℕ) (hi : 1 ≤ i) :
    purchaseProfile P r S (i + 1) ≤ purchaseProfile P r S i := by
  by_cases hk : i + 1 ≤ RevenueOrdered.Ratio.numVals r
  · unfold purchaseProfile
    rw [if_pos ⟨by omega, hk⟩, if_pos ⟨hi, by omega⟩]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, le_trans (level_mono r i hi hk) hx.2⟩
    · intro x _ _
      exact hP.nonneg x S
  · have : purchaseProfile P r S (i + 1) = 0 := by
      unfold purchaseProfile
      rw [if_neg (by omega)]
    rw [this]
    exact N_nonneg P hP r S i

open RevenueOrdered.PurchaseRatio in
lemma N_anti {C : Type*} [Fintype C] (P : C → Finset C → ℝ)
    (hP : RevenueOrdered.Ratio.IsRegular P) (r : C → ℝ) (S : Finset C) (i : ℕ) (hi : 1 ≤ i) :
    ∀ j, i ≤ j → purchaseProfile P r S j ≤ purchaseProfile P r S i := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact le_trans (N_succ_le P hP r S j (by omega)) ih

lemma telescope (f : ℕ → ℝ) : ∀ m : ℕ,
    ∑ l ∈ Finset.Icc 1 m, (f l - f (l - 1)) = f m - f 0
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), telescope f m]
    simp

lemma level_eq {C : Type*} [Fintype C] (r : C → ℝ) (l : ℕ) (h1 : 1 ≤ l)
    (h2 : l ≤ RevenueOrdered.Ratio.numVals r) :
    RevenueOrdered.Ratio.level r l =
      RevenueOrdered.Ratio.sortedVals r ⟨l - 1, by omega⟩ := by
  simp [RevenueOrdered.Ratio.level, h1, h2]

lemma key {C : Type*} [Fintype C] (r : C → ℝ) (x : C) :
    ∑ l ∈ Finset.Icc 1 (RevenueOrdered.Ratio.numVals r),
      (if RevenueOrdered.Ratio.level r l ≤ r x then
        RevenueOrdered.Ratio.level r l - RevenueOrdered.Ratio.level r (l - 1) else 0) = r x := by
  have hmem : r x ∈ RevenueOrdered.Ratio.revVals r := by
    simp [RevenueOrdered.Ratio.revVals]
  have hrange : r x ∈ Set.range (RevenueOrdered.Ratio.sortedVals r) := by
    have hr := Finset.range_orderEmbOfFin (RevenueOrdered.Ratio.revVals r)
      (rfl : (RevenueOrdered.Ratio.revVals r).card = RevenueOrdered.Ratio.numVals r)
    have hmem' : r x ∈ ((RevenueOrdered.Ratio.revVals r : Finset ℝ) : Set ℝ) :=
      Finset.mem_coe.mpr hmem
    rw [← hr] at hmem'
    exact hmem'
  obtain ⟨j, hj⟩ := hrange
  have hjk : j.val + 1 ≤ RevenueOrdered.Ratio.numVals r := j.isLt
  have hiff : ∀ l ∈ Finset.Icc 1 (RevenueOrdered.Ratio.numVals r),
      (RevenueOrdered.Ratio.level r l ≤ r x ↔ l ≤ j.val + 1) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    rw [level_eq r l hl.1 hl.2, ← hj, OrderEmbedding.le_iff_le, Fin.le_def]
    simp only
    omega
  rw [Finset.sum_congr rfl (fun l hl => by rw [if_congr (hiff l hl) rfl rfl])]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 (RevenueOrdered.Ratio.numVals r)).filter (fun l => l ≤ j.val + 1)
      = Finset.Icc 1 (j.val + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, telescope, level_zero, level_eq r (j.val + 1) (by omega) hjk, ← hj]
  simp

open RevenueOrdered.PurchaseRatio in
lemma layer {C : Type*} [Fintype C] (P : C → Finset C → ℝ) (r : C → ℝ) (S : Finset C) :
    RevenueOrdered.Ratio.revenue P r S =
      ∑ l ∈ Finset.Icc 1 (RevenueOrdered.Ratio.numVals r),
        (RevenueOrdered.Ratio.level r l - RevenueOrdered.Ratio.level r (l - 1)) *
          purchaseProfile P r S l := by
  have h1 : ∀ l ∈ Finset.Icc 1 (RevenueOrdered.Ratio.numVals r), purchaseProfile P r S l =
      ∑ x ∈ S, if RevenueOrdered.Ratio.level r l ≤ r x then P x S else 0 := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    unfold purchaseProfile
    rw [if_pos hl, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun l hl => by rw [h1 l hl])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold RevenueOrdered.Ratio.revenue
  refine Finset.sum_congr rfl (fun x _ => ?_)
  calc P x S * r x
      = P x S * ∑ l ∈ Finset.Icc 1 (RevenueOrdered.Ratio.numVals r),
          (if RevenueOrdered.Ratio.level r l ≤ r x then
            RevenueOrdered.Ratio.level r l - RevenueOrdered.Ratio.level r (l - 1) else 0) := by
        rw [key r x]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        split_ifs <;> ring

end FD2F4BF9Aux

open RevenueOrdered.PurchaseRatio

theorem solution {C : Type*} [Fintype C]
    (P : C → Finset C → ℝ) (hP : RevenueOrdered.Ratio.IsRegular P) (r : C → ℝ) (hr : ∀ x, 0 < r x)
    (S : Finset C) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ RevenueOrdered.Ratio.numVals r)
    (hℓpos : 0 < purchaseProfile P r S ℓ)
    (hℓmax : ∀ i, ℓ < i → i ≤ RevenueOrdered.Ratio.numVals r → ¬ 0 < purchaseProfile P r S i) :
    RevenueOrdered.Ratio.revenue P r S =
        ∑ i ∈ Finset.Icc 1 ℓ,
          (purchaseProfile P r S i - purchaseProfile P r S (i + 1)) * RevenueOrdered.Ratio.level r i ∧
      RevenueOrdered.Ratio.revenue P r S =
        ∑ i ∈ Finset.Icc 1 ℓ,
          (purchaseProfile P r S i - purchaseProfile P r S (i + 1)) / purchaseProfile P r S i *
            (purchaseProfile P r S i * RevenueOrdered.Ratio.level r i) := by
  classical
  let k := RevenueOrdered.Ratio.numVals r
  let N : ℕ → ℝ := fun i => purchaseProfile P r S i
  have hNnn : ∀ i, 0 ≤ N i := fun i => FD2F4BF9Aux.N_nonneg P hP r S i
  have hzero : ∀ i, ℓ < i → N i = 0 := by
    intro i hi
    by_cases hik : i ≤ k
    · exact le_antisymm (not_lt.mp (hℓmax i hi hik)) (hNnn i)
    · show purchaseProfile P r S i = 0
      unfold purchaseProfile
      rw [if_neg (by omega)]
  have hpos : ∀ i, 1 ≤ i → i ≤ ℓ → 0 < N i := by
    intro i h1 h2
    exact lt_of_lt_of_le hℓpos (FD2F4BF9Aux.N_anti P hP r S i h1 ℓ h2)
  have hsum : RevenueOrdered.Ratio.revenue P r S =
      ∑ i ∈ Finset.Icc 1 ℓ, (N i - N (i + 1)) * RevenueOrdered.Ratio.level r i := by
    rw [FD2F4BF9Aux.layer P r S]
    change (∑ i ∈ Finset.Icc 1 k, (RevenueOrdered.Ratio.level r i -
      RevenueOrdered.Ratio.level r (i - 1)) * N i) = _
    rw [FD2F4BF9Aux.abel, hzero (k + 1) (by dsimp [k]; omega), FD2F4BF9Aux.level_zero]
    simp only [mul_zero, zero_mul, add_zero, sub_zero]
    have hsub : ∑ i ∈ Finset.Icc 1 k, RevenueOrdered.Ratio.level r i * (N i - N (i + 1)) =
        ∑ i ∈ Finset.Icc 1 ℓ, RevenueOrdered.Ratio.level r i * (N i - N (i + 1)) := by
      symm
      apply Finset.sum_subset
      · intro i hi
        simp only [Finset.mem_Icc] at hi ⊢
        dsimp [k]
        omega
      · intro i hi hni
        simp only [Finset.mem_Icc] at hi hni
        have h1 : N i = 0 := hzero i (by omega)
        have h2 : N (i + 1) = 0 := hzero (i + 1) (by omega)
        rw [h1, h2]
        ring
    rw [hsub]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  refine ⟨hsum, hsum.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  change (N i - N (i + 1)) * RevenueOrdered.Ratio.level r i =
    (N i - N (i + 1)) / N i * (N i * RevenueOrdered.Ratio.level r i)
  field_simp [(hpos i hi1 hi2).ne']
