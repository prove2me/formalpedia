-- Prove2me | solution 2 for ShapleyFair.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:02:57.39547+00:00
-- url     : https://prove2.me/submissions/4a8edf85-7988-44dc-9eaa-723a474dcbf3

import Theorems.hex_ac.hex_b3.Thm_ShapleyFair_theorem_3_1
import Theorems.hex_35.hex_58.Thm_ShapleyFair_theorem_3_6
import Theorems.hex_8a.hex_da.Thm_ShapleyFair_shapley_additivity_over_items
import Theorems.hex_8a.hex_27.Thm_ShapleyFair_observation_4_4
import Theorems.hex_63.hex_c7.Thm_ShapleyFair_theorem_4_5
import Theorems.hex_2d.hex_be.Thm_ShapleyFair_theorem_4_6

open ShapleyFair

private theorem item_nonneg {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (i : Fin n) :
    0 ≤ itemShapley v i := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  refine Finset.sum_nonneg fun π _ => sub_nonneg.mpr ?_
  let S := predecessors π i
  change itemCoalitionValue v S ≤ itemCoalitionValue v (insert i S)
  unfold itemCoalitionValue
  rw [if_neg (Finset.insert_nonempty i S).ne_empty]
  have hb : BddAbove {w : ℝ | ∃ j ∈ insert i S, w = v j} := by
    apply (Set.finite_range v).bddAbove.mono
    rintro _ ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  split
  · exact (hv i).trans (le_csSup hb ⟨i, Finset.mem_insert_self _ _, rfl⟩)
  · rename_i h
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
    refine csSup_le ⟨v j, j, hj, rfl⟩ ?_
    rintro _ ⟨k, hk, rfl⟩
    exact le_csSup hb ⟨k, Finset.mem_insert_of_mem hk, rfl⟩

private theorem one_item_concave {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    IsConcaveInstance (linearInstance (fun i (_ : Fin 1) => v i)) := by
  simp only [IsConcaveInstance, Instance.Valid, linearInstance, Fin.sum_univ_one]
  refine ⟨⟨fun i x hx => mul_nonneg (hx 0).1 (hv i), by simp⟩, fun i => ?_⟩
  refine ⟨⟨convex_Icc _ _, ?_⟩, ?_, ?_⟩
  · intro x _ y _ s t _ _ _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact le_of_eq (by ring)
  · exact fun _ _ _ _ h => mul_le_mul_of_nonneg_right (h 0) (hv i)
  · exact ((continuous_apply (0 : Fin 1)).mul continuous_const).continuousOn

private theorem log_guarantee {n m : ℕ} (hn : 0 < n) (a : Fin n → Fin m → ℝ)
    (ha : ∀ i e, 0 ≤ a i e) (hx : Feasible (linearAlgAllocation a)) :
    IsSVF (linearInstance a) (Real.log n + 1) (linearAlgAllocation a) := by
  let L := Real.log n + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hn))
  have hpos : 0 < L := zero_lt_one.trans_le hL
  apply observation_4_4 hn a ha L hL _ hx.1
  intro i e
  let v := fun j => a j e
  let b := fun j (_ : Fin 1) => v j
  have hv : ∀ j, 0 ≤ v j := fun j => ha j e
  obtain ⟨y, hy, hfair⟩ := theorem_3_1 hn (linearInstance b) (one_item_concave v hv)
  have hshare (j : Fin n) : itemShapley v j / L ≤ y j 0 * v j := by
    have h := hfair.2 j
    rw [shapley_additivity_over_items hn b (fun k _ => hv k)] at h
    simpa only [linearInstance, Fin.sum_univ_one] using h
  have hx0 := mul_nonneg (hx.1 i e).1 (ha i e)
  by_cases hi : v i = 0
  · exact (hshare i).trans (by rw [hi, mul_zero]; exact hx0)
  let q := fun j => if v j = 0 then 0 else itemShapley v j / v j
  have hbound : itemRatio a e ≤ L := by
    calc
      ∑ j, q j ≤ ∑ j, y j 0 * L := by
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [q]
        split
        · exact mul_nonneg (hy.1 j 0).1 hpos.le
        · rename_i hj
          apply (div_le_iff₀ ((hv j).lt_of_ne (Ne.symm hj))).mpr
          rw [mul_right_comm]
          exact (div_le_iff₀ hpos).mp (hshare j)
      _ = L := by rw [← Finset.sum_mul, hy.2, one_mul]
  apply (div_le_iff₀ hpos).mpr
  by_cases hr : itemRatio a e = 0
  · have hq : q i ≤ itemRatio a e := by
      change q i ≤ ∑ j, q j
      apply Finset.single_le_sum _ (Finset.mem_univ i)
      intro j _
      dsimp only [q]
      split
      · exact le_rfl
      · exact div_nonneg (item_nonneg v hv j) (hv j)
    rw [hr] at hq
    simp only [q, if_neg hi] at hq
    have h := (div_le_iff₀ ((hv i).lt_of_ne (Ne.symm hi))).mp hq
    rw [zero_mul] at h
    exact h.trans (mul_nonneg hx0 hpos.le)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hbound hx0)
    change itemShapley v i ≤ linearAlgAllocation a i e * v i * itemRatio a e
    change a i e ≠ 0 at hi
    rw [linearAlgAllocation, if_neg hr, if_neg hi, mul_assoc]
    exact le_of_eq (div_mul_cancel₀ _ (mul_ne_zero hi hr)).symm

theorem solution :
    (∀ {n m : ℕ}, 0 < n → ∀ a : Fin n → Fin m → ℝ,
      (∀ i e, 0 ≤ a i e) → ∀ γ : ℝ, RatioBound a γ →
      Feasible (linearAlgAllocation a) ∧
        IsSVF (linearInstance a)
          (min (typeCount a : ℝ) (min (Real.log γ + 1) (Real.log n + 1)))
          (linearAlgAllocation a)) ∧
    (∃ c d : ℕ, ∀ n m : ℕ, linearAlgCost n m ≤ c * (n + m + 1) ^ d) ∧
    (∀ n : ℕ, 0 < n → ∃ β : ℝ, 2 ≤ β ∧
      ∀ x : Allocation n 1, ∀ α : ℝ,
        Feasible x → IsSVF (exponentialCappedInstance n 1 β) α x →
          Real.log n ≤ α) ∧
    (∀ k n : ℕ, 1 ≤ k → 2 ^ k ≤ n →
      let a : Fin n → Fin 1 → ℝ := fun i _ => fewTypeHardValue k i
      typeCount a = k ∧
        ∀ x : Allocation n 1, ∀ α : ℝ,
          Feasible x → IsSVF (fewTypeHardInstance k n) α x → (k : ℝ) / 4 ≤ α) ∧
    (∀ n g : ℕ, 1 ≤ g → g ≤ n →
      let a : Fin n → Fin 1 → ℝ := fun i _ => gammaHardValue g i
      RatioBound a g ∧
        (∃ i j : Fin n, a j 0 ≠ 0 ∧ a i 0 = (g : ℝ) * a j 0) ∧
        ∀ x : Allocation n 1, ∀ α : ℝ,
          Feasible x → IsSVF (gammaHardInstance g n) α x →
            harmonicReal (g - 1) / 2 ≤ α) := by
  refine ⟨?_, theorem_4_5.2.1, ?_, theorem_4_5.2.2, theorem_4_6.2.2⟩
  · intro n m hn a ha γ hγ
    have hk : 1 ≤ typeCount a := by
      classical
      exact Finset.card_pos.mpr ⟨a ⟨0, hn⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
    obtain ⟨hx, ht⟩ := theorem_4_5.1 hn hk a ha le_rfl
    have hg := (theorem_4_6.1 hn a ha γ hγ).2
    have hl := log_guarantee hn a ha hx
    refine ⟨hx, ?_⟩
    rcases min_choice (typeCount a : ℝ) (min (Real.log γ + 1) (Real.log n + 1)) with h | h
    · rw [h]; exact ht
    rw [h]
    rcases min_choice (Real.log γ + 1) (Real.log n + 1) with h' | h'
    · rw [h']; exact hg
    · rw [h']; exact hl
  · intro n hn
    obtain ⟨β, hβ, _, h⟩ := theorem_3_6 n 1 hn le_rfl hn
    exact ⟨β, hβ, by simpa only [Nat.cast_one, div_one] using h⟩
