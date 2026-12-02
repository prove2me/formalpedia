-- Prove2me | solution 1 for LefebvreVariations.kmp_shifted_split_coupling
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T17:45:32.900446+00:00
-- url     : https://prove2.me/submissions/52af1a7b-3cb0-4780-ac3b-f16538466a93

import Mathlib

theorem solution (B D : ℕ) (A C : ℕ) (h L : ℝ) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hAC : |(A : ℝ) - (C : ℝ)| ≤ h) (hBD : |(B : ℝ) - (D : ℝ)| ≤ h)
    (hLB : L ≤ (B : ℝ)) (hLD : L ≤ (D : ℝ)) :
    ∃ q : Fin (B + 1) × Fin (D + 1) → ℝ,
      (∀ p, 0 ≤ q p) ∧
      (∀ z : Fin (B + 1), ∑ z' : Fin (D + 1), q (z, z') = 1 / ((B : ℝ) + 1)) ∧
      (∀ z' : Fin (D + 1), ∑ z : Fin (B + 1), q (z, z') = 1 / ((D : ℝ) + 1)) ∧
      ∑ p ∈ Finset.univ.filter (fun p : Fin (B + 1) × Fin (D + 1) =>
          A + (p.1 : ℕ) ≠ C + (p.2 : ℕ)), q p ≤ 3 * h / (L + 1) := by
  classical
  set m0 : ℝ := min (1 / ((B : ℝ) + 1)) (1 / ((D : ℝ) + 1))
  have hBpos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  have hDpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hm0_pos : 0 < m0 := lt_min (by positivity) (by positivity)
  have hm0_leB : m0 ≤ 1 / ((B : ℝ) + 1) := min_le_left _ _
  have hm0_leD : m0 ≤ 1 / ((D : ℝ) + 1) := min_le_right _ _
  let mB : Fin (B + 1) → Prop := fun z => ∃ z' : Fin (D + 1), A + (z : ℕ) = C + (z' : ℕ)
  let mD : Fin (D + 1) → Prop := fun z' => ∃ z : Fin (B + 1), A + (z : ℕ) = C + (z' : ℕ)
  let r1 : Fin (B + 1) → ℝ := fun z => 1 / ((B : ℝ) + 1) - if mB z then m0 else 0
  let r2 : Fin (D + 1) → ℝ := fun z' => 1 / ((D : ℝ) + 1) - if mD z' then m0 else 0
  have hr1_nn : ∀ z, 0 ≤ r1 z := fun z => by dsimp [r1]; split_ifs <;> linarith
  have hr2_nn : ∀ z', 0 ≤ r2 z' := fun z' => by dsimp [r2]; split_ifs <;> linarith
  have hrow_match : ∀ z : Fin (B + 1),
      ∑ z' : Fin (D + 1), (if A + (z : ℕ) = C + (z' : ℕ) then m0 else 0) = if mB z then m0 else 0 := by
    intro z; by_cases hz : mB z
    · rcases hz with ⟨z0, hz0⟩; rw [if_pos ⟨z0, hz0⟩, Finset.sum_eq_single z0]
      · simp [hz0]
      · intro z' _ hne; have : A + (z : ℕ) ≠ C + (z' : ℕ) := fun heq => hne (Fin.ext (by omega)); simp [this]
      · intro h; exact absurd (Finset.mem_univ z0) h
    · rw [if_neg hz]; refine Finset.sum_eq_zero fun z' _ => ?_
      have : A + (z : ℕ) ≠ C + (z' : ℕ) := fun heq => hz ⟨z', heq⟩; simp [this]
  have hcol_match : ∀ z' : Fin (D + 1),
      ∑ z : Fin (B + 1), (if A + (z : ℕ) = C + (z' : ℕ) then m0 else 0) = if mD z' then m0 else 0 := by
    intro z'; by_cases hz' : mD z'
    · rcases hz' with ⟨z0, hz0⟩; rw [if_pos ⟨z0, hz0⟩, Finset.sum_eq_single z0]
      · simp [hz0]
      · intro z _ hne; have : A + (z : ℕ) ≠ C + (z' : ℕ) := fun heq => hne (Fin.ext (by omega)); simp [this]
      · intro h; exact absurd (Finset.mem_univ z0) h
    · rw [if_neg hz']; refine Finset.sum_eq_zero fun z _ => ?_
      have : A + (z : ℕ) ≠ C + (z' : ℕ) := fun heq => hz' ⟨z, heq⟩; simp [this]
  set M : Finset (Fin (B + 1) × Fin (D + 1)) := Finset.univ.filter (fun p => A + (p.1 : ℕ) = C + (p.2 : ℕ))
  set S : ℝ := ∑ p : Fin (B + 1) × Fin (D + 1), if A + (p.1 : ℕ) = C + (p.2 : ℕ) then m0 else 0
  have hS_eq : S = (M.card : ℝ) * m0 := by dsimp [S, M]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsum_r1 : ∑ z : Fin (B + 1), r1 z = 1 - S := by
    have hS1 : S = ∑ z : Fin (B + 1), if mB z then m0 else 0 := by
      dsimp [S]; rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun z _ => hrow_match z
    rw [hS1]; simp only [r1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have : ((B : ℝ) + 1) * (1 / ((B : ℝ) + 1)) = 1 := by field_simp
    linarith
  have hsum_r2 : ∑ z' : Fin (D + 1), r2 z' = 1 - S := by
    have hS2 : S = ∑ z' : Fin (D + 1), if mD z' then m0 else 0 := by
      dsimp [S]; rw [Fintype.sum_prod_type_right]; exact Finset.sum_congr rfl fun z' _ => hcol_match z'
    rw [hS2]; simp only [r2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have : ((D : ℝ) + 1) * (1 / ((D : ℝ) + 1)) = 1 := by field_simp
    linarith
  have h1S_nn : 0 ≤ 1 - S := by rw [← hsum_r1]; exact Finset.sum_nonneg fun z _ => hr1_nn z
  let q : Fin (B + 1) × Fin (D + 1) → ℝ := fun p =>
    (if A + (p.1 : ℕ) = C + (p.2 : ℕ) then m0 else 0) +
      if 1 - S = 0 then 0 else r1 p.1 * r2 p.2 / (1 - S)
  have hrow_sum : ∀ z : Fin (B + 1), ∑ z' : Fin (D + 1), q (z, z') = 1 / ((B : ℝ) + 1) := by
    intro z; dsimp [q]; rw [Finset.sum_add_distrib, hrow_match z]
    by_cases h0 : 1 - S = 0
    · simp only [if_pos h0, Finset.sum_const_zero, add_zero]
      have hr0 : r1 z = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hr1_nn x).mp (by linarith) z (Finset.mem_univ z)
      dsimp [r1] at hr0; linarith
    · simp only [if_neg h0, ← Finset.sum_div, ← Finset.mul_sum, hsum_r2]
      rw [mul_div_cancel_right₀ _ h0]; dsimp [r1]; ring
  refine ⟨q, ?_, hrow_sum, ?_, ?_⟩
  · intro p; dsimp [q]; refine add_nonneg (by split_ifs <;> linarith) ?_
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hr1_nn p.1) (hr2_nn p.2)) h1S_nn
  · intro z'; dsimp [q]; rw [Finset.sum_add_distrib, hcol_match z']
    by_cases h0 : 1 - S = 0
    · simp only [if_pos h0, Finset.sum_const_zero, add_zero]
      have hr0 : r2 z' = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hr2_nn x).mp (by linarith) z' (Finset.mem_univ z')
      dsimp [r2] at hr0; linarith
    · simp only [if_neg h0, ← Finset.sum_div, ← Finset.sum_mul, hsum_r1]
      rw [mul_div_cancel_left₀ _ h0]; dsimp [r2]; ring
  · have hmis_le : ∑ p ∈ Finset.univ.filter (fun p : Fin (B + 1) × Fin (D + 1) =>
        A + (p.1 : ℕ) ≠ C + (p.2 : ℕ)), q p ≤ 1 - S := by
      have htot : ∑ p : Fin (B + 1) × Fin (D + 1), q p = 1 := by
        rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun z _ => hrow_sum z,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]; field_simp
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin (B + 1) × Fin (D + 1) => A + (p.1 : ℕ) = C + (p.2 : ℕ)) q
      have hM_ge : S ≤ ∑ p ∈ M, q p := by
        rw [hS_eq, ← nsmul_eq_mul, ← Finset.sum_const]; dsimp [M]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpeq : A + (p.1 : ℕ) = C + (p.2 : ℕ) := (Finset.mem_filter.mp hp).2
        dsimp [q]; rw [if_pos hpeq]
        have hnn : 0 ≤ if 1 - S = 0 then 0 else r1 p.1 * r2 p.2 / (1 - S) := by
          split_ifs
          · exact le_rfl
          · exact div_nonneg (mul_nonneg (hr1_nn p.1) (hr2_nn p.2)) h1S_nn
        linarith
      linarith
    refine hmis_le.trans ?_
    set N : ℕ := max B D
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hm0_eq : m0 = 1 / ((N : ℝ) + 1) := by
      dsimp [m0, N]; rcases le_total B D with hle | hle
      · rw [max_eq_right hle, min_eq_right]
        exact one_div_le_one_div_of_le hBpos (by exact_mod_cast Nat.add_le_add_right hle 1)
      · rw [max_eq_left hle, min_eq_left]
        exact one_div_le_one_div_of_le hDpos (by exact_mod_cast Nat.add_le_add_right hle 1)
    have hL_le_N : L ≤ (N : ℝ) := by
      dsimp [N]; rcases le_total B D with hle | hle
      · rw [max_eq_right hle]; exact hLD
      · rw [max_eq_left hle]; exact hLB
    set lo : ℕ := max A C; set hi : ℕ := min (A + B) (C + D)
    have hAC' := abs_le.mp hAC; have hBD' := abs_le.mp hBD
    have hbound : (N : ℝ) + 1 - 3 * h ≤ (hi : ℝ) + 1 - (lo : ℝ) := by
      have hloA : (lo : ℝ) ≤ (A : ℝ) + h := by dsimp [lo]; rw [Nat.cast_max]; exact max_le (by linarith) (by linarith)
      have hloC : (lo : ℝ) ≤ (C : ℝ) + h := by dsimp [lo]; rw [Nat.cast_max]; exact max_le (by linarith) (by linarith)
      have hhiA : (A : ℝ) + (B : ℝ) - 2 * h ≤ (hi : ℝ) := by dsimp [hi]; rw [Nat.cast_min, Nat.cast_add, Nat.cast_add]; exact le_min (by linarith) (by linarith)
      have hhiC : (C : ℝ) + (D : ℝ) - 2 * h ≤ (hi : ℝ) := by dsimp [hi]; rw [Nat.cast_min, Nat.cast_add, Nat.cast_add]; exact le_min (by linarith) (by linarith)
      dsimp [N]; rw [Nat.cast_max]; rcases le_total (B : ℝ) (D : ℝ) with hle | hle
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hle]; linarith
    by_cases hlh : lo ≤ hi
    · have hM_card : hi + 1 - lo ≤ M.card := by
        rw [← Nat.card_Icc lo hi]
        refine Finset.card_le_card_of_injOn
          (fun x => (⟨(x - A) % (B + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
                     ⟨(x - C) % (D + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) ?_ ?_
        · intro x hx; simp only [Finset.mem_coe, Finset.mem_Icc] at hx
          have h1 : (x - A) % (B + 1) = x - A := Nat.mod_eq_of_lt (by omega)
          have h2 : (x - C) % (D + 1) = x - C := Nat.mod_eq_of_lt (by omega)
          simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2]; omega
        · intro x₁ hx₁ x₂ hx₂ heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hx₁ hx₂
          have h1 := congrArg (fun p : Fin (B + 1) × Fin (D + 1) => (p.1 : ℕ)) heq; dsimp at h1
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      have hM_real : (N : ℝ) + 1 - 3 * h ≤ (M.card : ℝ) := by
        have h1 : (hi : ℝ) + 1 - (lo : ℝ) ≤ (M.card : ℝ) := by
          have : ((hi + 1 - lo : ℕ) : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hM_card
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this; exact this
        linarith
      rw [hS_eq, hm0_eq]
      have h1 : 1 - (M.card : ℝ) * (1 / ((N : ℝ) + 1)) ≤ 3 * h / ((N : ℝ) + 1) := by
        rw [mul_one_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]; linarith
      exact h1.trans (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))
    · have hle0 : (N : ℝ) + 1 - 3 * h ≤ 0 := by
        have : (hi : ℝ) + 1 ≤ (lo : ℝ) := by exact_mod_cast (by omega : hi + 1 ≤ lo)
        linarith
      have hS_nn : 0 ≤ S := by rw [hS_eq]; positivity
      have h1_le : (1 : ℝ) ≤ 3 * h / (L + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith
