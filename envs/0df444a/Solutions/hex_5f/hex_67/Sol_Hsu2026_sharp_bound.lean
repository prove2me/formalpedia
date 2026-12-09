-- Prove2me | solution 1 for Hsu2026.sharp_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:45:06.530473+00:00
-- url     : https://prove2.me/submissions/a0c532d9-0632-470a-a116-c139c295ad1d

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

lemma sb_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ sharpMatrix n i j := by
  unfold sharpMatrix
  split_ifs <;> norm_num

lemma sb_support (n : ℕ) (i j : Fin n) (h : sharpMatrix n i j ≠ 0) :
    j.val ≤ i.val ∧ i.val ≤ j.val + 1 := by
  unfold sharpMatrix at h
  split_ifs at h with h1 h2 h3
  · omega
  · exact absurd rfl h
  · rcases h3 with h3 | h3
    · subst h3; omega
    · omega
  · exact absurd rfl h

lemma sb_diag (n : ℕ) (i : Fin n) : 0 < sharpMatrix n i i := by
  unfold sharpMatrix
  split_ifs <;> simp_all

lemma sb_sub (n : ℕ) (i j : Fin n) (h : j.val + 1 = i.val) : 0 < sharpMatrix n i j := by
  unfold sharpMatrix
  split_ifs with h1 h2 h3
  · omega
  · omega
  · norm_num
  · exact absurd (Or.inr h) h3

lemma sb_pow_nonneg (n k : ℕ) (i j : Fin n) : 0 ≤ (sharpMatrix n ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (ih i m) (sb_nonneg n m j)

lemma sb_pow_support (n k : ℕ) (i j : Fin n) (h : (sharpMatrix n ^ k) i j ≠ 0) :
    j.val ≤ i.val ∧ i.val ≤ j.val + k := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply] at h
    split_ifs at h with h1
    · subst h1; omega
    · exact absurd rfl h
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := ih i m (left_ne_zero_of_mul hm)
    have h2 := sb_support n m j (right_ne_zero_of_mul hm)
    omega

lemma sb_pow_pos (n k : ℕ) (hn : 1 ≤ n) (i : Fin n) (hi : i.val ≤ k) :
    0 < (sharpMatrix n ^ k) i ⟨0, by omega⟩ := by
  induction k generalizing i with
  | zero =>
    have : i = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    rw [this]
    simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0]
      have hpos : 0 < sharpMatrix n ⟨0, by omega⟩ ⟨0, by omega⟩ *
          (sharpMatrix n ^ k) ⟨0, by omega⟩ ⟨0, by omega⟩ :=
        mul_pos (sb_diag n _) (ih _ (by simp))
      refine lt_of_lt_of_le hpos ?_
      exact Finset.single_le_sum (f := fun m => sharpMatrix n ⟨0, by omega⟩ m *
          (sharpMatrix n ^ k) m ⟨0, by omega⟩)
        (fun m _ => mul_nonneg (sb_nonneg n _ _) (sb_pow_nonneg n k _ _)) (Finset.mem_univ _)
    · set i' : Fin n := ⟨i.val - 1, by omega⟩
      have hpos : 0 < sharpMatrix n i i' * (sharpMatrix n ^ k) i' ⟨0, by omega⟩ :=
        mul_pos (sb_sub n i i' (by simp [i']; omega)) (ih i' (by simp [i']; omega))
      refine lt_of_lt_of_le hpos ?_
      exact Finset.single_le_sum (f := fun m => sharpMatrix n i m *
          (sharpMatrix n ^ k) m ⟨0, by omega⟩)
        (fun m _ => mul_nonneg (sb_nonneg n _ _) (sb_pow_nonneg n k _ _)) (Finset.mem_univ _)

lemma sb_pred_closed (n : ℕ) (hn : 1 ≤ n) (X : Finset (Fin n))
    (hX : ∀ y ∈ X, 1 ≤ y.val → (⟨y.val - 1, by omega⟩ : Fin n) ∈ X) (hne : X.Nonempty) :
    (⟨0, by omega⟩ : Fin n) ∈ X := by
  obtain ⟨y, hy⟩ := hne
  have key : ∀ d, ∀ y ∈ X, d ≤ y.val → (⟨y.val - d, by omega⟩ : Fin n) ∈ X := by
    intro d
    induction d with
    | zero => intro y hy _; simpa using hy
    | succ d ih =>
      intro y hy hd
      have h1 := ih y hy (by omega)
      have h2 := hX _ h1 (by simp; omega)
      have : (⟨y.val - (d + 1), by omega⟩ : Fin n) = ⟨(y.val - d) - 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [this]; exact h2
  have := key y.val y hy le_rfl
  simpa using this

lemma sb_sarymsakov (n : ℕ) (hn : 2 ≤ n) : IsSarymsakov (sharpMatrix n) := by
  refine ⟨⟨sb_nonneg n, fun i => ?_⟩, ?_⟩
  · unfold sharpMatrix
    by_cases h0 : i.val = 0
    · simp only [h0, if_true]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
      · simp
      · intro b _ hb
        have : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    · simp only [h0, if_false]
      set i' : Fin n := ⟨i.val - 1, by omega⟩
      have hii' : i ≠ i' := fun h => by
        have := congrArg Fin.val h; simp [i'] at this; omega
      have hpt : ∀ j : Fin n, (if j = i ∨ j.val + 1 = i.val then (1 / 2 : ℝ) else 0) =
          (if j = i then 1 / 2 else 0) + (if j = i' then 1 / 2 else 0) := by
        intro j
        have e : j.val + 1 = i.val ↔ j = i' := by
          constructor
          · intro h; exact Fin.ext (by simp [i']; omega)
          · intro h; rw [h]; simp [i']; omega
        simp only [e]
        by_cases h1 : j = i
        · simp [h1, hii']
        · by_cases h2 : j = i'
          · simp [h1, h2, Ne.symm hii']
          · simp [h1, h2]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp; norm_num
  · intro I J hI hJ hIJ
    by_contra hc
    push Not at hc
    obtain ⟨hint, hcard⟩ := hc
    have hint' : consequent (sharpMatrix n) I ∩ consequent (sharpMatrix n) J = ∅ := hint
    have hsub : ∀ X : Finset (Fin n), X ⊆ consequent (sharpMatrix n) X := by
      intro X x hx
      simp only [consequent, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, sb_diag n x⟩
    have hpredF : ∀ X : Finset (Fin n), ∀ y ∈ X, 1 ≤ y.val →
        (⟨y.val - 1, by omega⟩ : Fin n) ∈ consequent (sharpMatrix n) X := by
      intro X y hy h1
      simp only [consequent, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨y, hy, sb_sub n y _ (by simp; omega)⟩
    have hU : I ∪ J ⊆ consequent (sharpMatrix n) I ∪ consequent (sharpMatrix n) J :=
      Finset.union_subset_union (hsub I) (hsub J)
    have heq := Finset.eq_of_subset_of_card_le hU hcard
    have hn1 : 1 ≤ n := by omega
    have closed : ∀ X Y : Finset (Fin n), (X = I ∧ Y = J) ∨ (X = J ∧ Y = I) →
        ∀ y ∈ X, 1 ≤ y.val → (⟨y.val - 1, by omega⟩ : Fin n) ∈ X := by
      intro X Y hXY y hy h1
      have hF := hpredF X y hy h1
      have hmem : (⟨y.val - 1, by omega⟩ : Fin n) ∈ I ∪ J := by
        rw [heq]
        rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.mem_union_left _ hF
        · exact Finset.mem_union_right _ hF
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases Finset.mem_union.1 hmem with h | h
        · exact h
        · exfalso
          have : (⟨y.val - 1, by omega⟩ : Fin n) ∈
              consequent (sharpMatrix n) X ∩ consequent (sharpMatrix n) Y :=
            Finset.mem_inter.2 ⟨hF, hsub _ h⟩
          rw [hint'] at this; simp at this
      · rcases Finset.mem_union.1 hmem with h | h
        · exfalso
          have : (⟨y.val - 1, by omega⟩ : Fin n) ∈
              consequent (sharpMatrix n) Y ∩ consequent (sharpMatrix n) X :=
            Finset.mem_inter.2 ⟨hsub _ h, hF⟩
          rw [hint'] at this; simp at this
        · exact h
    have h0I := sb_pred_closed n hn1 I (closed I J (Or.inl ⟨rfl, rfl⟩)) hI
    have h0J := sb_pred_closed n hn1 J (closed J I (Or.inr ⟨rfl, rfl⟩)) hJ
    exact Finset.disjoint_left.1 hIJ h0I h0J

theorem solution {n : ℕ} (hn : 2 ≤ n) :
    IsSarymsakov (sharpMatrix n) ∧
    (∀ k < n - 1, ∀ l : Fin n,
      ¬ (0 < (sharpMatrix n ^ k) ⟨0, by omega⟩ l ∧ 0 < (sharpMatrix n ^ k) ⟨n - 1, by omega⟩ l)) ∧
    ∀ i : Fin n, 0 < (sharpMatrix n ^ (n - 1)) i ⟨0, by omega⟩ := by
  refine ⟨sb_sarymsakov n hn, ?_, ?_⟩
  · intro k hk l ⟨h1, h2⟩
    have a := sb_pow_support n k _ l h1.ne'
    have b := sb_pow_support n k _ l h2.ne'
    simp at a b
    omega
  · intro i
    exact sb_pow_pos n (n - 1) (by omega) i (by omega)
