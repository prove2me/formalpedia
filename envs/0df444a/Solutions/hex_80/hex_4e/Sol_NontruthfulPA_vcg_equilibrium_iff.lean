-- Prove2me | solution 1 for NontruthfulPA.vcg_equilibrium_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:25:17.870671+00:00
-- url     : https://prove2.me/submissions/13e4eb4c-bcf1-4908-a8d2-bc0cb25b1652

import Mathlib
import Definitions.hex_fa.hex_68.Def_NontruthfulPA_Model

open NontruthfulPA

theorem vcgEq_payV_ext {k n : ℕ} (hkn : k ≤ n) {α : ℕ → ℝ} (hα : IsPosVec k α)
    (c : ℕ → ℝ) (r : ℕ) :
    payV k α c r = ∑ t ∈ Finset.Ico r n, (α t - α (t + 1)) * c (t + 1) := by
  unfold payV
  apply Finset.sum_subset
  · intro t ht
    simp only [Finset.mem_Ico] at ht ⊢
    omega
  · intro t ht hnt
    simp only [Finset.mem_Ico] at ht hnt
    have h1 : α t = 0 := hα.2.2 t (by omega)
    have h2 : α (t + 1) = 0 := hα.2.2 (t + 1) (by omega)
    simp [h1, h2]

theorem vcgEq_dev_down {k n : ℕ} (hkn : k ≤ n) {α : ℕ → ℝ} (hα : IsPosVec k α)
    (c : ℕ → ℝ) (i r : ℕ) (x : ℝ) (hir : i < r) :
    payV k α (devBids c i r x) r = payV k α c r := by
  rw [vcgEq_payV_ext hkn hα, vcgEq_payV_ext hkn hα]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Finset.mem_Ico] at ht
  have : devBids c i r x (t + 1) = c (t + 1) := by
    simp only [devBids, insertRank, removeRank]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1
  rw [this]

theorem vcgEq_dev_up {k n : ℕ} (hkn : k ≤ n) {α : ℕ → ℝ} (hα : IsPosVec k α)
    (c : ℕ → ℝ) (i r : ℕ) (x : ℝ) (hri : r < i) (hin : i ≤ n) :
    payV k α (devBids c i r x) r =
      (α r - α (r + 1)) * c r +
        ∑ t ∈ Finset.Ico (r + 1) i, (α t - α (t + 1)) * c t + payV k α c i := by
  rw [vcgEq_payV_ext hkn hα, vcgEq_payV_ext hkn hα,
    ← Finset.sum_Ico_consecutive _ hri.le hin, Finset.sum_eq_sum_Ico_succ_bot hri]
  have e1 : devBids c i r x (r + 1) = c r := by
    simp only [devBids, insertRank, removeRank]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1
  rw [e1]
  have e2 : ∑ t ∈ Finset.Ico (r + 1) i, (α t - α (t + 1)) * devBids c i r x (t + 1) =
      ∑ t ∈ Finset.Ico (r + 1) i, (α t - α (t + 1)) * c t := by
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_Ico] at ht
    simp only [devBids, insertRank, removeRank]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 2
  have e3 : ∑ t ∈ Finset.Ico i n, (α t - α (t + 1)) * devBids c i r x (t + 1) =
      ∑ t ∈ Finset.Ico i n, (α t - α (t + 1)) * c (t + 1) := by
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_Ico] at ht
    simp only [devBids, insertRank, removeRank]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 2
  rw [e2, e3]

theorem vcgEq_down_diff {k n : ℕ} (hkn : k ≤ n) {α : ℕ → ℝ} (hα : IsPosVec k α)
    (c : ℕ → ℝ) (i j : ℕ) (hij : i < j) (hjn : j ≤ n) :
    payV k α c i = (α i - α (i + 1)) * c (i + 1) +
      ∑ t ∈ Finset.Ico (i + 1) j, (α t - α (t + 1)) * c (t + 1) + payV k α c j := by
  rw [vcgEq_payV_ext hkn hα, vcgEq_payV_ext hkn hα,
    ← Finset.sum_Ico_consecutive _ hij.le hjn, Finset.sum_eq_sum_Ico_succ_bot hij]

theorem solution {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : IsPosVec k α)
    (hβ : IsPosVec k β) {v b : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : Antitone v)
    (hb0 : ∀ i, 0 ≤ b i) (hb : Antitone b) :
    IsPDEquilibrium (payV k α) β v b (Equiv.refl (Fin n)) ↔
      ((∀ i j : Fin n, j < i →
          (β j - β i) * v i - ∑ t ∈ Finset.Ico ((j : ℕ) + 1) i, (α t - α (t + 1)) * padBids b t
            ≤ (α j - α (j + 1)) * padBids b j) ∧
        (∀ i j : Fin n, i < j →
          (α i - α (i + 1)) * padBids b (i + 1) ≤
            (β i - β j) * v i -
              ∑ t ∈ Finset.Ico ((i : ℕ) + 1) j, (α t - α (t + 1)) * padBids b (t + 1))) := by
  have hrank : rankBids (Equiv.refl (Fin n)) b = padBids b := rfl
  -- per-pair characterisation of the deviation condition
  have key : ∀ i r : Fin n,
      (β r * v i - payV k α (devBids (padBids b) i r (b i)) r ≤
        β i * v i - payV k α (padBids b) i) ↔
      ((r < i → (β r - β i) * v i -
          ∑ t ∈ Finset.Ico ((r : ℕ) + 1) i, (α t - α (t + 1)) * padBids b t
            ≤ (α r - α (r + 1)) * padBids b r) ∧
        (i < r → (α i - α (i + 1)) * padBids b (i + 1) ≤
            (β i - β r) * v i -
              ∑ t ∈ Finset.Ico ((i : ℕ) + 1) r, (α t - α (t + 1)) * padBids b (t + 1))) := by
    intro i r
    rcases lt_trichotomy (r : ℕ) i with h | h | h
    · have hri : r < i := h
      have hir : ¬ i < r := fun h' => absurd (lt_trans h' hri) (lt_irrefl _)
      rw [vcgEq_dev_up hkn hα _ i r _ h i.isLt.le]
      simp only [hri, hir, true_implies, false_implies, and_true]
      constructor <;> intro H <;> linarith
    · have hri : r = i := Fin.ext h
      subst hri
      simp only [lt_irrefl, false_implies, and_self, iff_true]
      apply le_of_eq
      rw [vcgEq_payV_ext hkn hα, vcgEq_payV_ext hkn hα]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      simp only [Finset.mem_Ico] at ht
      simp only [devBids, insertRank, removeRank]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      congr 2
    · have hir : i < r := h
      have hri : ¬ r < i := fun h' => absurd (lt_trans h' hir) (lt_irrefl _)
      rw [vcgEq_dev_down hkn hα _ i r _ h, vcgEq_down_diff hkn hα _ i r h r.isLt.le]
      simp only [hri, hir, true_implies, false_implies, true_and]
      constructor <;> intro H <;> linarith
  constructor
  · rintro ⟨-, -, hdev⟩
    rw [hrank] at hdev
    refine ⟨fun i j hji => ((key i j).1 (hdev i j)).1 hji,
      fun i j hij => ((key i j).1 (hdev i j)).2 hij⟩
  · rintro ⟨h23, h24⟩
    refine ⟨hb0, fun i j hij => hb hij.le, ?_⟩
    intro i r
    rw [hrank]
    exact (key i r).2 ⟨h23 i r, h24 i r⟩
