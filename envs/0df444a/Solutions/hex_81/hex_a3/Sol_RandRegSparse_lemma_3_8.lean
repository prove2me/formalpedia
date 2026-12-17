-- Prove2me | solution 1 for RandRegSparse.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:16:29.733958+00:00
-- url     : https://prove2.me/submissions/d9270c3c-8277-4072-849c-729bc7dde5cb

import Mathlib
import Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility

namespace RandRegSparse.L38

open RandRegSparse

/-- The set of LP values. -/
def vals {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) : Set ℝ :=
  {v : ℝ | ∃ x : Fin n → Fin n → ℝ, IsFeasibleFlow E D x ∧ v = ∑ i, ∑ j, x i j}

lemma fulfilled_eq {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) :
    fulfilled E D = sSup (vals E D) := rfl

lemma val_le_n {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ n := by
  calc ∑ i, ∑ j, x i j ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hx.2.2.1 i)
    _ = n := by simp

lemma val_le_sum {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ ∑ j, D j := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => hx.2.2.2 j)

lemma zero_feasible {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    IsFeasibleFlow E D (fun _ _ => 0) := by
  refine ⟨fun _ _ => le_refl _, fun _ _ _ => rfl, fun i => by simp, fun j => by simpa using hD j⟩

lemma vals_nonempty {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    (vals E D).Nonempty := ⟨_, _, zero_feasible E hD, rfl⟩

lemma vals_bdd {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) :
    BddAbove (vals E D) := by
  refine ⟨n, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  exact val_le_n hx

lemma le_fulfilled {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} {x : Fin n → Fin n → ℝ}
    (hx : IsFeasibleFlow E D x) : ∑ i, ∑ j, x i j ≤ fulfilled E D :=
  le_csSup (vals_bdd E D) ⟨x, hx, rfl⟩

lemma fulfilled_le {n : ℕ} {E : Fin n → Fin n → Prop} {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    {b : ℝ} (hb : ∀ x, IsFeasibleFlow E D x → ∑ i, ∑ j, x i j ≤ b) : fulfilled E D ≤ b :=
  csSup_le (vals_nonempty E hD) (by rintro v ⟨x, hx, rfl⟩; exact hb x hx)

lemma fulfilled_nonneg {n : ℕ} (E : Fin n → Fin n → Prop) {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    0 ≤ fulfilled E D := by
  have := le_fulfilled (zero_feasible E hD)
  simpa using this

/-- `z(K_{n,n}, D) = min(n, ∑ D)`. -/
lemma fulfilled_top {n : ℕ} {D : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j) :
    fulfilled (fun _ _ => True) D = min (n : ℝ) (∑ j, D j) := by
  apply le_antisymm
  · exact fulfilled_le hD (fun x hx => le_min (val_le_n hx) (val_le_sum hx))
  · set T := ∑ j, D j with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun j _ => hD j)
    rcases eq_or_lt_of_le hT0 with h0 | hpos
    · rw [← h0, min_eq_right (Nat.cast_nonneg n)]
      exact fulfilled_nonneg _ hD
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.cast_zero]
      exact le_trans (min_le_left _ _) (fulfilled_nonneg _ hD)
    set m := min (n : ℝ) T with hm
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hm0 : 0 ≤ m := le_min hnr.le hT0
    let x : Fin n → Fin n → ℝ := fun _ j => D j * m / (n * T)
    have hfeas : IsFeasibleFlow (fun _ _ => True) D x := by
      refine ⟨fun i j => ?_, fun i j h => absurd trivial h, fun i => ?_, fun j => ?_⟩
      · exact div_nonneg (mul_nonneg (hD j) hm0) (mul_nonneg hnr.le hT0)
      · have : ∑ j, x i j = m / n := by
          simp only [x, ← Finset.sum_div, ← Finset.sum_mul, ← hT]
          field_simp
        rw [this, div_le_one hnr]; exact min_le_left _ _
      · have : ∑ i, x i j = D j * (m / T) := by
          simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
        rw [this]
        have : m / T ≤ 1 := by rw [div_le_one hpos]; exact min_le_right _ _
        nlinarith [hD j]
    have hval : ∑ i, ∑ j, x i j = m := by
      simp only [x, ← Finset.sum_div, ← Finset.sum_mul, ← hT, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [← hval]; exact le_fulfilled hfeas

/-- Monotonicity of `z(G, ·)`. -/
lemma fulfilled_mono {n : ℕ} (E : Fin n → Fin n → Prop) {D D' : Fin n → ℝ} (hD : ∀ j, 0 ≤ D j)
    (hle : ∀ j, D j ≤ D' j) : fulfilled E D ≤ fulfilled E D' :=
  fulfilled_le hD (fun x hx =>
    le_fulfilled ⟨hx.1, hx.2.1, hx.2.2.1, fun j => (hx.2.2.2 j).trans (hle j)⟩)

/-- (A.16): `z(G, D) − z(G, D') ≤ ∑ (D − D')` for `0 ≤ D' ≤ D`, by column scaling. -/
lemma fulfilled_sub_le {n : ℕ} (E : Fin n → Fin n → Prop) {D D' : Fin n → ℝ}
    (h : ∀ j, 0 ≤ D' j ∧ D' j ≤ D j) :
    fulfilled E D ≤ fulfilled E D' + ∑ j, (D j - D' j) := by
  have hD : ∀ j, 0 ≤ D j := fun j => (h j).1.trans (h j).2
  apply fulfilled_le hD
  intro x hx
  set c : Fin n → ℝ := fun j => ∑ i, x i j with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg (fun i _ => hx.1 i j)
  let s : Fin n → ℝ := fun j => if c j ≤ D' j then 1 else D' j / c j
  have hs0 : ∀ j, 0 ≤ s j := by
    intro j; simp only [s]; split_ifs
    · norm_num
    · exact div_nonneg (h j).1 (hc0 j)
  have hs1 : ∀ j, s j ≤ 1 := by
    intro j; simp only [s]; split_ifs with hj
    · exact le_refl _
    · push_neg at hj
      rw [div_le_one ((h j).1.trans_lt hj)]; exact hj.le
  have hcs : ∀ j, c j * s j = min (c j) (D' j) := by
    intro j; simp only [s]; split_ifs with hj
    · rw [mul_one, min_eq_left hj]
    · push_neg at hj
      have : c j ≠ 0 := ((h j).1.trans_lt hj).ne'
      rw [min_eq_right hj.le]; field_simp
  let x' : Fin n → Fin n → ℝ := fun i j => x i j * s j
  have hfeas : IsFeasibleFlow E D' x' := by
    refine ⟨fun i j => mul_nonneg (hx.1 i j) (hs0 j), fun i j hE => by simp [x', hx.2.1 i j hE],
      fun i => ?_, fun j => ?_⟩
    · calc ∑ j, x' i j ≤ ∑ j, x i j :=
            Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (hx.1 i j) (hs1 j))
        _ ≤ 1 := hx.2.2.1 i
    · have : ∑ i, x' i j = c j * s j := by simp [x', c, Finset.sum_mul]
      rw [this, hcs]; exact min_le_right _ _
  have h1 := le_fulfilled hfeas
  have hval : ∑ i, ∑ j, x' i j = ∑ j, min (c j) (D' j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hcs]; simp [x', c, Finset.sum_mul]
  have hval0 : ∑ i, ∑ j, x i j = ∑ j, c j := by rw [Finset.sum_comm]
  have hmin : ∀ j, c j - (D j - D' j) ≤ min (c j) (D' j) := by
    intro j
    apply le_min
    · linarith [(h j).2]
    · linarith [hx.2.2.2 j]
  have : ∑ j, c j - ∑ j, (D j - D' j) ≤ ∑ j, min (c j) (D' j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum (fun j _ => hmin j)
  linarith

end RandRegSparse.L38

open RandRegSparse RandRegSparse.L38 in
theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (E : Fin n → Fin n → Prop) :
    (∀ D : Fin n → ℝ, (∀ j, 0 ≤ D j) → ∀ (j : Fin n) (r : ℝ), r ∈ Set.Icc (0 : ℝ) (1 / p) →
        flexLoss E (D + Pi.single j r) ≤ flexLoss E D + r) ∧
    (∀ D D' : Fin n → ℝ, (∀ j, 0 ≤ D' j ∧ D' j ≤ D j) → ∑ j, D j ≤ (n : ℝ) →
        flexLoss E D' ≤ flexLoss E D) := by
  constructor
  · intro D hD j r hr
    have hr0 : 0 ≤ r := hr.1
    have hle : ∀ k, D k ≤ (D + Pi.single j r : Fin n → ℝ) k := by
      intro k
      simp only [Pi.add_apply]
      by_cases hk : k = j
      · subst hk; simp [hr0]
      · simp [Pi.single_apply, hk]
    have hD' : ∀ k, 0 ≤ (D + Pi.single j r : Fin n → ℝ) k := fun k => (hD k).trans (hle k)
    have hsum : ∑ k, (D + Pi.single j r : Fin n → ℝ) k = ∑ k, D k + r := by
      simp [Finset.sum_add_distrib]
    unfold flexLoss
    rw [fulfilled_top hD, fulfilled_top hD', hsum]
    have h1 := fulfilled_mono E hD hle
    have h2 : min (n : ℝ) (∑ k, D k + r) ≤ min (n : ℝ) (∑ k, D k) + r := by
      rcases le_total (n : ℝ) (∑ k, D k) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; linarith
      · rw [min_eq_right h]; exact min_le_right _ _
    linarith
  · intro D D' h hsum
    have hD : ∀ j, 0 ≤ D j := fun j => (h j).1.trans (h j).2
    have hD' : ∀ j, 0 ≤ D' j := fun j => (h j).1
    have hsum' : ∑ j, D' j ≤ ∑ j, D j := Finset.sum_le_sum (fun j _ => (h j).2)
    unfold flexLoss
    rw [fulfilled_top hD, fulfilled_top hD', min_eq_right hsum, min_eq_right (hsum'.trans hsum)]
    have := fulfilled_sub_le E h
    have hs : ∑ j, (D j - D' j) = ∑ j, D j - ∑ j, D' j := Finset.sum_sub_distrib _ _
    linarith
