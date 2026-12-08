-- Prove2me | solution 1 for QBehNSA.proposition_S3
-- status  : ACCEPTED   (prove)
-- author  : @Zehao Jin
-- created : 2026-12-08T18:47:42.969073+00:00
-- url     : https://prove2.me/submissions/c2e7f645-6f93-44fa-865c-c411062a2f78

import Mathlib

namespace QBehNSAS3Aux

/-- Entries `b i` at positions `(i, σ i)`. -/
noncomputable def Q {m : ℕ} (σ : Fin m → Fin m) (b : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if j = σ i then b i else 0

/-- Diagonal `a` plus entries `b i` at positions `(i, σ i)`. -/
noncomputable def M {m : ℕ} (σ : Fin m → Fin m) (a b : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal a + Q σ b

lemma Q_mul_Q {m : ℕ} (σ : Fin m → Fin m) (hσ : ∀ i, σ (σ i) = i) (b : Fin m → ℝ)
    (i j : Fin m) : (Q σ b * Q σ b) i j = if j = i then b i * b (σ i) else 0 := by
  simp only [Q, Matrix.mul_apply, Matrix.of_apply]
  have : ∀ l : Fin m, ((if l = σ i then b i else 0) * (if j = σ l then b l else 0)) =
      if l = σ i then (if j = i then b i * b (σ i) else 0) else 0 := by
    intro l
    by_cases hl : l = σ i
    · rw [if_pos hl, if_pos hl, hl, hσ]
      split_ifs <;> ring
    · rw [if_neg hl, if_neg hl, zero_mul]
  rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_ite_eq']
  simp

lemma M_transpose {m : ℕ} (σ : Fin m → Fin m) (hσ : ∀ i, σ (σ i) = i) (a b : Fin m → ℝ)
    (hb : ∀ i, b (σ i) = b i) : Matrix.transpose (M σ a b) = M σ a b := by
  ext i j
  simp only [M, Q, Matrix.transpose_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.of_apply]
  have h2 : (i = σ j) ↔ (j = σ i) := by
    constructor
    · intro h; rw [h, hσ]
    · intro h; rw [h, hσ]
  by_cases h1 : i = j
  · subst h1; rfl
  · by_cases h3 : j = σ i
    · have h4 : i = σ j := h2.mpr h3
      rw [if_neg (Ne.symm h1), if_neg h1, if_pos h3, if_pos h4, h3, hb]
    · have h4 : ¬ i = σ j := fun h => h3 (h2.mp h)
      rw [if_neg (Ne.symm h1), if_neg h1, if_neg h3, if_neg h4]

lemma M_mul_self {m : ℕ} (σ : Fin m → Fin m) (hσ : ∀ i, σ (σ i) = i) (a b : Fin m → ℝ)
    (hb : ∀ i, b (σ i) = b i) (h1 : ∀ i, a i ^ 2 + b i ^ 2 = a i)
    (h2 : ∀ i, b i * (a i + a (σ i)) = b i) : M σ a b * M σ a b = M σ a b := by
  ext i j
  simp only [M, add_mul, mul_add, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Q_mul_Q σ hσ, Matrix.diagonal_apply]
  simp only [Q, Matrix.of_apply, hb]
  have e1 := h1 i
  have e2 := h2 i
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    by_cases hs : i = σ i
    · rw [if_pos hs]
      rw [← hs] at e2
      nlinarith [e1, e2]
    · rw [if_neg hs]
      nlinarith [e1]
  · simp only [if_neg hij, if_neg (Ne.symm hij)]
    by_cases hs : j = σ i
    · subst hs
      simp only [if_true]
      nlinarith [e2]
    · rw [if_neg hs]; ring

/-- Conjugating by the reversal permutation preserves the hypotheses. -/
lemma rev_hyps {m : ℕ} (σ : Fin m → Fin m) (hσ : ∀ i, σ (σ i) = i) (a b : Fin m → ℝ)
    (hb : ∀ i, b (σ i) = b i) (h1 : ∀ i, a i ^ 2 + b i ^ 2 = a i)
    (h2 : ∀ i, b i * (a i + a (σ i)) = b i) :
    (∀ i, (fun i : Fin m => (σ i.rev).rev) ((fun i : Fin m => (σ i.rev).rev) i) = i) ∧
    (∀ i, (fun i : Fin m => b i.rev) ((fun i : Fin m => (σ i.rev).rev) i) = (fun i : Fin m => b i.rev) i) ∧
    (∀ i, (fun i : Fin m => a i.rev) i ^ 2 + (fun i : Fin m => b i.rev) i ^ 2 = (fun i : Fin m => a i.rev) i) ∧
    (∀ i, (fun i : Fin m => b i.rev) i * ((fun i : Fin m => a i.rev) i +
      (fun i : Fin m => a i.rev) ((fun i : Fin m => (σ i.rev).rev) i)) = (fun i : Fin m => b i.rev) i) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simp [hσ]
  · simp [hb]
  · exact h1 _
  · simpa using h2 i.rev

/-- The involution `0 ↦ 0`, `i ↦ m - i` on `Fin m`. -/
def sig {m : ℕ} (i : Fin m) : Fin m :=
  if h : (i : ℕ) = 0 then i else ⟨m - i, by omega⟩

lemma sig_sig {m : ℕ} (i : Fin m) : sig (sig i) = i := by
  unfold sig
  by_cases h : (i : ℕ) = 0
  · simp [h]
  · rw [dif_neg h]
    have h' : ¬ (m - (i : ℕ)) = 0 := by omega
    simp only [h', dite_false]
    ext; simp; omega

lemma sig_cast {m : ℕ} (i : Fin m) : ((i : ℕ) : ℝ) * (((i : ℕ) : ℝ) + ((sig i : ℕ) : ℝ)) =
    ((i : ℕ) : ℝ) * (m : ℝ) := by
  unfold sig
  by_cases h : (i : ℕ) = 0
  · simp [h]
  · rw [dif_neg h]
    simp only
    rw [Nat.cast_sub (by omega)]
    ring

noncomputable def aa {m : ℕ} (i : Fin m) : ℝ := ((i : ℕ) : ℝ) / m

noncomputable def bb {m : ℕ} (s : ℝ) (i : Fin m) : ℝ :=
  s * (Real.sqrt (((i : ℕ) : ℝ) * ((sig i : ℕ) : ℝ)) / m)

lemma bb_sig {m : ℕ} (s : ℝ) (i : Fin m) : bb s (sig i) = bb s i := by
  unfold bb; rw [sig_sig, mul_comm (((sig i : ℕ) : ℝ))]

lemma hyp1 {m : ℕ} (s : ℝ) (hs : s ^ 2 = 1) (i : Fin m) : aa i ^ 2 + bb s i ^ 2 = aa i := by
  have hm : (m : ℝ) ≠ 0 := by have := i.pos; positivity
  unfold aa bb
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), hs]
  have := sig_cast i
  field_simp
  linear_combination this

lemma hyp2 {m : ℕ} (s : ℝ) (i : Fin m) : bb s i * (aa i + aa (sig i)) = bb s i := by
  have hm : (m : ℝ) ≠ 0 := by have := i.pos; positivity
  by_cases h : (i : ℕ) = 0
  · unfold bb; simp [h]
  · have : aa i + aa (sig i) = 1 := by
      unfold aa sig
      rw [dif_neg h]
      simp only
      rw [Nat.cast_sub (by omega)]
      field_simp
      ring
    rw [this, mul_one]

end QBehNSAS3Aux

open QBehNSAS3Aux in
theorem solution (m : ℕ) (hm : 3 ≤ m) :
    ∃ P : Fin 4 → Matrix (Fin m) (Fin m) ℝ,
      (∀ i, Matrix.transpose (P i) = P i ∧ P i * P i = P i) ∧
      ∑ i, P i = (2 - 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hpm : ∀ s : ℝ, s ^ 2 = 1 →
      Matrix.transpose (M (m := m) sig aa (bb s)) = M (m := m) sig aa (bb s) ∧
        M (m := m) sig aa (bb s) * M (m := m) sig aa (bb s) = M (m := m) sig aa (bb s) := fun s hs =>
    ⟨M_transpose sig sig_sig aa (bb s) (bb_sig s),
      M_mul_self sig sig_sig aa (bb s) (bb_sig s) (hyp1 s hs) (hyp2 s)⟩
  have hpm' : ∀ s : ℝ, s ^ 2 = 1 →
      Matrix.transpose (M (fun i : Fin m => (sig i.rev).rev) (fun i : Fin m => aa i.rev) (fun i : Fin m => bb s i.rev)) =
          M (fun i : Fin m => (sig i.rev).rev) (fun i : Fin m => aa i.rev) (fun i : Fin m => bb s i.rev) ∧
        M (fun i : Fin m => (sig i.rev).rev) (fun i : Fin m => aa i.rev) (fun i : Fin m => bb s i.rev) *
          M (fun i : Fin m => (sig i.rev).rev) (fun i : Fin m => aa i.rev) (fun i : Fin m => bb s i.rev) =
          M (fun i : Fin m => (sig i.rev).rev) (fun i : Fin m => aa i.rev) (fun i : Fin m => bb s i.rev) := by
    intro s hs
    obtain ⟨g1, g2, g3, g4⟩ := rev_hyps sig sig_sig aa (bb s) (bb_sig s) (hyp1 s hs) (hyp2 s)
    exact ⟨M_transpose _ g1 _ _ g2, M_mul_self _ g1 _ _ g2 g3 g4⟩
  refine ⟨![M sig aa (bb 1), M sig aa (bb (-1)),
    M (fun i : Fin m => (sig i.rev).rev) (fun i : Fin m => aa i.rev) (fun i : Fin m => bb 1 i.rev),
    M (fun i : Fin m => (sig i.rev).rev) (fun i : Fin m => aa i.rev) (fun i : Fin m => bb (-1) i.rev)], ?_, ?_⟩
  · intro k
    fin_cases k
    · exact hpm 1 (by norm_num)
    · exact hpm (-1) (by norm_num)
    · exact hpm' 1 (by norm_num)
    · exact hpm' (-1) (by norm_num)
  · rw [Fin.sum_univ_four]
    change M sig aa (bb 1) + M sig aa (bb (-1)) +
      M (fun i : Fin m => (sig i.rev).rev) (fun i : Fin m => aa i.rev) (fun i : Fin m => bb 1 i.rev) +
      M (fun i : Fin m => (sig i.rev).rev) (fun i : Fin m => aa i.rev)
        (fun i : Fin m => bb (-1) i.rev) = _
    ext i j
    simp only [Matrix.add_apply, M, Q, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hneg : ∀ k : Fin m, bb (-1) k = - bb 1 k := fun k => by unfold bb; ring
    simp only [hneg]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, mul_one]
      have hrev : 2 * (aa i + aa i.rev) = 2 - 2 / (m : ℝ) := by
        unfold aa
        rw [Fin.val_rev, Nat.cast_sub (by omega)]
        push_cast
        field_simp
        ring
      split_ifs <;> linarith
    · simp only [if_neg hij, mul_zero]
      split_ifs <;> ring
