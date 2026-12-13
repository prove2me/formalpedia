-- Prove2me | solution 1 for CatalyticLorenzRE.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T19:02:35.768607+00:00
-- url     : https://prove2.me/submissions/323bc462-455f-436e-8345-4d1378a9c374

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace CatalyticLorenzRE
namespace L15

lemma diag_re {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ} (h : Pair.IsEffect Λ) (i : Fin n) :
    0 ≤ (Λ i i).re ∧ (Λ i i).re ≤ 1 := by
  have h1 : 0 ≤ Λ i i := h.1.diag_nonneg
  have h2 : 0 ≤ (1 - Λ) i i := h.2.diag_nonneg
  rw [Complex.nonneg_iff] at h1 h2
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h2
  exact ⟨h1.1, by linarith [h2.1]⟩

lemma tr_diag {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) :
    (Λ * diagonal (fun i => (d i : ℂ))).trace.re = ∑ i, (Λ i i).re * d i := by
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.re_sum]

lemma tr_diag' {n : ℕ} (Λ : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) :
    ((1 - Λ) * diagonal (fun i => (d i : ℂ))).trace.re = ∑ i, (1 - (Λ i i).re) * d i := by
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.re_sum]

lemma eff_diag {n : ℕ} (l : Fin n → ℝ) (h0 : ∀ i, 0 ≤ l i) (h1 : ∀ i, l i ≤ 1) :
    Pair.IsEffect (diagonal (fun i => (l i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_diagonal_iff]; intro i
    simpa using (Complex.zero_le_real.2 (h0 i))
  · have e : (1 : Matrix (Fin n) (Fin n) ℂ) - diagonal (fun i => (l i : ℂ)) =
        diagonal (fun i => ((1 - l i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [e, Matrix.posSemidef_diagonal_iff]; intro i
    have : (0:ℂ) ≤ ((1 - l i : ℝ) : ℂ) := Complex.zero_le_real.2 (by linarith [h1 i])
    simpa using this

lemma val_diag1 {n : ℕ} (l p : Fin n → ℝ) :
    ((diagonal (fun i => (l i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i => (p i : ℂ))).trace.re = ∑ i, l i * p i := by
  refine (tr_diag _ p).trans ?_
  simp

lemma val_diag2 {n : ℕ} (l p : Fin n → ℝ) :
    ((1 - (diagonal (fun i => (l i : ℂ)) : Matrix (Fin n) (Fin n) ℂ)) *
      diagonal (fun i => (p i : ℂ))).trace.re = ∑ i, (1 - l i) * p i := by
  refine (tr_diag' _ p).trans ?_
  simp

lemma pguess_bdd (X : CPair) (hX : X.IsFin) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    BddAbove {v : ℝ | ∃ Λ : Matrix X.toPair.ι X.toPair.ι ℂ, Pair.IsEffect Λ ∧
      v = t * (Λ * X.toPair.ρ).trace.re + (1 - t) * ((1 - Λ) * X.toPair.σ).trace.re} := by
  refine ⟨1, ?_⟩
  rintro v ⟨Λ, hΛ, rfl⟩
  have e1 : (Λ * X.toPair.ρ).trace.re = ∑ i, (Λ i i).re * X.p i := tr_diag Λ X.p
  have e2 : ((1 - Λ) * X.toPair.σ).trace.re = ∑ i, (1 - (Λ i i).re) * X.q i := tr_diag' Λ X.q
  rw [e1, e2]
  have a : ∑ i, (Λ i i).re * X.p i ≤ 1 := by
    calc _ ≤ ∑ i, X.p i := Finset.sum_le_sum (fun i _ => by
          have := diag_re hΛ i; nlinarith [hX.1.1 i])
      _ = 1 := hX.1.2
  have b : ∑ i, (1 - (Λ i i).re) * X.q i ≤ 1 := by
    calc _ ≤ ∑ i, X.q i := Finset.sum_le_sum (fun i _ => by
          have := diag_re hΛ i; nlinarith [hX.2.1.1 i])
      _ = 1 := hX.2.1.2
  nlinarith [ht.1, ht.2]

theorem lorenz_of_maj (X Y : CPair) (hX : X.IsFin) (h : ClassRelMaj X Y) :
    LorenzGE X.toPair Y.toPair := by
  intro t ht
  obtain ⟨M, hM0, hM1, hMp, hMq⟩ := h
  unfold Pair.pguess
  refine csSup_le ⟨_, 0, ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩, rfl⟩ ?_
  rintro v ⟨Λ', hΛ', rfl⟩
  set lam : Fin X.n → ℝ := fun x => ∑ y, M y x * (Λ' y y).re with hlam
  have hl0 : ∀ x, 0 ≤ lam x := fun x =>
    Finset.sum_nonneg (fun y _ => mul_nonneg (hM0 y x) (diag_re hΛ' y).1)
  have hl1 : ∀ x, lam x ≤ 1 := fun x => by
    calc lam x ≤ ∑ y, M y x := Finset.sum_le_sum (fun y _ => by
          have := diag_re hΛ' y; nlinarith [hM0 y x])
      _ = 1 := hM1 x
  have e1 : (Λ' * Y.toPair.ρ).trace.re = ∑ x, lam x * X.p x := by
    refine (tr_diag Λ' Y.p).trans ?_
    have : ∀ y, Y.p y = ∑ x, M y x * X.p x := fun y => by
      rw [← hMp]; rfl
    simp only [hlam, Finset.sum_mul]
    simp_rw [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring
  have e2 : ((1 - Λ') * Y.toPair.σ).trace.re = ∑ x, (1 - lam x) * X.q x := by
    refine (tr_diag' Λ' Y.q).trans ?_
    have : ∀ y, Y.q y = ∑ x, M y x * X.q x := fun y => by
      rw [← hMq]; rfl
    have h3 : ∀ x, 1 - lam x = ∑ y, M y x * (1 - (Λ' y y).re) := fun x => by
      simp only [hlam, mul_sub, Finset.sum_sub_distrib, mul_one, hM1 x]
    simp only [h3, Finset.sum_mul]
    simp_rw [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring
  have hE := eff_diag lam hl0 hl1
  refine le_csSup (pguess_bdd X hX t ht) ⟨diagonal (fun i => (lam i : ℂ)), hE, ?_⟩
  rw [e1, e2]
  have a1 := val_diag1 lam X.p
  have a2 := val_diag2 lam X.q
  exact congrArg₂ (· + ·) (congrArg (t * ·) a1.symm) (congrArg ((1 - t) * ·) a2.symm)


lemma sum_e {n m : ℕ} (F : Fin (n * m) → ℝ) :
    ∑ i, F i = ∑ a : Fin n, ∑ b : Fin m, F (finProdFinEquiv (a, b)) := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)) F, Fintype.sum_prod_type]

lemma binary_isFin {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : (CPair.binary t).IsFin := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [CPair.binary]
  · show ∑ i : Fin 2, ![(1:ℝ), 0] i = 1
    simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp [CPair.binary] <;> linarith
  · show ∑ i : Fin 2, ![t, 1 - t] i = 1
    simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp [CPair.binary]
    intro h; linarith

lemma tensor_isFin {X Y : CPair} (hX : X.IsFin) (hY : Y.IsFin) : (X.tensor Y).IsFin := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; exact mul_nonneg (hX.1.1 _) (hY.1.1 _)
  · refine (sum_e (n := X.n) (m := Y.n) (fun i => (X.tensor Y).p i)).trans ?_
    simp only [CPair.tensor, Equiv.symm_apply_apply]
    rw [← Finset.sum_mul_sum, hX.1.2, hY.1.2]; norm_num
  · intro i; exact mul_nonneg (hX.2.1.1 _) (hY.2.1.1 _)
  · refine (sum_e (n := X.n) (m := Y.n) (fun i => (X.tensor Y).q i)).trans ?_
    simp only [CPair.tensor, Equiv.symm_apply_apply]
    rw [← Finset.sum_mul_sum, hX.2.1.2, hY.2.1.2]; norm_num
  · intro i hi
    simp only [CPair.tensor] at hi ⊢
    rcases mul_eq_zero.1 hi with h | h
    · rw [hX.2.2 _ h]; simp
    · rw [hY.2.2 _ h]; simp

lemma eqone (X : CPair) (hX : X.IsFin) (h : ∀ i, X.p i = X.q i) :
    ClassRelMaj X CPair.one ∧ ClassRelMaj CPair.one X := by
  constructor
  · change ∃ M : Matrix (Fin 1) (Fin X.n) ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ j, ∑ i, M i j = 1) ∧
      M *ᵥ X.p = (fun _ : Fin 1 => (1:ℝ)) ∧ M *ᵥ X.q = (fun _ : Fin 1 => (1:ℝ))
    refine ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun j => by simp, ?_, ?_⟩
    · ext y; simp [Matrix.mulVec, dotProduct, hX.1.2]
    · ext y; simp [Matrix.mulVec, dotProduct, hX.2.1.2]
  · change ∃ M : Matrix (Fin X.n) (Fin 1) ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ j, ∑ i, M i j = 1) ∧
      M *ᵥ (fun _ : Fin 1 => (1:ℝ)) = X.p ∧ M *ᵥ (fun _ : Fin 1 => (1:ℝ)) = X.q
    refine ⟨fun i _ => X.q i, fun i _ => hX.2.1.1 i, fun j => hX.2.1.2, ?_, ?_⟩
    · ext y; simp [Matrix.mulVec, dotProduct, h]
    · ext y; simp [Matrix.mulVec, dotProduct]

lemma maj_tens_bin {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ClassRelMaj ((CPair.binary t).tensor (CPair.binary s)) (CPair.binary (t * s)) := by
  change ∃ M : Matrix (Fin 2) (Fin (2 * 2)) ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ j, ∑ i, M i j = 1) ∧
    M *ᵥ ((CPair.binary t).tensor (CPair.binary s)).p = (CPair.binary (t * s)).p ∧
    M *ᵥ ((CPair.binary t).tensor (CPair.binary s)).q = (CPair.binary (t * s)).q
  refine ⟨fun y i => if (finProdFinEquiv.symm i) = (0, 0) then (if y = 0 then 1 else 0)
      else (if y = 0 then 0 else 1), ?_, ?_, ?_, ?_⟩
  · intro y i; dsimp only; split_ifs <;> simp
  · intro i; dsimp only; simp only [Fin.sum_univ_two]; split_ifs <;> simp_all
  · ext y
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_e]
    fin_cases y <;>
    simp [CPair.tensor, CPair.binary, Fin.sum_univ_two]
  · ext y
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_e]
    fin_cases y <;>
    simp [CPair.tensor, CPair.binary, Fin.sum_univ_two] <;> ring

lemma maj_bin_tens {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ClassRelMaj (CPair.binary (t * s)) ((CPair.binary t).tensor (CPair.binary s)) := by
  change ∃ M : Matrix (Fin (2 * 2)) (Fin 2) ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ j, ∑ i, M i j = 1) ∧
    M *ᵥ (CPair.binary (t * s)).p = ((CPair.binary t).tensor (CPair.binary s)).p ∧
    M *ᵥ (CPair.binary (t * s)).q = ((CPair.binary t).tensor (CPair.binary s)).q
  have hne : 1 - t * s ≠ 0 := by nlinarith [mul_nonneg ht0 hs0, mul_lt_one_of_nonneg_of_lt_one_left ht0 ht1 hs1.le]
  have hpos : 0 < 1 - t * s := lt_of_le_of_ne (by nlinarith) (Ne.symm hne)
  refine ⟨fun i j => if j = 0 then (if finProdFinEquiv.symm i = (0, 0) then 1 else 0)
      else (if finProdFinEquiv.symm i = (0, 0) then 0 else
        ((CPair.binary t).q (finProdFinEquiv.symm i).1 *
          (CPair.binary s).q (finProdFinEquiv.symm i).2) / (1 - t * s)), ?_, ?_, ?_, ?_⟩
  · intro i j
    have h1 : ∀ a : Fin 2, 0 ≤ (CPair.binary t).q a := by
      intro a; fin_cases a <;> simp [CPair.binary] <;> linarith
    have h2 : ∀ a : Fin 2, 0 ≤ (CPair.binary s).q a := by
      intro a; fin_cases a <;> simp [CPair.binary] <;> linarith
    dsimp only
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (h1 _) (h2 _)) hpos.le
  · intro j
    rw [sum_e]
    fin_cases j
    · simp only [Fin.sum_univ_two, Equiv.symm_apply_apply]
      simp
    · simp [Fin.sum_univ_two, CPair.binary]
      field_simp
      ring
  · ext i
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [CPair.tensor, CPair.binary]
  · ext i
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [CPair.tensor, CPair.binary] <;> field_simp

lemma maj_bin_bin {t s : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) (hs1 : s < 1) :
    ClassRelMaj (CPair.binary t) (CPair.binary s) := by
  change ∃ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ j, ∑ i, M i j = 1) ∧
    M *ᵥ (CPair.binary t).p = (CPair.binary s).p ∧ M *ᵥ (CPair.binary t).q = (CPair.binary s).q
  have h1 : 0 < 1 - t := by linarith
  refine ⟨fun i j => if i = 0 then (if j = 0 then 1 else (s - t) / (1 - t)) else (if j = 0 then 0 else 1 - (s - t) / (1 - t)), ?_, ?_, ?_, ?_⟩
  · have : (s - t) / (1 - t) ≤ 1 := by rw [div_le_one h1]; linarith
    have : 0 ≤ (s - t) / (1 - t) := div_nonneg (by linarith) h1.le
    intro i j; dsimp only; split_ifs <;> linarith
  · intro j; fin_cases j <;> simp [Fin.sum_univ_two]
  · ext y; fin_cases y <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, CPair.binary]
  · ext y; fin_cases y <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, CPair.binary] <;> field_simp <;> ring

noncomputable def xs (k m : ℕ) : CPair :=
  ⟨k + m, Fin.append (unif k) (fun _ : Fin m => (0 : ℝ)), unif (k + m)⟩

lemma xs_pl {k m : ℕ} (j : Fin k) : (xs k m).p (Fin.castAdd m j) = 1 / (k : ℝ) := by
  simp [xs, unif]

lemma xs_pr {k m : ℕ} (j : Fin m) : (xs k m).p (Fin.natAdd k j) = 0 := by
  simp [xs]

lemma xs_q {k m : ℕ} (i : Fin (k + m)) : (xs k m).q i = 1 / ((k + m : ℕ) : ℝ) := by
  simp [xs, unif]

lemma xs_isFin {k m : ℕ} (hk : 1 ≤ k) : (xs k m).IsFin := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (0 : ℝ) < (k + m : ℕ) := by exact_mod_cast Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · show ∀ i : Fin (k + m), 0 ≤ (xs k m).p i
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [xs_pl]; positivity
    · rw [xs_pr]
  · refine (Fin.sum_univ_add (fun i : Fin (k + m) => (xs k m).p i)).trans ?_
    simp only [xs_pl, xs_pr]
    simp
    field_simp
  · show ∀ i : Fin (k + m), 0 ≤ (xs k m).q i
    intro i; rw [xs_q]; positivity
  · show ∑ i : Fin (k + m), (xs k m).q i = 1
    simp only [xs_q]
    simp
    field_simp
  · show ∀ i : Fin (k + m), (xs k m).q i = 0 → (xs k m).p i = 0
    intro i hi
    rw [xs_q] at hi
    exact absurd hi (by positivity)

lemma xs_zero_eq {k : ℕ} : ∀ i : Fin (k + 0), (xs k 0).p i = (xs k 0).q i := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [xs_pl, xs_q]; simp
  · exact j.elim0

lemma uu_isFin {k : ℕ} (hk : 1 ≤ k) : (⟨k, unif k, unif k⟩ : CPair).IsFin := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; simp [unif] <;> positivity
  · simp [unif] <;> field_simp
  · intro i; simp [unif] <;> positivity
  · simp [unif] <;> field_simp
  · intro i hi; simp [unif] at hi; omega

lemma maj_xs_bin {k m : ℕ} (hk : 1 ≤ k) :
    ClassRelMaj (xs k m) (CPair.binary ((k : ℝ) / ((k + m : ℕ) : ℝ))) := by
  change ∃ M : Matrix (Fin 2) (Fin (k + m)) ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ j, ∑ i, M i j = 1) ∧
    M *ᵥ (xs k m).p = (CPair.binary ((k : ℝ) / ((k + m : ℕ) : ℝ))).p ∧
    M *ᵥ (xs k m).q = (CPair.binary ((k : ℝ) / ((k + m : ℕ) : ℝ))).q
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (0 : ℝ) < (k + m : ℕ) := by exact_mod_cast Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
  refine ⟨fun y x => if x.val < k then (if y = 0 then 1 else 0) else (if y = 0 then 0 else 1),
    ?_, ?_, ?_, ?_⟩
  · intro y x; dsimp only; split_ifs <;> simp
  · intro x; simp only [Fin.sum_univ_two]; split_ifs <;> simp_all
  · ext y
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    fin_cases y <;> simp [xs, CPair.binary, unif] <;> field_simp
  · ext y
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    fin_cases y <;> simp [xs, CPair.binary, unif] <;> field_simp <;> push_cast <;> ring

lemma maj_bin_xs {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ClassRelMaj (CPair.binary ((k : ℝ) / ((k + m : ℕ) : ℝ))) (xs k m) := by
  change ∃ M : Matrix (Fin (k + m)) (Fin 2) ℝ, (∀ i j, 0 ≤ M i j) ∧ (∀ j, ∑ i, M i j = 1) ∧
    M *ᵥ (CPair.binary ((k : ℝ) / ((k + m : ℕ) : ℝ))).p = (xs k m).p ∧
    M *ᵥ (CPair.binary ((k : ℝ) / ((k + m : ℕ) : ℝ))).q = (xs k m).q
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) < (k + m : ℕ) := by exact_mod_cast Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
  refine ⟨fun x j => if j = 0 then (if x.val < k then 1 / (k : ℝ) else 0)
      else (if x.val < k then 0 else 1 / (m : ℝ)), ?_, ?_, ?_, ?_⟩
  · intro x j; dsimp only; split_ifs <;> first | exact le_rfl | positivity
  · intro j
    simp only [Fin.sum_univ_add]
    fin_cases j <;> simp <;> field_simp
  · ext x
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, xs, CPair.binary, unif]
  · ext x
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, xs, CPair.binary, unif] <;>
      field_simp <;> push_cast <;> ring


section real
variable {D : CPair → ℝ}

lemma mono_le (hmono : ClassLorenzMono D) {X Y : CPair} (hX : X.IsFin) (hY : Y.IsFin)
    (h : ClassRelMaj X Y) : D Y ≤ D X :=
  hmono X Y hX hY (lorenz_of_maj X Y hX h)

lemma mono_eq (hmono : ClassLorenzMono D) {X Y : CPair} (hX : X.IsFin) (hY : Y.IsFin)
    (h1 : ClassRelMaj X Y) (h2 : ClassRelMaj Y X) : D X = D Y :=
  le_antisymm (mono_le hmono hY hX h2) (mono_le hmono hX hY h1)

lemma one_isFin : CPair.one.IsFin := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i; exact zero_le_one
  · show ∑ i : Fin 1, (1 : ℝ) = 1
    simp
  · intro i; exact zero_le_one
  · show ∑ i : Fin 1, (1 : ℝ) = 1
    simp
  · intro i hi; exact absurd hi one_ne_zero

lemma D_one (hmono : ClassLorenzMono D) (hadd : IsAdditiveCl D) : D CPair.one = 0 := by
  have h1 := hadd CPair.one CPair.one one_isFin one_isFin
  have hf := tensor_isFin one_isFin one_isFin
  have h2 := eqone (CPair.one.tensor CPair.one) hf (fun i => rfl)
  have h3 := mono_eq hmono hf one_isFin h2.1 h2.2
  linarith

lemma phi_add (hmono : ClassLorenzMono D) (hadd : IsAdditiveCl D) {t s : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    D (CPair.binary (t * s)) = D (CPair.binary t) + D (CPair.binary s) := by
  have hbt := binary_isFin ht0 ht1.le
  have hbs := binary_isFin hs0 hs1.le
  have hts : t * s < 1 := mul_lt_one_of_nonneg_of_lt_one_left ht0.le ht1 hs1.le
  have hbts := binary_isFin (mul_pos ht0 hs0) hts.le
  rw [← hadd _ _ hbt hbs]
  exact (mono_eq hmono (tensor_isFin hbt hbs) hbts (maj_tens_bin ht0.le ht1.le hs0.le hs1.le)
    (maj_bin_tens ht0.le ht1 hs0.le hs1)).symm

lemma phi_anti (hmono : ClassLorenzMono D) {t s : ℝ} (ht0 : 0 < t) (hts : t ≤ s) (hs1 : s < 1) :
    D (CPair.binary s) ≤ D (CPair.binary t) :=
  mono_le hmono (binary_isFin ht0 (by linarith)) (binary_isFin (by linarith) hs1.le)
    (maj_bin_bin ht0.le hts hs1)

lemma phi_pow (hmono : ClassLorenzMono D) (hadd : IsAdditiveCl D) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) : ∀ a : ℕ, D (CPair.binary (t ^ (a + 1))) = (a + 1) * D (CPair.binary t) := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    have hp : 0 < t ^ (a + 1) := pow_pos ht0 _
    have hp1 : t ^ (a + 1) < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
    rw [pow_succ, phi_add hmono hadd hp hp1 ht0 ht1, ih]
    push_cast; ring

lemma phi_half (hmono : ClassLorenzMono D) (hadd : IsAdditiveCl D)
    (hbit : D (CPair.binary (1 / 2)) = 1) :
    ∀ b : ℕ, D (CPair.binary ((1 / 2 : ℝ) ^ (b + 1))) = b + 1 := by
  intro b
  have := phi_pow hmono hadd (t := 1 / 2) (by norm_num) (by norm_num) b
  rw [this, hbit]; ring

lemma phi_val (hmono : ClassLorenzMono D) (hadd : IsAdditiveCl D)
    (hbit : D (CPair.binary (1 / 2)) = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    D (CPair.binary t) = -Real.log t / Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT : 0 < -Real.log t := by linarith [Real.log_neg ht0 ht1]
  set T := -Real.log t with hTdef
  set ℓ := Real.log 2 with hℓ
  set L := T / ℓ with hL
  have hL0 : 0 < L := div_pos hT hl
  -- key bound
  have key : ∀ a : ℕ, 1 ≤ a → 1 ≤ (a : ℝ) * L →
      |(a : ℝ) * D (CPair.binary t) - a * L| ≤ 1 := by
    intro a ha haL
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hpa := phi_pow hmono hadd ht0 ht1 a'
    have hta0 : 0 < t ^ (a' + 1) := pow_pos ht0 _
    have hta1 : t ^ (a' + 1) < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
    have hlogta : Real.log (t ^ (a' + 1)) = -((a' + 1 : ℕ) * T) := by
      rw [Real.log_pow, hTdef]; push_cast; ring
    have hlh : ∀ c : ℕ, Real.log ((1 / 2 : ℝ) ^ (c + 1)) = -((c + 1 : ℕ) * ℓ) := by
      intro c
      rw [Real.log_pow, hℓ, one_div, Real.log_inv]; push_cast; ring
    have hh0 : ∀ c : ℕ, 0 < (1 / 2 : ℝ) ^ (c + 1) := fun c => by positivity
    have hh1 : ∀ c : ℕ, (1 / 2 : ℝ) ^ (c + 1) < 1 := fun c =>
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have haL' : (1 : ℝ) ≤ ((a' + 1 : ℕ) : ℝ) * L := haL
    set x : ℝ := ((a' + 1 : ℕ) : ℝ) * L with hx
    have hxℓ : x * ℓ = ((a' + 1 : ℕ) : ℝ) * T := by
      rw [hx, hL]; field_simp
    rw [abs_le]
    constructor
    · -- lower bound for φ(t^a): ≥ c with c = ⌊x⌋ ≥ 1
      obtain ⟨c, hc⟩ : ∃ c : ℕ, ⌊x⌋₊ = c + 1 := ⟨⌊x⌋₊ - 1, by
        have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using haL')
        omega⟩
      have hcx : ((c + 1 : ℕ) : ℝ) ≤ x := by rw [← hc]; exact Nat.floor_le (by linarith)
      have hcx2 : x < ((c + 1 : ℕ) : ℝ) + 1 := by
        have := Nat.lt_floor_add_one x; rw [hc] at this; push_cast at this ⊢; linarith
      have hle : t ^ (a' + 1) ≤ (1 / 2 : ℝ) ^ (c + 1) := by
        rw [← Real.log_le_log_iff hta0 (hh0 c), hlogta, hlh]
        have : ((c + 1 : ℕ) : ℝ) * ℓ ≤ ((a' + 1 : ℕ) : ℝ) * T := by
          rw [← hxℓ]; exact mul_le_mul_of_nonneg_right hcx hl.le
        linarith
      have := phi_anti hmono hta0 hle (hh1 c)
      rw [phi_half hmono hadd hbit c, hpa] at this
      push_cast at this hcx2 ⊢
      linarith
    · obtain ⟨c, hc⟩ : ∃ c : ℕ, ⌊x⌋₊ + 1 = c + 1 := ⟨⌊x⌋₊, rfl⟩
      have hcx : x < ((c + 1 : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one x
        have h2 : (c : ℝ) = (⌊x⌋₊ : ℝ) := by
          have : c = ⌊x⌋₊ := by omega
          rw [this]
        push_cast; linarith
      have hle : (1 / 2 : ℝ) ^ (c + 1) ≤ t ^ (a' + 1) := by
        rw [← Real.log_le_log_iff (hh0 c) hta0, hlogta, hlh]
        have : ((a' + 1 : ℕ) : ℝ) * T ≤ ((c + 1 : ℕ) : ℝ) * ℓ := by
          rw [← hxℓ]; exact mul_le_mul_of_nonneg_right hcx.le hl.le
        linarith
      have := phi_anti hmono (hh0 c) hle hta1
      rw [phi_half hmono hadd hbit c, hpa] at this
      have h3 : (c : ℝ) ≤ x := by
        have := Nat.floor_le (show 0 ≤ x by linarith)
        have : c = ⌊x⌋₊ := by omega
        subst this; linarith
      push_cast at this ⊢
      linarith
  by_contra hne
  have hδ : 0 < |D (CPair.binary t) - L| := abs_pos.2 (fun h => hne (by rw [hL] at h; linarith))
  obtain ⟨a, ha⟩ := exists_nat_ge (max (max (1 / L) (2 / |D (CPair.binary t) - L|)) 1)
  have ha1 : (1 : ℝ) ≤ a := le_trans (le_max_right _ _) ha
  have ha2 : 1 / L ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha3 : 2 / |D (CPair.binary t) - L| ≤ a :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have haL : 1 ≤ (a : ℝ) * L := by
    rw [div_le_iff₀ hL0] at ha2; linarith
  have := key a (by exact_mod_cast ha1) haL
  have e : (a : ℝ) * D (CPair.binary t) - a * L = a * (D (CPair.binary t) - L) := by ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ a)] at this
  rw [div_le_iff₀ hδ] at ha3
  linarith

end real

theorem main (D : CPair → ℝ) (hmono : ClassLorenzMono D) (hadd : IsAdditiveCl D)
    (hbit : D (CPair.binary (1 / 2)) = 1) :
    D CPair.one = 0 ∧ ExpansibleUnif D := by
  have h0 := D_one hmono hadd
  refine ⟨h0, ?_⟩
  intro k m hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (0 : ℝ) < (k + m : ℕ) := by exact_mod_cast Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
  have huu : D ⟨k, unif k, unif k⟩ = 0 := by
    have hf := uu_isFin hk
    have h2 := eqone ⟨k, unif k, unif k⟩ hf (fun i => rfl)
    rw [mono_eq hmono hf one_isFin h2.1 h2.2, h0]
  unfold assocEntropy
  change Real.logb 2 ((k + m : ℕ) : ℝ) - D (xs k m) = Real.logb 2 (k : ℝ) - D ⟨k, unif k, unif k⟩
  rw [huu]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h2 := eqone (xs k 0) (xs_isFin hk) xs_zero_eq
    rw [mono_eq hmono (xs_isFin hk) one_isFin h2.1 h2.2, h0]
    simp
  · have hf := xs_isFin (m := m) hk
    have hq0 : 0 < (k : ℝ) / ((k + m : ℕ) : ℝ) := div_pos hk' hN
    have hq1 : (k : ℝ) / ((k + m : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hN]; push_cast; have : (0:ℝ) < m := by exact_mod_cast hm
      linarith
    have hb := binary_isFin hq0 hq1.le
    rw [mono_eq hmono hf hb (maj_xs_bin hk) (maj_bin_xs hk hm),
      phi_val hmono hadd hbit hq0 hq1]
    rw [Real.logb, Real.logb, Real.log_div hk'.ne' hN.ne']
    ring

end L15
end CatalyticLorenzRE

theorem solution (D : CatalyticLorenzRE.CPair → ℝ) (hmono : CatalyticLorenzRE.ClassLorenzMono D)
    (hadd : CatalyticLorenzRE.IsAdditiveCl D)
    (hbit : D (CatalyticLorenzRE.CPair.binary (1 / 2)) = 1) :
    D CatalyticLorenzRE.CPair.one = 0 ∧ CatalyticLorenzRE.ExpansibleUnif D :=
  CatalyticLorenzRE.L15.main D hmono hadd hbit
