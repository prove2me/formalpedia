-- Prove2me | solution 1 for CommutativeRankNC.Approximation.claim_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:53:56.546716+00:00
-- url     : https://prove2.me/submissions/644981f7-52f4-4072-8319-5f8f4d8e0957

import Definitions.hex_1a.hex_4c.Def_CommutativeRankNC_Approximation_Scaling
namespace CommutativeRankNC.Approximation
def m34sg (b : Bool) : ℝ := if b then -1 else 1
lemma m34sg_sq (b : Bool) : m34sg b * m34sg b = 1 := by cases b <;> norm_num [m34sg]
lemma m34_E {m : ℕ} {p : SignVector m → ℝ} (hp : TWiseUnbiased 4 p) (s : ℕ) (hs : s ≤ 4)
    (I : Fin s ↪ Fin m) :
    ∑ e, p e * ∏ j, m34sg (e (I j)) = if s = 0 then 1 else 0 := by
  have h1 : ∀ e : SignVector m, ∏ j, m34sg (e (I j)) =
      ∑ δ : Fin s → Bool, if (∀ j, e (I j) = δ j) then ∏ j, m34sg (δ j) else 0 := by
    intro e
    have : ∀ δ : Fin s → Bool, (∀ j, e (I j) = δ j) ↔ (fun j => e (I j)) = δ := by
      intro δ; constructor
      · intro h; funext j; exact h j
      · intro h j; rw [← h]
    simp only [this]
    rw [Finset.sum_ite_eq]; simp
  calc ∑ e, p e * ∏ j, m34sg (e (I j))
      = ∑ δ : Fin s → Bool, (∏ j, m34sg (δ j)) *
          ∑ e : SignVector m, (if (∀ j, e (I j) = δ j) then p e else 0) := by
        simp_rw [h1, Finset.mul_sum, Finset.sum_comm (γ := Fin s → Bool)]
        apply Finset.sum_congr rfl; intro δ _
        apply Finset.sum_congr rfl; intro e _
        split_ifs <;> ring
    _ = ∑ δ : Fin s → Bool, (∏ j, m34sg (δ j)) * (2 : ℝ) ^ (-(s : ℤ)) := by
        apply Finset.sum_congr rfl; intro δ _
        rw [hp.2 s hs I δ]
    _ = (∏ _j : Fin s, ∑ b : Bool, m34sg b) * (2 : ℝ) ^ (-(s : ℤ)) := by
        rw [← Finset.sum_mul, Finset.prod_univ_sum]; rfl
    _ = if s = 0 then 1 else 0 := by
        have : ∑ b : Bool, m34sg b = 0 := by simp [m34sg]
        rw [this]
        rcases Nat.eq_zero_or_pos s with h | h
        · subst h; simp
        · simp [Finset.prod_const, zero_pow (Nat.pos_iff_ne_zero.mp h), Nat.pos_iff_ne_zero.mp h]
lemma m34_E0 {m : ℕ} {p : SignVector m → ℝ} (hp : TWiseUnbiased 4 p) : ∑ e, p e = 1 := hp.1.2
lemma m34_E2 {m : ℕ} {p : SignVector m → ℝ} (hp : TWiseUnbiased 4 p) {i j : Fin m} (h : i ≠ j) :
    ∑ e, p e * (m34sg (e i) * m34sg (e j)) = 0 := by
  have := m34_E hp 2 (by norm_num) ⟨![i, j], by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  rw [if_neg (by norm_num)] at this
  rw [← this]; apply Finset.sum_congr rfl; intro e _; rw [Fin.prod_univ_two]; rfl
lemma m34_E4 {m : ℕ} {p : SignVector m → ℝ} (hp : TWiseUnbiased 4 p) {i j k l : Fin m}
    (h1 : i ≠ j) (h2 : i ≠ k) (h3 : i ≠ l) (h4 : j ≠ k) (h5 : j ≠ l) (h6 : k ≠ l) :
    ∑ e, p e * (m34sg (e i) * m34sg (e j) * m34sg (e k) * m34sg (e l)) = 0 := by
  have := m34_E hp 4 le_rfl ⟨![i, j, k, l], by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  rw [if_neg (by norm_num)] at this
  rw [← this]; apply Finset.sum_congr rfl; intro e _; rw [Fin.prod_univ_four]; rfl
lemma m34_E_four {m : ℕ} {p : SignVector m → ℝ} (hp : TWiseUnbiased 4 p) (i j k l : Fin m) :
    ∑ e, p e * (m34sg (e i) * m34sg (e j) * m34sg (e k) * m34sg (e l)) =
      (if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) +
      (if i = l ∧ j = k then 1 else 0) - 2 * (if i = j ∧ j = k ∧ k = l then 1 else 0) := by
  have sq := m34sg_sq
  have E2' : ∀ a b : Fin m, ∑ e, p e * (m34sg (e a) * m34sg (e b)) = if a = b then 1 else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [sq, m34_E0 hp]
    · simp [hab, m34_E2 hp hab]
  by_cases hij : i = j
  · subst hij
    have : ∀ e : SignVector m, m34sg (e i) * m34sg (e i) * m34sg (e k) * m34sg (e l) =
        m34sg (e k) * m34sg (e l) := by intro e; rw [sq, one_mul]
    simp_rw [this, E2']
    by_cases hkl : k = l <;> by_cases hik : i = k <;> simp_all; norm_num
  · by_cases hkl : k = l
    · subst hkl
      have : ∀ e : SignVector m, m34sg (e i) * m34sg (e j) * m34sg (e k) * m34sg (e k) =
          m34sg (e i) * m34sg (e j) := by intro e; rw [mul_assoc, sq, mul_one]
      simp_rw [this, E2']
      simp only [hij, if_false, false_and]
      by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
    · 
      by_cases hki : k = i
      · subst hki
        by_cases hlj : l = j
        · subst hlj
          have : ∀ e : SignVector m, m34sg (e k) * m34sg (e l) * m34sg (e k) * m34sg (e l) = 1 := by
            intro e
            calc _ = (m34sg (e k) * m34sg (e k)) * (m34sg (e l) * m34sg (e l)) := by ring
              _ = 1 := by rw [sq, sq, one_mul]
          simp_rw [this]; simp [m34_E0 hp, hij]
        · have : ∀ e : SignVector m, m34sg (e k) * m34sg (e j) * m34sg (e k) * m34sg (e l) =
              m34sg (e j) * m34sg (e l) := by
            intro e
            calc _ = (m34sg (e k) * m34sg (e k)) * (m34sg (e j) * m34sg (e l)) := by ring
              _ = _ := by rw [sq, one_mul]
          simp_rw [this, E2']
          simp_all [eq_comm]
      · by_cases hkj : k = j
        · subst hkj
          by_cases hli : l = i
          · subst hli
            have : ∀ e : SignVector m, m34sg (e l) * m34sg (e k) * m34sg (e k) * m34sg (e l) = 1 := by
              intro e
              calc _ = (m34sg (e k) * m34sg (e k)) * (m34sg (e l) * m34sg (e l)) := by ring
                _ = 1 := by rw [sq, sq, one_mul]
            simp_rw [this]; simp [m34_E0 hp, hij]
          · have : ∀ e : SignVector m, m34sg (e i) * m34sg (e k) * m34sg (e k) * m34sg (e l) =
                m34sg (e i) * m34sg (e l) := by
              intro e
              calc _ = (m34sg (e k) * m34sg (e k)) * (m34sg (e i) * m34sg (e l)) := by ring
                _ = _ := by rw [sq, one_mul]
            simp_rw [this, E2']
            simp_all [eq_comm]
        · 
          by_cases hli : l = i
          · subst hli
            have : ∀ e : SignVector m, m34sg (e l) * m34sg (e j) * m34sg (e k) * m34sg (e l) =
                m34sg (e j) * m34sg (e k) := by
              intro e
              calc _ = (m34sg (e l) * m34sg (e l)) * (m34sg (e j) * m34sg (e k)) := by ring
                _ = _ := by rw [sq, one_mul]
            simp_rw [this, E2']
            simp_all [eq_comm]
          · by_cases hlj : l = j
            · subst hlj
              have : ∀ e : SignVector m, m34sg (e i) * m34sg (e l) * m34sg (e k) * m34sg (e l) =
                  m34sg (e i) * m34sg (e k) := by
                intro e
                calc _ = (m34sg (e l) * m34sg (e l)) * (m34sg (e i) * m34sg (e k)) := by ring
                  _ = _ := by rw [sq, one_mul]
              simp_rw [this, E2']
              simp_all [eq_comm]
            · rw [m34_E4 hp hij (Ne.symm hki) (Ne.symm hli) (Ne.symm hkj) (Ne.symm hlj) hkl]
              simp_all [eq_comm]
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
open Matrix
lemma m34_sv (b : Bool) : ((signValue b : ℚ) : ℂ) = ((m34sg b : ℝ) : ℂ) := by
  cases b <;> simp [signValue, m34sg]
lemma m34_fs_nonneg {n : ℕ} (B : CMatrix n) : 0 ≤ (trace (Bᴴ * B)).re := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_nonneg; intro a _; apply Finset.sum_nonneg; intro b _
  rw [mul_comm]; simp only [RCLike.star_def, Complex.mul_conj]; simp [Complex.normSq_nonneg]
lemma m34_tr_sq_le {n : ℕ} (B : CMatrix n) : (trace (B * B)).re ≤ (trace (Bᴴ * B)).re := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  have key : ∀ a b : Fin n, (B a b * B b a).re ≤ (Complex.normSq (B a b) + Complex.normSq (B b a)) / 2 := by
    intro a b
    have h1 : (B a b * B b a).re ≤ ‖B a b * B b a‖ := Complex.re_le_norm _
    rw [norm_mul] at h1
    have h2 : ‖B a b‖ * ‖B b a‖ ≤ (‖B a b‖^2 + ‖B b a‖^2)/2 := by nlinarith [sq_nonneg (‖B a b‖ - ‖B b a‖)]
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; linarith
  have e2 : ∀ a b : Fin n, (star (B b a) * B b a).re = Complex.normSq (B b a) := by
    intro a b; rw [mul_comm]; simp only [RCLike.star_def, Complex.mul_conj]; simp
  calc ∑ a, ∑ b, (B a b * B b a).re ≤ ∑ a, ∑ b, (Complex.normSq (B a b) + Complex.normSq (B b a)) / 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key a b
    _ = ∑ a, ∑ b, Complex.normSq (B b a) := by
        have h : ∑ a, ∑ b, Complex.normSq (B a b) = ∑ a, ∑ b, Complex.normSq (B b a) :=
          Finset.sum_comm
        simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
        rw [h]; ring
    _ = ∑ a, ∑ b, (star (B b a) * B b a).re := by
        apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; rw [e2]
lemma m34_expand {n m : ℕ} (A : Fin m → CMatrix n) (e : SignVector m) :
    fourthMoment A e = ∑ i, ∑ j, ∑ k, ∑ l,
      m34sg (e i) * m34sg (e j) * m34sg (e k) * m34sg (e l) *
        (trace ((A i)ᴴ * A j * (A k)ᴴ * A l)).re := by
  have hS : (signedMatrix A e)ᴴ * signedMatrix A e =
      ∑ i, ∑ j, (((m34sg (e i) * m34sg (e j) : ℝ)) : ℂ) • ((A i)ᴴ * A j) := by
    simp only [signedMatrix, m34_sv, conjTranspose_sum, conjTranspose_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [Finset.sum_comm]
  simp only [fourthMoment]
  rw [hS, pow_two]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, trace_sum, trace_smul, smul_eq_mul,
    Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro l _
  rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [trace_mul_comm ((A k)ᴴ * A l)]
  simp only [Matrix.mul_assoc]; ring
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
open Matrix
lemma m34_c1 {m : ℕ} (t : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, t i j k l * (if i = j ∧ k = l then 1 else 0) = ∑ i, ∑ k, t i i k k := by
  apply Finset.sum_congr rfl; intro i _
  simp [ite_and, mul_ite, Finset.sum_ite_eq]
lemma m34_c2 {m : ℕ} (t : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, t i j k l * (if i = k ∧ j = l then 1 else 0) = ∑ i, ∑ j, t i j i j := by
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  simp [ite_and, mul_ite, Finset.sum_ite_eq]
lemma m34_c3 {m : ℕ} (t : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, t i j k l * (if i = l ∧ j = k then 1 else 0) = ∑ i, ∑ j, t i j j i := by
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  simp [ite_and, mul_ite, Finset.sum_ite_eq]
lemma m34_c4 {m : ℕ} (t : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, t i j k l * (2 * if i = j ∧ j = k ∧ k = l then 1 else 0) = 2 * ∑ i, t i i i i := by
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  simp [ite_and, mul_ite, Finset.sum_ite_eq, mul_comm]
lemma m34_collapse {m : ℕ} (t : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, t i j k l *
      ((if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) +
      (if i = l ∧ j = k then 1 else 0) - 2 * (if i = j ∧ j = k ∧ k = l then 1 else 0)) =
    ∑ i, ∑ k, t i i k k + ∑ i, ∑ j, t i j i j + ∑ i, ∑ j, t i j j i - 2 * ∑ i, t i i i i := by
  rw [← m34_c1, ← m34_c2, ← m34_c3, ← m34_c4]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
theorem m34_claim {n m : ℕ} (A : Fin m → CMatrix n) (p : SignVector m → ℝ) (hp : TWiseUnbiased 4 p) :
    ∑ e, p e * fourthMoment A e ≤
      (Matrix.trace (rightMoment A ^ 2)).re + 2 * (Matrix.trace (leftMoment A ^ 2)).re := by
  set t : Fin m → Fin m → Fin m → Fin m → ℝ := fun i j k l =>
    (trace ((A i)ᴴ * A j * (A k)ᴴ * A l)).re with ht
  have h1 : ∑ e, p e * fourthMoment A e = ∑ i, ∑ j, ∑ k, ∑ l, t i j k l *
      ∑ e, p e * (m34sg (e i) * m34sg (e j) * m34sg (e k) * m34sg (e l)) := by
    simp only [m34_expand, Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro e _; ring
  simp_rw [m34_E_four hp] at h1
  rw [h1, m34_collapse]
  have P1 : ∑ i, ∑ k, t i i k k = (trace (rightMoment A ^ 2)).re := by
    simp only [rightMoment, pow_two, Finset.sum_mul, Finset.mul_sum, trace_sum, Complex.re_sum, ht,
      Matrix.mul_assoc]
    first | rfl | exact Finset.sum_comm
  have hM : (trace (leftMoment A ^ 2)).re = ∑ i, ∑ j, (trace (A i * (A i)ᴴ * (A j * (A j)ᴴ))).re := by
    simp only [leftMoment, pow_two, Finset.sum_mul, Finset.mul_sum, trace_sum, Complex.re_sum]
    first | rfl | exact Finset.sum_comm
  have P3 : ∑ i, ∑ j, t i j j i = (trace (leftMoment A ^ 2)).re := by
    rw [hM, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    simp only [ht]
    rw [show (A j)ᴴ * A i * (A i)ᴴ * A j = (A j)ᴴ * (A i * (A i)ᴴ * A j) by simp [Matrix.mul_assoc],
      trace_mul_comm]
    simp [Matrix.mul_assoc]
  have P2 : ∑ i, ∑ j, t i j i j ≤ (trace (leftMoment A ^ 2)).re := by
    rw [hM]
    apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
    have := m34_tr_sq_le ((A i)ᴴ * A j)
    simp only [ht]
    calc (trace ((A i)ᴴ * A j * (A i)ᴴ * A j)).re = (trace ((A i)ᴴ * A j * ((A i)ᴴ * A j))).re := by
          simp [Matrix.mul_assoc]
      _ ≤ _ := this
      _ = _ := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
        rw [show (A j)ᴴ * A i * ((A i)ᴴ * A j) = (A j)ᴴ * (A i * (A i)ᴴ * A j) by simp [Matrix.mul_assoc],
          trace_mul_comm]
        simp [Matrix.mul_assoc]
  have P4 : 0 ≤ ∑ i, t i i i i := by
    apply Finset.sum_nonneg; intro i _
    have := m34_fs_nonneg ((A i)ᴴ * A i)
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at this
    simp only [ht]; simpa [Matrix.mul_assoc] using this
  linarith
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution {n m : ℕ} (hn : 0 < n) (A : Fin m → CMatrix n)
    (hfull : HasFullRankSpan A)
    (hds : doublyStochasticDistance A ≤ 1 / (16*(n : ℝ)))
    (p : SignVector m → ℝ) (hp : TWiseUnbiased 4 p) :
    ∑ e, p e * fourthMoment A e ≤
      (Matrix.trace (rightMoment A ^ 2)).re + 2 * (Matrix.trace (leftMoment A ^ 2)).re :=
  m34_claim A p hp
