-- Prove2me | solution 1 for CommutativeRankNC.Approximation.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:00:49.066822+00:00
-- url     : https://prove2.me/submissions/08591c2b-016d-4956-a227-704fa8f77dda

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
namespace CommutativeRankNC.Approximation
open Matrix
open scoped ComplexOrder
lemma m33_trace_sq {n : ℕ} {H : CMatrix n} (hH : H.IsHermitian) :
    (trace (H ^ 2)).re = ∑ i, (hH.eigenvalues i) ^ 2 := by
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  set U := hH.eigenvectorUnitary
  set D : CMatrix n := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hU : (star (U : CMatrix n)) * (U : CMatrix n) = 1 := Unitary.coe_star_mul_self U
  have : H ^ 2 = (U : CMatrix n) * (D * D) * star (U : CMatrix n) := by
    rw [pow_two, hs]
    calc (U : CMatrix n) * D * star (U : CMatrix n) * ((U : CMatrix n) * D * star (U : CMatrix n))
        = (U : CMatrix n) * D * (star (U : CMatrix n) * (U : CMatrix n)) * D * star (U : CMatrix n) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [this, trace_mul_cycle, hU, Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  simp [Function.comp, pow_two, D]
lemma m33_trace_eigen {n : ℕ} {H : CMatrix n} (hH : H.IsHermitian) :
    (trace H).re = ∑ i, hH.eigenvalues i := by
  rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
lemma m33_rank_ge {n : ℕ} (S : CMatrix n) (t : ℝ) :
    2 * t * (trace (Sᴴ * S)).re - t ^ 2 * (trace ((Sᴴ * S) ^ 2)).re ≤ (S.rank : ℝ) := by
  have hH : (Sᴴ * S).IsHermitian := isHermitian_conjTranspose_mul_self S
  have hpsd : ∀ i, 0 ≤ hH.eigenvalues i := fun i => eigenvalues_conjTranspose_mul_self_nonneg S i
  rw [← rank_conjTranspose_mul_self, hH.rank_eq_card_non_zero_eigs, m33_trace_sq hH,
    m33_trace_eigen hH, Fintype.card_subtype, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro i _
  by_cases h : hH.eigenvalues i = 0
  · simp [h]
  · rw [if_pos h]; nlinarith [sq_nonneg (t * hH.eigenvalues i - 1)]
lemma m33_frob_herm {n : ℕ} {X : CMatrix n} (hX : X.IsHermitian) :
    (trace (X ^ 2)).re = frobeniusSquared X := by
  simp only [pow_two, trace, diag, mul_apply, Complex.re_sum, frobeniusSquared]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  have : X b a = star (X a b) := by
    have := congrFun (congrFun hX b) a; rw [conjTranspose_apply] at this; exact this.symm
  rw [this]; simp [Complex.mul_conj]
lemma m33_frob_decomp {n : ℕ} (X : CMatrix n) :
    frobeniusSquared X = frobeniusSquared (X - 1) + 2 * ∑ a, ((X - 1) a a).re + n := by
  have hX : X = (X - 1) + 1 := by abel
  conv_lhs => rw [hX]
  simp only [frobeniusSquared, Matrix.add_apply, Complex.normSq_add]
  simp only [Finset.sum_add_distrib, one_apply]
  have h2 : ∑ i, ∑ j, (((X - 1) i j) * (starRingEnd ℂ) (if i = j then (1:ℂ) else 0)).re =
      ∑ a, ((X - 1) a a).re := by
    apply Finset.sum_congr rfl; intro i _
    simp [apply_ite, mul_ite]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (if i = j then (1:ℂ) else 0) = n := by
    simp [apply_ite]
  have h2' : ∑ i : Fin n, ∑ j : Fin n, 2 * (((X - 1) i j) * (starRingEnd ℂ) (if i = j then (1:ℂ) else 0)).re =
      2 * ∑ a, ((X - 1) a a).re := by
    rw [← h2, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  rw [h3, h2']; ring
lemma m33_bounds {n : ℕ} (hn : 0 < n) {X : CMatrix n} (hX : X.IsHermitian)
    (hd : frobeniusSquared (X - 1) ≤ 1 / (16 * (n : ℝ))) :
    3 * (n : ℝ) / 4 ≤ (trace X).re ∧ (trace (X ^ 2)).re ≤ 25 * (n : ℝ) / 16 := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set u := ∑ a, ((X - 1) a a).re
  have hD0 : 0 ≤ frobeniusSquared (X - 1) := by
    unfold frobeniusSquared; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hu2 : u ^ 2 ≤ n * frobeniusSquared (X - 1) := by
    have h1 : u ^ 2 ≤ (Finset.univ.card : ℝ) * ∑ a : Fin n, ((X - 1) a a).re ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h2 : ∑ a : Fin n, ((X - 1) a a).re ^ 2 ≤ frobeniusSquared (X - 1) := by
      unfold frobeniusSquared
      apply Finset.sum_le_sum; intro a _
      calc ((X - 1) a a).re ^ 2 ≤ Complex.normSq ((X - 1) a a) := by
            rw [Complex.normSq_apply]; nlinarith [sq_nonneg ((X - 1) a a).im]
        _ ≤ ∑ j, Complex.normSq ((X - 1) a j) :=
            Finset.single_le_sum (f := fun j => Complex.normSq ((X - 1) a j))
              (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    nlinarith
  have hnD : (n : ℝ) * frobeniusSquared (X - 1) ≤ 1 / 16 := by
    have : (n : ℝ) * (1 / (16 * n)) = 1 / 16 := by field_simp
    nlinarith
  have hu : |u| ≤ 1 / 4 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u + 1/4), sq_nonneg (u - 1/4)]
  have htr : (trace X).re = n + u := by
    have : X = (X - 1) + 1 := by abel
    conv_lhs => rw [this]
    rw [trace_add, trace_one, Complex.add_re]
    simp [trace, u, add_comm]
  rw [abs_le] at hu
  have hDle : frobeniusSquared (X - 1) ≤ 1 / 16 := by
    calc _ ≤ 1 / (16 * (n:ℝ)) := hd
      _ ≤ 1 / 16 := by apply one_div_le_one_div_of_le (by norm_num); nlinarith
  constructor
  · rw [htr]; nlinarith
  · rw [m33_frob_herm hX, m33_frob_decomp X]; nlinarith
lemma m33_hS {n m : ℕ} (A : Fin m → CMatrix n) (e : SignVector m) :
    (signedMatrix A e)ᴴ * signedMatrix A e =
      ∑ i, ∑ j, (((m34sg (e i) * m34sg (e j) : ℝ)) : ℂ) • ((A i)ᴴ * A j) := by
  simp only [signedMatrix, m34_sv, conjTranspose_sum, conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [Finset.sum_comm]
lemma m33_EX {n m : ℕ} (A : Fin m → CMatrix n) (p : SignVector m → ℝ) (hp : TWiseUnbiased 4 p) :
    ∑ e, p e * (trace ((signedMatrix A e)ᴴ * signedMatrix A e)).re = (trace (rightMoment A)).re := by
  have E2' : ∀ a b : Fin m, ∑ e, p e * (m34sg (e a) * m34sg (e b)) = if a = b then 1 else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [m34sg_sq, m34_E0 hp]
    · simp [hab, m34_E2 hp hab]
  simp only [m33_hS, trace_sum, trace_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [rightMoment, trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  have : ∀ j, ∑ e, p e * (m34sg (e i) * m34sg (e j) * (trace ((A i)ᴴ * A j)).re) =
      (if i = j then 1 else 0) * (trace ((A i)ᴴ * A j)).re := by
    intro j; rw [← E2' i j, Finset.sum_mul]; apply Finset.sum_congr rfl; intro e _; ring
  simp only [this]; simp
lemma m33_main {n m : ℕ} (hn : 0 < n) (A : Fin m → CMatrix n)
    (hds : doublyStochasticDistance A ≤ 1 / (16*(n : ℝ)))
    (p : SignVector m → ℝ) (hp : TWiseUnbiased 4 p) :
    cZero * (n : ℝ) ≤ ∑ e, p e * ((signedMatrix A e).rank : ℝ) := by
  have hM : (leftMoment A).IsHermitian := by
    unfold leftMoment IsHermitian; rw [conjTranspose_sum]; simp [conjTranspose_mul]
  have hN : (rightMoment A).IsHermitian := by
    unfold rightMoment IsHermitian; rw [conjTranspose_sum]; simp [conjTranspose_mul]
  have h0 : ∀ X : CMatrix n, 0 ≤ frobeniusSquared X := fun X => by
    unfold frobeniusSquared; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  unfold doublyStochasticDistance at hds
  have hdM : frobeniusSquared (leftMoment A - 1) ≤ 1 / (16 * (n:ℝ)) := by
    linarith [h0 (rightMoment A - 1)]
  have hdN : frobeniusSquared (rightMoment A - 1) ≤ 1 / (16 * (n:ℝ)) := by
    linarith [h0 (leftMoment A - 1)]
  obtain ⟨-, bM⟩ := m33_bounds hn hM hdM
  obtain ⟨bN1, bN⟩ := m33_bounds hn hN hdN
  have hY := m34_claim A p hp
  have hX := m33_EX A p hp
  have hp0 : ∀ e, 0 ≤ p e := hp.1.1
  have hpt : ∀ e, p e * (8/25 * (trace ((signedMatrix A e)ᴴ * signedMatrix A e)).re -
      16/625 * fourthMoment A e) ≤ p e * ((signedMatrix A e).rank : ℝ) := by
    intro e
    apply mul_le_mul_of_nonneg_left _ (hp0 e)
    have := m33_rank_ge (signedMatrix A e) (4/25)
    unfold fourthMoment; simp only at this ⊢; nlinarith
  have := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hpt e
  simp only [mul_sub, Finset.sum_sub_distrib] at this
  have e1 : ∑ e, p e * (8/25 * (trace ((signedMatrix A e)ᴴ * signedMatrix A e)).re) =
      8/25 * (trace (rightMoment A)).re := by
    rw [← hX, Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
  have e2 : ∑ e, p e * (16/625 * fourthMoment A e) = 16/625 * ∑ e, p e * fourthMoment A e := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
  rw [e1, e2] at this
  unfold cZero; nlinarith
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
theorem m33_lemma {n m : ℕ} (hn : 0 < n) (A : Fin m → CMatrix n)
    (hds : doublyStochasticDistance A ≤ 1 / (16*(n : ℝ)))
    (p : SignVector m → ℝ) (hp : TWiseUnbiased 4 p) :
    0 < (∑ e : SignVector m,
      if cZero * (n : ℝ) ≤ ((signedMatrix A e).rank : ℝ) then p e else 0) ∧
    ∃ e : SignVector m, 0 < p e ∧ cZero * (n : ℝ) ≤ ((signedMatrix A e).rank : ℝ) := by
  have hE := m33_main hn A hds p hp
  have hp0 : ∀ e, 0 ≤ p e := hp.1.1
  have hsum : ∑ e, p e = 1 := hp.1.2
  have hex : ∃ e : SignVector m, 0 < p e ∧ cZero * (n : ℝ) ≤ ((signedMatrix A e).rank : ℝ) := by
    by_contra hno
    push Not at hno
    obtain ⟨e0, he0⟩ : ∃ e0, 0 < p e0 := by
      by_contra h; push Not at h
      have : ∑ e, p e ≤ 0 := Finset.sum_nonpos fun e _ => h e
      linarith
    have hlt : ∑ e, p e * ((signedMatrix A e).rank : ℝ) < ∑ e, p e * (cZero * n) := by
      apply Finset.sum_lt_sum
      · intro e _
        rcases (hp0 e).lt_or_eq with h | h
        · exact mul_le_mul_of_nonneg_left (hno e h).le (hp0 e)
        · rw [← h]; simp
      · exact ⟨e0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hno e0 he0) he0⟩
    rw [← Finset.sum_mul, hsum] at hlt
    linarith
  refine ⟨?_, hex⟩
  obtain ⟨e, hpe, hr⟩ := hex
  calc 0 < p e := hpe
    _ = (if cZero * (n : ℝ) ≤ ((signedMatrix A e).rank : ℝ) then p e else 0) := by rw [if_pos hr]
    _ ≤ _ := Finset.single_le_sum (f := fun e => if cZero * (n : ℝ) ≤ ((signedMatrix A e).rank : ℝ) then p e else 0)
          (fun e _ => by split_ifs <;> simp [hp0 e]) (Finset.mem_univ e)
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution {n m : ℕ} (hn : 0 < n) (A : Fin m → CMatrix n)
    (hfull : HasFullRankSpan A)
    (hds : doublyStochasticDistance A ≤ 1 / (16*(n : ℝ)))
    (p : SignVector m → ℝ) (hp : TWiseUnbiased 4 p) :
    0 < (∑ e : SignVector m,
      if cZero * (n : ℝ) ≤ ((signedMatrix A e).rank : ℝ) then p e else 0) ∧
    ∃ e : SignVector m, 0 < p e ∧ cZero * (n : ℝ) ≤ ((signedMatrix A e).rank : ℝ) :=
  m33_lemma hn A hds p hp
