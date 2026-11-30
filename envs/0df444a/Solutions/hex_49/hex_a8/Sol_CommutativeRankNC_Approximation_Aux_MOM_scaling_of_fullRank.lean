-- Prove2me | solution 1 for CommutativeRankNC.Approximation.Aux.MOM_scaling_of_fullRank
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:21:00.358847+00:00
-- url     : https://prove2.me/submissions/77d80b7c-f131-4942-8895-ae1e96b53f80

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
open Matrix
open scoped ComplexOrder
lemma msc_quad {n : ℕ} (A : CMatrix n) (x : Fin n → ℂ) :
    star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
lemma msc_right_posDef {n m : ℕ} (A : Fin m → CMatrix n) (h : HasFullRankSpan A) :
    (rightMoment A).PosDef := by
  obtain ⟨a, ha⟩ := h
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · unfold rightMoment IsHermitian; rw [conjTranspose_sum]; simp [conjTranspose_mul]
  · intro x hx
    simp only [rightMoment, sum_mulVec, dotProduct_sum, msc_quad]
    have hex : ∃ i, A i *ᵥ x ≠ 0 := by
      by_contra hno; push Not at hno
      have : (∑ i, a i • A i) *ᵥ x = 0 := by
        simp [sum_mulVec, smul_mulVec, hno]
      exact hx ((mulVec_injective_of_isUnit ha).eq_iff' (mulVec_zero _) |>.1 this)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => dotProduct_star_self_nonneg _)
      ⟨i, Finset.mem_univ _, dotProduct_star_self_pos_iff.2 hi⟩
lemma msc_left_eq {n m : ℕ} (A : Fin m → CMatrix n) :
    leftMoment A = rightMoment (fun i => (A i)ᴴ) := by
  simp [leftMoment, rightMoment]
lemma msc_full_ct {n m : ℕ} (A : Fin m → CMatrix n) (h : HasFullRankSpan A) :
    HasFullRankSpan (fun i => (A i)ᴴ) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun i => star (a i), ?_⟩
  have : (∑ i, star (a i) • (A i)ᴴ) = (∑ i, a i • A i)ᴴ := by
    rw [conjTranspose_sum]; simp [conjTranspose_smul]
  rw [this]
  exact (isUnit_conjTranspose _).2 ha
lemma msc_left_posDef {n m : ℕ} (A : Fin m → CMatrix n) (h : HasFullRankSpan A) :
    (leftMoment A).PosDef := by
  rw [msc_left_eq]; exact msc_right_posDef _ (msc_full_ct A h)
noncomputable def msc_cD {n : ℕ} (U : unitary (CMatrix n)) (d : Fin n → ℂ) : CMatrix n :=
  (U : CMatrix n) * diagonal d * star (U : CMatrix n)
lemma msc_cD_mul {n : ℕ} (U : unitary (CMatrix n)) (d1 d2 : Fin n → ℂ) :
    msc_cD U d1 * msc_cD U d2 = msc_cD U (fun i => d1 i * d2 i) := by
  have hU : star (U : CMatrix n) * (U : CMatrix n) = 1 := Unitary.coe_star_mul_self U
  unfold msc_cD
  calc (U : CMatrix n) * diagonal d1 * star (U : CMatrix n) * ((U : CMatrix n) * diagonal d2 * star (U : CMatrix n))
      = (U : CMatrix n) * diagonal d1 * (star (U : CMatrix n) * (U : CMatrix n)) * diagonal d2 * star (U : CMatrix n) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc (U : CMatrix n), diagonal_mul_diagonal]
lemma msc_cD_ct {n : ℕ} (U : unitary (CMatrix n)) (d : Fin n → ℂ) :
    (msc_cD U d)ᴴ = msc_cD U (fun i => star (d i)) := by
  unfold msc_cD
  rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose (star (U : CMatrix n)), star_star,
    diagonal_conjTranspose, ← star_eq_conjTranspose, Matrix.mul_assoc]
  rfl
lemma msc_cD_det {n : ℕ} (U : unitary (CMatrix n)) (d : Fin n → ℂ) :
    (msc_cD U d).det = ∏ i, d i := by
  have hU : (U : CMatrix n) * star (U : CMatrix n) = 1 := Unitary.coe_mul_star_self U
  unfold msc_cD
  rw [det_mul, det_mul, det_diagonal, mul_comm (det (U : CMatrix n)), mul_assoc, ← det_mul, hU, det_one,
    mul_one]
lemma msc_cD_one {n : ℕ} (U : unitary (CMatrix n)) : msc_cD U (fun _ => 1) = 1 := by
  unfold msc_cD; rw [diagonal_one, Matrix.mul_one]; exact Unitary.coe_mul_star_self U
lemma msc_spec {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) :
    P = msc_cD hP.eigenvectorUnitary (fun i => ((hP.eigenvalues i : ℝ) : ℂ)) := by
  have hs := hP.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  exact hs
noncomputable def msc_isq {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) : CMatrix n :=
  msc_cD hP.eigenvectorUnitary (fun i => (((Real.sqrt (hP.eigenvalues i))⁻¹ : ℝ) : ℂ))
lemma msc_isq_herm {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) : (msc_isq hP)ᴴ = msc_isq hP := by
  unfold msc_isq; rw [msc_cD_ct]; congr 1; funext i; simp
lemma msc_isq_norm {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) (hpos : ∀ i, 0 < hP.eigenvalues i) :
    msc_isq hP * P * msc_isq hP = 1 := by
  rw [show msc_isq hP * P * msc_isq hP = msc_isq hP * msc_cD hP.eigenvectorUnitary
      (fun i => ((hP.eigenvalues i : ℝ) : ℂ)) * msc_isq hP from
    congrArg (fun X => msc_isq hP * X * msc_isq hP) (msc_spec hP)]
  unfold msc_isq
  rw [msc_cD_mul, msc_cD_mul, ← msc_cD_one hP.eigenvectorUnitary]
  congr 1; funext i
  have h1 := hpos i
  have hs : Real.sqrt (hP.eigenvalues i) ^ 2 = hP.eigenvalues i := Real.sq_sqrt h1.le
  have hs0 : Real.sqrt (hP.eigenvalues i) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  rw [show (Real.sqrt (hP.eigenvalues i))⁻¹ * hP.eigenvalues i * (Real.sqrt (hP.eigenvalues i))⁻¹ =
    hP.eigenvalues i / Real.sqrt (hP.eigenvalues i) ^ 2 by ring, hs, div_self h1.ne']
lemma msc_isq_unit {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) (hpos : ∀ i, 0 < hP.eigenvalues i) :
    IsUnit (msc_isq hP) := by
  rw [isUnit_iff_isUnit_det, msc_isq, msc_cD_det]
  apply IsUnit.mk0
  rw [Finset.prod_ne_zero_iff]; intro i _
  have := hpos i
  simp [(Real.sqrt_pos.2 this).ne']
lemma msc_isq_normSq_det {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) (hpos : ∀ i, 0 < hP.eigenvalues i) :
    Complex.normSq (msc_isq hP).det = (∏ i, hP.eigenvalues i)⁻¹ := by
  rw [msc_isq, msc_cD_det, map_prod, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl; intro i _
  rw [Complex.normSq_ofReal]
  have := hpos i
  have hs : Real.sqrt (hP.eigenvalues i) * Real.sqrt (hP.eigenvalues i) = hP.eigenvalues i :=
    Real.mul_self_sqrt this.le
  rw [← mul_inv, hs]
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
open Matrix
open scoped ComplexOrder
lemma msc_amgm {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, 0 ≤ μ i) {c : ℝ} (hc : 0 < c)
    (hs : ∑ i, μ i ≤ n * c) : ∏ i, μ i ≤ c ^ n := by
  have h1 : ∀ i, μ i ≤ c * Real.exp (μ i / c - 1) := by
    intro i
    have := Real.add_one_le_exp (μ i / c - 1)
    have h2 : μ i = c * (μ i / c - 1 + 1) := by field_simp; ring
    calc μ i = c * (μ i / c - 1 + 1) := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left this hc.le
  calc ∏ i, μ i ≤ ∏ i, (c * Real.exp (μ i / c - 1)) :=
        Finset.prod_le_prod (fun i _ => hμ i) (fun i _ => h1 i)
    _ = c ^ n * Real.exp (∑ i, (μ i / c - 1)) := by
        rw [Finset.prod_mul_distrib, Real.exp_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ c ^ n * 1 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le _)
        rw [Real.exp_le_one_iff]
        rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have : (∑ i, μ i) / c ≤ n := by rw [div_le_iff₀ hc]; linarith
        linarith
    _ = c ^ n := mul_one _
lemma msc_scalar {x N : ℝ} (hx : 0 < x) (hxN : x ≤ N) (hN : 1 ≤ N) :
    x ≤ Real.exp ((x - 1) - (x - 1) ^ 2 / (4 * N)) := by
  set r := Real.sqrt x with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hx
  have hrx : r ^ 2 = x := Real.sq_sqrt hx.le
  have hlog : Real.log x ≤ 2 * (r - 1) := by
    have : Real.log x = 2 * Real.log r := by
      rw [← hrx, Real.log_pow]; push_cast; ring
    rw [this]; linarith [Real.log_le_sub_one_of_pos hr0]
  have hrN : r ≤ N := by nlinarith
  have key : 2 * (r - 1) ≤ (x - 1) - (x - 1) ^ 2 / (4 * N) := by
    rw [← hrx]
    have h4 : 0 < 4 * N := by linarith
    have : (r ^ 2 - 1) ^ 2 / (4 * N) ≤ (r - 1) ^ 2 := by
      rw [div_le_iff₀ h4]
      have : (r ^ 2 - 1) ^ 2 = (r - 1) ^ 2 * (r + 1) ^ 2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith
    nlinarith
  calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ ≤ _ := Real.exp_le_exp.2 (hlog.trans key)
lemma msc_det_bound {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) (hpos : ∀ i, 0 < lam i)
    (hsum : ∑ i, lam i = n) :
    ∏ i, lam i ≤ Real.exp (-(∑ i, (lam i - 1) ^ 2) / (4 * n)) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : ∀ i, lam i ≤ n := by
    intro i; rw [← hsum]
    exact Finset.single_le_sum (f := lam) (fun j _ => (hpos j).le) (Finset.mem_univ i)
  calc ∏ i, lam i ≤ ∏ i, Real.exp ((lam i - 1) - (lam i - 1) ^ 2 / (4 * n)) :=
        Finset.prod_le_prod (fun i _ => (hpos i).le) (fun i _ => msc_scalar (hpos i) (hle i) hN)
    _ = Real.exp (∑ i, ((lam i - 1) - (lam i - 1) ^ 2 / (4 * n))) := (Real.exp_sum _ _).symm
    _ = _ := by
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, ← Finset.sum_div]
        simp; ring
lemma msc_frob_eig {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) :
    frobeniusSquared (P - 1) = ∑ i, (hP.eigenvalues i - 1) ^ 2 := by
  have h1 : (P - 1).IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_sub, hP.eq, conjTranspose_one]
  rw [← m33_frob_herm h1]
  have : (P - 1) ^ 2 = P ^ 2 - 2 • P + 1 := by
    rw [pow_two, pow_two]; simp only [sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul, two_smul]; abel
  rw [this, trace_add, trace_sub, trace_one, Complex.add_re, Complex.sub_re, m33_trace_sq hP,
    trace_smul, nsmul_eq_mul]
  have ht := m33_trace_eigen hP
  have h2 : (((2 : ℕ) : ℂ) * P.trace).re = 2 * (P.trace).re := by simp [Complex.mul_re]
  rw [h2, ht]
  simp only [Fintype.card_fin, Complex.natCast_re]
  have : ∑ i, (hP.eigenvalues i - 1) ^ 2 = ∑ i, hP.eigenvalues i ^ 2 - 2 * ∑ i, hP.eigenvalues i + n := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]; simp
  rw [this]
lemma msc_frob_tr {n : ℕ} (X : CMatrix n) : frobeniusSquared X = (trace (Xᴴ * X)).re := by
  simp only [frobeniusSquared, trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  rw [mul_comm]; simp [Complex.mul_conj]
lemma msc_frob_cs {n m : ℕ} (a : Fin m → ℂ) (A : Fin m → CMatrix n) :
    frobeniusSquared (∑ i, a i • A i) ≤ (∑ i, Complex.normSq (a i)) * ∑ i, frobeniusSquared (A i) := by
  set s := ∑ i, Complex.normSq (a i)
  have entry : ∀ u v, Complex.normSq ((∑ i, a i • A i) u v) ≤ s * ∑ i, Complex.normSq (A i u v) := by
    intro u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ‖∑ i, a i * A i u v‖ ≤ ∑ i, ‖a i‖ * ‖A i u v‖ :=
      (norm_sum_le _ _).trans (by simp [norm_mul])
    have h2 : (∑ i, ‖a i‖ * ‖A i u v‖) ^ 2 ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖A i u v‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    simp only [s, Complex.normSq_eq_norm_sq]
    calc ‖∑ i, a i * A i u v‖ ^ 2 ≤ (∑ i, ‖a i‖ * ‖A i u v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
  calc frobeniusSquared (∑ i, a i • A i) ≤ ∑ u, ∑ v, s * ∑ i, Complex.normSq (A i u v) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => entry u v
    _ = s * ∑ i, frobeniusSquared (A i) := by
        simp only [frobeniusSquared, Finset.mul_sum]
        rw [show (∑ u : Fin n, ∑ v : Fin n, ∑ i, s * Complex.normSq (A i u v)) =
            ∑ u : Fin n, ∑ i, ∑ v : Fin n, s * Complex.normSq (A i u v) from
          Finset.sum_congr rfl fun u _ => Finset.sum_comm]
        exact Finset.sum_comm
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
open Matrix
open scoped ComplexOrder
def msc_sc {n m : ℕ} (L R : CMatrix n) (D : Fin m → CMatrix n) : Fin m → CMatrix n :=
  fun i => L * D i * R
lemma msc_left_mul {n m : ℕ} (C : CMatrix n) (A : Fin m → CMatrix n) :
    leftMoment (fun i => C * A i) = C * leftMoment A * Cᴴ := by
  simp only [leftMoment, Finset.mul_sum, Finset.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
lemma msc_right_mul {n m : ℕ} (C : CMatrix n) (A : Fin m → CMatrix n) :
    rightMoment (fun i => A i * C) = Cᴴ * rightMoment A * C := by
  simp only [rightMoment, Finset.mul_sum, Finset.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
lemma msc_tr_eq {n m : ℕ} (A : Fin m → CMatrix n) :
    (trace (leftMoment A)).re = (trace (rightMoment A)).re := by
  simp only [leftMoment, rightMoment, trace_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _; rw [trace_mul_comm]
lemma msc_full_sc {n m : ℕ} (L R : CMatrix n) (hL : IsUnit L) (hR : IsUnit R) (D : Fin m → CMatrix n)
    (a : Fin m → ℂ) (ha : IsUnit (∑ i, a i • D i)) : IsUnit (∑ i, a i • msc_sc L R D i) := by
  have : (∑ i, a i • msc_sc L R D i) = L * (∑ i, a i • D i) * R := by
    simp only [msc_sc, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [this]; exact (hL.mul ha).mul hR
lemma msc_eig_re_det {n : ℕ} {P : CMatrix n} (hP : P.IsHermitian) :
    (P.det).re = ∏ i, hP.eigenvalues i := by
  rw [hP.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod (K := ℂ)]; exact RCLike.ofReal_re (K := ℂ) _
lemma msc_sum_frob {n m : ℕ} (A : Fin m → CMatrix n) :
    ∑ i, frobeniusSquared (A i) = (trace (rightMoment A)).re := by
  simp only [rightMoment, trace_sum, Complex.re_sum, msc_frob_tr]
lemma msc_boundB {n m : ℕ} (hn : 0 < n) (D : Fin m → CMatrix n) (a : Fin m → ℂ)
    (L R : CMatrix n) (htr : (trace (rightMoment (msc_sc L R D))).re = n) :
    Complex.normSq L.det * Complex.normSq R.det * Complex.normSq (∑ i, a i • D i).det ≤
      (∑ i, Complex.normSq (a i)) ^ n := by
  set s := ∑ i, Complex.normSq (a i)
  set X := ∑ i, a i • msc_sc L R D i with hXdef
  have hX : X = L * (∑ i, a i • D i) * R := by
    simp only [hXdef, msc_sc, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h1 : Complex.normSq X.det = Complex.normSq L.det * Complex.normSq R.det *
      Complex.normSq (∑ i, a i • D i).det := by
    rw [hX, det_mul, det_mul, map_mul, map_mul]; ring
  have hH : (Xᴴ * X).IsHermitian := isHermitian_conjTranspose_mul_self X
  have h2 : Complex.normSq X.det = ∏ i, hH.eigenvalues i := by
    rw [← msc_eig_re_det hH, det_mul, det_conjTranspose, mul_comm, Complex.star_def, Complex.mul_conj]
    simp
  have hμ : ∀ i, 0 ≤ hH.eigenvalues i := fun i => eigenvalues_conjTranspose_mul_self_nonneg X i
  have h3 : ∑ i, hH.eigenvalues i ≤ n * s := by
    rw [← m33_trace_eigen hH, ← msc_frob_tr]
    calc frobeniusSquared X ≤ s * ∑ i, frobeniusSquared (msc_sc L R D i) := msc_frob_cs a _
      _ = n * s := by rw [msc_sum_frob, htr]; ring
  rw [← h1, h2]
  by_cases hs : s = 0
  · 
    have ha : ∀ i, a i = 0 := by
      intro i
      have : Complex.normSq (a i) = 0 := by
        have := Finset.single_le_sum (f := fun i => Complex.normSq (a i))
          (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        linarith [Complex.normSq_nonneg (a i)]
      exact Complex.normSq_eq_zero.1 this
    have hX0 : X = 0 := by simp [hXdef, ha]
    have : ∏ i, hH.eigenvalues i = 0 := by haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; rw [← h2, hX0]; simp
    rw [this, hs]; simp [hn.ne']
  · have hs0 : 0 < s := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) (Ne.symm hs)
    exact msc_amgm _ hμ hs0 h3
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
open Matrix
open scoped ComplexOrder
noncomputable def msc_Phi {n : ℕ} (L R : CMatrix n) : ℝ := Complex.normSq L.det * Complex.normSq R.det
lemma msc_ds_norm {n m : ℕ} (A : Fin m → CMatrix n) (h : leftMoment A = 1) :
    doublyStochasticDistance A = frobeniusSquared (rightMoment A - 1) := by
  unfold doublyStochasticDistance; rw [h, sub_self]; simp [frobeniusSquared]
lemma msc_step {n m : ℕ} (hn : 0 < n) (D : Fin m → CMatrix n) (hD : HasFullRankSpan D) {η : ℝ}
    (L R : CMatrix n) (hL : IsUnit L) (hR : IsUnit R)
    (hnorm : leftMoment (msc_sc L R D) = 1) (hbad : η < doublyStochasticDistance (msc_sc L R D)) :
    ∃ L' R' : CMatrix n, IsUnit L' ∧ IsUnit R' ∧ leftMoment (msc_sc L' R' D) = 1 ∧
      msc_Phi L R * Real.exp (η / (4 * n)) ≤ msc_Phi L' R' := by
  obtain ⟨a, ha⟩ := hD
  set A := msc_sc L R D
  have hA : HasFullRankSpan A := ⟨a, msc_full_sc L R hL hR D a ha⟩
  have hN := msc_right_posDef A hA
  set N := rightMoment A
  have hNH : N.IsHermitian := hN.1
  have hlam : ∀ i, 0 < hNH.eigenvalues i := fun i => hN.eigenvalues_pos i
  set C1 := msc_isq hNH
  have hC1u := msc_isq_unit hNH hlam
  set R1 := R * C1
  have hA1 : msc_sc L R1 D = fun i => A i * C1 := by
    funext i; simp [msc_sc, A, R1, Matrix.mul_assoc]
  have hR1 : IsUnit R1 := hR.mul hC1u
  have hfull1 : HasFullRankSpan (msc_sc L R1 D) := ⟨a, msc_full_sc L R1 hL hR1 D a ha⟩
  have hM1 := msc_left_posDef _ hfull1
  set M1 := leftMoment (msc_sc L R1 D)
  have hM1H : M1.IsHermitian := hM1.1
  have hμ : ∀ i, 0 < hM1H.eigenvalues i := fun i => hM1.eigenvalues_pos i
  set C2 := msc_isq hM1H
  have hC2u := msc_isq_unit hM1H hμ
  set L2 := C2 * L
  have hA2 : msc_sc L2 R1 D = fun i => C2 * msc_sc L R1 D i := by
    funext i; simp [msc_sc, L2, Matrix.mul_assoc]
  refine ⟨L2, R1, hC2u.mul hL, hR1, ?_, ?_⟩
  · rw [hA2, msc_left_mul, msc_isq_herm]; exact msc_isq_norm hM1H hμ
  · 
    have htrN : ∑ i, hNH.eigenvalues i = n := by
      rw [← m33_trace_eigen hNH, ← msc_tr_eq, hnorm, trace_one]; simp
    have htrM1 : ∑ i, hM1H.eigenvalues i = n := by
      rw [← m33_trace_eigen hM1H, msc_tr_eq, hA1, msc_right_mul, msc_isq_herm,
        msc_isq_norm hNH hlam, trace_one]; simp
    have hfrob : η < ∑ i, (hNH.eigenvalues i - 1) ^ 2 := by
      rw [← msc_frob_eig hNH, ← msc_ds_norm A hnorm]; exact hbad
    have hPl : 0 < ∏ i, hNH.eigenvalues i := Finset.prod_pos fun i _ => hlam i
    have hPm : 0 < ∏ i, hM1H.eigenvalues i := Finset.prod_pos fun i _ => hμ i
    have hdN : ∏ i, hNH.eigenvalues i ≤ Real.exp (-η / (4 * n)) := by
      refine (msc_det_bound hn _ hlam htrN).trans (Real.exp_le_exp.2 ?_)
      have h4 : (0:ℝ) < 4 * n := by positivity
      rw [div_le_div_iff_of_pos_right h4]; linarith
    have hdM : ∏ i, hM1H.eigenvalues i ≤ 1 := by
      have := msc_amgm _ (fun i => (hμ i).le) one_pos (by rw [htrM1]; simp)
      simpa using this
    have hΦ : msc_Phi L2 R1 = msc_Phi L R * (∏ i, hNH.eigenvalues i)⁻¹ * (∏ i, hM1H.eigenvalues i)⁻¹ := by
      simp only [msc_Phi, L2, R1, det_mul, map_mul, msc_isq_normSq_det hNH hlam, msc_isq_normSq_det hM1H hμ, C1, C2]
      ring
    rw [hΦ]
    have hΦ0 : 0 ≤ msc_Phi L R := mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have e1 : Real.exp (η / (4 * n)) ≤ (∏ i, hNH.eigenvalues i)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos _) hPl, ← Real.exp_neg, ← neg_div]; exact hdN
    have e2 : 1 ≤ (∏ i, hM1H.eigenvalues i)⁻¹ := one_le_inv_iff₀.2 ⟨hPm, hdM⟩
    calc msc_Phi L R * Real.exp (η / (4 * n)) ≤ msc_Phi L R * (∏ i, hNH.eigenvalues i)⁻¹ :=
          mul_le_mul_of_nonneg_left e1 hΦ0
      _ = msc_Phi L R * (∏ i, hNH.eigenvalues i)⁻¹ * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 (mul_nonneg hΦ0 (inv_nonneg.2 hPl.le))
theorem msc_scaling {n m : ℕ} (D : Fin m → CMatrix n) (hD : HasFullRankSpan D) : Scalable D := by
  intro η hη
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨1, 1, ?_⟩
    simpa [doublyStochasticDistance, frobeniusSquared] using hη.le
  by_contra hno
  push Not at hno
  have H : ∀ L R : CMatrix n, IsUnit L → IsUnit R → η < doublyStochasticDistance (msc_sc L R D) := by
    intro L R hL hR
    exact hno hL.unit hR.unit
  obtain ⟨a, ha⟩ := hD
  have hD' : HasFullRankSpan D := ⟨a, ha⟩
  have hM0 := msc_left_posDef D hD'
  have hM0H := hM0.1
  have hpos0 : ∀ i, 0 < hM0H.eigenvalues i := fun i => hM0.eigenvalues_pos i
  set L0 := msc_isq hM0H
  have hL0 : IsUnit L0 := msc_isq_unit hM0H hpos0
  have hn0 : leftMoment (msc_sc L0 1 D) = 1 := by
    have : msc_sc L0 1 D = fun i => L0 * D i := by funext i; simp [msc_sc]
    rw [this, msc_left_mul, msc_isq_herm]; exact msc_isq_norm hM0H hpos0
  set c := Real.exp (η / (4 * n))
  have iter : ∀ t : ℕ, ∃ L R : CMatrix n, IsUnit L ∧ IsUnit R ∧ leftMoment (msc_sc L R D) = 1 ∧
      msc_Phi L0 1 * c ^ t ≤ msc_Phi L R := by
    intro t
    induction t with
    | zero => exact ⟨L0, 1, hL0, isUnit_one, hn0, by simp⟩
    | succ t ih =>
      obtain ⟨L, R, hL, hR, hnorm, hΦ⟩ := ih
      obtain ⟨L', R', hL', hR', hnorm', hΦ'⟩ := msc_step hn D hD' L R hL hR hnorm (H L R hL hR)
      refine ⟨L', R', hL', hR', hnorm', ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hΦ (Real.exp_pos _).le).trans hΦ'
  set s := ∑ i, Complex.normSq (a i)
  set δ := Complex.normSq (∑ i, a i • D i).det
  have hδ : 0 < δ := Complex.normSq_pos.2 ((isUnit_iff_isUnit_det _).1 ha).ne_zero
  have hΦ0 : 0 < msc_Phi L0 1 := by
    unfold msc_Phi; rw [det_one, map_one, mul_one]
    exact Complex.normSq_pos.2 ((isUnit_iff_isUnit_det _).1 hL0).ne_zero
  have hc : 1 < c := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    have hp : 0 < η / (4 * n) := by positivity
    have := Real.add_one_lt_exp hp.ne'
    linarith
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (s ^ n / (δ * msc_Phi L0 1)) hc
  obtain ⟨L, R, hL, hR, hnorm, hΦ⟩ := iter t
  have hB := msc_boundB hn D a L R (by rw [← msc_tr_eq, hnorm, trace_one]; simp)
  have : s ^ n < δ * (msc_Phi L0 1 * c ^ t) := by
    rw [div_lt_iff₀ (mul_pos hδ hΦ0)] at ht; nlinarith
  have : δ * (msc_Phi L0 1 * c ^ t) ≤ δ * msc_Phi L R := mul_le_mul_of_nonneg_left hΦ hδ.le
  unfold msc_Phi at *
  nlinarith
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution {n m : ℕ} (D : Fin m → CMatrix n) (hD : HasFullRankSpan D) :
    Scalable D := msc_scaling D hD
