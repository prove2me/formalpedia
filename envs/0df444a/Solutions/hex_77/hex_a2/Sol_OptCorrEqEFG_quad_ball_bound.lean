-- Prove2me | solution 1 for OptCorrEqEFG.quad_ball_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:35:21.556939+00:00
-- url     : https://prove2.me/submissions/e338f5a3-767a-4b9f-90e4-97a85e1f7b17

import Theorems.hex_64.hex_ae.Thm_OptCorrEqEFG_poly_ball_bound

open MvPolynomial

namespace OptCorrEqEFG.QB

noncomputable def vv (N : ℕ) : Fin (N + 1) → MvPolynomial (Fin N) ℤ :=
  Matrix.vecCons 1 (fun i => X i)

noncomputable def fM {N : ℕ} (M : Fin (N + 1) → Fin (N + 1) → ℤ) : MvPolynomial (Fin N) ℤ :=
  ∑ i, ∑ j, C (M i j) * vv N i * vv N j

theorem aeval_vv {N : ℕ} (x : Fin N → ℝ) (i : Fin (N + 1)) :
    aeval x (vv N i) = Matrix.vecCons 1 x i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [vv]

theorem aeval_fM {N : ℕ} (x : Fin N → ℝ) (M : Fin (N + 1) → Fin (N + 1) → ℤ) :
    aeval x (fM M) = ∑ i, ∑ j, (M i j : ℝ) * Matrix.vecCons 1 x i * Matrix.vecCons 1 x j := by
  simp [fM, map_sum, map_mul, aeval_vv]

theorem vv_monomial {N : ℕ} (i : Fin (N + 1)) : ∃ e, vv N i = monomial e 1 := by
  refine Fin.cases ⟨0, by simp [vv]⟩ (fun j => ⟨Finsupp.single j 1, by simp [vv, X]⟩) i

theorem term_monomial {N : ℕ} (a : ℤ) (i j : Fin (N + 1)) :
    ∃ e, C a * vv N i * vv N j = monomial e a := by
  obtain ⟨e1, h1⟩ := vv_monomial i
  obtain ⟨e2, h2⟩ := vv_monomial j
  refine ⟨e1 + e2, ?_⟩
  rw [h1, h2, mul_assoc, monomial_mul, C_mul_monomial, one_mul, mul_one]

theorem vv_deg {N : ℕ} (i : Fin (N + 1)) : (vv N i).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [vv]
  · simp [vv, totalDegree_X]

theorem fM_deg {N : ℕ} (M : Fin (N + 1) → Fin (N + 1) → ℤ) : (fM M).totalDegree ≤ 2 := by
  unfold fM
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have := (totalDegree_mul (C (M i j)) (vv N i)).trans
    (add_le_add (le_of_eq (totalDegree_C _)) (vv_deg i))
  have := vv_deg (N := N) j
  omega

/-- coefficient bound for a product -/
theorem coeff_mul_bound {σ : Type} (p q : MvPolynomial σ ℤ) (Bp Bq : ℤ)
    (hp : ∀ m, |p.coeff m| ≤ Bp) (hq : ∀ m, |q.coeff m| ≤ Bq) (m : σ →₀ ℕ) :
    |(p * q).coeff m| ≤ p.support.card * (Bp * Bq) := by
  classical
  have hq0 : 0 ≤ Bq := (abs_nonneg _).trans (hq 0)
  conv_lhs => rw [p.as_sum, Finset.sum_mul, coeff_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ e ∈ p.support, |((monomial e (p.coeff e)) * q).coeff m| ≤ Bp * Bq := by
    intro e _
    rw [coeff_monomial_mul']
    split_ifs
    · rw [abs_mul]; exact mul_le_mul (hp e) (hq _) (abs_nonneg _) ((abs_nonneg _).trans (hp e))
    · simp only [abs_zero]
      exact mul_nonneg ((abs_nonneg _).trans (hp e)) hq0
  refine (Finset.sum_le_sum h1).trans ?_
  simp

theorem fM_support {N : ℕ} (M : Fin (N + 1) → Fin (N + 1) → ℤ) :
    (fM M).support.card ≤ (N + 1) * (N + 1) := by
  classical
  unfold fM
  refine (Finset.card_le_card (fun _ h => support_sum h)).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))),
      ((∑ j, C (M i j) * vv N i * vv N j : MvPolynomial (Fin N) ℤ).support.card) ≤ N + 1 := by
    intro i _
    refine (Finset.card_le_card (fun _ h => support_sum h)).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
        (C (M i j) * vv N i * vv N j : MvPolynomial (Fin N) ℤ).support.card ≤ 1 := by
      intro j _
      obtain ⟨e, he⟩ := term_monomial (M i j) i j
      rw [he]
      exact (Finset.card_le_card (support_monomial_subset)).trans (by simp)
    refine (Finset.sum_le_sum hj).trans ?_
    simp
  refine (Finset.sum_le_sum hi).trans ?_
  simp

theorem fM_coeff {N : ℕ} (M : Fin (N + 1) → Fin (N + 1) → ℤ) (hM : ∀ i j, |M i j| ≤ 2)
    (m : Fin N →₀ ℕ) : |(fM M).coeff m| ≤ 2 * ((N + 1) * (N + 1) : ℕ) := by
  classical
  unfold fM
  rw [coeff_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))),
      |(∑ j, C (M i j) * vv N i * vv N j : MvPolynomial (Fin N) ℤ).coeff m| ≤ 2 * (N + 1) := by
    intro i _
    rw [coeff_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
        |(C (M i j) * vv N i * vv N j : MvPolynomial (Fin N) ℤ).coeff m| ≤ 2 := by
      intro j _
      obtain ⟨e, he⟩ := term_monomial (M i j) i j
      rw [he, coeff_monomial]
      split_ifs
      · exact hM i j
      · simp
    refine (Finset.sum_le_sum hj).trans ?_
    simp; ring_nf; rfl
  refine (Finset.sum_le_sum hi).trans ?_
  simp; push_cast; ring_nf; rfl

/-- matrices with entries in `[-2,2]` form a set of size at most `5^((N+1)^2)` -/
theorem card_image_le {N k : ℕ} (A : Fin k → Fin (N + 1) → Fin (N + 1) → ℤ) (hA : ∀ t i j, |A t i j| ≤ 2) :
    (Finset.univ.image A).card ≤ 5 ^ ((N + 1) * (N + 1)) := by
  classical
  let g : (Fin (N + 1) → Fin (N + 1) → Fin 5) → (Fin (N + 1) → Fin (N + 1) → ℤ) :=
    fun h i j => ((h i j : ℕ) : ℤ) - 2
  have hsub : Finset.univ.image A ⊆ Finset.univ.image g := by
    intro M hM
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hM
    refine Finset.mem_image.2 ⟨fun i j => ⟨(A t i j + 2).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
    · have := abs_le.1 (hA t i j); omega
    · funext i j
      have := abs_le.1 (hA t i j)
      simp only [g]
      omega
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [Fintype.card_fun, pow_mul]

theorem nat_bound (n : ℕ) (hn : 1 ≤ n) :
    5 ^ (n * n) * (n * n * (2 * (n * n) * (2 * (n * n)))) < 2 ^ (9 * (n * n) + 8) := by
  have h5 : 5 ^ (n * n) ≤ 2 ^ (3 * (n * n)) := by
    rw [show 3 * (n * n) = 3 * (n * n) from rfl, pow_mul 2 3]; exact Nat.pow_le_pow_left (by norm_num : 5 ≤ 2 ^ 3) _
  have hn2' : n < 2 ^ n := Nat.lt_two_pow_self
  have hn2 : n ≤ 2 ^ n := hn2'.le
  have hnn : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  have h6 : n * n * (2 * (n * n) * (2 * (n * n))) ≤ 4 * 2 ^ (6 * (n * n)) := by
    have : n * n * (2 * (n * n) * (2 * (n * n))) = 4 * n ^ 6 := by ring
    rw [this]
    have : n ^ 6 ≤ 2 ^ (6 * (n * n)) := by
      calc n ^ 6 ≤ (2 ^ n) ^ 6 := Nat.pow_le_pow_left hn2 _
        _ = 2 ^ (6 * n) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (6 * (n * n)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc 5 ^ (n * n) * (n * n * (2 * (n * n) * (2 * (n * n))))
      ≤ 2 ^ (3 * (n * n)) * (4 * 2 ^ (6 * (n * n))) := Nat.mul_le_mul h5 h6
    _ = 2 ^ (9 * (n * n) + 2) := by ring
    _ < 2 ^ (9 * (n * n) + 8) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem tau_bound (n : ℕ) (hn : 1 ≤ n) : 9 * (n * n) + 8 ≤ 2 ^ (7 * n) := by
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have : n * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hn2.le hn2.le
  have h2 : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add]; ring_nf
  have h3 : 2 ^ (7 * n) = 2 ^ (2 * n) * 2 ^ (5 * n) := by rw [← pow_add]; ring_nf
  have h4 : 32 ≤ 2 ^ (5 * n) := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (5 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
  rw [h3]
  nlinarith

def K (N : ℕ) : ℕ := (N + 1) * (N + 1) * (2 * ((N + 1) * (N + 1)) * (2 * ((N + 1) * (N + 1))))

theorem K_bound {N : ℕ} (s : ℕ) (hs : s ≤ (N + 1) * (N + 1)) :
    (s : ℤ) * (2 * (((N + 1) * (N + 1) : ℕ) : ℤ) * (2 * (((N + 1) * (N + 1) : ℕ) : ℤ))) ≤ (K N : ℤ) := by
  have : s * (2 * ((N + 1) * (N + 1)) * (2 * ((N + 1) * (N + 1)))) ≤ K N :=
    Nat.mul_le_mul_right _ hs
  exact_mod_cast this

end OptCorrEqEFG.QB

open OptCorrEqEFG.QB in
theorem solution : ∃ c : ℕ, ∀ (N k : ℕ) (A : Fin k → Fin (N + 1) → Fin (N + 1) → ℤ),
    (∀ t i j, |A t i j| ≤ 2) →
    (∃ x : Fin N → ℝ, ∀ t, ∑ i, ∑ j, (A t i j : ℝ) * Matrix.vecCons 1 x i * Matrix.vecCons 1 x j = 0) →
    ∃ x : Fin N → ℝ, (∀ t, ∑ i, ∑ j, (A t i j : ℝ) * Matrix.vecCons 1 x i * Matrix.vecCons 1 x j = 0) ∧
      ∀ i, |x i| ≤ (2 : ℝ) ^ 2 ^ (c * (N + 1)) := by
  classical
  obtain ⟨c, hc⟩ := OptCorrEqEFG.poly_ball_bound
  refine ⟨c + 7, fun N k A hA hsol => ?_⟩
  let Q : MvPolynomial (Fin N) ℤ := ∑ M ∈ Finset.univ.image A, fM M ^ 2
  have hQ : ∀ x : Fin N → ℝ, aeval x Q = 0 ↔
      ∀ t, ∑ i, ∑ j, (A t i j : ℝ) * Matrix.vecCons 1 x i * Matrix.vecCons 1 x j = 0 := by
    intro x
    have hev : aeval x Q = ∑ M ∈ Finset.univ.image A, (aeval x (fM M)) ^ 2 := by
      simp [Q, map_sum, map_pow]
    rw [hev, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    constructor
    · intro h t
      have := h (A t) (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      rw [← aeval_fM]; exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    · intro h M hM
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hM
      rw [aeval_fM, h t]; ring
  have hdeg : Q.totalDegree ≤ 4 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun M _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    have := fM_deg M; omega
  have hcoef : ∀ m, |Q.coeff m| < 2 ^ (9 * ((N + 1) * (N + 1)) + 8) := by
    intro m
    have hM : ∀ M ∈ Finset.univ.image A, ∀ i j, |M i j| ≤ 2 := by
      intro M hM i j
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hM
      exact hA t i j
    have h1 : ∀ M ∈ Finset.univ.image A, |(fM M ^ 2).coeff m| ≤ (K N : ℤ) := by
      intro M hMS
      rw [sq]
      refine (coeff_mul_bound _ _ _ _ (fM_coeff M (hM M hMS)) (fM_coeff M (hM M hMS)) m).trans ?_
      exact K_bound _ (fM_support M)
    have h2 : |Q.coeff m| ≤ (Finset.univ.image A).card * (K N : ℤ) := by
      simp only [Q, coeff_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum h1).trans ?_
      simp
    have h3 := card_image_le A hA
    have h4 := nat_bound (N + 1) (by omega)
    have h5 : ((Finset.univ.image A).card * K N : ℕ) < 2 ^ (9 * ((N + 1) * (N + 1)) + 8) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ h3) h4
    have h6 : ((Finset.univ.image A).card : ℤ) * (K N : ℤ) < 2 ^ (9 * ((N + 1) * (N + 1)) + 8) := by
      exact_mod_cast h5
    exact lt_of_le_of_lt h2 h6
  obtain ⟨x0, hx0⟩ := hsol
  obtain ⟨x, hx, hb⟩ := hc N (9 * ((N + 1) * (N + 1)) + 8) Q (by omega) hdeg hcoef ⟨x0, (hQ x0).2 hx0⟩
  refine ⟨x, (hQ x).1 hx, fun i => (hb i).trans ?_⟩
  apply pow_le_pow_right₀ (by norm_num)
  have ht := tau_bound (N + 1) (by omega)
  calc (9 * ((N + 1) * (N + 1)) + 8) * 2 ^ (c * (N + 1)) ≤ 2 ^ (7 * (N + 1)) * 2 ^ (c * (N + 1)) :=
        Nat.mul_le_mul_right _ ht
    _ = 2 ^ ((c + 7) * (N + 1)) := by rw [← pow_add]; ring_nf
