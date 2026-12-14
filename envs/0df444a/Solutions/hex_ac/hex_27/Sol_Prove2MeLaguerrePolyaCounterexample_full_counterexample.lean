-- Prove2me | solution 1 for Prove2MeLaguerrePolyaCounterexample.full_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:10:30.021836+00:00
-- url     : https://prove2.me/submissions/c65bbdfb-ce7c-41d9-a6fa-57a9a022d0fb

import Definitions.hex_af.hex_31.Def_Prove2MeLaguerrePolyaCounterexample

open Prove2MeLaguerrePolyaCounterexample

open scoped BigOperators

namespace P2M_ac27960e

open Polynomial

noncomputable def s3 : ℂ := (Real.sqrt 3 : ℂ)

lemma s3_sq : s3 ^ 2 = 3 := by
  unfold s3
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

noncomputable def α : ℂ := (1 + s3 * Complex.I) / 2

lemma hα : α ^ 2 - α + 1 = 0 := by
  unfold α
  linear_combination (Complex.I ^ 2 / 4) * s3_sq + (3 / 4) * Complex.I_sq

noncomputable def aa : Fin 4 → ℂ := ![α, 1 - α, -α, -(1 - α)]

lemma prod_eq : (∏ i, (Polynomial.X + Polynomial.C (aa i))) = quartic := by
  have h1 : (X + C α) * (X + C (1 - α)) = (X ^ 2 + X + 1 : ℂ[X]) := by
    have e : C α * C (1 - α) = (1 : ℂ[X]) := by
      rw [← C_mul, ← C_1]
      congr 1
      linear_combination -hα
    have e2 : C α + C (1 - α) = (1 : ℂ[X]) := by
      rw [← C_add, ← C_1]
      congr 1
      ring
    linear_combination X * e2 + e
  have h2 : (X + C (-α)) * (X + C (-(1 - α))) = (X ^ 2 - X + 1 : ℂ[X]) := by
    have e : C α * C (1 - α) = (1 : ℂ[X]) := by
      rw [← C_mul, ← C_1]
      congr 1
      linear_combination -hα
    have e2 : C α + C (1 - α) = (1 : ℂ[X]) := by
      rw [← C_add, ← C_1]
      congr 1
      ring
    simp only [C_neg]
    linear_combination (-X) * e2 + e
  rw [Fin.prod_univ_four]
  simp only [aa, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [quartic]
  calc (X + C α) * (X + C (1 - α)) * (X + C (-α)) * (X + C (-(1 - α)))
      = ((X + C α) * (X + C (1 - α))) * ((X + C (-α)) * (X + C (-(1 - α)))) := by ring
    _ = (X ^ 2 + X + 1) * (X ^ 2 - X + 1) := by rw [h1, h2]
    _ = X ^ 4 + X ^ 2 + 1 := by ring

lemma root_exists : ∃ w : ℂ, quartic.eval w = 0 ∧ w.im ≠ 0 := by
  refine ⟨-α, ?_, ?_⟩
  · simp only [quartic, eval_add, eval_pow, eval_X, eval_one]
    linear_combination (α ^ 2 + α + 1) * hα
  · simp only [α, s3, Complex.neg_im, Complex.div_ofNat_im, Complex.add_im, Complex.one_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    intro h
    nlinarith

/-- Iterated derivatives of `exp ∘ g` for a real polynomial `g` whose non-constant
coefficients are nonnegative. -/
lemma iter (g : ℝ[X]) (hg : ∀ n, 0 ≤ g.coeff (n + 1)) :
    ∀ k : ℕ, ∃ P : ℝ[X], (∀ n, 0 ≤ P.coeff n) ∧
      iteratedDeriv k (fun t : ℂ => Complex.exp ((g.map Complex.ofRealHom).eval t)) =
        fun t => (P.map Complex.ofRealHom).eval t *
          Complex.exp ((g.map Complex.ofRealHom).eval t) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, ?_, ?_⟩
    · intro n
      rw [coeff_one]
      split_ifs <;> norm_num
    · simp
  | succ k ih =>
    obtain ⟨P, hP, hPk⟩ := ih
    refine ⟨derivative P + P * derivative g, ?_, ?_⟩
    · intro n
      rw [coeff_add]
      apply add_nonneg
      · rw [coeff_derivative]
        exact mul_nonneg (hP _) (by positivity)
      · rw [coeff_mul]
        apply Finset.sum_nonneg
        intro x _
        apply mul_nonneg (hP _)
        rw [coeff_derivative]
        exact mul_nonneg (hg _) (by positivity)
    · rw [iteratedDeriv_succ, hPk]
      funext t
      have h1 := (P.map Complex.ofRealHom).hasDerivAt t
      have h2 := ((g.map Complex.ofRealHom).hasDerivAt t).cexp
      have h3 : HasDerivAt (fun y => (P.map Complex.ofRealHom).eval y *
          Complex.exp ((g.map Complex.ofRealHom).eval y)) _ t := h1.mul h2
      rw [h3.deriv]
      simp only [derivative_map, Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul]
      ring

noncomputable def gpoly (x : ℝ) : ℝ[X] := C (-4 * x ^ 4) + C (12 * x ^ 2) * X ^ 2 + C 2 * X ^ 4

lemma gpoly_coeff (x : ℝ) : ∀ n, 0 ≤ (gpoly x).coeff (n + 1) := by
  intro n
  simp only [gpoly, coeff_add, coeff_C, coeff_C_mul_X_pow]
  split_ifs <;> first | contradiction | positivity

lemma generating_eq (x : ℝ) :
    generating aa x = fun t : ℂ => Complex.exp (((gpoly x).map Complex.ofRealHom).eval t) := by
  funext t
  simp only [generating, phi]
  rw [← Complex.exp_sum]
  congr 1
  rw [Fin.sum_univ_four]
  simp only [aa, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, gpoly, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, eval_add, eval_mul, eval_C, eval_pow,
    eval_X, Complex.ofRealHom_eq_coe]
  push_cast
  linear_combination (-(24 * (x : ℂ) ^ 2 * t ^ 2 + 4 * t ^ 4 * (α ^ 2 - α + 1))) * hα

lemma coeff_good : ∀ (k : ℕ) (x : ℝ), (coefficient aa k x).im = 0 ∧ 0 ≤ (coefficient aa k x).re := by
  intro k x
  obtain ⟨P, hP, hPk⟩ := iter (gpoly x) (gpoly_coeff x) k
  have hval : coefficient aa k x =
      ((P.coeff 0 * Real.exp ((gpoly x).coeff 0) / (k.factorial : ℝ) : ℝ) : ℂ) := by
    rw [coefficient, generating_eq, hPk]
    simp only [eval_map, eval₂_at_zero, Complex.ofRealHom_eq_coe]
    push_cast
    ring
  rw [hval]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  have := hP 0
  positivity

/-- For a real-rooted polynomial, `|p(0)| ≤ |p(i)|`. -/
lemma prod_le (s : Multiset ℂ) (hs : ∀ r ∈ s, r.im = 0) :
    ‖((s.map (fun r => X - C r)).prod).eval 0‖ ≤
      ‖((s.map (fun r => X - C r)).prod).eval Complex.I‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
      norm_mul]
    have hr : r.im = 0 := hs r (Multiset.mem_cons_self r s)
    have ih' := ih (fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr'))
    apply mul_le_mul _ ih' (norm_nonneg _) (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp [hr]

lemma realRooted_le (p : ℝ[X]) (hp : RealRooted p) :
    ‖p.eval₂ Complex.ofRealHom 0‖ ≤ ‖p.eval₂ Complex.ofRealHom Complex.I‖ := by
  set q := p.map Complex.ofRealHom with hq
  rw [← eval_map, ← eval_map, ← hq]
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := ℂ) (p := q))
  rw [← hfac, eval_mul, eval_mul, eval_C, eval_C, norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply prod_le
  intro r hr
  rw [mem_roots'] at hr
  apply hp.2
  rw [← eval_map, ← hq]
  exact hr.2

lemma not_LP : ¬ LaguerrePolya phi := by
  rintro ⟨p, hp, happrox⟩
  obtain ⟨N, hN⟩ := happrox 1 (1 / 10) one_pos (by norm_num)
  have h0 := hN N le_rfl 0 (by simp)
  have hI := hN N le_rfl Complex.I (by simp)
  have hphi0 : phi 0 = 1 := by simp [phi]
  have hphiI : ‖phi Complex.I‖ = Real.exp (-1) := by
    simp [phi, Complex.I_pow_four, Complex.norm_exp]
  have hexp : Real.exp (-1) < 1 / 2 := by
    have h := Real.add_one_lt_exp (x := 1) one_ne_zero
    rw [Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hle := realRooted_le (p N) (hp N)
  rw [hphi0] at h0
  have a1 : ‖(p N).eval₂ Complex.ofRealHom 0‖ ≥ 9 / 10 := by
    have := norm_sub_norm_le (1 : ℂ) ((p N).eval₂ Complex.ofRealHom 0)
    rw [norm_sub_rev, norm_one] at this
    linarith
  have a2 : ‖(p N).eval₂ Complex.ofRealHom Complex.I‖ ≤ Real.exp (-1) + 1 / 10 := by
    have := norm_le_insert' ((p N).eval₂ Complex.ofRealHom Complex.I) (phi Complex.I)
    linarith
  linarith

end P2M_ac27960e

open P2M_ac27960e in
theorem solution :
    Differentiable ℂ phi ∧ phi 0 = 1 ∧ (∀ x : ℝ, (phi x).im = 0) ∧
    (∃ w : ℂ, quartic.eval w = 0 ∧ w.im ≠ 0) ∧
    (∃ a : Fin 4 → ℂ, (∏ i, (Polynomial.X + Polynomial.C (a i))) = quartic ∧
      ∀ (k : ℕ) (x : ℝ), (coefficient a k x).im = 0 ∧ 0 ≤ (coefficient a k x).re) ∧
    ¬ LaguerrePolya phi := by
  refine ⟨?_, ?_, ?_, root_exists, ⟨aa, prod_eq, coeff_good⟩, not_LP⟩
  · unfold phi
    fun_prop
  · simp [phi]
  · intro x
    simp only [phi]
    rw [show (-((x : ℂ) ^ 4)) = ((-(x ^ 4) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.exp_ofReal_im _
