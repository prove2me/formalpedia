-- Prove2me | solution 1 for SPQPoly.p33_not_sos
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T08:09:17.360799+00:00
-- url     : https://prove2.me/submissions/6e4a8fba-7682-4a8a-94b8-9672f019b542

import Definitions.hex_b6.hex_77.Def_SPQPoly_p33

open MvPolynomial MonomialOrder SPQPoly
open scoped MonomialOrder

private abbrev P := MvPolynomial (Fin 3) ℝ
private abbrev Exponent := Fin 3 →₀ ℕ

-- In graded lexicographic order, adding two polynomials with nonnegative
-- leading coefficients preserves the larger leading monomial.
private theorem add_head {p q : P} (hp : 0 ≤ degLex.leadingCoeff p)
    (hq : 0 ≤ degLex.leadingCoeff q) (h : degLex.degree q ≼[degLex] degLex.degree p) :
    degLex.degree (p + q) = degLex.degree p ∧ 0 ≤ degLex.leadingCoeff (p + q) := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact ⟨degLex.degree_add_of_lt hlt, (degLex.leadingCoeff_add_of_lt hlt).symm ▸ hp⟩
  have he : degLex.degree q = degLex.degree p := degLex.toSyn.injective heq
  by_cases hzero : p = 0
  · subst p
    simpa using And.intro he hq
  have hpos : 0 < degLex.leadingCoeff p :=
    lt_of_le_of_ne hp (Ne.symm (degLex.leadingCoeff_ne_zero_iff.mpr hzero))
  have hcoeff : 0 < coeff (degLex.degree p) (p + q) := by
    rw [coeff_add]
    change 0 < degLex.leadingCoeff p + coeff (degLex.degree p) q
    rw [← he]
    exact add_pos_of_pos_of_nonneg hpos hq
  have hd : degLex.degree (p + q) = degLex.degree p := by
    apply degLex.toSyn.injective
    apply le_antisymm
    · exact degLex.degree_add_le.trans (sup_le le_rfl h)
    · exact degLex.le_degree (mem_support_iff.mpr hcoeff.ne')
  exact ⟨hd, by simpa only [MonomialOrder.leadingCoeff, hd] using hcoeff.le⟩

private theorem add_no_cancellation {p q : P} (hp : 0 ≤ degLex.leadingCoeff p)
    (hq : 0 ≤ degLex.leadingCoeff q) :
    0 ≤ degLex.leadingCoeff (p + q) ∧
      p.totalDegree ≤ (p + q).totalDegree ∧ q.totalDegree ≤ (p + q).totalDegree := by
  rcases le_total (degLex.toSyn (degLex.degree q)) (degLex.toSyn (degLex.degree p)) with h | h
  · obtain ⟨hd, hc⟩ := add_head hp hq h
    exact ⟨hc, degLex_totalDegree_monotone (by rw [hd]),
      degLex_totalDegree_monotone (by rwa [hd])⟩
  · obtain ⟨hd, hc⟩ := add_head hq hp h
    rw [add_comm q p] at hd hc
    exact ⟨hc, degLex_totalDegree_monotone (by rwa [hd]),
      degLex_totalDegree_monotone (by rw [hd])⟩

-- Exponents of the ten monomials of degree at most two, in the paper's order.
private def powers : Fin 10 → Fin 3 → ℕ :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![0,0,0], ![2,0,0],
    ![1,1,0], ![0,2,0], ![1,0,1], ![0,1,1], ![0,0,2]]

private noncomputable def expVec (i : Fin 10) : Exponent :=
  Finsupp.equivFunOnFinite.symm (powers i)

private theorem expVec_inj : Function.Injective expVec := by
  have unique : ∀ i j : Fin 10, powers i = powers j → i = j := by decide
  intro i j h
  exact unique i j (congrArg (fun e : Exponent => (e : Fin 3 → ℕ)) h)

private theorem covers_quadratics (d : Exponent) (hd : d.degree ≤ 2) :
    ∃ i, expVec i = d := by
  have hs : d 0 + d 1 + d 2 ≤ 2 := by
    simpa [Finsupp.degree_eq_sum, Fin.sum_univ_three, add_assoc] using hd
  have cover : ∀ a b c : Fin 3, a.val + b.val + c.val ≤ 2 →
      ∃ i : Fin 10, powers i = ![a.val, b.val, c.val] := by decide
  obtain ⟨i, hi⟩ := cover ⟨d 0, by omega⟩ ⟨d 1, by omega⟩ ⟨d 2, by omega⟩ hs
  refine ⟨i, Finsupp.ext fun k => ?_⟩
  change powers i k = d k
  rw [hi]
  fin_cases k <;> rfl

private theorem quadratic_expansion (q : P) (hq : q.totalDegree ≤ 2) :
    q = ∑ i : Fin 10, monomial (expVec i) (coeff (expVec i) q) := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_sum]
  by_cases h : ∃ i, expVec i = d
  · obtain ⟨i, rfl⟩ := h
    simp [coeff_monomial, expVec_inj.eq_iff]
  · have hz : coeff d q = 0 := by
      by_contra hn
      exact h (covers_quadratics d ((le_totalDegree (mem_support_iff.mpr hn)).trans hq))
    simp [coeff_monomial, not_exists.mp h, hz]

-- The separating functional is specified on monomials. Odd moments vanish.
private def weight : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 0 => 120
  | 2, 0, 0 | 0, 2, 0 | 0, 0, 2 | 4, 0, 0 | 0, 4, 0 | 0, 0, 4 => 95
  | 1, 1, 0 | 1, 0, 1 | 0, 1, 1 => -47
  | 3, 1, 0 | 3, 0, 1 | 1, 3, 0 | 0, 3, 1 | 1, 0, 3 | 0, 1, 3 => -47
  | 2, 2, 0 | 2, 0, 2 | 0, 2, 2 => 78
  | 2, 1, 1 | 1, 2, 1 | 1, 1, 2 => -10
  | _, _, _ => 0

private def moment (d : Exponent) : ℤ := weight (d 0) (d 1) (d 2)

private noncomputable def separator : P →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun d : Exponent => (moment d : ℝ))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private theorem separator_monomial (d : Exponent) (r : ℝ) :
    separator (monomial d r) = r * (moment d : ℝ) := by
  change Finsupp.linearCombination ℝ _ (Finsupp.single d r) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

private theorem separator_p33 : separator p33 = -3 := by
  simp only [p33, X_pow_eq_monomial]
  simp only [X, C_apply, monomial_mul, map_add, separator_monomial]
  simp (config := { decide := true }) [moment, weight]
  norm_num

private theorem degree_p33 : p33.totalDegree ≤ 4 := by
  simp only [p33, X_pow_eq_monomial]
  simp only [X, C_apply, monomial_mul]
  repeat' apply (totalDegree_add _ _).trans (max_le ?_ ?_)
  all_goals
    apply (totalDegree_monomial_le _ _).trans
    first
    | solve | simp
    | change Finsupp.degree (_ : Exponent) ≤ 4
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
      simp (config := { decide := true })

-- Moment matrix on the quadratic monomial basis. The first three rows
-- correspond to linear terms, and the last seven to even-degree terms.
private def gram : Fin 10 → Fin 10 → ℤ :=
  ![![95,-47,-47,0,0,0,0,0,0,0],
    ![-47,95,-47,0,0,0,0,0,0,0],
    ![-47,-47,95,0,0,0,0,0,0,0],
    ![0,0,0,120,95,-47,95,-47,-47,95],
    ![0,0,0,95,95,-47,78,-47,-10,78],
    ![0,0,0,-47,-47,78,-47,-10,-10,-10],
    ![0,0,0,95,78,-47,95,-10,-47,78],
    ![0,0,0,-47,-47,-10,-10,78,-10,-47],
    ![0,0,0,-47,-10,-10,-47,-10,78,-47],
    ![0,0,0,95,78,-10,78,-47,-47,95]]

private theorem gram_entry (i j : Fin 10) : moment (expVec i + expVec j) = gram i j := by
  have entries : ∀ i j : Fin 10, moment (expVec i + expVec j) = gram i j := by decide
  exact entries i j

private theorem gram_nonneg (c : Fin 10 → ℝ) :
    0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, (c i * c j) * (gram i j : ℝ) := by
  let d := c 4 + c 6 + c 9  -- coefficients of x², y², z²
  let e := c 8 + c 7 + c 5  -- coefficients of yz, zx, xy
  let contrast (a b : ℝ) := ((17*a + 37*b)^2 + 127*b^2) / 51
  calc
    0 ≤ (c 0 + c 1 + c 2)^2 / 3 +
        142 / 3 * ((c 0 - c 1)^2 + (c 1 - c 2)^2 + (c 2 - c 0)^2) +
        (120*c 3 + 95*d - 47*e)^2 / 120 +
        ((1015*d + 305*e)^2 + 19640*e^2) / 121800 +
        contrast (c 4 - c 6) (c 8 - c 7) +
        contrast (c 6 - c 9) (c 7 - c 5) +
        contrast (c 9 - c 4) (c 5 - c 8) := by
      dsimp only [contrast]
      positivity
    _ = _ := by
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        gram, Matrix.cons_val_zero, Matrix.cons_val_succ, d, e, contrast]
      push_cast
      ring

private theorem separator_square (q : P) (hq : q.totalDegree ≤ 2) :
    0 ≤ separator (q * q) := by
  classical
  let c (i : Fin 10) := coeff (expVec i) q
  have expansion : q = ∑ i, monomial (expVec i) (c i) := quadratic_expansion q hq
  have h := gram_nonneg c
  rw [expansion]
  rw [Finset.sum_mul]
  simpa only [Finset.mul_sum, map_sum, monomial_mul, separator_monomial, gram_entry] using h

private theorem separator_sos {s : P} (hs : IsSumSq s) :
    0 ≤ degLex.leadingCoeff s ∧ (s.totalDegree ≤ 4 → 0 ≤ separator s) := by
  induction hs with
  | zero => simp [MonomialOrder.leadingCoeff_zero]
  | @sq_add a r _ ih =>
    have hsq : 0 ≤ degLex.leadingCoeff (a * a) := by
      rw [degLex.leadingCoeff_mul]
      exact mul_self_nonneg _
    obtain ⟨hc, ha, hr⟩ := add_no_cancellation hsq ih.1
    refine ⟨hc, fun hd => ?_⟩
    rw [map_add]
    apply add_nonneg _ (ih.2 (hr.trans hd))
    apply separator_square
    by_cases hz : a = 0
    · simp [hz]
    · rw [totalDegree_mul_of_isDomain hz hz] at ha
      omega

theorem solution : ¬ IsSumSq p33 := by
  intro hs
  have h := (separator_sos hs).2 degree_p33
  rw [separator_p33] at h
  norm_num at h
