-- Prove2me | solution 1 for OpenProblems.QEDE003.kellerLift_isKeller
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T10:00:33.654922+00:00
-- url     : https://prove2.me/submissions/0d21ad4f-52a1-4083-b13d-750f26005890

import Definitions.hex_08.hex_96.Def_QED_E003_KellerLift

/-! # The weighted lift is Keller

For every good parameter, the coordinate divisions are exact and the
Jacobian determinant of the resulting polynomial map is the nonzero
constant `liftC n lam`. The final theorem `solution` packages this
identity in the form required by Prove2Me. -/

namespace KellerNext
open OpenProblems.QEDE003 Polynomial

theorem p_factor (n : ℕ) (z : ℂ) :
    X * liftP1 n z = liftP n z := by
  have h : X ∣ liftP n z := X_dvd_iff.mpr (by
    rw [coeff_zero_eq_eval_zero]
    simp [liftP])
  obtain ⟨s, hs⟩ := h
  rw [liftP1, hs, mul_divByMonic_cancel_left _ monic_X]

theorem p_one (n : ℕ) (z : ℂ) : (liftP n z).eval 1 = -liftC n z := by
  simp [liftC]

theorem p1_one (n : ℕ) (z : ℂ) : (liftP1 n z).eval 1 = -liftC n z := by
  simpa [← p_one n z] using congrArg (eval 1) (p_factor n z)

theorem dq_times_c {n : ℕ} {z : ℂ} (hn : 3 ≤ n) (hz : GoodLambda n z) :
    (liftQ n z).derivative * C (liftC n z) = X * (liftP n z).derivative := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  have hc := hz.2.1
  apply Polynomial.funext
  intro x
  simp [liftQ, liftP, derivative_pow]
  field_simp [hc]
  simp only [pow_succ]
  ring

theorem q_factor {n : ℕ} {z : ℂ} (hn : 3 ≤ n) (hz : GoodLambda n z) :
    X ^ 2 * liftQ2 n z = liftQ n z := by
  have hz0 : (liftQ n z).eval 0 = 0 := by simp [liftQ]
  have hd : (liftQ n z).derivative.eval 0 * liftC n z = 0 := by
    simpa using congrArg (eval 0) (dq_times_c hn hz)
  have hd0 := (mul_eq_zero.mp hd).resolve_right hz.2.1
  have hc1 : (liftQ n z).coeff 1 = 0 := by
    simpa [← coeff_zero_eq_eval_zero, coeff_derivative] using hd0
  have h : X^2 ∣ liftQ n z := X_pow_dvd_iff.mpr (by
    intro d hd'
    interval_cases d
    · simpa [coeff_zero_eq_eval_zero] using hz0
    · exact hc1)
  obtain ⟨s, hs⟩ := h
  rw [liftQ2, hs, mul_divByMonic_cancel_left _ (monic_X.pow 2)]

theorem q_one {n : ℕ} {z : ℂ} (hn : 3 ≤ n) (hz : GoodLambda n z) :
    (liftQ n z).eval 1 = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  let N : ℂ := (k : ℂ) + 2
  let U := (1 + z)^(k+1)
  let V := z^(k+1)
  have hF : U*(1+z) - V*z = N*V := by
    simpa [U, V, N, pow_succ, sub_eq_zero] using hz.1
  have hc : liftC (k+2) z = -N*(U-V) := by
    simp [liftC, liftP, U, V, N]
    ring
  have hQ : (liftQ (k+2) z).eval 1 = (N-1) / liftC (k+2) z * (U*(1+z)-V*z) -
      N*z / liftC (k+2) z * (U-V) := by
    simp [liftQ, N, U, V, pow_succ]
    ring_nf
    simp
  rw [hQ]
  field_simp [hz.2.1]
  rw [hc]
  linear_combination -hF

theorem q2_one {n : ℕ} {z : ℂ} (hn : 3 ≤ n) (hz : GoodLambda n z) :
    (liftQ2 n z).eval 1 = -1 := by
  simpa [q_one hn hz] using congrArg (eval 1) (q_factor hn hz)

theorem dq2_one {n : ℕ} {z : ℂ} (hn : 3 ≤ n) (hz : GoodLambda n z) :
    (liftQ2 n z).derivative.eval 1 = liftKappa n z + 2 := by
  have hd : (liftQ n z).derivative.eval 1 * liftC n z = (liftP n z).derivative.eval 1 := by
    simpa using congrArg (eval 1) (dq_times_c hn hz)
  have hd' : (liftQ n z).derivative.eval 1 = liftKappa n z :=
    (eq_div_iff hz.2.1).mpr hd
  have hf := congrArg (fun p : Polynomial ℂ => p.derivative.eval 1) (q_factor hn hz)
  simp [derivative_mul, derivative_pow, q2_one hn hz, hd'] at hf
  linear_combination hf

end KellerNext

open OpenProblems.QEDE003
namespace KellerNext
noncomputable section

private theorem aeval_taylor_one (p : Polynomial ℂ) (b : Poly3) :
    ∃ r : Poly3, Polynomial.aeval (1 + b) p =
      MvPolynomial.C (p.eval 1) + MvPolynomial.C (p.derivative.eval 1) * b + r * b ^ 2 := by
  let f := algebraMap ℂ Poly3
  obtain ⟨r, hr⟩ :=
    Polynomial.exists_mul_sq_add_linear_part_eq_eval_add (p.map f) (f 1) b
  rw [Polynomial.derivative_map] at hr
  simp only [Polynomial.eval_map_apply] at hr
  rw [map_one] at hr
  refine ⟨r, ?_⟩
  rw [← Polynomial.eval_map_algebraMap]
  change (p.map f).eval (1 + b) = _
  rw [← hr]
  change r * b ^ 2 + MvPolynomial.C (p.derivative.eval 1) * b + MvPolynomial.C (p.eval 1) = _
  ring

private theorem expansion_at_w (n : ℕ) (z : ℂ) (p : Polynomial ℂ) :
    ∃ r : Poly3, Polynomial.aeval (liftW n z) p =
      MvPolynomial.C (p.eval 1) +
      liftX * (MvPolynomial.C (p.derivative.eval 1) * (1 + MvPolynomial.C (liftA n z)) * liftY) +
      liftX ^ 2 * r := by
  let a : Poly3 := MvPolynomial.C (liftA n z)
  let e := liftZ + a * liftY ^ 2 + liftX * liftY * liftZ
  let d := (1 + a) * liftY + liftX * e
  have hw : liftW n z = 1 + liftX * d := by
    dsimp [liftW, liftU, liftV, liftGamma, liftT, d, e, a]
    ring
  obtain ⟨r, hr⟩ := aeval_taylor_one p (liftX * d)
  refine ⟨MvPolynomial.C (p.derivative.eval 1) * e + r * d ^ 2, ?_⟩
  rw [hw, hr]
  change _ = MvPolynomial.C (p.eval 1) +
    liftX * (MvPolynomial.C (p.derivative.eval 1) * (1 + a) * liftY) + _
  dsimp only [d]
  ring

private theorem coefficient_cancel {n : ℕ} {z : ℂ} (hz : GoodLambda n z) :
    (MvPolynomial.C (liftKappa n z + 2) : Poly3) * (1 + MvPolynomial.C (liftA n z)) = 1 := by
  have hden : 2 + liftKappa n z ≠ 0 := by
    intro h
    apply hz.2.2
    linear_combination h
  have h : (liftKappa n z + 2) * (1 + liftA n z) = 1 := by
    unfold liftA
    field_simp [hden]
    ring
  simpa only [map_mul, map_add, map_one] using congrArg (MvPolynomial.C (σ := Fin 3)) h

theorem x_two_mul_first_aux {n : ℕ} {z : ℂ} (hz : GoodLambda n z)
    (hval : (liftQ2 n z).eval 1 = -1)
    (hder : (liftQ2 n z).derivative.eval 1 = liftKappa n z + 2) :
    liftX ^ 2 * kellerLift n z 0 = liftAlpha n z := by
  obtain ⟨r, hr⟩ := expansion_at_w n z (liftQ2 n z)
  rw [hval, hder, coefficient_cancel hz, one_mul, map_neg, map_one] at hr
  let q := liftY ^ 2 + liftX * liftY ^ 3 + liftU ^ 2 * r
  have hq : liftAlpha n z = liftX ^ 2 * q := by
    rw [liftAlpha, hr]
    dsimp [liftU, liftV, q]
    ring
  change liftX ^ 2 * (liftAlpha n z).divMonomial (Finsupp.single 0 2) = liftAlpha n z
  rw [hq, liftX, MvPolynomial.X_pow_eq_monomial, MvPolynomial.divMonomial_monomial_mul]

theorem x_mul_second_aux {n : ℕ} {z : ℂ}
    (hval : (liftP1 n z).eval 1 = -liftC n z) :
    liftX * kellerLift n z 1 = liftBeta n z := by
  obtain ⟨r, hr⟩ := expansion_at_w n z (liftP1 n z)
  rw [hval, map_neg] at hr
  let d := MvPolynomial.C ((liftP1 n z).derivative.eval 1) * (1 + MvPolynomial.C (liftA n z)) * liftY
  let q := liftU * (d + liftX * r) - MvPolynomial.C (liftC n z) * liftY
  have hq : liftBeta n z = liftX * q := by
    rw [liftBeta, hr]
    dsimp [q, d, liftU, liftV]
    ring
  change liftX * (liftBeta n z).divMonomial (Finsupp.single 0 1) = liftBeta n z
  rw [hq, liftX, MvPolynomial.X_mul_divMonomial]

theorem alpha_exact {n : ℕ} {z : ℂ} (hn : 3 ≤ n) (hz : GoodLambda n z) :
    liftX ^ 2 * kellerLift n z 0 = liftAlpha n z :=
  x_two_mul_first_aux hz (q2_one hn hz) (dq2_one hn hz)

theorem beta_exact (n : ℕ) (z : ℂ) : liftX * kellerLift n z 1 = liftBeta n z :=
  x_mul_second_aux (p1_one n z)

end
end KellerNext

namespace KellerNext
open OpenProblems.QEDE003
open MvPolynomial
noncomputable section

/-- Passing from F to (F₀ F₂², F₁ F₂, F₂) multiplies its Jacobian by F₂³. -/
theorem weighted_det (F : Fin 3 → Poly3) :
    (jacobian ![F 0 * F 2 ^ 2, F 1 * F 2, F 2]).det =
      F 2 ^ 3 * (jacobian F).det := by
  simp [Matrix.det_fin_three, jacobian]
  ring

theorem third_coord_ne (n : ℕ) (z : ℂ) : kellerLift n z 2 ≠ 0 := by
  change liftX * liftGamma n z ≠ 0
  apply mul_ne_zero (MvPolynomial.X_ne_zero _)
  intro h
  have hh := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℂ))) h
  simp [liftGamma, liftV, liftT, liftX, liftY, liftZ] at hh

end
end KellerNext

namespace KellerNext
open OpenProblems.QEDE003
noncomputable section

/-- Remove the two divisions by x using the weights of the third coordinate. -/
theorem lift_coords (n : ℕ) (z : ℂ)
    (hA : liftX ^ 2 * kellerLift n z 0 = liftAlpha n z)
    (hB : liftX * kellerLift n z 1 = liftBeta n z)
    (hP : Polynomial.X * liftP1 n z = liftP n z)
    (hQ : Polynomial.X ^ 2 * liftQ2 n z = liftQ n z) :
    ![kellerLift n z 0 * kellerLift n z 2 ^ 2, kellerLift n z 1 * kellerLift n z 2,
        kellerLift n z 2] =
    ![liftGamma n z * liftW n z + Polynomial.aeval (liftW n z) (liftQ n z),
      MvPolynomial.C (liftC n z) * liftGamma n z + Polynomial.aeval (liftW n z) (liftP n z),
      liftX * liftGamma n z] := by
  let g := liftGamma n z
  let w := liftW n z
  let ev : Polynomial ℂ →ₐ[ℂ] Poly3 := Polynomial.aeval w
  have ep : w * ev (liftP1 n z) = ev (liftP n z) := by
    simpa [ev] using congrArg ev hP
  have eq : w ^ 2 * ev (liftQ2 n z) = ev (liftQ n z) := by
    simpa [ev] using congrArg ev hQ
  have hw : w = liftU * g := rfl
  funext i
  fin_cases i
  · change kellerLift n z 0 * (liftX * g) ^ 2 = g * w + ev (liftQ n z)
    calc
      _ = (liftX ^ 2 * kellerLift n z 0) * g ^ 2 := by ring
      _ = liftAlpha n z * g ^ 2 := by rw [hA]
      _ = _ := by
        rw [← eq]
        change (liftU + liftU ^ 2 * ev (liftQ2 n z)) * g ^ 2 =
          g * w + w ^ 2 * ev (liftQ2 n z)
        rw [hw]
        ring
  · change kellerLift n z 1 * (liftX * g) = MvPolynomial.C (liftC n z) * g + ev (liftP n z)
    calc
      _ = (liftX * kellerLift n z 1) * g := by ring
      _ = liftBeta n z * g := by rw [hB]
      _ = _ := by
        rw [← ep]
        change (MvPolynomial.C (liftC n z) + liftU * ev (liftP1 n z)) * g =
          MvPolynomial.C (liftC n z) * g + w * ev (liftP1 n z)
        rw [hw]
        ring
  · rfl

end
end KellerNext

namespace KellerNext
open OpenProblems.QEDE003
noncomputable section

theorem outerJac (g w x : Poly3) (P Q : Polynomial ℂ) (c : ℂ)
    (h : Polynomial.C c * Q.derivative = Polynomial.X * P.derivative) :
    (jacobian ![g * w + Polynomial.aeval w Q,
        MvPolynomial.C c * g + Polynomial.aeval w P, x * g]).det =
      MvPolynomial.C c * g ^ 2 * (jacobian ![w, g, x]).det := by
  let M : Matrix (Fin 3) (Fin 3) Poly3 :=
    !![g + Polynomial.aeval w Q.derivative, w, 0;
       Polynomial.aeval w P.derivative, MvPolynomial.C c, 0;
       0, x, g]
  have hJ : jacobian ![g * w + Polynomial.aeval w Q,
      MvPolynomial.C c * g + Polynomial.aeval w P, x * g] = M * jacobian ![w, g, x] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;>
      simp [jacobian, M, Matrix.mul_apply, Fin.sum_univ_three,
        Derivation.map_aeval, smul_eq_mul] <;> ring
  have hrel : MvPolynomial.C c * Polynomial.aeval w Q.derivative =
      w * Polynomial.aeval w P.derivative := by
    simpa using congrArg (Polynomial.aeval w) h
  have hd : M.det = MvPolynomial.C c * g ^ 2 := by
    simp [M, Matrix.det_fin_three]
    linear_combination g * hrel
  rw [hJ, Matrix.det_mul, hd]

theorem innerJac (n : ℕ) (lam : ℂ) :
    (jacobian ![liftW n lam, liftGamma n lam, liftX]).det =
      liftGamma n lam * liftX ^ 3 := by
  simp [Matrix.det_fin_three, jacobian, liftW, liftGamma, liftU, liftX, liftY,
    liftZ, liftV, liftT, MvPolynomial.pderiv_X]
  ring

theorem right_det (n : ℕ) (lam : ℂ)
    (h : Polynomial.C (liftC n lam) * (liftQ n lam).derivative =
      Polynomial.X * (liftP n lam).derivative) :
    (jacobian ![liftGamma n lam * liftW n lam + Polynomial.aeval (liftW n lam) (liftQ n lam),
      MvPolynomial.C (liftC n lam) * liftGamma n lam + Polynomial.aeval (liftW n lam) (liftP n lam),
      liftX * liftGamma n lam]).det =
      MvPolynomial.C (liftC n lam) * (liftX * liftGamma n lam) ^ 3 := by
  rw [outerJac _ _ _ _ _ _ h, innerJac]
  ring

end
end KellerNext

open OpenProblems.QEDE003 KellerNext in
theorem solution (n : ℕ) (hn : 3 ≤ n) (lam : ℂ) (hlam : GoodLambda n lam) :
    IsKeller (kellerLift n lam) := by
  refine ⟨liftC n lam, hlam.2.1, ?_⟩
  let F := kellerLift n lam
  have hQ' : Polynomial.C (liftC n lam) * (liftQ n lam).derivative =
      Polynomial.X * (liftP n lam).derivative := by
    rw [mul_comm]
    exact dq_times_c hn hlam
  have hcoords := lift_coords n lam (alpha_exact hn hlam) (beta_exact n lam)
    (p_factor n lam) (q_factor hn hlam)
  have hdet : F 2 ^ 3 * (jacobian F).det = F 2 ^ 3 * MvPolynomial.C (liftC n lam) := by
    rw [← weighted_det, hcoords, right_det n lam hQ']
    exact mul_comm _ _
  exact mul_left_cancel₀ (pow_ne_zero 3 (third_coord_ne n lam)) hdet
