-- Prove2me | solution 1 for LefebvreVariations.jacobian_two_variables_degree_two
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T17:55:05.605135+00:00
-- url     : https://prove2.me/submissions/1398850f-3ad2-4165-b253-9affb418e354

import Mathlib

set_option autoImplicit false

open MvPolynomial

namespace JacAux

section defs

variable {R : Type*} [CommRing R]

/-- A binary quadratic form. -/
def quad (D E F x y : R) : R := D * x ^ 2 + E * x * y + F * y ^ 2

/-- First coordinate of `L⁻¹ (P - a)`, with `k = (det L)⁻¹`. -/
def U0 (a0 a1 c0 c1 k P Q : R) : R := k * (c1 * (P - a0) - c0 * (Q - a1))

/-- Second coordinate of `L⁻¹ (P - a)`. -/
def U1 (a0 a1 b0 b1 k P Q : R) : R := k * (b0 * (Q - a1) - b1 * (P - a0))

end defs

/-! ### Algebra over `ℂ` -/

/-- The quadratic map `(q₀, q₁)` with coefficients on the twisted cubic is constant along
its own direction. -/
theorem tw (D0 F0 D1 F1 x y t : ℂ) (r1 : D0 ^ 2 = F1 * D1) (r2 : D0 * F1 = F0 * D1)
    (r3 : F1 ^ 2 = F0 * D0) :
    quad D0 (-2 * F1) F0 (x + t * quad D0 (-2 * F1) F0 x y) (y + t * quad D1 (-2 * D0) F1 x y)
        = quad D0 (-2 * F1) F0 x y ∧
      quad D1 (-2 * D0) F1 (x + t * quad D0 (-2 * F1) F0 x y)
        (y + t * quad D1 (-2 * D0) F1 x y) = quad D1 (-2 * D0) F1 x y := by
  have E1 : D0 * (D0 * x ^ 2 + -2 * F1 * x * y + F0 * y ^ 2)
      - F1 * (D1 * x ^ 2 + -2 * D0 * x * y + F1 * y ^ 2) = 0 := by
    linear_combination x ^ 2 * r1 - y ^ 2 * r3
  have E2 : D1 * (D0 * x ^ 2 + -2 * F1 * x * y + F0 * y ^ 2)
      - D0 * (D1 * x ^ 2 + -2 * D0 * x * y + F1 * y ^ 2) = 0 := by
    linear_combination 2 * x * y * r1 - y ^ 2 * r2
  have E3 : F1 * (D0 * x ^ 2 + -2 * F1 * x * y + F0 * y ^ 2)
      - F0 * (D1 * x ^ 2 + -2 * D0 * x * y + F1 * y ^ 2) = 0 := by
    linear_combination x ^ 2 * r2 - 2 * x * y * r3
  simp only [quad]
  constructor
  · linear_combination
      (2 * t * x + t ^ 2 * (D0 * x ^ 2 + -2 * F1 * x * y + F0 * y ^ 2)) * E1
        - (2 * t * y + t ^ 2 * (D1 * x ^ 2 + -2 * D0 * x * y + F1 * y ^ 2)) * E3
  · linear_combination
      (2 * t * x + t ^ 2 * (D0 * x ^ 2 + -2 * F1 * x * y + F0 * y ^ 2)) * E2
        - (2 * t * y + t ^ 2 * (D1 * x ^ 2 + -2 * D0 * x * y + F1 * y ^ 2)) * E1

/-- The same, from the trace and determinant conditions. -/
theorem nil (D0 E0 F0 D1 E1 F1 : ℂ) (T1 : E1 = -2 * D0) (T2 : E0 = -2 * F1)
    (M3 : D0 * E1 - E0 * D1 = 0) (M4 : D0 * F1 - F0 * D1 = 0) (M5 : E0 * F1 - F0 * E1 = 0)
    (x y t : ℂ) :
    quad D0 E0 F0 (x + t * quad D0 E0 F0 x y) (y + t * quad D1 E1 F1 x y) = quad D0 E0 F0 x y ∧
      quad D1 E1 F1 (x + t * quad D0 E0 F0 x y) (y + t * quad D1 E1 F1 x y)
        = quad D1 E1 F1 x y := by
  subst T1 T2
  exact tw D0 F0 D1 F1 x y t (by linear_combination (-1 / 2 : ℂ) * M3)
    (by linear_combination M4) (by linear_combination (-1 / 2 : ℂ) * M5)

/-- The coefficients of `L⁻¹ Q` satisfy the trace and determinant conditions. -/
theorem rel (b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 k : ℂ)
    (h1 : b0 * e1 + 2 * d0 * c1 - 2 * c0 * d1 - e0 * b1 = 0)
    (h2 : 2 * b0 * f1 + e0 * c1 - c0 * e1 - 2 * f0 * b1 = 0)
    (h3 : d0 * e1 - e0 * d1 = 0) (h4 : d0 * f1 - f0 * d1 = 0) (h5 : e0 * f1 - f0 * e1 = 0)
    (D0 E0 F0 D1 E1 F1 : ℂ)
    (hD0 : D0 = k * (c1 * d0 - c0 * d1)) (hE0 : E0 = k * (c1 * e0 - c0 * e1))
    (hF0 : F0 = k * (c1 * f0 - c0 * f1)) (hD1 : D1 = k * (b0 * d1 - b1 * d0))
    (hE1 : E1 = k * (b0 * e1 - b1 * e0)) (hF1 : F1 = k * (b0 * f1 - b1 * f0)) :
    E1 = -2 * D0 ∧ E0 = -2 * F1 ∧ D0 * E1 - E0 * D1 = 0 ∧ D0 * F1 - F0 * D1 = 0 ∧
      E0 * F1 - F0 * E1 = 0 := by
  subst hD0 hE0 hF0 hD1 hE1 hF1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination k * h1
  · linear_combination k * h2
  · linear_combination k ^ 2 * (b0 * c1 - c0 * b1) * h3
  · linear_combination k ^ 2 * (b0 * c1 - c0 * b1) * h4
  · linear_combination k ^ 2 * (b0 * c1 - c0 * b1) * h5

/-- `G (F (x, y)) = (x, y)`. -/
theorem GF_ok (a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 k : ℂ)
    (hk : k * (b0 * c1 - c0 * b1) = 1)
    (h1 : b0 * e1 + 2 * d0 * c1 - 2 * c0 * d1 - e0 * b1 = 0)
    (h2 : 2 * b0 * f1 + e0 * c1 - c0 * e1 - 2 * f0 * b1 = 0)
    (h3 : d0 * e1 - e0 * d1 = 0) (h4 : d0 * f1 - f0 * d1 = 0) (h5 : e0 * f1 - f0 * e1 = 0)
    (D0 E0 F0 D1 E1 F1 : ℂ)
    (hD0 : D0 = k * (c1 * d0 - c0 * d1)) (hE0 : E0 = k * (c1 * e0 - c0 * e1))
    (hF0 : F0 = k * (c1 * f0 - c0 * f1)) (hD1 : D1 = k * (b0 * d1 - b1 * d0))
    (hE1 : E1 = k * (b0 * e1 - b1 * e0)) (hF1 : F1 = k * (b0 * f1 - b1 * f0))
    (x y P Q : ℂ) (hP : P = a0 + b0 * x + c0 * y + quad d0 e0 f0 x y)
    (hQ : Q = a1 + b1 * x + c1 * y + quad d1 e1 f1 x y) :
    U0 a0 a1 c0 c1 k P Q
        - quad D0 E0 F0 (U0 a0 a1 c0 c1 k P Q) (U1 a0 a1 b0 b1 k P Q) = x ∧
      U1 a0 a1 b0 b1 k P Q
        - quad D1 E1 F1 (U0 a0 a1 c0 c1 k P Q) (U1 a0 a1 b0 b1 k P Q) = y := by
  obtain ⟨T1, T2, M3, M4, M5⟩ :=
    rel b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 k h1 h2 h3 h4 h5 D0 E0 F0 D1 E1 F1 hD0 hE0 hF0 hD1 hE1 hF1
  have N := nil D0 E0 F0 D1 E1 F1 T1 T2 M3 M4 M5 x y 1
  simp only [one_mul] at N
  have hu0 : U0 a0 a1 c0 c1 k P Q = x + quad D0 E0 F0 x y := by
    subst hP hQ hD0 hE0 hF0
    simp only [U0, quad]
    linear_combination x * hk
  have hu1 : U1 a0 a1 b0 b1 k P Q = y + quad D1 E1 F1 x y := by
    subst hP hQ hD1 hE1 hF1
    simp only [U1, quad]
    linear_combination y * hk
  rw [hu0, hu1]
  exact ⟨by rw [N.1]; ring, by rw [N.2]; ring⟩

/-- `F (G (P, Q)) = (P, Q)`. -/
theorem FG_ok (a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 k : ℂ)
    (hk : k * (b0 * c1 - c0 * b1) = 1)
    (h1 : b0 * e1 + 2 * d0 * c1 - 2 * c0 * d1 - e0 * b1 = 0)
    (h2 : 2 * b0 * f1 + e0 * c1 - c0 * e1 - 2 * f0 * b1 = 0)
    (h3 : d0 * e1 - e0 * d1 = 0) (h4 : d0 * f1 - f0 * d1 = 0) (h5 : e0 * f1 - f0 * e1 = 0)
    (D0 E0 F0 D1 E1 F1 : ℂ)
    (hD0 : D0 = k * (c1 * d0 - c0 * d1)) (hE0 : E0 = k * (c1 * e0 - c0 * e1))
    (hF0 : F0 = k * (c1 * f0 - c0 * f1)) (hD1 : D1 = k * (b0 * d1 - b1 * d0))
    (hE1 : E1 = k * (b0 * e1 - b1 * e0)) (hF1 : F1 = k * (b0 * f1 - b1 * f0))
    (P Q u0 u1 g0 g1 : ℂ) (hu0 : u0 = U0 a0 a1 c0 c1 k P Q) (hu1 : u1 = U1 a0 a1 b0 b1 k P Q)
    (hg0 : g0 = u0 - quad D0 E0 F0 u0 u1) (hg1 : g1 = u1 - quad D1 E1 F1 u0 u1) :
    a0 + b0 * g0 + c0 * g1 + quad d0 e0 f0 g0 g1 = P ∧
      a1 + b1 * g0 + c1 * g1 + quad d1 e1 f1 g0 g1 = Q := by
  obtain ⟨T1, T2, M3, M4, M5⟩ :=
    rel b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 k h1 h2 h3 h4 h5 D0 E0 F0 D1 E1 F1 hD0 hE0 hF0 hD1 hE1 hF1
  have N := nil D0 E0 F0 D1 E1 F1 T1 T2 M3 M4 M5 u0 u1 (-1)
  have hq0 : quad D0 E0 F0 g0 g1 = quad D0 E0 F0 u0 u1 := by
    rw [← N.1, hg0, hg1]
    congr 1 <;> ring
  have hq1 : quad D1 E1 F1 g0 g1 = quad D1 E1 F1 u0 u1 := by
    rw [← N.2, hg0, hg1]
    congr 1 <;> ring
  have i0 : b0 * quad D0 E0 F0 g0 g1 + c0 * quad D1 E1 F1 g0 g1 = quad d0 e0 f0 g0 g1 := by
    subst hD0 hE0 hF0 hD1 hE1 hF1
    simp only [quad]
    linear_combination (d0 * g0 ^ 2 + e0 * g0 * g1 + f0 * g1 ^ 2) * hk
  have i1 : b1 * quad D0 E0 F0 g0 g1 + c1 * quad D1 E1 F1 g0 g1 = quad d1 e1 f1 g0 g1 := by
    subst hD0 hE0 hF0 hD1 hE1 hF1
    simp only [quad]
    linear_combination (d1 * g0 ^ 2 + e1 * g0 * g1 + f1 * g1 ^ 2) * hk
  have j0 : b0 * u0 + c0 * u1 = P - a0 := by
    rw [hu0, hu1]
    simp only [U0, U1]
    linear_combination (P - a0) * hk
  have j1 : b1 * u0 + c1 * u1 = Q - a1 := by
    rw [hu0, hu1]
    simp only [U0, U1]
    linear_combination (Q - a1) * hk
  constructor
  · linear_combination -i0 + b0 * hq0 + c0 * hq1 + b0 * hg0 + c0 * hg1 + j0
  · linear_combination -i1 + b1 * hq0 + c1 * hq1 + b1 * hg0 + c1 * hg1 + j1

/-! ### Polynomials -/

theorem sing_eq (i j i' j' : ℕ) :
    (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j
      = Finsupp.single (0 : Fin 2) i' + Finsupp.single 1 j') ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem mono_eq (i j : ℕ) (a : ℂ) :
    monomial (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) a
      = C a * X 0 ^ i * X 1 ^ j := by
  rw [monomial_add_single, ← C_mul_X_pow_eq_monomial]

/-- A polynomial of total degree at most 2 in two variables. -/
theorem deg2_form (p : MvPolynomial (Fin 2) ℂ) (h : p.totalDegree ≤ 2) :
    ∃ a b c d e f : ℂ,
      p = C a + C b * X 0 + C c * X 1 + C d * X 0 ^ 2 + C e * X 0 * X 1 + C f * X 1 ^ 2 := by
  have key : p =
      monomial (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 0)
          (coeff (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 0) p)
        + monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 0)
          (coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 0) p)
        + monomial (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 1)
          (coeff (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 1) p)
        + monomial (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 0)
          (coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 0) p)
        + monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
          (coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) p)
        + monomial (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 2)
          (coeff (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 2) p) := by
    ext m
    have hm : m = Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1) := by
      ext i
      fin_cases i <;> simp
    rw [hm]
    generalize m 0 = i
    generalize m 1 = j
    simp only [coeff_add, coeff_monomial, sing_eq]
    by_cases hij : i + j ≤ 2
    · have hi : i ≤ 2 := by omega
      have hj : j ≤ 2 := by omega
      interval_cases i <;> interval_cases j <;> first | omega | simp
    · have hz : coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) p = 0 := by
        by_contra hne
        have hs := le_totalDegree (mem_support_iff.mpr hne)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
        simp [Fin.sum_univ_two] at hs
        omega
      rw [hz]
      split_ifs <;> first | omega | simp
  rw [mono_eq, mono_eq, mono_eq, mono_eq, mono_eq, mono_eq] at key
  refine ⟨coeff (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 0) p,
    coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 0) p,
    coeff (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 1) p,
    coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 0) p,
    coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) p,
    coeff (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 2) p, ?_⟩
  conv_lhs => rw [key]
  ring

/-- A unit of the polynomial ring is a nonzero constant. -/
theorem unit_const (p : MvPolynomial (Fin 2) ℂ) (h : IsUnit p) : ∃ c : ℂ, c ≠ 0 ∧ p = C c := by
  obtain ⟨q, hq⟩ := h.exists_right_inv
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hd := totalDegree_mul_of_isDomain hp0 hq0
  rw [hq, totalDegree_one] at hd
  have hpd : p.totalDegree = 0 := by omega
  have hpc := totalDegree_eq_zero_iff_eq_C.mp hpd
  refine ⟨coeff 0 p, ?_, hpc⟩
  intro hc
  rw [hc, C_0] at hpc
  exact hp0 hpc

theorem eval_aeval' (x : Fin 2 → ℂ) (F : Fin 2 → MvPolynomial (Fin 2) ℂ)
    (p : MvPolynomial (Fin 2) ℂ) :
    eval x (aeval F p) = eval (fun j => eval x (F j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

/-- The inverse map. -/
noncomputable def Gp (a0 a1 b0 b1 c0 c1 k D0 E0 F0 D1 E1 F1 : ℂ) :
    Fin 2 → MvPolynomial (Fin 2) ℂ :=
  ![U0 (C a0) (C a1) (C c0) (C c1) (C k) (X 0) (X 1)
      - quad (C D0) (C E0) (C F0) (U0 (C a0) (C a1) (C c0) (C c1) (C k) (X 0) (X 1))
        (U1 (C a0) (C a1) (C b0) (C b1) (C k) (X 0) (X 1)),
    U1 (C a0) (C a1) (C b0) (C b1) (C k) (X 0) (X 1)
      - quad (C D1) (C E1) (C F1) (U0 (C a0) (C a1) (C c0) (C c1) (C k) (X 0) (X 1))
        (U1 (C a0) (C a1) (C b0) (C b1) (C k) (X 0) (X 1))]

theorem evalG0 (a0 a1 b0 b1 c0 c1 k D0 E0 F0 D1 E1 F1 : ℂ) (x : Fin 2 → ℂ) :
    eval x (Gp a0 a1 b0 b1 c0 c1 k D0 E0 F0 D1 E1 F1 0)
      = U0 a0 a1 c0 c1 k (x 0) (x 1)
        - quad D0 E0 F0 (U0 a0 a1 c0 c1 k (x 0) (x 1)) (U1 a0 a1 b0 b1 k (x 0) (x 1)) := by
  simp [Gp, U0, U1, quad]

theorem evalG1 (a0 a1 b0 b1 c0 c1 k D0 E0 F0 D1 E1 F1 : ℂ) (x : Fin 2 → ℂ) :
    eval x (Gp a0 a1 b0 b1 c0 c1 k D0 E0 F0 D1 E1 F1 1)
      = U1 a0 a1 b0 b1 k (x 0) (x 1)
        - quad D1 E1 F1 (U0 a0 a1 c0 c1 k (x 0) (x 1)) (U1 a0 a1 b0 b1 k (x 0) (x 1)) := by
  simp [Gp, U0, U1, quad]

theorem evalF (a b c d e f : ℂ) (x : Fin 2 → ℂ) :
    eval x (C a + C b * X 0 + C c * X 1 + C d * X 0 ^ 2 + C e * X 0 * X 1 + C f * X 1 ^ 2)
      = a + b * x 0 + c * x 1 + quad d e f (x 0) (x 1) := by
  simp only [quad, map_add, map_mul, map_pow, eval_C, eval_X]
  ring

theorem pd0 (a b c d e f : ℂ) :
    pderiv (0 : Fin 2)
        (C a + C b * X 0 + C c * X 1 + C d * X 0 ^ 2 + C e * X 0 * X 1 + C f * X 1 ^ 2)
      = C b + 2 * C d * X 0 + C e * X 1 := by
  simp [pderiv_X]
  ring

theorem pd1 (a b c d e f : ℂ) :
    pderiv (1 : Fin 2)
        (C a + C b * X 0 + C c * X 1 + C d * X 0 ^ 2 + C e * X 0 * X 1 + C f * X 1 ^ 2)
      = C c + C e * X 0 + 2 * C f * X 1 := by
  simp [pderiv_X]
  ring

end JacAux

open JacAux in
theorem solution
    (F : Fin 2 → MvPolynomial (Fin 2) ℂ) (hdeg : ∀ i, (F i).totalDegree ≤ 2)
    (hF : IsUnit (Matrix.of fun i j => pderiv j (F i)).det) :
    ∃ G : Fin 2 → MvPolynomial (Fin 2) ℂ,
      (∀ i, aeval F (G i) = X i) ∧ (∀ i, aeval G (F i) = X i) := by
  obtain ⟨a0, b0, c0, d0, e0, f0, hF0⟩ := deg2_form (F 0) (hdeg 0)
  obtain ⟨a1, b1, c1, d1, e1, f1, hF1⟩ := deg2_form (F 1) (hdeg 1)
  obtain ⟨c, hc, hdetC⟩ := unit_const _ hF
  have hdet : ∀ s t : ℂ,
      (b0 + 2 * d0 * s + e0 * t) * (c1 + e1 * s + 2 * f1 * t)
        - (c0 + e0 * s + 2 * f0 * t) * (b1 + 2 * d1 * s + e1 * t) = c := by
    intro s t
    have h := congrArg (eval ![s, t]) hdetC
    rw [Matrix.det_fin_two] at h
    simp only [Matrix.of_apply, hF0, hF1, pd0, pd1] at h
    simp at h
    linear_combination h
  have p00 := hdet 0 0
  have p10 := hdet 1 0
  have pm0 := hdet (-1) 0
  have p01 := hdet 0 1
  have p0m := hdet 0 (-1)
  have p11 := hdet 1 1
  have hδ : b0 * c1 - c0 * b1 ≠ 0 := by
    have : b0 * c1 - c0 * b1 = c := by linear_combination p00
    rw [this]
    exact hc
  have h1 : b0 * e1 + 2 * d0 * c1 - 2 * c0 * d1 - e0 * b1 = 0 := by
    linear_combination (p10 - pm0) / 2
  have h2 : 2 * b0 * f1 + e0 * c1 - c0 * e1 - 2 * f0 * b1 = 0 := by
    linear_combination (p01 - p0m) / 2
  have h3 : d0 * e1 - e0 * d1 = 0 := by
    linear_combination (p10 + pm0) / 4 - p00 / 2
  have h4 : d0 * f1 - f0 * d1 = 0 := by
    linear_combination (p11 - p10 - p01 + p00) / 4
  have h5 : e0 * f1 - f0 * e1 = 0 := by
    linear_combination (p01 + p0m) / 4 - p00 / 2
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k * (b0 * c1 - c0 * b1) = 1 := ⟨_, inv_mul_cancel₀ hδ⟩
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℂ, D0 = k * (c1 * d0 - c0 * d1) := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℂ, E0 = k * (c1 * e0 - c0 * e1) := ⟨_, rfl⟩
  obtain ⟨F0, hF0'⟩ : ∃ F0 : ℂ, F0 = k * (c1 * f0 - c0 * f1) := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D1 : ℂ, D1 = k * (b0 * d1 - b1 * d0) := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℂ, E1 = k * (b0 * e1 - b1 * e0) := ⟨_, rfl⟩
  obtain ⟨F1, hF1'⟩ : ∃ F1 : ℂ, F1 = k * (b0 * f1 - b1 * f0) := ⟨_, rfl⟩
  have eF0 : ∀ x : Fin 2 → ℂ,
      eval x (F 0) = a0 + b0 * x 0 + c0 * x 1 + quad d0 e0 f0 (x 0) (x 1) := by
    intro x
    rw [hF0, evalF]
  have eF1 : ∀ x : Fin 2 → ℂ,
      eval x (F 1) = a1 + b1 * x 0 + c1 * x 1 + quad d1 e1 f1 (x 0) (x 1) := by
    intro x
    rw [hF1, evalF]
  refine ⟨Gp a0 a1 b0 b1 c0 c1 k D0 E0 F0 D1 E1 F1,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · apply MvPolynomial.funext
    intro x
    rw [eval_aeval', evalG0, eval_X]
    exact (GF_ok a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 k hk h1 h2 h3 h4 h5 D0 E0 F0 D1 E1 F1
      hD0 hE0 hF0' hD1 hE1 hF1' (x 0) (x 1) _ _ (eF0 x) (eF1 x)).1
  · apply MvPolynomial.funext
    intro x
    rw [eval_aeval', evalG1, eval_X]
    exact (GF_ok a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 k hk h1 h2 h3 h4 h5 D0 E0 F0 D1 E1 F1
      hD0 hE0 hF0' hD1 hE1 hF1' (x 0) (x 1) _ _ (eF0 x) (eF1 x)).2
  · apply MvPolynomial.funext
    intro x
    rw [eval_aeval', hF0, evalF, eval_X]
    exact (FG_ok a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 k hk h1 h2 h3 h4 h5 D0 E0 F0 D1 E1 F1
      hD0 hE0 hF0' hD1 hE1 hF1' (x 0) (x 1) _ _ _ _ rfl rfl
      (evalG0 a0 a1 b0 b1 c0 c1 k D0 E0 F0 D1 E1 F1 x)
      (evalG1 a0 a1 b0 b1 c0 c1 k D0 E0 F0 D1 E1 F1 x)).1
  · apply MvPolynomial.funext
    intro x
    rw [eval_aeval', hF1, evalF, eval_X]
    exact (FG_ok a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 k hk h1 h2 h3 h4 h5 D0 E0 F0 D1 E1 F1
      hD0 hE0 hF0' hD1 hE1 hF1' (x 0) (x 1) _ _ _ _ rfl rfl
      (evalG0 a0 a1 b0 b1 c0 c1 k D0 E0 F0 D1 E1 F1 x)
      (evalG1 a0 a1 b0 b1 c0 c1 k D0 E0 F0 D1 E1 F1 x)).2


