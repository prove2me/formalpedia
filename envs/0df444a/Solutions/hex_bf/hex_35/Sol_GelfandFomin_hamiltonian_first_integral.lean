-- Prove2me | solution 1 for GelfandFomin.hamiltonian_first_integral
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:10:16.454253+00:00
-- url     : https://prove2.me/submissions/b9d75489-7831-4658-bd8d-398aec35a7fa

import Mathlib

namespace GelfandFominLib
open Set

/-- Constancy on `[a, b]` from a zero two-sided derivative at every point of `[a, b]`. -/
theorem const_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, HasDerivAt f 0 x) : ∀ x ∈ Icc a b, f x = f a :=
  constant_of_has_deriv_right_zero (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (Ico_subset_Icc_self hx)).hasDerivWithinAt)

/-- **Case 1** (Gelfand-Fomin Sec. 4.2, eq. (16)). -/
theorem case1_first_integral {Fp : ℝ → ℝ → ℝ} {y' : ℝ → ℝ} {a b : ℝ}
    (heul : ∀ x ∈ Icc a b, HasDerivAt (fun t => Fp t (y' t)) 0 x) :
    ∀ x ∈ Icc a b, Fp x (y' x) = Fp a (y' a) :=
  const_of_hasDerivAt_zero heul

/-- **Eq. (17) times `y'`** (Case 2): `d/dx (F - y' F_y') = y' (F_y - d/dx F_y')`. -/
theorem beltrami_deriv {F Fy Fp : ℝ → ℝ → ℝ}
    (hF : ∀ u p, HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2)
      (Fy u p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fp u p • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, p))
    {y y' y'' : ℝ → ℝ} {x q : ℝ}
    (hy : HasDerivAt y (y' x) x) (hy' : HasDerivAt y' (y'' x) x)
    (hq : HasDerivAt (fun t => Fp (y t) (y' t)) q x) :
    HasDerivAt (fun t => F (y t) (y' t) - y' t * Fp (y t) (y' t))
      (y' x * (Fy (y x) (y' x) - q)) x := by
  have hc := (hF (y x) (y' x)).comp_hasDerivAt x (hy.prodMk hy')
  have h1 : HasDerivAt (fun t => F (y t) (y' t))
      (Fy (y x) (y' x) * y' x + Fp (y x) (y' x) * y'' x) x := by
    refine hc.congr_deriv ?_
    simp
  have := h1.sub (hy'.mul hq)
  refine this.congr_deriv ?_
  ring

/-- **Case 2, the Beltrami identity** (Gelfand-Fomin Sec. 4.2): if `F` does not depend on `x`,
then along an extremal `F - y' F_y'` is constant. -/
theorem beltrami {F Fy Fp : ℝ → ℝ → ℝ}
    (hF : ∀ u p, HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2)
      (Fy u p • ContinuousLinearMap.fst ℝ ℝ ℝ + Fp u p • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, p))
    {y y' y'' : ℝ → ℝ} {a b : ℝ}
    (hy : ∀ x ∈ Icc a b, HasDerivAt y (y' x) x) (hy' : ∀ x ∈ Icc a b, HasDerivAt y' (y'' x) x)
    (heul : ∀ x ∈ Icc a b, HasDerivAt (fun t => Fp (y t) (y' t)) (Fy (y x) (y' x)) x) :
    ∀ x ∈ Icc a b, F (y x) (y' x) - y' x * Fp (y x) (y' x) =
      F (y a) (y' a) - y' a * Fp (y a) (y' a) := by
  refine const_of_hasDerivAt_zero fun x hx => ?_
  have := beltrami_deriv hF (hy x hx) (hy' x hx) (heul x hx)
  simpa using this

/-- **Sec. 17**: if `F` does not depend on `x`, then `H = -F + p(y')`, `p = F_{y'}`, is a first
integral of the Euler equations (curves in any real normed space). -/
theorem hamiltonian_first_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → ℝ} {Fy Fp : E → E → E →L[ℝ] ℝ}
    (hF : ∀ u p, HasFDerivAt (fun q : E × E => F q.1 q.2)
      ((Fy u p).comp (ContinuousLinearMap.fst ℝ E E) + (Fp u p).comp (ContinuousLinearMap.snd ℝ E E))
      (u, p))
    {y y' y'' : ℝ → E} {a b : ℝ}
    (hy : ∀ x ∈ Icc a b, HasDerivAt y (y' x) x) (hy' : ∀ x ∈ Icc a b, HasDerivAt y' (y'' x) x)
    (heul : ∀ x ∈ Icc a b, HasDerivAt (fun t => Fp (y t) (y' t)) (Fy (y x) (y' x)) x) :
    ∀ x ∈ Icc a b, Fp (y x) (y' x) (y' x) - F (y x) (y' x) =
      Fp (y a) (y' a) (y' a) - F (y a) (y' a) := by
  refine const_of_hasDerivAt_zero fun x hx => ?_
  have hc := (hF (y x) (y' x)).comp_hasDerivAt x ((hy x hx).prodMk (hy' x hx))
  have hP := (heul x hx).clm_apply (hy' x hx)
  have := hP.sub hc
  refine this.congr_deriv ?_
  simp

/-- `√(1 + sinh² u) = cosh u`. -/
theorem sqrt_one_add_sinh_sq (u : ℝ) : Real.sqrt (1 + Real.sinh u ^ 2) = Real.cosh u := by
  rw [show 1 + Real.sinh u ^ 2 = Real.cosh u ^ 2 by rw [Real.cosh_sq]; ring]
  exact Real.sqrt_sq (Real.cosh_pos u).le

/-- **Example 2** (Gelfand-Fomin pp. 20-21, eq. (18)): the catenary `y = C cosh((x + C₁)/C)`
satisfies the first integral `y = C √(1 + y'²)` and the Euler equation of
`F(y, y') = y √(1 + y'²)`: `d/dx (y y' / √(1 + y'²)) = √(1 + y'²)`. -/
theorem catenary {C C₁ : ℝ} (hC : 0 < C) (x : ℝ) :
    HasDerivAt (fun t => C * Real.cosh ((t + C₁) / C)) (Real.sinh ((x + C₁) / C)) x ∧
    C * Real.cosh ((x + C₁) / C) = C * Real.sqrt (1 + Real.sinh ((x + C₁) / C) ^ 2) ∧
    HasDerivAt (fun t => C * Real.cosh ((t + C₁) / C) * Real.sinh ((t + C₁) / C) /
        Real.sqrt (1 + Real.sinh ((t + C₁) / C) ^ 2))
      (Real.sqrt (1 + Real.sinh ((x + C₁) / C) ^ 2)) x := by
  have hu : ∀ t, HasDerivAt (fun t => (t + C₁) / C) (1 / C) t := fun t => by
    simpa using ((hasDerivAt_id t).add_const C₁).div_const C
  refine ⟨?_, by rw [sqrt_one_add_sinh_sq], ?_⟩
  · have := ((Real.hasDerivAt_cosh _).comp x (hu x)).const_mul C
    refine this.congr_deriv ?_
    field_simp
  · have hf : (fun t => C * Real.cosh ((t + C₁) / C) * Real.sinh ((t + C₁) / C) /
        Real.sqrt (1 + Real.sinh ((t + C₁) / C) ^ 2)) = fun t => C * Real.sinh ((t + C₁) / C) := by
      funext t
      rw [sqrt_one_add_sinh_sq]
      field_simp [(Real.cosh_pos ((t + C₁) / C)).ne']
    rw [hf, sqrt_one_add_sinh_sq]
    have := ((Real.hasDerivAt_sinh _).comp x (hu x)).const_mul C
    refine this.congr_deriv ?_
    field_simp

/-- **Example 1** (Gelfand-Fomin pp. 19-20): for `J[y] = ∫₁² √(1 + y'²)/x dx`, `y(1) = 0`,
`y(2) = 1`, the extremal is the circle `(y - 2)² + x² = 5`, i.e. `y = 2 - √(5 - x²)`; it has
`y' = x/√(5 - x²)` and the first integral `F_{y'} = y'/(x √(1 + y'²)) = 1/√5` on `[1, 2]`. -/
theorem example1 :
    (2 - Real.sqrt (5 - 1 ^ 2) = 0 ∧ 2 - Real.sqrt (5 - 2 ^ 2) = 1) ∧
    ∀ x ∈ Set.Icc (1 : ℝ) 2,
      ((2 - Real.sqrt (5 - x ^ 2)) - 2) ^ 2 + x ^ 2 = 5 ∧
      HasDerivAt (fun t => 2 - Real.sqrt (5 - t ^ 2)) (x / Real.sqrt (5 - x ^ 2)) x ∧
      x / Real.sqrt (5 - x ^ 2) / (x * Real.sqrt (1 + (x / Real.sqrt (5 - x ^ 2)) ^ 2)) =
        1 / Real.sqrt 5 := by
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · norm_num [show (4 : ℝ) = 2 ^ 2 by norm_num]
  · norm_num
  obtain ⟨h1, h2⟩ := hx
  have hpos : 0 < 5 - x ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (5 - x ^ 2) := Real.sqrt_pos.2 hpos
  have hss : Real.sqrt (5 - x ^ 2) ^ 2 = 5 - x ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [hss]
  · have hd : HasDerivAt (fun t : ℝ => 5 - t ^ 2) (-(2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_sub 5)
    have := (hd.sqrt hpos.ne').const_sub 2
    refine this.congr_deriv ?_
    field_simp
  · have hx0 : 0 < x := by linarith
    have hin : 1 + (x / Real.sqrt (5 - x ^ 2)) ^ 2 = (Real.sqrt 5 / Real.sqrt (5 - x ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), hss]
      field_simp
      ring
    rw [hin, Real.sqrt_sq (div_pos (Real.sqrt_pos.2 (by norm_num)) hs).le]
    field_simp

end GelfandFominLib

open Set

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → ℝ} {Fy Fp : E → E → E →L[ℝ] ℝ}
    (hF : ∀ u p, HasFDerivAt (fun q : E × E => F q.1 q.2)
      ((Fy u p).comp (ContinuousLinearMap.fst ℝ E E) + (Fp u p).comp (ContinuousLinearMap.snd ℝ E E))
      (u, p))
    {y y' y'' : ℝ → E} {a b : ℝ}
    (hy : ∀ x ∈ Icc a b, HasDerivAt y (y' x) x) (hy' : ∀ x ∈ Icc a b, HasDerivAt y' (y'' x) x)
    (heul : ∀ x ∈ Icc a b, HasDerivAt (fun t => Fp (y t) (y' t)) (Fy (y x) (y' x)) x) :
    ∀ x ∈ Icc a b, Fp (y x) (y' x) (y' x) - F (y x) (y' x) =
      Fp (y a) (y' a) (y' a) - F (y a) (y' a) :=
  GelfandFominLib.hamiltonian_first_integral hF hy hy' heul
