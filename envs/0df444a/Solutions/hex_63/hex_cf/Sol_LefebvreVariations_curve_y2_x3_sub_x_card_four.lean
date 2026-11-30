-- Prove2me | solution 1 for LefebvreVariations.curve_y2_x3_sub_x_card_four
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T08:12:50.925716+00:00
-- url     : https://prove2.me/submissions/6d43756b-1327-49bf-bca3-7e778fe5a07e

import Mathlib

set_option autoImplicit false

/-! ### From `Descent/AddSubMap.lean` -/

section PartDescentAddSubMap

/-!
# The sum-difference map does what it should

Mathlib defines `WeierstrassCurve.addSubMap`, the map of `ℙ²` sending
`(x(P)·x(Q) : x(P)+x(Q) : 1)` to `(x(P+Q)·x(P-Q) : x(P+Q)+x(P-Q) : 1)`, and leaves
as a TODO the proof that it really does so. Here it is proved, in all
cases: points at infinity, `P = ±Q`, points of order 2.
-/

open WeierstrassCurve MvPolynomial

namespace BSD

section Identita

variable {F : Type*} [CommRing F] (a1 a2 a3 a4 a6 : F) {x X y Y : F}

/-- Sum of the `x`-coordinates of `P+Q` and `P-Q`, numerator. -/
lemma addSub_I1 (hE : y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6)
    (hE' : Y ^ 2 + a1 * X * Y + a3 * Y = X ^ 3 + a2 * X ^ 2 + a4 * X + a6) :
    ((y - Y) ^ 2 + a1 * (y - Y) * (x - X) - (a2 + x + X) * (x - X) ^ 2) +
      ((y + Y + a1 * X + a3) ^ 2 + a1 * (y + Y + a1 * X + a3) * (x - X)
        - (a2 + x + X) * (x - X) ^ 2) =
      2 * (x + X) * (x * X) + (a1 ^ 2 + 4 * a2) * (x * X) + (2 * a4 + a1 * a3) * (x + X)
        + (a3 ^ 2 + 4 * a6) := by
  linear_combination (2) * hE + (2) * hE'

/-- Product of the `x`-coordinates of `P+Q` and `P-Q`, numerator. -/
lemma addSub_I2 (hE : y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6)
    (hE' : Y ^ 2 + a1 * X * Y + a3 * Y = X ^ 3 + a2 * X ^ 2 + a4 * X + a6) :
    ((y - Y) ^ 2 + a1 * (y - Y) * (x - X) - (a2 + x + X) * (x - X) ^ 2) *
      ((y + Y + a1 * X + a3) ^ 2 + a1 * (y + Y + a1 * X + a3) * (x - X)
        - (a2 + x + X) * (x - X) ^ 2) =
      ((x * X) ^ 2 - (2 * a4 + a1 * a3) * (x * X) - (a3 ^ 2 + 4 * a6) * (x + X)
        - (a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2)) * (x - X) ^ 2 := by
  linear_combination (-2*X^3 - X^2*a1^2 - 2*X^2*a2 + 2*X^2*x - 2*X*Y*a1 + X*a1^2*x - X*a1*a3
    + 4*X*a2*x + 2*X*x^2 - 2*Y^2 - 2*Y*a3 + a1*a3*x + a1*x*y - a2*x^2 + a3*y + a4*x + a6 - x^3
    + y^2) * hE + (-X^3 - X^2*a2 + 2*X^2*x + X*Y*a1 + X*a1^2*x + X*a1*a3 + 4*X*a2*x + X*a4
    + 2*X*x^2 + Y^2 + Y*a3 - a1^2*x^2 - a1*a3*x - 4*a2*x^2 - 2*a4*x - a6 - 4*x^3) * hE'

/-- Doubling: the denominator. -/
lemma addSub_I3 (hE : y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6) :
    (2 * y + a1 * x + a3) ^ 2 =
      2 * (x + x) * (x * x) + (a1 ^ 2 + 4 * a2) * (x * x) + (2 * a4 + a1 * a3) * (x + x)
        + (a3 ^ 2 + 4 * a6) := by
  linear_combination (4) * hE

/-- Doubling: the numerator. -/
lemma addSub_I4 (hE : y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6) :
    (3 * x ^ 2 + 2 * a2 * x + a4 - a1 * y) ^ 2
      + a1 * (3 * x ^ 2 + 2 * a2 * x + a4 - a1 * y) * (2 * y + a1 * x + a3)
      - (a2 + 2 * x) * (2 * y + a1 * x + a3) ^ 2 =
      (x * x) ^ 2 - (2 * a4 + a1 * a3) * (x * x) - (a3 ^ 2 + 4 * a6) * (x + x)
        - (a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2) := by
  linear_combination (-a1^2 - 4*a2 - 8*x) * hE

end Identita

section Valutazione

variable {F : Type*} [CommRing F] (W : WeierstrassCurve F)

/-- The sum-difference map evaluated at a vector. -/
lemma addSubMap_eval (s t u : F) :
    (fun i => (W.addSubMap i).eval ![s, t, u]) =
      ![s ^ 2 - W.b₄ * s * u - W.b₆ * t * u - W.b₈ * u ^ 2,
        2 * t * s + W.b₂ * s * u + W.b₄ * t * u + W.b₆ * u ^ 2,
        t ^ 2 - 4 * s * u] := by
  ext i
  fin_cases i <;> simp [addSubMap]

end Valutazione

section Punti

open Affine Affine.Point

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- The statement: the sum-difference map sends `sym2x P Q` to a nonzero
multiple of `sym2x (P+Q) (P-Q)`. -/
def AddSubSpec (P Q : W.toAffine.Point) : Prop :=
  ∃ c : F, c ≠ 0 ∧ (fun i => (W.addSubMap i).eval (P.sym2x Q)) = c • (P + Q).sym2x (P - Q)

variable {W}

/-- Replacing `Q` by `-Q` swaps `P+Q` and `P-Q`. -/
lemma AddSubSpec.of_neg {P Q : W.toAffine.Point} (h : AddSubSpec W P (-Q)) : AddSubSpec W P Q := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  rw [sym2x_neg_right] at h
  rw [h, sub_neg_eq_add, ← sub_eq_add_neg, sym2x_comm]

omit [DecidableEq F] [W.IsElliptic] in
/-- The `x`-coordinate of the sum, cleared of the denominator. -/
lemma sq_mul_addX (x x' n ψ : F) (hψ : ψ ≠ 0) :
    ψ ^ 2 * W.toAffine.addX x x' (n / ψ) = n ^ 2 + W.a₁ * n * ψ - (W.a₂ + x + x') * ψ ^ 2 := by
  simp only [Affine.addX]
  field_simp
  ring

/-- The case `Q = P`. -/
lemma addSubSpec_self {x y : F} (h : W.toAffine.Nonsingular x y) :
    AddSubSpec W (some x y h) (some x y h) := by
  have hE : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
    (Affine.equation_iff _ _).1 h.1
  have hψ : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
    simp only [Affine.negY]; ring
  have I3 := addSub_I3 W.a₁ W.a₂ W.a₃ W.a₄ W.a₆ hE
  have I4 := addSub_I4 W.a₁ W.a₂ W.a₃ W.a₄ W.a₆ hE
  have h1 : 2 * (x + x) * (x * x) + W.b₂ * (x * x) * 1 + W.b₄ * (x + x) * 1 + W.b₆ * 1 ^ 2 =
      (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination -I3
  have h2 : (x + x) ^ 2 - 4 * (x * x) * 1 = 0 := by ring
  by_cases hy : y = W.toAffine.negY x y
  · -- point of order 2: `P + P = 0`
    have hψ0 : 2 * y + W.a₁ * x + W.a₃ = 0 := by rw [← hψ, sub_eq_zero]; exact hy
    rw [hψ0, zero_pow two_ne_zero] at h1
    have hne := W.addSubMap_ne_zero (sym2x_ne_zero (some x y h) (some x y h))
    rw [sym2x_some_some, addSubMap_eval] at hne
    refine ⟨(x * x) ^ 2 - W.b₄ * (x * x) * 1 - W.b₆ * (x + x) * 1 - W.b₈ * 1 ^ 2, ?_, ?_⟩
    · intro h0
      apply hne
      rw [h0, h1, h2]
      ext i; fin_cases i <;> rfl
    · rw [add_self_of_Y_eq hy, sub_self, sym2x_zero_zero, sym2x_some_some, addSubMap_eval, h1, h2]
      ext i; fin_cases i <;> simp
  · -- doubling
    have hψ0 : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by rw [← hψ, sub_ne_zero]; exact hy
    have hX := sq_mul_addX (W := W) x x (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) _ hψ0
    refine ⟨(2 * y + W.a₁ * x + W.a₃) ^ 2, pow_ne_zero _ hψ0, ?_⟩
    rw [add_self_of_Y_ne hy, sub_self, sym2x_some_zero, sym2x_some_some, addSubMap_eval,
      slope_of_Y_ne rfl hy, hψ, h1, h2]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
      rw [hX]
      simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination -I4
    · simp
    · simp

/-- The generic case: `x(P) ≠ x(Q)`. -/
lemma addSubSpec_of_X_ne {x y x' y' : F} (h : W.toAffine.Nonsingular x y)
    (h' : W.toAffine.Nonsingular x' y') (hx : x ≠ x') :
    AddSubSpec W (some x y h) (some x' y' h') := by
  have hE : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
    (Affine.equation_iff _ _).1 h.1
  have hE' : y' ^ 2 + W.a₁ * x' * y' + W.a₃ * y' = x' ^ 3 + W.a₂ * x' ^ 2 + W.a₄ * x' + W.a₆ :=
    (Affine.equation_iff _ _).1 h'.1
  have hD : x - x' ≠ 0 := sub_ne_zero.2 hx
  have hD2 : (x - x') ^ 2 ≠ 0 := pow_ne_zero _ hD
  have I1 := addSub_I1 W.a₁ W.a₂ W.a₃ W.a₄ W.a₆ hE hE'
  have I2 := addSub_I2 W.a₁ W.a₂ W.a₃ W.a₄ W.a₆ hE hE'
  have hp := sq_mul_addX (W := W) x x' (y - y') _ hD
  have hm := sq_mul_addX (W := W) x x' (y - W.toAffine.negY x' y') _ hD
  have hneg : y - W.toAffine.negY x' y' = y + y' + W.a₁ * x' + W.a₃ := by
    simp only [Affine.negY]; ring
  rw [hneg] at hm
  refine ⟨(x - x') ^ 2, hD2, ?_⟩
  rw [sub_eq_add_neg (some x y h) (some x' y' h'), neg_some, add_of_X_ne hx, add_of_X_ne hx,
    sym2x_some_some, sym2x_some_some, addSubMap_eval, slope_of_X_ne hx, slope_of_X_ne hx, hneg]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ hD2
    have e : (x - x') ^ 2 * ((x - x') ^ 2 * (W.toAffine.addX x x' ((y - y') / (x - x')) *
        W.toAffine.addX x x' ((y + y' + W.a₁ * x' + W.a₃) / (x - x')))) =
        ((x - x') ^ 2 * W.toAffine.addX x x' ((y - y') / (x - x'))) *
        ((x - x') ^ 2 * W.toAffine.addX x x' ((y + y' + W.a₁ * x' + W.a₃) / (x - x'))) := by ring
    rw [e, hp, hm]
    simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination -I2
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
      smul_eq_mul]
    rw [mul_add ((x - x') ^ 2), hp, hm]
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination -I1
  · simp
    ring

variable (W)

/-- **The sum-difference map does what it should**, for every pair of points. -/
theorem addSubSpec (P Q : W.toAffine.Point) : AddSubSpec W P Q := by
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [← zero_def]
    rw [add_zero, sub_zero, sym2x_zero_zero, addSubMap_eval, one_smul]
    ext i; fin_cases i <;> simp
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [← zero_def]
    rw [zero_add, zero_sub, sym2x_neg_right, sym2x_zero_some, sym2x_some_some, addSubMap_eval,
      one_smul]
    ext i; fin_cases i <;> simp <;> ring
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [← zero_def]
    rw [add_zero, sub_zero, sym2x_some_zero, sym2x_some_some, addSubMap_eval, one_smul]
    ext i; fin_cases i <;> simp <;> ring
  · by_cases hx : x = x'
    · subst hx
      rcases Affine.Y_eq_of_X_eq h.1 h'.1 rfl with hy | hy
      · subst hy
        exact addSubSpec_self h
      · apply AddSubSpec.of_neg
        have : -(some x y' h') = some x y h := by
          rw [neg_some]
          congr 1
          exact hy.symm
        rw [this]
        exact addSubSpec_self h
    · exact addSubSpec_of_X_ne h h' hx

end Punti

end BSD

end PartDescentAddSubMap

/-! ### From `Descent/NaiveHeight.lean` -/

section PartDescentNaiveHeight

/-!
# The naive height and the approximate parallelogram law

For an elliptic curve `W` over a field `K` with a theory of heights:

* `naiveHeight`: the logarithmic height of the `x`-coordinate of a point;
* `abs_naiveHeight_add_sub_le`: there is `C` with
  `|h(P+Q) + h(P-Q) - 2(h(P) + h(Q))| ≤ C` for all `P`, `Q`;
* `northcott_naiveHeight`: the points of bounded height are finite in number;
* `fg_of_finiteIndex`: if `E(K)/2E(K)` is finite, `E(K)` is finitely generated;
* `finite_torsion`: the torsion of `E(K)` is finite, with no hypothesis.

Mathlib has the key lemma on the sum-difference map and the abstract descent
theorem; the rest was marked TODO.
-/

open WeierstrassCurve MvPolynomial Height
open Affine Affine.Point

namespace BSD

variable {K : Type*} [Field K] [DecidableEq K] [AdmissibleAbsValues K]
  (W : WeierstrassCurve K) [W.IsElliptic]

/-- The naive height of a point: the logarithmic height of its `x`-coordinate. -/
noncomputable def naiveHeight (P : W.toAffine.Point) : ℝ := logHeight P.xRep

lemma naiveHeight_nonneg (P : W.toAffine.Point) : 0 ≤ naiveHeight W P := logHeight_nonneg _

lemma naiveHeight_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    naiveHeight W (some x y h) = logHeight₁ x := by
  rw [naiveHeight, xRep_some, logHeight₁_eq_logHeight]

section Simmetrico

/-- The three linear forms giving `sym2x` from the vector of products. -/
noncomputable def symForms : Fin 3 → MvPolynomial (Fin 2 × Fin 2) K :=
  ![X (0, 0), X (0, 1) + X (1, 0), X (1, 1)]

/-- The coefficients recovering the squares of the products from the forms `symForms`. -/
noncomputable def symCoeff : (Fin 2 × Fin 2) × Fin 3 → MvPolynomial (Fin 2 × Fin 2) K :=
  fun a => match a with
    | ((0, 0), 0) => X (0, 0)
    | ((0, 1), 0) => -X (1, 1)
    | ((0, 1), 1) => X (0, 1)
    | ((1, 0), 0) => -X (1, 1)
    | ((1, 0), 1) => X (1, 0)
    | ((1, 1), 2) => X (1, 1)
    | _ => 0

lemma isHomogeneous_symForms (j : Fin 3) : (symForms (K := K) j).IsHomogeneous 1 := by
  fin_cases j
  · exact isHomogeneous_X _ _
  · exact (isHomogeneous_X _ _).add (isHomogeneous_X _ _)
  · exact isHomogeneous_X _ _

lemma isHomogeneous_symCoeff (a : (Fin 2 × Fin 2) × Fin 3) :
    (symCoeff (K := K) a).IsHomogeneous 1 := by
  obtain ⟨⟨i, j⟩, k⟩ := a
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
      | exact isHomogeneous_X _ _
      | exact (isHomogeneous_X _ _).neg
      | exact isHomogeneous_zero _ _ _

/-- The vector of products `p i * q j`. -/
def prodVec (p q : Fin 2 → K) : Fin 2 × Fin 2 → K := fun a => p a.1 * q a.2

lemma symForms_eval (P Q : W.toAffine.Point) :
    (fun j => (symForms j).eval (prodVec P.xRep Q.xRep)) = P.sym2x Q := by
  ext j
  fin_cases j <;> simp [symForms, prodVec, sym2x]

lemma symCoeff_condition (p q : Fin 2 → K) (k : Fin 2 × Fin 2) :
    ∑ j, (symCoeff (k, j)).eval (prodVec p q) * (symForms j).eval (prodVec p q) =
      (prodVec p q k) ^ (1 + 1) := by
  obtain ⟨i, j⟩ := k
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, symCoeff, symForms, prodVec] <;> ring

/-- The height of `sym2x P Q` is `h(P) + h(Q)` up to a constant. -/
theorem abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.toAffine.Point,
      |logHeight (P.sym2x Q) - (naiveHeight W P + naiveHeight W Q)| ≤ C := by
  obtain ⟨C₁, h₁⟩ := logHeight_eval_le' (K := K) (N := 1) isHomogeneous_symForms
  obtain ⟨C₂, h₂⟩ := logHeight_eval_ge' (K := K) (M := 1) (N := 1) isHomogeneous_symCoeff
  refine ⟨max C₁ (-C₂), fun P Q => ?_⟩
  have hz : logHeight (prodVec P.xRep Q.xRep) = naiveHeight W P + naiveHeight W Q :=
    logHeight_fun_mul_eq (xRep_ne_zero P) (xRep_ne_zero Q)
  have hle := h₁ (prodVec P.xRep Q.xRep)
  have hge := h₂ symForms (x := prodVec P.xRep Q.xRep) (symCoeff_condition _ _)
  rw [symForms_eval, hz] at hle hge
  rw [abs_sub_le_iff]
  constructor
  · have := le_max_left C₁ (-C₂); push_cast at hle; linarith
  · have := le_max_right C₁ (-C₂); push_cast at hge; linarith

end Simmetrico

/-- **Approximate parallelogram law** for the naive height. -/
theorem abs_naiveHeight_add_sub_le :
    ∃ C, ∀ P Q : W.toAffine.Point,
      |naiveHeight W (P + Q) + naiveHeight W (P - Q) -
        2 * (naiveHeight W P + naiveHeight W Q)| ≤ C := by
  obtain ⟨C₁, h₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, h₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q => ?_⟩
  obtain ⟨c, hc, hF⟩ := addSubSpec W P Q
  have e : logHeight (fun i => (W.addSubMap i).eval (P.sym2x Q)) =
      logHeight ((P + Q).sym2x (P - Q)) := by
    rw [hF, logHeight_smul_eq_logHeight _ hc]
  have a1 := abs_sub_le_iff.1 (h₁ P Q)
  have a2 := abs_sub_le_iff.1 (h₁ (P + Q) (P - Q))
  have a3 := abs_sub_le_iff.1 (h₂ (P.sym2x Q))
  rw [e] at a3
  rw [abs_sub_le_iff]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

section Finitezza

variable [Northcott (logHeight₁ (K := K))]

/-- The points of bounded naive height are finite in number. -/
instance northcott_naiveHeight : Northcott (naiveHeight W) where
  finite_le B := by
    classical
    have hS : {x : K | logHeight₁ x ≤ B}.Finite := Northcott.finite_le B
    -- for each `x` there are at most two `y`
    have hy : ∀ x : K, {y : K | W.toAffine.Equation x y}.Finite := by
      intro x
      by_cases hne : ∃ y, W.toAffine.Equation x y
      · obtain ⟨y₁, hy₁⟩ := hne
        refine ((Set.finite_singleton (W.toAffine.negY x y₁)).insert y₁).subset ?_
        intro y hy
        rcases Affine.Y_eq_of_X_eq hy hy₁ rfl with h | h
        · exact Or.inl h
        · exact Or.inr h
      · have : {y : K | W.toAffine.Equation x y} = ∅ := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hne ⟨y, h⟩
        rw [this]; exact Set.finite_empty
    let g : W.toAffine.Point → Option (K × K) := fun P =>
      match P with
      | .zero => none
      | .some x y _ => some (x, y)
    have hg : Function.Injective g := by
      rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
      · rfl
      · cases hPQ
      · cases hPQ
      · simp only [g, Option.some.injEq, Prod.mk.injEq] at hPQ
        obtain ⟨rfl, rfl⟩ := hPQ
        rfl
    let T : Set (Option (K × K)) :=
      insert none (Option.some '' (⋃ x ∈ {x : K | logHeight₁ x ≤ B},
        (fun y => (x, y)) '' {y : K | W.toAffine.Equation x y}))
    have hT : T.Finite :=
      ((hS.biUnion fun x _ => (hy x).image _).image _).insert _
    refine (hT.preimage hg.injOn).subset ?_
    rintro (_ | ⟨x, y, h⟩) hP
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨(x, y), ?_, rfl⟩
      rw [Set.mem_ofPred_eq, naiveHeight_some] at hP
      exact Set.mem_biUnion hP ⟨y, h.1, rfl⟩

/-- **Mordell–Weil from weak Mordell–Weil.** If `2E(K)` has finite index
in `E(K)`, then `E(K)` is finitely generated. -/
theorem fg_of_finiteIndex
    (h : (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.FiniteIndex) :
    AddGroup.FG W.toAffine.Point := by
  obtain ⟨C, hC⟩ := abs_naiveHeight_add_sub_le W
  exact AddCommGroup.fg_of_descent' h (naiveHeight_nonneg W) hC

/-- **The torsion of `E(K)` is finite.** -/
theorem finite_torsion : Finite (AddCommGroup.torsion W.toAffine.Point) := by
  obtain ⟨C, hC⟩ := abs_naiveHeight_add_sub_le W
  exact AddCommGroup.finite_torsion_of_descent' hC

end Finitezza

end BSD

end PartDescentNaiveHeight

/-! ### From `Descent/TwoDescent.lean` -/

section PartDescentTwoDescent

/-!
# 2-descent on `y² = (x - e₁)(x - e₂)(x - e₃)`: the algebraic part

Over a field `K` in which `2 ≠ 0`, with `e₁`, `e₂`, `e₃` distinct:

* **halving**: if `x(P) - eᵢ` is a square for `i = 1, 2, 3`, then `P` is
  twice a point;
* **chord**: if `x(P) ≠ x(Q)`, then `(x(P) - e)(x(Q) - e)(x(P+Q) - e)` is a
  square for every root `e`.
-/

open WeierstrassCurve Affine Affine.Point

namespace BSD

variable {K : Type*} [Field K]

/-- The curve `y² = (x - e₁)(x - e₂)(x - e₃)`. -/
def twoTorsionCurve (e₁ e₂ e₃ : K) : WeierstrassCurve K :=
  ⟨0, -(e₁ + e₂ + e₃), 0, e₁ * e₂ + e₁ * e₃ + e₂ * e₃, -(e₁ * e₂ * e₃)⟩

lemma twoTorsionCurve_equation (e₁ e₂ e₃ x y : K) :
    (twoTorsionCurve e₁ e₂ e₃).toAffine.Equation x y ↔
      y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
  rw [Affine.equation_iff]
  simp only [twoTorsionCurve]
  constructor <;> intro h <;> linear_combination h

lemma twoTorsionCurve_negY (e₁ e₂ e₃ x y : K) :
    (twoTorsionCurve e₁ e₂ e₃).toAffine.negY x y = -y := by
  simp [Affine.negY, twoTorsionCurve]

/-- A point of the curve with `y ≠ 0` is nonsingular. -/
lemma twoTorsionCurve_nonsingular (h2 : (2 : K) ≠ 0) {e₁ e₂ e₃ x y : K}
    (h : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃)) (hy : y ≠ 0) :
    (twoTorsionCurve e₁ e₂ e₃).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨(twoTorsionCurve_equation ..).2 h, Or.inr ?_⟩
  simp only [twoTorsionCurve]
  intro h'
  have : 2 * y = 0 := by linear_combination h'
  exact hy ((mul_eq_zero.1 this).resolve_left h2)

section Dimezzamento

variable [DecidableEq K]

/-- **Halving.** If `x - eᵢ = αᵢ²` for every `i`, the point `(x, y)` is, up to
sign, twice a point. -/
theorem exists_two_nsmul_eq_or_eq_neg (h2 : (2 : K) ≠ 0) {e₁ e₂ e₃ : K} (h12 : e₁ ≠ e₂)
    (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) {x y : K}
    (h : (twoTorsionCurve e₁ e₂ e₃).toAffine.Nonsingular x y) {α₁ α₂ α₃ : K}
    (h₁ : α₁ ^ 2 = x - e₁) (h₂ : α₂ ^ 2 = x - e₂) (h₃ : α₃ ^ 2 = x - e₃) :
    ∃ Q : (twoTorsionCurve e₁ e₂ e₃).toAffine.Point,
      2 • Q = some x y h ∨ 2 • Q = -some x y h := by
  have s12 : α₁ + α₂ ≠ 0 := by
    intro h0
    apply h12
    have : α₁ ^ 2 = α₂ ^ 2 := by
      have : α₁ = -α₂ := eq_neg_of_add_eq_zero_left h0
      rw [this]; ring
    rw [h₁, h₂] at this
    linear_combination -this
  have s13 : α₁ + α₃ ≠ 0 := by
    intro h0
    apply h13
    have : α₁ ^ 2 = α₃ ^ 2 := by
      have : α₁ = -α₃ := eq_neg_of_add_eq_zero_left h0
      rw [this]; ring
    rw [h₁, h₃] at this
    linear_combination -this
  have s23 : α₂ + α₃ ≠ 0 := by
    intro h0
    apply h23
    have : α₂ ^ 2 = α₃ ^ 2 := by
      have : α₂ = -α₃ := eq_neg_of_add_eq_zero_left h0
      rw [this]; ring
    rw [h₂, h₃] at this
    linear_combination -this
  have he₁ : e₁ = x - α₁ ^ 2 := by linear_combination h₁
  have he₂ : e₂ = x - α₂ ^ 2 := by linear_combination h₂
  have he₃ : e₃ = x - α₃ ^ 2 := by linear_combination h₃
  set X := x + (α₁ * α₂ + α₁ * α₃ + α₂ * α₃) with hX
  set Y := (α₁ + α₂) * (α₁ + α₃) * (α₂ + α₃) with hY
  have hY0 : Y ≠ 0 := mul_ne_zero (mul_ne_zero s12 s13) s23
  have hEq : Y ^ 2 = (X - e₁) * (X - e₂) * (X - e₃) := by
    rw [he₁, he₂, he₃, hX, hY]; ring
  have hns := twoTorsionCurve_nonsingular h2 hEq hY0
  have hYneg : Y ≠ (twoTorsionCurve e₁ e₂ e₃).toAffine.negY X Y := by
    rw [twoTorsionCurve_negY]
    intro h'
    have : 2 * Y = 0 := by linear_combination h'
    exact hY0 ((mul_eq_zero.1 this).resolve_left h2)
  refine ⟨some X Y hns, ?_⟩
  have hψ : Y - (twoTorsionCurve e₁ e₂ e₃).toAffine.negY X Y = 2 * Y := by
    rw [twoTorsionCurve_negY]; ring
  have hψ0 : 2 * Y ≠ 0 := mul_ne_zero h2 hY0
  have hmul := sq_mul_addX (W := twoTorsionCurve e₁ e₂ e₃) X X
    (3 * X ^ 2 + 2 * (twoTorsionCurve e₁ e₂ e₃).a₂ * X + (twoTorsionCurve e₁ e₂ e₃).a₄
      - (twoTorsionCurve e₁ e₂ e₃).a₁ * Y) (2 * Y) hψ0
  have hx : (twoTorsionCurve e₁ e₂ e₃).toAffine.addX X X
      ((twoTorsionCurve e₁ e₂ e₃).toAffine.slope X X Y Y) = x := by
    rw [slope_of_Y_ne rfl hYneg, hψ]
    apply mul_left_cancel₀ (pow_ne_zero 2 hψ0)
    rw [hmul]
    simp only [twoTorsionCurve]
    rw [he₁, he₂, he₃, hX, hY]
    ring
  rw [two_nsmul, add_self_of_Y_ne hYneg]
  apply eq_or_eq_neg_of_xRep_eq_xRep
  rw [xRep_some, xRep_some, hx]

end Dimezzamento

section Corda

variable {x1 y1 x2 y2 f1 f2 f3 : K}

/-- The line through two points of the curve, evaluated at a root. -/
lemma chord_identity (hE1 : y1 ^ 2 = (x1 - f1) * (x1 - f2) * (x1 - f3))
    (hE2 : y2 ^ 2 = (x2 - f1) * (x2 - f2) * (x2 - f3)) :
    (x1 - f1) * (x2 - f1) *
        (((y1 - y2) ^ 2 - (-(f1 + f2 + f3) + x1 + x2) * (x1 - x2) ^ 2) - f1 * (x1 - x2) ^ 2) =
      (y1 * (x1 - x2) + (y1 - y2) * (f1 - x1)) ^ 2 := by
  linear_combination (-f1*x1 + f1*x2 + x1*x2 - x2^2) * hE1
    + (f1*x1 - f1*x2 - x1^2 + x1*x2) * hE2

/-- If `x3` is the `x` of the third point on the line, `(x1 - f1)(x2 - f1)(x3 - f1)` is a square. -/
lemma isSquare_chord (hE1 : y1 ^ 2 = (x1 - f1) * (x1 - f2) * (x1 - f3))
    (hE2 : y2 ^ 2 = (x2 - f1) * (x2 - f2) * (x2 - f3)) (hD : x1 ≠ x2) {x3 : K}
    (hx3 : (x1 - x2) ^ 2 * x3 =
      (y1 - y2) ^ 2 - (-(f1 + f2 + f3) + x1 + x2) * (x1 - x2) ^ 2) :
    IsSquare ((x1 - f1) * (x2 - f1) * (x3 - f1)) := by
  have hD' : x1 - x2 ≠ 0 := sub_ne_zero.2 hD
  refine ⟨(y1 * (x1 - x2) + (y1 - y2) * (f1 - x1)) / (x1 - x2), ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hD' hD')]
  linear_combination chord_identity hE1 hE2 + (x1 - f1) * (x2 - f1) * hx3

end Corda

section Differenza

variable [DecidableEq K] {e₁ e₂ e₃ : K}

/-- **Chord.** If `x(P) ≠ x(Q)`, the difference `P - Q` is an affine point and for
every root `e` the product `(x(P) - e)(x(Q) - e)(x(P - Q) - e)` is a square. -/
theorem exists_sub_eq_some_and_isSquare {x1 y1 x2 y2 : K}
    (h1 : (twoTorsionCurve e₁ e₂ e₃).toAffine.Nonsingular x1 y1)
    (h2 : (twoTorsionCurve e₁ e₂ e₃).toAffine.Nonsingular x2 y2) (hx : x1 ≠ x2) :
    ∃ (x3 y3 : K) (h3 : (twoTorsionCurve e₁ e₂ e₃).toAffine.Nonsingular x3 y3),
      some x1 y1 h1 - some x2 y2 h2 = some x3 y3 h3 ∧
      IsSquare ((x1 - e₁) * (x2 - e₁) * (x3 - e₁)) ∧
      IsSquare ((x1 - e₂) * (x2 - e₂) * (x3 - e₂)) ∧
      IsSquare ((x1 - e₃) * (x2 - e₃) * (x3 - e₃)) := by
  have hE1 := (twoTorsionCurve_equation ..).1 h1.1
  have hE2 := (twoTorsionCurve_equation ..).1 h2.1
  have hE2' : (-y2) ^ 2 = (x2 - e₁) * (x2 - e₂) * (x2 - e₃) := by rw [neg_sq]; exact hE2
  have hD : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have hmul := sq_mul_addX (W := twoTorsionCurve e₁ e₂ e₃) x1 x2 (y1 - -y2) (x1 - x2) hD
  have hx3 : (x1 - x2) ^ 2 * (twoTorsionCurve e₁ e₂ e₃).toAffine.addX x1 x2
      ((y1 - -y2) / (x1 - x2)) =
      (y1 - -y2) ^ 2 - (-(e₁ + e₂ + e₃) + x1 + x2) * (x1 - x2) ^ 2 := by
    rw [hmul]; simp only [twoTorsionCurve]; ring
  have key : ∃ (y3 : K) (h3 : (twoTorsionCurve e₁ e₂ e₃).toAffine.Nonsingular
      ((twoTorsionCurve e₁ e₂ e₃).toAffine.addX x1 x2 ((twoTorsionCurve e₁ e₂ e₃).toAffine.slope
        x1 x2 y1 ((twoTorsionCurve e₁ e₂ e₃).toAffine.negY x2 y2))) y3),
      some x1 y1 h1 - some x2 y2 h2 = some _ y3 h3 := by
    rw [sub_eq_add_neg, neg_some, add_of_X_ne hx]
    exact ⟨_, _, rfl⟩
  obtain ⟨y3, h3, hsub⟩ := key
  refine ⟨_, y3, h3, hsub, ?_, ?_, ?_⟩
  · rw [slope_of_X_ne hx, twoTorsionCurve_negY]
    exact isSquare_chord hE1 hE2' hx hx3
  · rw [slope_of_X_ne hx, twoTorsionCurve_negY]
    refine isSquare_chord (f1 := e₂) (f2 := e₁) (f3 := e₃) (by rw [hE1]; ring) (by rw [hE2']; ring)
      hx (by rw [hx3]; ring)
  · rw [slope_of_X_ne hx, twoTorsionCurve_negY]
    refine isSquare_chord (f1 := e₃) (f2 := e₁) (f3 := e₂) (by rw [hE1]; ring) (by rw [hE2']; ring)
      hx (by rw [hx3]; ring)

end Differenza

end BSD

end PartDescentTwoDescent

/-! ### From `Descent/SquareClass.lean` -/

section PartDescentSquareClass

/-!
# Square classes of rationals

The arithmetic ingredients of 2-descent over `ℚ`:

* a positive rational with all `p`-adic valuations even is a square;
* if `y² = (x - e₁)(x - e₂)(x - e₃)` with `eᵢ` rational and `y ≠ 0`, then the
  `p`-adic valuation of `x - e₁` is even for every prime `p` at which
  the differences `e₁ - eⱼ` have zero valuation.
-/

namespace BSD

/-- A nonzero natural number with all valuations even is a square. -/
lemma isSquare_nat_of_even {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → Even (padicValNat p n)) : IsSquare n := by
  set f : ℕ →₀ ℕ := n.factorization.mapRange (· / 2) (by simp) with hf
  have hfp : ∀ p ∈ f.support, p.Prime := by
    intro p hp
    have hp' : p ∈ n.factorization.support := Finsupp.support_mapRange hp
    rw [Nat.support_factorization] at hp'
    exact Nat.prime_of_mem_primeFactors hp'
  set m := f.prod (· ^ ·) with hm
  have hmf : m.factorization = f := Nat.prod_pow_factorization_eq_self hfp
  have hm0 : m ≠ 0 := by
    rw [hm, Finsupp.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (hfp p hp).ne_zero
  refine ⟨m, ?_⟩
  apply Nat.eq_of_factorization_eq hn (mul_ne_zero hm0 hm0)
  intro p
  rw [Nat.factorization_mul hm0 hm0, hmf, Finsupp.add_apply, hf, Finsupp.mapRange_apply]
  by_cases hp : p.Prime
  · have := h p hp
    rw [← Nat.factorization_def n hp] at this
    obtain ⟨k, hk⟩ := this
    rw [hk]
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]

/-- A positive rational with all `p`-adic valuations even is a square. -/
lemma isSquare_rat_of_even {q : ℚ} (hq : 0 < q)
    (h : ∀ p : ℕ, p.Prime → Even (padicValRat p q)) : IsSquare q := by
  rw [Rat.isSquare_iff]
  have hnum : 0 < q.num := Rat.num_pos.2 hq
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have key : ∀ p : ℕ, p.Prime →
      Even (padicValNat p q.num.natAbs) ∧ Even (padicValNat p q.den) := by
    intro p hp
    have hv := h p hp
    rw [padicValRat_def] at hv
    have hint : padicValInt p q.num = padicValNat p q.num.natAbs := rfl
    rw [hint] at hv
    by_cases hd : p ∣ q.den
    · have hn : ¬ p ∣ q.num.natAbs := by
        intro hn
        have := Nat.dvd_gcd hn hd
        rw [hcop.gcd_eq_one] at this
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
      have h0 : padicValNat p q.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hn
      rw [h0] at hv
      refine ⟨by rw [h0]; exact ⟨0, rfl⟩, ?_⟩
      have : Even ((padicValNat p q.den : ℤ)) := by
        have := hv.neg
        simpa using this
      exact (Int.even_coe_nat _).1 this
    · have h0 : padicValNat p q.den = 0 := padicValNat.eq_zero_of_not_dvd hd
      rw [h0] at hv
      refine ⟨?_, by rw [h0]; exact ⟨0, rfl⟩⟩
      have : Even ((padicValNat p q.num.natAbs : ℤ)) := by simpa using hv
      exact (Int.even_coe_nat _).1 this
  constructor
  · have : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg hnum.le).symm
    rw [this, Int.isSquare_natCast_iff]
    exact isSquare_nat_of_even (Int.natAbs_ne_zero.2 hnum.ne') fun p hp => (key p hp).1
  · exact isSquare_nat_of_even q.den_nz fun p hp => (key p hp).2

/-- Two nonzero rationals with the same sign and valuations congruent modulo 2
have a square product. -/
lemma isSquare_mul_of_same_class {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsign : 0 < a ↔ 0 < b)
    (h : ∀ p : ℕ, p.Prime → Even (padicValRat p a + padicValRat p b)) : IsSquare (a * b) := by
  have hpos : 0 < a * b := by
    rcases lt_or_gt_of_ne ha with h1 | h1
    · have hb' : b < 0 := lt_of_le_of_ne (not_lt.1 fun hb' => absurd (hsign.2 hb') (not_lt.2 h1.le)) hb
      exact mul_pos_of_neg_of_neg h1 hb'
    · exact mul_pos h1 (hsign.1 h1)
  refine isSquare_rat_of_even hpos fun p hp => ?_
  have := Fact.mk hp
  rw [padicValRat.mul ha hb]
  exact h p hp

/-- If `a ≠ 0` and both `a` and `a·b` are squares, so is `b`. -/
lemma isSquare_of_mul_left {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (h1 : IsSquare a)
    (h2 : IsSquare (a * b)) : IsSquare b := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have hs0 : s ≠ 0 := by rintro rfl; exact ha (by rw [hs, mul_zero])
  refine ⟨t / s, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hs0 hs0), ← hs, mul_comm]
  exact ht

/-- If the differences `e₁ - e₂` and `e₁ - e₃` have zero `p`-adic valuation, the
valuation of `x - e₁` is even. -/
lemma even_padicValRat_sub_root {x y e₁ e₂ e₃ : ℚ}
    (hE : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃)) (hy : y ≠ 0) {p : ℕ} (hp : p.Prime)
    (n12 : e₁ ≠ e₂) (n13 : e₁ ≠ e₃) (h12 : padicValRat p (e₁ - e₂) = 0)
    (h13 : padicValRat p (e₁ - e₃) = 0) :
    Even (padicValRat p (x - e₁)) := by
  have := Fact.mk hp
  have hprod : (x - e₁) * (x - e₂) * (x - e₃) ≠ 0 := by rw [← hE]; exact pow_ne_zero 2 hy
  have a1 : x - e₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have a2 : x - e₂ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have a3 : x - e₃ ≠ 0 := right_ne_zero_of_mul hprod
  have hsum : padicValRat p (x - e₁) + padicValRat p (x - e₂) + padicValRat p (x - e₃) =
      2 * padicValRat p y := by
    rw [← padicValRat.mul a1 a2, ← padicValRat.mul (mul_ne_zero a1 a2) a3, ← hE, padicValRat.pow]
    norm_num
  -- negative valuation: all equal
  have shift : ∀ a d : ℚ, a ≠ 0 → a + d ≠ 0 → d ≠ 0 → padicValRat p d = 0 →
      padicValRat p a < 0 → padicValRat p (a + d) = padicValRat p a := fun a d ha had hd hd0 hlt =>
    padicValRat.add_eq_of_lt had ha hd (by rw [hd0]; exact hlt)
  -- two valuations cannot both be positive
  have excl : ∀ a b d : ℚ, a - b = d → d ≠ 0 → padicValRat p d = 0 →
      ¬ (0 < padicValRat p a ∧ 0 < padicValRat p b) := by
    rintro a b d hab hd hd0 ⟨h1, h2⟩
    have := padicValRat.min_le_padicValRat_add (p := p) (q := a) (r := -b)
      (by rw [← sub_eq_add_neg, hab]; exact hd)
    rw [← sub_eq_add_neg, hab, hd0, padicValRat.neg] at this
    exact absurd this (not_le.2 (lt_min h1 h2))
  have d12 : e₁ - e₂ ≠ 0 := sub_ne_zero.2 n12
  have d13 : e₁ - e₃ ≠ 0 := sub_ne_zero.2 n13
  have d21 : e₂ - e₁ ≠ 0 := sub_ne_zero.2 n12.symm
  have d31 : e₃ - e₁ ≠ 0 := sub_ne_zero.2 n13.symm
  have h21 : padicValRat p (e₂ - e₁) = 0 := by rw [← neg_sub, padicValRat.neg]; exact h12
  have h31 : padicValRat p (e₃ - e₁) = 0 := by rw [← neg_sub, padicValRat.neg]; exact h13
  have e12 : x - e₂ = (x - e₁) + (e₁ - e₂) := by ring
  have e13 : x - e₃ = (x - e₁) + (e₁ - e₃) := by ring
  have e21 : x - e₁ = (x - e₂) + (e₂ - e₁) := by ring
  have e31 : x - e₁ = (x - e₃) + (e₃ - e₁) := by ring
  have F1a : padicValRat p (x - e₁) < 0 → padicValRat p (x - e₂) = padicValRat p (x - e₁) :=
    fun hlt => by rw [e12]; exact shift _ _ a1 (by rw [← e12]; exact a2) d12 h12 hlt
  have F1b : padicValRat p (x - e₁) < 0 → padicValRat p (x - e₃) = padicValRat p (x - e₁) :=
    fun hlt => by rw [e13]; exact shift _ _ a1 (by rw [← e13]; exact a3) d13 h13 hlt
  have F2 : padicValRat p (x - e₂) < 0 → padicValRat p (x - e₁) = padicValRat p (x - e₂) :=
    fun hlt => by rw [e21]; exact shift _ _ a2 (by rw [← e21]; exact a1) d21 h21 hlt
  have F3 : padicValRat p (x - e₃) < 0 → padicValRat p (x - e₁) = padicValRat p (x - e₃) :=
    fun hlt => by rw [e31]; exact shift _ _ a3 (by rw [← e31]; exact a1) d31 h31 hlt
  have G2 := excl (x - e₁) (x - e₂) (e₂ - e₁) (by ring) d21 h21
  have G3 := excl (x - e₁) (x - e₃) (e₃ - e₁) (by ring) d31 h31
  rw [Int.even_iff]
  rcases lt_trichotomy (padicValRat p (x - e₁)) 0 with hlt | heq | hgt
  · have := F1a hlt
    have := F1b hlt
    omega
  · omega
  · have h2 : padicValRat p (x - e₂) = 0 := by
      rcases lt_trichotomy (padicValRat p (x - e₂)) 0 with h | h | h
      · have := F2 h; omega
      · exact h
      · exact absurd ⟨hgt, h⟩ G2
    have h3 : padicValRat p (x - e₃) = 0 := by
      rcases lt_trichotomy (padicValRat p (x - e₃)) 0 with h | h | h
      · have := F3 h; omega
      · exact h
      · exact absurd ⟨hgt, h⟩ G3
    omega

end BSD

end PartDescentSquareClass

/-! ### From `Descent/WeakMordellWeil.lean` -/

section PartDescentWeakMordellWeil

/-!
# Mordell–Weil for `y² = (x - e₁)(x - e₂)(x - e₃)` over `ℚ`

For distinct rational `e₁`, `e₂`, `e₃`:

* `finiteIndex_two_nsmul`: `E(ℚ)/2E(ℚ)` is finite (weak Mordell–Weil);
* `fg_twoTorsionCurve`: `E(ℚ)` is finitely generated (Mordell–Weil).

The descent: to a point with `y ≠ 0` one associates the class modulo squares of
`x - eᵢ`, which is determined by the sign and the parity of the valuations at the
primes occurring in the differences `eᵢ - eⱼ`. Two points with the same class
differ by twice a point.
-/

open WeierstrassCurve Affine Affine.Point

namespace BSD

section Coordinate

variable {K : Type*} [Field K] {W : WeierstrassCurve K}

/-- The `x`-coordinate of a point (`0` for the point at infinity). -/
def pointX : W.toAffine.Point → K
  | .zero => 0
  | .some x _ _ => x

/-- The `y`-coordinate of a point (`0` for the point at infinity). -/
def pointY : W.toAffine.Point → K
  | .zero => 0
  | .some _ y _ => y

/-- A point viewed as a pair of coordinates, or nothing for the point at infinity. -/
def pointToOption : W.toAffine.Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)

lemma pointToOption_injective : Function.Injective (pointToOption (W := W)) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
  · rfl
  · cases hPQ
  · cases hPQ
  · simp only [pointToOption, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

end Coordinate

section Classe

/-- The class modulo squares of a rational, seen through the sign and the
parity of the valuations at the primes of `S`. -/
def sqClass (S : Finset ℕ) (a : ℚ) : Bool × (S → ZMod 2) :=
  (decide (0 < a), fun p => ((padicValRat p a : ℤ) : ZMod 2))

/-- Two rationals with the same class, and even valuations outside `S`, have a
square product. -/
lemma isSquare_mul_of_sqClass_eq {S : Finset ℕ} {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : sqClass S a = sqClass S b)
    (hout : ∀ p : ℕ, p.Prime → p ∉ S → Even (padicValRat p a) ∧ Even (padicValRat p b)) :
    IsSquare (a * b) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [sqClass] at h1 h2
  refine isSquare_mul_of_same_class ha hb (decide_eq_decide.1 h1) fun p hp => ?_
  by_cases hpS : p ∈ S
  · have := congrFun h2 ⟨p, hpS⟩
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    obtain ⟨k, hk⟩ := this
    refine ⟨padicValRat p a + k, ?_⟩
    push_cast at hk
    omega
  · obtain ⟨ea, eb⟩ := hout p hp hpS
    exact ea.add eb

end Classe

section Discesa

variable (e₁ e₂ e₃ : ℚ)

/-- The curve `y² = (x - e₁)(x - e₂)(x - e₃)` over `ℚ`. -/
abbrev ratCurve : WeierstrassCurve ℚ := twoTorsionCurve e₁ e₂ e₃

/-- The primes occurring in the numerator or the denominator of a rational. -/
def ratPrimes (d : ℚ) : Finset ℕ := (d.num.natAbs * d.den).primeFactors

lemma padicValRat_eq_zero_of_notMem_ratPrimes {d : ℚ} (hd : d ≠ 0) {p : ℕ} (hp : p.Prime)
    (h : p ∉ ratPrimes d) : padicValRat p d = 0 := by
  have hn0 : d.num.natAbs * d.den ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hd)) d.den_nz
  have hnd : ¬ p ∣ d.num.natAbs * d.den := fun hdvd =>
    h (Nat.mem_primeFactors.2 ⟨hp, hdvd, hn0⟩)
  have h1 : padicValInt p d.num = 0 :=
    padicValNat.eq_zero_of_not_dvd fun h' => hnd (h'.mul_right _)
  have h2 : padicValNat p d.den = 0 :=
    padicValNat.eq_zero_of_not_dvd fun h' => hnd (h'.mul_left _)
  rw [padicValRat_def, h1, h2]
  simp

/-- The primes occurring in the differences of the roots. -/
def badPrimes : Finset ℕ := ratPrimes (e₁ - e₂) ∪ ratPrimes (e₁ - e₃) ∪ ratPrimes (e₂ - e₃)

/-- The descent invariant of a point. -/
def descentClass (P : (ratCurve e₁ e₂ e₃).toAffine.Point) :
    (Bool × (badPrimes e₁ e₂ e₃ → ZMod 2)) × (Bool × (badPrimes e₁ e₂ e₃ → ZMod 2)) ×
      (Bool × (badPrimes e₁ e₂ e₃ → ZMod 2)) :=
  (sqClass _ (pointX P - e₁), sqClass _ (pointX P - e₂), sqClass _ (pointX P - e₃))

variable {e₁ e₂ e₃}

/-- Two points with `y ≠ 0` and the same invariant differ by twice a point. -/
theorem sub_mem_range_of_descentClass_eq (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    {P Q : (ratCurve e₁ e₂ e₃).toAffine.Point} (hP : pointY P ≠ 0) (hQ : pointY Q ≠ 0)
    (h : descentClass e₁ e₂ e₃ P = descentClass e₁ e₂ e₃ Q) :
    P - Q ∈ (nsmulAddMonoidHom (α := (ratCurve e₁ e₂ e₃).toAffine.Point) 2).range := by
  rcases P with _ | ⟨x1, y1, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x2, y2, h2⟩
  · exact absurd rfl hQ
  change y1 ≠ 0 at hP
  change y2 ≠ 0 at hQ
  have hE1 := (twoTorsionCurve_equation ..).1 h1.1
  have hE2 := (twoTorsionCurve_equation ..).1 h2.1
  by_cases hx : x1 = x2
  · subst hx
    rcases Affine.Y_eq_of_X_eq h1.1 h2.1 rfl with hy | hy
    · subst hy
      rw [sub_self]
      exact zero_mem _
    · refine ⟨some x1 y1 h1, ?_⟩
      have hneg : some x1 y2 h2 = -some x1 y1 h1 := by
        rw [neg_some]
        congr 1
        rw [hy, Affine.negY_negY]
      rw [hneg, sub_neg_eq_add]
      exact two_nsmul _
  · -- equal classes give square products
    have hp1 : (x1 - e₁) * (x1 - e₂) * (x1 - e₃) ≠ 0 := by rw [← hE1]; exact pow_ne_zero 2 hP
    have hp2 : (x2 - e₁) * (x2 - e₂) * (x2 - e₃) ≠ 0 := by rw [← hE2]; exact pow_ne_zero 2 hQ
    have a11 : x1 - e₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hp1)
    have a12 : x1 - e₂ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp1)
    have a13 : x1 - e₃ ≠ 0 := right_ne_zero_of_mul hp1
    have a21 : x2 - e₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hp2)
    have a22 : x2 - e₂ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp2)
    have a23 : x2 - e₃ ≠ 0 := right_ne_zero_of_mul hp2
    have v12 : ∀ {p : ℕ}, p.Prime → p ∉ badPrimes e₁ e₂ e₃ → padicValRat p (e₁ - e₂) = 0 :=
      fun hp hpS => padicValRat_eq_zero_of_notMem_ratPrimes (sub_ne_zero.2 h12) hp
        fun hm => hpS (by simp [badPrimes, hm])
    have v13 : ∀ {p : ℕ}, p.Prime → p ∉ badPrimes e₁ e₂ e₃ → padicValRat p (e₁ - e₃) = 0 :=
      fun hp hpS => padicValRat_eq_zero_of_notMem_ratPrimes (sub_ne_zero.2 h13) hp
        fun hm => hpS (by simp [badPrimes, hm])
    have v23 : ∀ {p : ℕ}, p.Prime → p ∉ badPrimes e₁ e₂ e₃ → padicValRat p (e₂ - e₃) = 0 :=
      fun hp hpS => padicValRat_eq_zero_of_notMem_ratPrimes (sub_ne_zero.2 h23) hp
        fun hm => hpS (by simp [badPrimes, hm])
    have v21 : ∀ {p : ℕ}, p.Prime → p ∉ badPrimes e₁ e₂ e₃ → padicValRat p (e₂ - e₁) = 0 :=
      fun hp hpS => by rw [← neg_sub, padicValRat.neg]; exact v12 hp hpS
    have v31 : ∀ {p : ℕ}, p.Prime → p ∉ badPrimes e₁ e₂ e₃ → padicValRat p (e₃ - e₁) = 0 :=
      fun hp hpS => by rw [← neg_sub, padicValRat.neg]; exact v13 hp hpS
    have v32 : ∀ {p : ℕ}, p.Prime → p ∉ badPrimes e₁ e₂ e₃ → padicValRat p (e₃ - e₂) = 0 :=
      fun hp hpS => by rw [← neg_sub, padicValRat.neg]; exact v23 hp hpS
    have c1 := congrArg Prod.fst h
    have c2 := congrArg (fun t => t.2.1) h
    have c3 := congrArg (fun t => t.2.2) h
    simp only [descentClass, pointX] at c1 c2 c3
    have s1 : IsSquare ((x1 - e₁) * (x2 - e₁)) :=
      isSquare_mul_of_sqClass_eq a11 a21 c1 fun p hp hpS =>
        ⟨even_padicValRat_sub_root hE1 hP hp h12 h13 (v12 hp hpS) (v13 hp hpS),
          even_padicValRat_sub_root hE2 hQ hp h12 h13 (v12 hp hpS) (v13 hp hpS)⟩
    have s2 : IsSquare ((x1 - e₂) * (x2 - e₂)) :=
      isSquare_mul_of_sqClass_eq a12 a22 c2 fun p hp hpS =>
        ⟨even_padicValRat_sub_root (e₁ := e₂) (e₂ := e₁) (e₃ := e₃) (by rw [hE1]; ring) hP hp
            h12.symm h23 (v21 hp hpS) (v23 hp hpS),
          even_padicValRat_sub_root (e₁ := e₂) (e₂ := e₁) (e₃ := e₃) (by rw [hE2]; ring) hQ hp
            h12.symm h23 (v21 hp hpS) (v23 hp hpS)⟩
    have s3 : IsSquare ((x1 - e₃) * (x2 - e₃)) :=
      isSquare_mul_of_sqClass_eq a13 a23 c3 fun p hp hpS =>
        ⟨even_padicValRat_sub_root (e₁ := e₃) (e₂ := e₁) (e₃ := e₂) (by rw [hE1]; ring) hP hp
            h13.symm h23.symm (v31 hp hpS) (v32 hp hpS),
          even_padicValRat_sub_root (e₁ := e₃) (e₂ := e₁) (e₃ := e₂) (by rw [hE2]; ring) hQ hp
            h13.symm h23.symm (v31 hp hpS) (v32 hp hpS)⟩
    -- the chord
    obtain ⟨x3, y3, h3, hsub, t1, t2, t3⟩ := exists_sub_eq_some_and_isSquare h1 h2 hx
    obtain ⟨α₁, hα₁⟩ := isSquare_of_mul_left (mul_ne_zero a11 a21) s1 t1
    obtain ⟨α₂, hα₂⟩ := isSquare_of_mul_left (mul_ne_zero a12 a22) s2 t2
    obtain ⟨α₃, hα₃⟩ := isSquare_of_mul_left (mul_ne_zero a13 a23) s3 t3
    obtain ⟨R, hR⟩ := exists_two_nsmul_eq_or_eq_neg (two_ne_zero) h12 h13 h23 h3
      (by rw [sq, ← hα₁]) (by rw [sq, ← hα₂]) (by rw [sq, ← hα₃])
    rw [hsub]
    rcases hR with hR | hR
    · exact ⟨R, hR⟩
    · refine ⟨-R, ?_⟩
      change 2 • (-R) = _
      rw [smul_neg, hR, neg_neg]

/-- The points with `y = 0`, including the point at infinity, are finite in number. -/
lemma finite_pointY_eq_zero :
    {P : (ratCurve e₁ e₂ e₃).toAffine.Point | pointY P = 0}.Finite := by
  let T : Set (Option (ℚ × ℚ)) :=
    {none, Option.some (e₁, (0 : ℚ)), Option.some (e₂, (0 : ℚ)), Option.some (e₃, (0 : ℚ))}
  have hT : T.Finite := Set.toFinite _
  refine (hT.preimage pointToOption_injective.injOn).subset ?_
  rintro (_ | ⟨x, y, h⟩) hP
  · exact Or.inl rfl
  · change y = 0 at hP
    subst hP
    have hE := (twoTorsionCurve_equation ..).1 h.1
    have h0 : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by rw [← hE]; ring
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · have : x = e₁ := sub_eq_zero.1 h0
        subst this
        exact Or.inr (Or.inl rfl)
      · have : x = e₂ := sub_eq_zero.1 h0
        subst this
        exact Or.inr (Or.inr (Or.inl rfl))
    · have : x = e₃ := sub_eq_zero.1 h0
      subst this
      exact Or.inr (Or.inr (Or.inr rfl))

/-- **Weak Mordell–Weil** for `y² = (x - e₁)(x - e₂)(x - e₃)` su `ℚ`. -/
theorem finiteIndex_two_nsmul (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    (nsmulAddMonoidHom (α := (ratCurve e₁ e₂ e₃).toAffine.Point) 2).range.FiniteIndex := by
  classical
  set H := (nsmulAddMonoidHom (α := (ratCurve e₁ e₂ e₃).toAffine.Point) 2).range with hH
  have hfin : Finite ((ratCurve e₁ e₂ e₃).toAffine.Point ⧸ H) := by
    rw [← Set.finite_univ_iff]
    let B := {P : (ratCurve e₁ e₂ e₃).toAffine.Point // pointY P ≠ 0}
    let g : B → (ratCurve e₁ e₂ e₃).toAffine.Point ⧸ H := fun P => (P.1 : _ ⧸ H)
    let f : B → _ := fun P => descentClass e₁ e₂ e₃ P.1
    have hfac : g.FactorsThrough f := by
      intro P Q hPQ
      exact QuotientAddGroup.eq_iff_sub_mem.2
        (sub_mem_range_of_descentClass_eq h12 h13 h23 P.2 Q.2 hPQ)
    have hfin1 : (Set.range (Function.extend f g fun _ => 0)).Finite := Set.finite_range _
    have hfin2 : ((fun P : (ratCurve e₁ e₂ e₃).toAffine.Point => (P : _ ⧸ H)) ''
        {P | pointY P = 0}).Finite := finite_pointY_eq_zero.image _
    refine (hfin1.union hfin2).subset ?_
    intro q _
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
    by_cases hP : pointY P = 0
    · exact Or.inr ⟨P, hP, rfl⟩
    · exact Or.inl ⟨f ⟨P, hP⟩, hfac.extend_apply _ ⟨P, hP⟩⟩
  exact AddSubgroup.finiteIndex_of_finite_quotient

lemma ratCurve_isElliptic (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    (ratCurve e₁ e₂ e₃).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (ratCurve e₁ e₂ e₃).Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
    simp only [ratCurve, twoTorsionCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have q12 : e₁ - e₂ ≠ 0 := sub_ne_zero.2 h12
  have q13 : e₁ - e₃ ≠ 0 := sub_ne_zero.2 h13
  have q23 : e₂ - e₃ ≠ 0 := sub_ne_zero.2 h23
  positivity

/-- **Mordell–Weil** for `y² = (x - e₁)(x - e₂)(x - e₃)` over `ℚ`, with distinct
rational roots: the group of rational points is finitely generated. -/
theorem fg_twoTorsionCurve (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    AddGroup.FG (ratCurve e₁ e₂ e₃).toAffine.Point := by
  have := ratCurve_isElliptic h12 h13 h23
  exact fg_of_finiteIndex _ (finiteIndex_two_nsmul h12 h13 h23)

end Discesa

/-- The congruent number curve `y² = x³ - x` has a finitely generated group of
rational points. -/
theorem fg_congruent_one : AddGroup.FG (ratCurve (-1) 0 1).toAffine.Point :=
  fg_twoTorsionCurve (by norm_num) (by norm_num) (by norm_num)

/-- The curve `y² = x³ - 25x`, attached to the congruent number 5, has a finitely
generated group of rational points. -/
theorem fg_congruent_five : AddGroup.FG (ratCurve (-5) 0 5).toAffine.Point :=
  fg_twoTorsionCurve (by norm_num) (by norm_num) (by norm_num)

/-- An example with non-integer roots: `y² = (x - 1/2)(x - 1/3)(x + 2/5)`. -/
theorem fg_rational_roots : AddGroup.FG (ratCurve (1 / 2) (1 / 3) (-2 / 5)).toAffine.Point :=
  fg_twoTorsionCurve (by norm_num) (by norm_num) (by norm_num)

end BSD

end PartDescentWeakMordellWeil

/-! ### From `InfiniteOrder.lean` -/

section PartInfiniteOrder

/-!
# Torsion and points of infinite order on `y² = x³ − d²x`

Let `d` be a natural number not divisible by `4` (for instance squarefree) and
`C_d : y² = x³ − d²x` over `ℚ`.

* `add_self_eq_some`: for a rational point `P = (x, y)` with `y ≠ 0`, the
  `x`-coordinate of `2P` is `(x² + d²)² / (4x(x² − d²))`.
* `padicValRat_two_mul_neg`: that number has negative 2-adic valuation.
* `padicValRat_add_self`: if `v₂(x) < 0` then `v₂(x(2P)) = v₂(x) − 2`.

So for `y ≠ 0` the points `2P, 4P, 8P, …` have pairwise distinct
`x`-coordinates, and `P` has infinite order:

* `not_isOfFinAddOrder_of_ne_zero`: a point with `y ≠ 0` has infinite order;
* `isOfFinAddOrder_iff_two_nsmul_eq_zero`: the torsion of `C_d(ℚ)` is its
  2-torsion;
* `exists_not_isOfFinAddOrder_iff_isCongruent`: `C_d(ℚ)` has a point of
  infinite order if and only if `d` is a congruent number, i.e. the area of a
  right triangle with rational sides.

Nothing here uses reduction modulo primes: only the duplication formula and
parity.
-/

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine

namespace CMPoints

/-- The curve `y² = x³ − d²x` in affine coordinates. -/
abbrev congCurve (d : ℕ) : Affine ℚ := (⟨0, 0, 0, -(d : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine

lemma congCurve_equation_iff (d : ℕ) (x y : ℚ) :
    (congCurve d).Equation x y ↔ y ^ 2 = x * (x ^ 2 - (d : ℚ) ^ 2) := by
  rw [Affine.equation_iff]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- A point of the curve with `y ≠ 0` is nonsingular. -/
lemma nonsingular_of_equation_of_ne {d : ℕ} {x y : ℚ}
    (heq : y ^ 2 = x * (x ^ 2 - (d : ℚ) ^ 2)) (hy : y ≠ 0) : (congCurve d).Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨(congCurve_equation_iff d x y).2 heq, Or.inr ?_⟩
  intro h0
  exact hy (by linear_combination h0 / 2)

/-! ## The duplication formula -/

/-- **Duplication.** For `y ≠ 0`, the point `2P` is affine with
`x(2P) = (x² + d²)² / (4x(x² − d²))`. -/
theorem add_self_eq_some {d : ℕ} {x y : ℚ} (h : (congCurve d).Nonsingular x y) (hy : y ≠ 0) :
    x ≠ 0 ∧ x ^ 2 - (d : ℚ) ^ 2 ≠ 0 ∧
      ∃ (y' : ℚ) (h' : (congCurve d).Nonsingular
          ((x ^ 2 + (d : ℚ) ^ 2) ^ 2 / (4 * x * (x ^ 2 - (d : ℚ) ^ 2))) y'),
        (Point.some x y h + Point.some x y h : (congCurve d).Point) = Point.some _ y' h' := by
  have heq : y ^ 2 = x * (x ^ 2 - (d : ℚ) ^ 2) := (congCurve_equation_iff d x y).1 h.left
  have hprod : x * (x ^ 2 - (d : ℚ) ^ 2) ≠ 0 := by
    rw [← heq]
    exact pow_ne_zero 2 hy
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hprod
  have hB : x ^ 2 - (d : ℚ) ^ 2 ≠ 0 := right_ne_zero_of_mul hprod
  have hneg : y ≠ (congCurve d).negY x y := by
    simp only [negY]
    intro hyy
    exact hy (by linear_combination hyy / 2)
  have hslope : (congCurve d).slope x x y y = (3 * x ^ 2 - (d : ℚ) ^ 2) / (2 * y) := by
    rw [slope_of_Y_ne rfl hneg]
    simp only [negY]
    congr 1 <;> ring
  have hX : (congCurve d).addX x x ((congCurve d).slope x x y y) =
      (x ^ 2 + (d : ℚ) ^ 2) ^ 2 / (4 * x * (x ^ 2 - (d : ℚ) ^ 2)) := by
    have h4 : (2 * y) ^ 2 = 4 * x * (x ^ 2 - (d : ℚ) ^ 2) := by linear_combination 4 * heq
    rw [hslope]
    simp only [addX]
    rw [div_pow, h4]
    field_simp
    ring
  refine ⟨hx0, hB, ?_⟩
  have key := Point.add_self_of_Y_ne (h₁ := h) hneg
  rw [key]
  generalize_proofs hns
  revert hns
  rw [hX]
  intro hns
  exact ⟨_, hns, rfl⟩

/-! ## 2-adic valuations -/

lemma padicValRat_natCast_sq_nonneg (d : ℕ) : 0 ≤ padicValRat 2 ((d : ℚ) ^ 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [padicValRat.pow, padicValRat.of_nat]
    positivity

/-- The valuations of `x² ± d²` when `v₂(x) < 0`. -/
lemma padicValRat_sq_add {d : ℕ} (hd : d ≠ 0) {x : ℚ} (hv : padicValRat 2 x < 0) (s : ℚ)
    (hs : s = 1 ∨ s = -1) :
    x ^ 2 + s * (d : ℚ) ^ 2 ≠ 0 ∧
      padicValRat 2 (x ^ 2 + s * (d : ℚ) ^ 2) = 2 * padicValRat 2 x := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hv
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsv : padicValRat 2 (s * (d : ℚ) ^ 2) = padicValRat 2 ((d : ℚ) ^ 2) := by
    rcases hs with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, padicValRat.neg]
  have hx2 : padicValRat 2 (x ^ 2) = 2 * padicValRat 2 x := by
    rw [padicValRat.pow]
    norm_num
  have hlt : padicValRat 2 (x ^ 2) < padicValRat 2 (s * (d : ℚ) ^ 2) := by
    rw [hsv, hx2]
    have := padicValRat_natCast_sq_nonneg d
    omega
  have hne : x ^ 2 + s * (d : ℚ) ^ 2 ≠ 0 := by
    intro h
    have h1 : x ^ 2 = -(s * (d : ℚ) ^ 2) := by linear_combination h
    rw [h1, padicValRat.neg] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hne, ?_⟩
  rw [padicValRat.add_eq_of_lt hne (pow_ne_zero 2 hx0) (mul_ne_zero hs0 (pow_ne_zero 2 hd0)) hlt,
    hx2]

/-- If `v₂(x) < 0`, the `x`-coordinate of `2P` has valuation `v₂(x) − 2`. -/
theorem padicValRat_add_self {d : ℕ} (hd : d ≠ 0) {x : ℚ} (hv : padicValRat 2 x < 0) :
    padicValRat 2 ((x ^ 2 + (d : ℚ) ^ 2) ^ 2 / (4 * x * (x ^ 2 - (d : ℚ) ^ 2))) =
      padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hv
  obtain ⟨hA, hAv⟩ := padicValRat_sq_add hd hv 1 (Or.inl rfl)
  obtain ⟨hB, hBv⟩ := padicValRat_sq_add hd hv (-1) (Or.inr rfl)
  rw [one_mul] at hA hAv
  rw [neg_one_mul, ← sub_eq_add_neg] at hB hBv
  rw [padicValRat.div (pow_ne_zero 2 hA) (mul_ne_zero (mul_ne_zero (by norm_num) hx0) hB),
    padicValRat.pow, padicValRat.mul (mul_ne_zero (by norm_num) hx0) hB,
    padicValRat.mul (by norm_num) hx0, hAv, hBv]
  have h4v : padicValRat 2 (4 : ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow]
    have : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) (by norm_num)
    rw [this]
    norm_num
  rw [h4v]
  push_cast
  ring

/-! ## Parity -/

lemma sq_of_odd {a : ℤ} (h : a % 2 = 1) : ∃ t : ℤ, a ^ 2 = 8 * t + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l := ⟨k / 2, by omega⟩
    exact ⟨2 * l ^ 2 + l, by ring⟩
  · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l + 1 := ⟨k / 2, by omega⟩
    exact ⟨2 * l ^ 2 + 3 * l + 1, by ring⟩

lemma sq_of_even {a : ℤ} (h : a % 2 = 0) : ∃ t : ℤ, a ^ 2 = 4 * t := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
  exact ⟨k ^ 2, by ring⟩

lemma not_two_dvd {N r : ℤ} (h : N = 2 * r + 1) : ¬ (2 : ℤ) ^ 1 ∣ N := by
  subst h
  rw [show (2 : ℤ) ^ 1 = 2 by norm_num]
  omega

lemma not_eight_dvd {N r : ℤ} (h : N = 4 * (2 * r + 1)) : ¬ (2 : ℤ) ^ 3 ∣ N := by
  subst h
  rw [show (2 : ℤ) ^ 3 = 8 by norm_num]
  omega

lemma not_thirtyTwo_dvd {N r : ℤ} (h : N = 16 * (2 * r + 1)) : ¬ (2 : ℤ) ^ 5 ∣ N := by
  subst h
  rw [show (2 : ℤ) ^ 5 = 32 by norm_num]
  omega

lemma not_oneTwentyEight_dvd {N r : ℤ} (h : N = 64 * (2 * r + 1)) : ¬ (2 : ℤ) ^ 7 ∣ N := by
  subst h
  rw [show (2 : ℤ) ^ 7 = 128 by norm_num]
  omega

/-- **The parity argument.** If `4 ∤ d` and `m`, `n` are not both even, some
power of `2` divides `4mn(m² − d²n²)` but not `(m² + d²n²)²`. -/
theorem exists_two_pow_dvd {d m n : ℤ} (hd : ¬ (4 : ℤ) ∣ d) (hmn : ¬ ((2 : ℤ) ∣ m ∧ (2 : ℤ) ∣ n)) :
    ∃ j : ℕ, (2 : ℤ) ^ j ∣ 4 * m * n * (m ^ 2 - d ^ 2 * n ^ 2) ∧
      ¬ (2 : ℤ) ^ j ∣ (m ^ 2 + d ^ 2 * n ^ 2) ^ 2 := by
  rcases (by omega : d % 2 = 1 ∨ d % 4 = 2) with hd1 | hd2
  · obtain ⟨u, hu⟩ := sq_of_odd hd1
    rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
      rcases Int.emod_two_eq_zero_or_one n with hn | hn
    · exact absurd ⟨Int.dvd_of_emod_eq_zero hm, Int.dvd_of_emod_eq_zero hn⟩ hmn
    · -- `m` even, `n` odd
      obtain ⟨t, ht⟩ := sq_of_even hm
      obtain ⟨w, hw⟩ := sq_of_odd hn
      refine ⟨1, ⟨2 * m * n * (m ^ 2 - d ^ 2 * n ^ 2), by ring⟩,
        not_two_dvd (r := 2 * (2 * t + 4 * (8 * u * w + u + w)) ^ 2 +
          2 * (2 * t + 4 * (8 * u * w + u + w))) ?_⟩
      have hS : m ^ 2 + d ^ 2 * n ^ 2 = 2 * (2 * t + 4 * (8 * u * w + u + w)) + 1 := by
        linear_combination ht + n ^ 2 * hu + (8 * u + 1) * hw
      rw [hS]
      ring
    · -- `m` odd, `n` even
      obtain ⟨a, ha⟩ := sq_of_odd hm
      obtain ⟨t, ht⟩ := sq_of_even hn
      refine ⟨1, ⟨2 * m * n * (m ^ 2 - d ^ 2 * n ^ 2), by ring⟩,
        not_two_dvd (r := 2 * (4 * a + 2 * d ^ 2 * t) ^ 2 + 2 * (4 * a + 2 * d ^ 2 * t)) ?_⟩
      have hS : m ^ 2 + d ^ 2 * n ^ 2 = 2 * (4 * a + 2 * d ^ 2 * t) + 1 := by
        linear_combination ha + d ^ 2 * ht
      rw [hS]
      ring
    · -- `m` odd, `n` odd
      obtain ⟨a, ha⟩ := sq_of_odd hm
      obtain ⟨w, hw⟩ := sq_of_odd hn
      have hT : m ^ 2 - d ^ 2 * n ^ 2 = 8 * (a - (8 * u * w + u + w)) := by
        linear_combination ha - n ^ 2 * hu - (8 * u + 1) * hw
      have hS : m ^ 2 + d ^ 2 * n ^ 2 = 8 * (a + (8 * u * w + u + w)) + 2 := by
        linear_combination ha + n ^ 2 * hu + (8 * u + 1) * hw
      refine ⟨3, ⟨4 * m * n * (a - (8 * u * w + u + w)), by rw [hT]; ring⟩,
        not_eight_dvd (r := 8 * (a + (8 * u * w + u + w)) ^ 2 +
          4 * (a + (8 * u * w + u + w))) ?_⟩
      rw [hS]
      ring
  · obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
    have he : e % 2 = 1 := by omega
    obtain ⟨u, hu⟩ := sq_of_odd he
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · have hn : n % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one n with hn | hn
        · exact absurd ⟨Int.dvd_of_emod_eq_zero hm, Int.dvd_of_emod_eq_zero hn⟩ hmn
        · exact hn
      obtain ⟨w, hw⟩ := sq_of_odd hn
      obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
      have hD : 4 * (2 * m') * n * ((2 * m') ^ 2 - (2 * e) ^ 2 * n ^ 2) =
          32 * (m' * n * (m' ^ 2 - e ^ 2 * n ^ 2)) := by ring
      rcases Int.emod_two_eq_zero_or_one m' with hm' | hm'
      · -- `m = 2m'` with `m'` even
        obtain ⟨t, ht⟩ := sq_of_even hm'
        have hS : (2 * m') ^ 2 + (2 * e) ^ 2 * n ^ 2 =
            4 * (2 * (2 * t + 4 * (8 * u * w + u + w)) + 1) := by
          linear_combination 4 * ht + 4 * n ^ 2 * hu + 4 * (8 * u + 1) * hw
        refine ⟨5, ⟨m' * n * (m' ^ 2 - e ^ 2 * n ^ 2), by rw [hD]; norm_num⟩,
          not_thirtyTwo_dvd (r := 2 * (2 * t + 4 * (8 * u * w + u + w)) ^ 2 +
            2 * (2 * t + 4 * (8 * u * w + u + w))) ?_⟩
        rw [hS]
        ring
      · -- `m = 2m'` with `m'` odd
        obtain ⟨a, ha⟩ := sq_of_odd hm'
        have hT : m' ^ 2 - e ^ 2 * n ^ 2 = 8 * (a - (8 * u * w + u + w)) := by
          linear_combination ha - n ^ 2 * hu - (8 * u + 1) * hw
        have hS : (2 * m') ^ 2 + (2 * e) ^ 2 * n ^ 2 =
            8 * (4 * (a + (8 * u * w + u + w)) + 1) := by
          linear_combination 4 * ha + 4 * n ^ 2 * hu + 4 * (8 * u + 1) * hw
        refine ⟨7, ⟨2 * (m' * n * (a - (8 * u * w + u + w))), by rw [hD, hT]; norm_num; ring⟩,
          not_oneTwentyEight_dvd (r := 8 * (a + (8 * u * w + u + w)) ^ 2 +
            4 * (a + (8 * u * w + u + w))) ?_⟩
        rw [hS]
        ring
    · -- `m` odd
      obtain ⟨a, ha⟩ := sq_of_odd hm
      refine ⟨1, ⟨2 * m * n * (m ^ 2 - (2 * e) ^ 2 * n ^ 2), by ring⟩,
        not_two_dvd (r := 2 * (4 * a + 2 * e ^ 2 * n ^ 2) ^ 2 + 2 * (4 * a + 2 * e ^ 2 * n ^ 2)) ?_⟩
      have hS : m ^ 2 + (2 * e) ^ 2 * n ^ 2 = 2 * (4 * a + 2 * e ^ 2 * n ^ 2) + 1 := by
        linear_combination ha
      rw [hS]
      ring

/-- A quotient of integers `N / D` has negative 2-adic valuation as soon as
some power of `2` divides `D` but not `N`. -/
lemma padicValRat_div_neg {N D : ℤ} (hN : N ≠ 0) (hD : D ≠ 0) {j : ℕ} (h1 : (2 : ℤ) ^ j ∣ D)
    (h2 : ¬ (2 : ℤ) ^ j ∣ N) : padicValRat 2 ((N : ℚ) / D) < 0 := by
  have hN' : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 hN
  have hD' : (D : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD
  have e1 : j ≤ padicValInt 2 D := by
    have := (padicValInt_dvd_iff (p := 2) j D).1 (by exact_mod_cast h1)
    exact this.resolve_left hD
  have e2 : padicValInt 2 N < j := by
    by_contra hle
    exact h2 (by exact_mod_cast (padicValInt_dvd_iff (p := 2) j N).2 (Or.inr (not_lt.1 hle)))
  rw [padicValRat.div hN' hD', padicValRat.of_int, padicValRat.of_int]
  omega

/-- **For `4 ∤ d` and `y ≠ 0`, the `x`-coordinate of `2P` has negative 2-adic
valuation.** -/
theorem padicValRat_two_mul_neg {d : ℕ} (hd4 : ¬ 4 ∣ d) {x : ℚ} (hx0 : x ≠ 0)
    (hB : x ^ 2 - (d : ℚ) ^ 2 ≠ 0) :
    padicValRat 2 ((x ^ 2 + (d : ℚ) ^ 2) ^ 2 / (4 * x * (x ^ 2 - (d : ℚ) ^ 2))) < 0 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd4 (dvd_zero 4)
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd0
  set m : ℤ := x.num with hm
  set n : ℤ := (x.den : ℤ) with hn
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact_mod_cast x.den_ne_zero
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.2 hn0
  have hx : x = (m : ℚ) / n := by
    rw [hm, hn]
    exact_mod_cast (Rat.num_div_den x).symm
  have hm0 : m ≠ 0 := by
    intro h
    rw [hx, h] at hx0
    simp at hx0
  have hmn : ¬ ((2 : ℤ) ∣ m ∧ (2 : ℤ) ∣ n) := by
    rintro ⟨h1, h2⟩
    have h1' : 2 ∣ x.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 h1
      simpa using this
    have h2' : 2 ∣ x.den := by
      rw [hn] at h2
      exact_mod_cast h2
    have := Nat.dvd_gcd h1' h2'
    rw [x.reduced.gcd_eq_one] at this
    omega
  have hdZ : ¬ (4 : ℤ) ∣ (d : ℤ) := by
    intro h
    exact hd4 (by exact_mod_cast h)
  obtain ⟨j, hj1, hj2⟩ := exists_two_pow_dvd hdZ hmn
  have hT0 : m ^ 2 - (d : ℤ) ^ 2 * n ^ 2 ≠ 0 := by
    intro h
    apply hB
    have hq : ((m : ℚ)) ^ 2 - (d : ℚ) ^ 2 * (n : ℚ) ^ 2 = 0 := by exact_mod_cast h
    rw [hx]
    field_simp
    linear_combination hq
  have hS0 : m ^ 2 + (d : ℤ) ^ 2 * n ^ 2 ≠ 0 := by
    have h1 : 0 < m ^ 2 := by positivity
    have h2 : 0 ≤ (d : ℤ) ^ 2 * n ^ 2 := by positivity
    omega
  have hval := padicValRat_div_neg (N := (m ^ 2 + (d : ℤ) ^ 2 * n ^ 2) ^ 2)
    (D := 4 * m * n * (m ^ 2 - (d : ℤ) ^ 2 * n ^ 2)) (pow_ne_zero 2 hS0)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm0) hn0) hT0) hj1 hj2
  have hTq : ((m : ℚ)) ^ 2 - (d : ℚ) ^ 2 * (n : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hT0
  have hrew : (x ^ 2 + (d : ℚ) ^ 2) ^ 2 / (4 * x * (x ^ 2 - (d : ℚ) ^ 2)) =
      (((m ^ 2 + (d : ℤ) ^ 2 * n ^ 2) ^ 2 : ℤ) : ℚ) /
        ((4 * m * n * (m ^ 2 - (d : ℤ) ^ 2 * n ^ 2) : ℤ) : ℚ) := by
    have hB' : ((m : ℚ) / n) ^ 2 - (d : ℚ) ^ 2 ≠ 0 := by rwa [hx] at hB
    have hm0Q : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm0
    rw [hx]
    push_cast
    field_simp
  rw [hrew]
  exact hval

/-! ## Infinite order -/

/-- The multiples `2ᵏ P` of a point with `v₂(x) < 0` are affine points with
valuation `v₂(x) − 2k`. -/
theorem exists_two_pow_nsmul_eq_some {d : ℕ} (hd : d ≠ 0) {x y : ℚ}
    (h : (congCurve d).Nonsingular x y) (hv : padicValRat 2 x < 0) (k : ℕ) :
    ∃ (x' y' : ℚ) (h' : (congCurve d).Nonsingular x' y'),
      (2 ^ k • Point.some x y h : (congCurve d).Point) = Point.some x' y' h' ∧
        padicValRat 2 x' = padicValRat 2 x - 2 * k := by
  induction k with
  | zero => exact ⟨x, y, h, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x₁, y₁, h₁, heq, hval⟩ := ih
    have hv₁ : padicValRat 2 x₁ < 0 := by
      rw [hval]
      have : (0 : ℤ) ≤ 2 * (k : ℤ) := by positivity
      omega
    have hy₁ : y₁ ≠ 0 := by
      intro hy
      have hx₁ : x₁ ≠ 0 := fun h0 => by simp [h0] at hv₁
      obtain ⟨hB, -⟩ := padicValRat_sq_add hd hv₁ (-1) (Or.inr rfl)
      rw [neg_one_mul, ← sub_eq_add_neg] at hB
      have he := (congCurve_equation_iff d x₁ y₁).1 h₁.left
      rw [hy] at he
      exact mul_ne_zero hx₁ hB (by linear_combination -he)
    obtain ⟨-, -, y₂, h₂, heq₂⟩ := add_self_eq_some h₁ hy₁
    refine ⟨_, y₂, h₂, ?_, ?_⟩
    · rw [pow_succ, mul_nsmul, two_nsmul, heq, heq₂]
    · rw [padicValRat_add_self hd hv₁, hval]
      push_cast
      ring

/-- A point with `v₂(x) < 0` has infinite order. -/
theorem not_isOfFinAddOrder_of_padicValRat_neg {d : ℕ} (hd : d ≠ 0) {x y : ℚ}
    (h : (congCurve d).Nonsingular x y) (hv : padicValRat 2 x < 0) :
    ¬ IsOfFinAddOrder (Point.some x y h : (congCurve d).Point) := by
  intro hfin
  have : Finite (AddSubgroup.zmultiples (Point.some x y h : (congCurve d).Point)) :=
    finite_zmultiples.2 hfin
  let f : ℕ → AddSubgroup.zmultiples (Point.some x y h : (congCurve d).Point) := fun k =>
    ⟨2 ^ k • Point.some x y h, AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _⟩
  have hinj : Function.Injective f := by
    intro k l hkl
    have hkl' : (2 ^ k • Point.some x y h : (congCurve d).Point) = 2 ^ l • Point.some x y h :=
      congrArg Subtype.val hkl
    obtain ⟨x₁, y₁, h₁, e₁, v₁⟩ := exists_two_pow_nsmul_eq_some hd h hv k
    obtain ⟨x₂, y₂, h₂, e₂, v₂⟩ := exists_two_pow_nsmul_eq_some hd h hv l
    rw [e₁, e₂] at hkl'
    have hx : x₁ = x₂ := by
      injection hkl'
    rw [hx, v₂] at v₁
    omega
  exact not_injective_infinite_finite f hinj

/-- **A rational point with `y ≠ 0` has infinite order** (for `4 ∤ d`). -/
theorem not_isOfFinAddOrder_of_ne_zero {d : ℕ} (hd4 : ¬ 4 ∣ d) {x y : ℚ}
    (h : (congCurve d).Nonsingular x y) (hy : y ≠ 0) :
    ¬ IsOfFinAddOrder (Point.some x y h : (congCurve d).Point) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd4 (dvd_zero 4)
  obtain ⟨hx0, hB, y', h', heq⟩ := add_self_eq_some h hy
  intro hfin
  have h2 : IsOfFinAddOrder (2 • Point.some x y h : (congCurve d).Point) := hfin.nsmul
  rw [two_nsmul, heq] at h2
  exact not_isOfFinAddOrder_of_padicValRat_neg hd0 h' (padicValRat_two_mul_neg hd4 hx0 hB) h2

/-- **The torsion of `C_d(ℚ)` is its 2-torsion** (for `4 ∤ d`). -/
theorem isOfFinAddOrder_iff_two_nsmul_eq_zero {d : ℕ} (hd4 : ¬ 4 ∣ d) (P : (congCurve d).Point) :
    IsOfFinAddOrder P ↔ 2 • P = 0 := by
  constructor
  · intro hfin
    rcases P with _ | ⟨x, y, h⟩
    · exact nsmul_zero 2
    · by_cases hy : y = 0
      · rw [two_nsmul]
        exact Point.add_self_of_Y_eq (by simp only [negY]; rw [hy]; ring)
      · exact absurd hfin (not_isOfFinAddOrder_of_ne_zero hd4 h hy)
  · intro h2
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, by norm_num, h2⟩

/-! ## Congruent numbers -/

/-- `d` is a congruent number: the area of a right triangle with rational sides. -/
def IsCongruent (d : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = d

/-- A rational right triangle of area `d` gives a rational point with `y ≠ 0`. -/
theorem exists_point_of_isCongruent {d : ℕ} (h : IsCongruent d) :
    ∃ x y : ℚ, y ^ 2 = x * (x ^ 2 - (d : ℚ) ^ 2) ∧ y ≠ 0 := by
  obtain ⟨a, b, c, ha, hb, hc, h1, h2⟩ := h
  have hca : 0 < c - a := by
    have : a ^ 2 < c ^ 2 := by nlinarith
    have := lt_of_pow_lt_pow_left₀ 2 hc.le this
    linarith
  have hca0 : c - a ≠ 0 := hca.ne'
  have hD : (d : ℚ) = a * b / 2 := h2.symm
  have hD0 : (d : ℚ) ≠ 0 := by
    rw [hD]
    positivity
  have hk : b ^ 2 - (c - a) ^ 2 = 2 * a * (c - a) := by linear_combination h1
  obtain ⟨t, ht⟩ : ∃ t : ℚ, (c - a) * t = 1 := ⟨(c - a)⁻¹, mul_inv_cancel₀ hca0⟩
  have ht0 : t ≠ 0 := right_ne_zero_of_mul (ht ▸ one_ne_zero)
  have hx2 : ((d : ℚ) * b * t) ^ 2 - (d : ℚ) ^ 2 = 2 * a * (d : ℚ) ^ 2 * t := by
    linear_combination (d : ℚ) ^ 2 * t ^ 2 * hk +
      ((d : ℚ) ^ 2 * ((c - a) * t + 1) + 2 * a * (d : ℚ) ^ 2 * t) * ht
  refine ⟨(d : ℚ) * b * t, 2 * (d : ℚ) ^ 2 * t, ?_,
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hD0)) ht0⟩
  linear_combination (-((d : ℚ) * b * t)) * hx2 + 4 * (d : ℚ) ^ 3 * t ^ 2 * hD

/-- A rational point with `y ≠ 0` gives a rational right triangle of area `d`. -/
theorem isCongruent_of_point {d : ℕ} (hd : d ≠ 0) {x y : ℚ}
    (heq : y ^ 2 = x * (x ^ 2 - (d : ℚ) ^ 2)) (hy : y ≠ 0) : IsCongruent d := by
  have hd0 : (0 : ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hprod : x * (x ^ 2 - (d : ℚ) ^ 2) ≠ 0 := by
    rw [← heq]
    exact pow_ne_zero 2 hy
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hprod
  have hB : x ^ 2 - (d : ℚ) ^ 2 ≠ 0 := right_ne_zero_of_mul hprod
  have hA : x ^ 2 + (d : ℚ) ^ 2 ≠ 0 := by positivity
  refine ⟨|(x ^ 2 - (d : ℚ) ^ 2) / y|, |2 * (d : ℚ) * x / y|, |(x ^ 2 + (d : ℚ) ^ 2) / y|,
    abs_pos.2 (div_ne_zero hB hy),
    abs_pos.2 (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd0.ne') hx0) hy),
    abs_pos.2 (div_ne_zero hA hy), ?_, ?_⟩
  · rw [sq_abs, sq_abs, sq_abs]
    field_simp
    ring
  · rw [← abs_mul]
    have hmul : (x ^ 2 - (d : ℚ) ^ 2) / y * (2 * (d : ℚ) * x / y) = 2 * (d : ℚ) := by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hy hy)]
      linear_combination (-2 * (d : ℚ)) * heq
    rw [hmul, abs_of_pos (by positivity)]
    ring

/-- **`C_d(ℚ)` has a point of infinite order if and only if `d` is a congruent
number** (for `4 ∤ d`). -/
theorem exists_not_isOfFinAddOrder_iff_isCongruent {d : ℕ} (hd4 : ¬ 4 ∣ d) :
    (∃ P : (congCurve d).Point, ¬ IsOfFinAddOrder P) ↔ IsCongruent d := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd4 (dvd_zero 4)
  constructor
  · rintro ⟨P, hP⟩
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨1, one_pos, nsmul_zero 1⟩) hP
    · have hy : y ≠ 0 := by
        intro hy
        apply hP
        rw [isOfFinAddOrder_iff_two_nsmul_eq_zero hd4, two_nsmul]
        exact Point.add_self_of_Y_eq (by simp only [negY]; rw [hy]; ring)
      exact isCongruent_of_point hd0 ((congCurve_equation_iff d x y).1 h.left) hy
  · intro hc
    obtain ⟨x, y, heq, hy⟩ := exists_point_of_isCongruent hc
    exact ⟨_, not_isOfFinAddOrder_of_ne_zero hd4 (nonsingular_of_equation_of_ne heq hy) hy⟩

/-! ## Three examples -/

/-- `(−4, 6)` on `y² = x³ − 25x` has infinite order. -/
theorem exists_not_isOfFinAddOrder_five : ∃ P : (congCurve 5).Point, ¬ IsOfFinAddOrder P :=
  ⟨_, not_isOfFinAddOrder_of_ne_zero (by decide)
    (nonsingular_of_equation_of_ne (x := -4) (y := 6) (by norm_num) (by norm_num)) (by norm_num)⟩

/-- `(−3, 9)` on `y² = x³ − 36x` has infinite order. -/
theorem exists_not_isOfFinAddOrder_six : ∃ P : (congCurve 6).Point, ¬ IsOfFinAddOrder P :=
  ⟨_, not_isOfFinAddOrder_of_ne_zero (by decide)
    (nonsingular_of_equation_of_ne (x := -3) (y := 9) (by norm_num) (by norm_num)) (by norm_num)⟩

/-- `(25, 120)` on `y² = x³ − 49x` has infinite order. -/
theorem exists_not_isOfFinAddOrder_seven : ∃ P : (congCurve 7).Point, ¬ IsOfFinAddOrder P :=
  ⟨_, not_isOfFinAddOrder_of_ne_zero (by decide)
    (nonsingular_of_equation_of_ne (x := 25) (y := 120) (by norm_num) (by norm_num))
    (by norm_num)⟩

end CMPoints

end PartInfiniteOrder

/-! ### From `Descent/CurveOne.lean` -/

section PartDescentCurveOne

/-!
# `y² = x³ − x` has exactly four rational points

Mathlib only. Let `E : y² = (x + 1) x (x − 1)` over `ℚ`.

* `descentClass_eq_of_codeOne_eq`: for points with `y ≠ 0`, the 2-descent
  invariant is determined by two bits (the sign of `x` and the parity of
  `v₂(x + 1)`), because `x + 1 > 0`, `x` and `x − 1` have the same sign, and
  `v₂(x)` is even;
* `card_quotient_one_le`: so, if there is a point of infinite order,
  `E(ℚ) / 2E(ℚ)` has at most 4 elements;
* `eight_le_card_quotient`: in a finitely generated abelian group with four
  points killed by `2` and an element of infinite order, the index of `2G` is at
  least 8;
* `isOfFinAddOrder_one`: hence every rational point has finite order;
* `card_point_curve_one`: the points are `O, (0, 0), (1, 0), (−1, 0)`.

This is Fermat's theorem that 1 is not a congruent number, in the language of
the curve.
-/

set_option autoImplicit false

open WeierstrassCurve Affine Affine.Point

namespace BSD

namespace One

/-! ## Parities in `ZMod 2` -/

lemma zmod_two_cast_eq_zero {n : ℤ} (h : Even n) : ((n : ℤ) : ZMod 2) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).2 (even_iff_two_dvd.1 h)

/-! ## The bad primes -/

lemma mem_badPrimes {p : ℕ} (hp : p ∈ badPrimes (-1) 0 1) : p.Prime ∧ p = 2 := by
  have e1 : ((-1 : ℚ) - 0).num.natAbs * ((-1 : ℚ) - 0).den = 1 := by
    rw [show ((-1 : ℚ) - 0) = ((-1 : ℤ) : ℚ) by norm_num, Rat.num_intCast, Rat.den_intCast]
    rfl
  have e2 : ((-1 : ℚ) - 1).num.natAbs * ((-1 : ℚ) - 1).den = 2 := by
    rw [show ((-1 : ℚ) - 1) = ((-2 : ℤ) : ℚ) by norm_num, Rat.num_intCast, Rat.den_intCast]
    rfl
  have e3 : ((0 : ℚ) - 1).num.natAbs * ((0 : ℚ) - 1).den = 1 := by
    rw [show ((0 : ℚ) - 1) = ((-1 : ℤ) : ℚ) by norm_num, Rat.num_intCast, Rat.den_intCast]
    rfl
  simp only [badPrimes, ratPrimes, Finset.mem_union, e1, e2, e3, Nat.mem_primeFactors] at hp
  rcases hp with (⟨hp, hd, -⟩ | ⟨hp, hd, -⟩) | ⟨hp, hd, -⟩
  · exact absurd (Nat.dvd_one.1 hd) hp.ne_one
  · exact ⟨hp, (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd⟩
  · exact absurd (Nat.dvd_one.1 hd) hp.ne_one

/-! ## Local facts at a point with `y ≠ 0` -/

section Point

variable {x y : ℚ}

/-- `x + 1 > 0`, and `x`, `x − 1` have the same sign. -/
lemma pos_and_sign (hE : y ^ 2 = (x - (-1)) * (x - 0) * (x - 1)) (hy : y ≠ 0) :
    0 < x - (-1) ∧ (0 < x - 0 ↔ 0 < x - 1) := by
  have hpos : 0 < (x - (-1)) * (x - 0) * (x - 1) := by
    rw [← hE]
    positivity
  have ha : 0 < x - (-1) := by
    by_contra h
    have h1 : x - (-1) ≤ 0 := not_lt.1 h
    have h2 : x - 0 ≤ 0 := by linarith
    have h3 : x - 1 ≤ 0 := by linarith
    have h4 : 0 ≤ (x - (-1)) * (x - 0) := mul_nonneg_of_nonpos_of_nonpos h1 h2
    have h5 := mul_nonpos_of_nonneg_of_nonpos h4 h3
    linarith
  refine ⟨ha, ⟨fun hb => ?_, fun hc => by linarith⟩⟩
  by_contra h
  have h3 : x - 1 ≤ 0 := not_lt.1 h
  have h4 : 0 ≤ (x - (-1)) * (x - 0) := mul_nonneg ha.le hb.le
  have h5 := mul_nonpos_of_nonneg_of_nonpos h4 h3
  linarith

lemma ne_zero_of_point (hE : y ^ 2 = (x - (-1)) * (x - 0) * (x - 1)) (hy : y ≠ 0) :
    x - (-1) ≠ 0 ∧ x - 0 ≠ 0 ∧ x - 1 ≠ 0 := by
  have hp : (x - (-1)) * (x - 0) * (x - 1) ≠ 0 := by
    rw [← hE]
    exact pow_ne_zero 2 hy
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hp), right_ne_zero_of_mul (left_ne_zero_of_mul hp),
    right_ne_zero_of_mul hp⟩

/-- The valuations of `x` are even at every prime: the root `0` differs from the
other two roots by units. -/
lemma even_padicValRat_b (hE : y ^ 2 = (x - (-1)) * (x - 0) * (x - 1)) (hy : y ≠ 0) {p : ℕ}
    (hp : p.Prime) : Even (padicValRat p (x - 0)) := by
  haveI := Fact.mk hp
  have hE' : y ^ 2 = (x - 0) * (x - (-1)) * (x - 1) := by
    rw [hE]
    ring
  refine even_padicValRat_sub_root hE' hy hp (by norm_num) (by norm_num) ?_ ?_
  · rw [show (0 : ℚ) - (-1) = 1 by norm_num, padicValRat.one]
  · rw [show (0 : ℚ) - 1 = -1 by norm_num, padicValRat.neg, padicValRat.one]

/-- The profile of a point with `y ≠ 0`. -/
lemma profile (hE : y ^ 2 = (x - (-1)) * (x - 0) * (x - 1)) (hy : y ≠ 0) :
    0 < x - (-1) ∧ ((0 < x - 1) ↔ (0 < x - 0)) ∧
      ((padicValRat 2 (x - 0) : ℤ) : ZMod 2) = 0 ∧
      ∀ p : ℕ, p.Prime → ((padicValRat p (x - 1) : ℤ) : ZMod 2) =
        ((padicValRat p (x - (-1)) : ℤ) : ZMod 2) + ((padicValRat p (x - 0) : ℤ) : ZMod 2) := by
  obtain ⟨ha, hsign⟩ := pos_and_sign hE hy
  obtain ⟨ha0, hb0, hc0⟩ := ne_zero_of_point hE hy
  refine ⟨ha, hsign.symm, ?_, ?_⟩
  · exact zmod_two_cast_eq_zero (even_padicValRat_b hE hy Nat.prime_two)
  · intro p hp
    haveI := Fact.mk hp
    have hv := congrArg (padicValRat p) hE
    rw [padicValRat.pow, padicValRat.mul (mul_ne_zero ha0 hb0) hc0, padicValRat.mul ha0 hb0] at hv
    have hev : Even (padicValRat p (x - (-1)) + padicValRat p (x - 0) + padicValRat p (x - 1)) :=
      ⟨padicValRat p y, by rw [← hv]; push_cast; ring⟩
    have h0 := zmod_two_cast_eq_zero hev
    push_cast at h0
    have hneg : ((padicValRat p (x - 1) : ℤ) : ZMod 2) =
        -(((padicValRat p (x - (-1)) : ℤ) : ZMod 2) + ((padicValRat p (x - 0) : ℤ) : ZMod 2)) := by
      linear_combination h0
    rw [hneg, ZMod.neg_eq_self_mod_two]

end Point

/-! ## The two bits -/

/-- The sign of `x` and the parity of `v₂(x + 1)`. -/
noncomputable def codeOne (P : (ratCurve (-1) 0 1).toAffine.Point) : Bool × ZMod 2 :=
  (decide (0 < pointX P - 0), ((padicValRat 2 (pointX P - (-1)) : ℤ) : ZMod 2))

lemma sqClass_eq {S : Finset ℕ} {a b : ℚ} (hs : 0 < a ↔ 0 < b)
    (hv : ∀ p ∈ S, ((padicValRat p a : ℤ) : ZMod 2) = ((padicValRat p b : ℤ) : ZMod 2)) :
    sqClass S a = sqClass S b := by
  simp only [sqClass, Prod.mk.injEq]
  exact ⟨decide_eq_decide.2 hs, funext fun p => hv p.1 p.2⟩

/-- **Two bits determine the descent invariant.** -/
theorem descentClass_eq_of_codeOne_eq {P Q : (ratCurve (-1) 0 1).toAffine.Point}
    (hP : pointY P ≠ 0) (hQ : pointY Q ≠ 0) (h : codeOne P = codeOne Q) :
    descentClass (-1) 0 1 P = descentClass (-1) 0 1 Q := by
  rcases P with _ | ⟨x1, y1, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x2, y2, h2⟩
  · exact absurd rfl hQ
  change y1 ≠ 0 at hP
  change y2 ≠ 0 at hQ
  have hE1 := (twoTorsionCurve_equation ..).1 h1.1
  have hE2 := (twoTorsionCurve_equation ..).1 h2.1
  obtain ⟨a1, s1, b1, c1⟩ := profile hE1 hP
  obtain ⟨a2, s2, b2, c2⟩ := profile hE2 hQ
  have h' : (decide (0 < x1 - 0), ((padicValRat 2 (x1 - (-1)) : ℤ) : ZMod 2)) =
      (decide (0 < x2 - 0), ((padicValRat 2 (x2 - (-1)) : ℤ) : ZMod 2)) := h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hσ', hε⟩ := h'
  have hσ : 0 < x1 - 0 ↔ 0 < x2 - 0 := decide_eq_decide.1 hσ'
  have hA : ∀ p ∈ badPrimes (-1) 0 1, ((padicValRat p (x1 - (-1)) : ℤ) : ZMod 2) =
      ((padicValRat p (x2 - (-1)) : ℤ) : ZMod 2) := by
    intro p hp
    obtain ⟨-, rfl⟩ := mem_badPrimes hp
    exact hε
  have hB : ∀ p ∈ badPrimes (-1) 0 1, ((padicValRat p (x1 - 0) : ℤ) : ZMod 2) =
      ((padicValRat p (x2 - 0) : ℤ) : ZMod 2) := by
    intro p hp
    obtain ⟨-, rfl⟩ := mem_badPrimes hp
    rw [b1, b2]
  have hC : ∀ p ∈ badPrimes (-1) 0 1, ((padicValRat p (x1 - 1) : ℤ) : ZMod 2) =
      ((padicValRat p (x2 - 1) : ℤ) : ZMod 2) := by
    intro p hp
    rw [c1 p (mem_badPrimes hp).1, c2 p (mem_badPrimes hp).1, hA p hp, hB p hp]
  show (sqClass (badPrimes (-1) 0 1) (x1 - (-1)), sqClass (badPrimes (-1) 0 1) (x1 - 0),
      sqClass (badPrimes (-1) 0 1) (x1 - 1)) =
    (sqClass (badPrimes (-1) 0 1) (x2 - (-1)), sqClass (badPrimes (-1) 0 1) (x2 - 0),
      sqClass (badPrimes (-1) 0 1) (x2 - 1))
  rw [sqClass_eq (iff_of_true a1 a2) hA, sqClass_eq hσ hB,
    sqClass_eq (s1.trans (hσ.trans s2.symm)) hC]

/-! ## The index of `2E(ℚ)` -/

/-- A point with `y = 0` is killed by `2`. -/
lemma two_nsmul_eq_zero_of_pointY_eq_zero {P : (ratCurve (-1) 0 1).toAffine.Point}
    (h : pointY P = 0) : 2 • P = 0 := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact nsmul_zero 2
  · change y = 0 at h
    rw [two_nsmul]
    refine Point.add_self_of_Y_eq ?_
    rw [twoTorsionCurve_negY, h, _root_.neg_zero]

/-- The curve, written with its coefficients. -/
lemma ratCurve_one_eq :
    ratCurve (-1) 0 1 = (⟨0, 0, 0, -((1 : ℕ) : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ) := by
  simp only [ratCurve, twoTorsionCurve]
  norm_num

lemma two_nsmul_eq_zero_of_isOfFinAddOrder :
    ∀ P : (ratCurve (-1) 0 1).toAffine.Point, IsOfFinAddOrder P → 2 • P = 0 := by
  rw [ratCurve_one_eq]
  exact fun P hP => (CMPoints.isOfFinAddOrder_iff_two_nsmul_eq_zero (d := 1) (by norm_num) P).1 hP

/-- A point of finite order is the point at infinity or has `y = 0`. -/
lemma pointY_eq_zero_of_isOfFinAddOrder :
    ∀ P : (ratCurve (-1) 0 1).toAffine.Point, IsOfFinAddOrder P → pointY P = 0 := by
  rw [ratCurve_one_eq]
  rintro (_ | ⟨x, y, h⟩) hfin
  · rfl
  · by_contra hy
    exact CMPoints.not_isOfFinAddOrder_of_ne_zero (d := 1) (by norm_num) h hy hfin

instance finite_quotient : Finite ((ratCurve (-1) 0 1).toAffine.Point ⧸
    (nsmulAddMonoidHom (α := (ratCurve (-1) 0 1).toAffine.Point) 2).range) := by
  haveI := finiteIndex_two_nsmul (e₁ := -1) (e₂ := 0) (e₃ := 1) (by norm_num) (by norm_num)
    (by norm_num)
  exact AddSubgroup.finite_quotient_of_finiteIndex

/-- **If there is a point of infinite order, `E(ℚ) / 2E(ℚ)` has at most 4 elements.** -/
theorem card_quotient_one_le (P₀ : (ratCurve (-1) 0 1).toAffine.Point)
    (hP₀ : ¬ IsOfFinAddOrder P₀) :
    Nat.card ((ratCurve (-1) 0 1).toAffine.Point ⧸
      (nsmulAddMonoidHom (α := (ratCurve (-1) 0 1).toAffine.Point) 2).range) ≤ 4 := by
  classical
  set H := (nsmulAddMonoidHom (α := (ratCurve (-1) 0 1).toAffine.Point) 2).range with hH
  let B := {P : (ratCurve (-1) 0 1).toAffine.Point // pointY P ≠ 0}
  let g : B → (ratCurve (-1) 0 1).toAffine.Point ⧸ H := fun P => (P.1 : _ ⧸ H)
  let f : B → Bool × ZMod 2 := fun P => codeOne P.1
  have hfac : g.FactorsThrough f := by
    intro P Q hPQ
    exact QuotientAddGroup.eq_iff_sub_mem.2
      (sub_mem_range_of_descentClass_eq (by norm_num) (by norm_num) (by norm_num) P.2 Q.2
        (descentClass_eq_of_codeOne_eq P.2 Q.2 hPQ))
  have hsurj : Function.Surjective (Function.extend f g fun _ => 0) := by
    intro q
    obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk_surjective q
    by_cases hQ : pointY Q = 0
    · have h2Q := two_nsmul_eq_zero_of_pointY_eq_zero hQ
      have hR : pointY (Q + 2 • P₀) ≠ 0 := by
        intro h0
        have h2R := two_nsmul_eq_zero_of_pointY_eq_zero h0
        rw [nsmul_add, h2Q, zero_add, ← mul_nsmul] at h2R
        exact hP₀ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2 * 2, by norm_num, h2R⟩)
      refine ⟨f ⟨Q + 2 • P₀, hR⟩, ?_⟩
      rw [hfac.extend_apply _ ⟨Q + 2 • P₀, hR⟩]
      refine QuotientAddGroup.eq_iff_sub_mem.2 ?_
      rw [add_sub_cancel_left]
      exact ⟨P₀, rfl⟩
    · exact ⟨f ⟨Q, hQ⟩, hfac.extend_apply _ ⟨Q, hQ⟩⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  have hcode : Nat.card (Bool × ZMod 2) = 4 := by
    simp [Nat.card_eq_fintype_card]
  omega

/-! ## A lower bound for the index of `2G` -/

/-- In a finitely generated abelian group whose torsion is killed by `2`, with four
distinct elements killed by `2` and an element of infinite order, `G / 2G` has at
least 8 elements. -/
theorem eight_le_card_quotient {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (htors : ∀ g : G, IsOfFinAddOrder g → 2 • g = 0)
    (t : Fin 4 → G) (ht : Function.Injective t) (ht2 : ∀ i, 2 • t i = 0)
    [Finite (G ⧸ (nsmulAddMonoidHom (α := G) 2).range)]
    (P₀ : G) (hP₀ : ¬ IsOfFinAddOrder P₀) :
    8 ≤ Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) := by
  classical
  haveI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 inferInstance
  set Tor : Submodule ℤ G := Submodule.torsion ℤ G with hTor
  have hmem : ∀ g : G, g ∈ Tor ↔ IsOfFinAddOrder g := by
    intro g
    rw [hTor, Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨a, ha⟩
      have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨(a : ℤ).natAbs, Int.natAbs_pos.2 ha0, ?_⟩
      have h1 : ((a : ℤ).natAbs : ℤ) • g = 0 := by
        rcases Int.natAbs_eq (a : ℤ) with h | h
        · rw [← h]
          exact ha
        · have : ((a : ℤ).natAbs : ℤ) = -(a : ℤ) := by omega
          rw [this, neg_smul]
          exact neg_eq_zero.2 ha
      exact_mod_cast h1
    · intro hg
      obtain ⟨k, hk, hkg⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hg
      refine ⟨⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hk.ne')⟩, ?_⟩
      show (k : ℤ) • g = 0
      exact_mod_cast hkg
  set π : G →ₗ[ℤ] G ⧸ Tor := Tor.mkQ with hπ
  have hπ0 : ∀ g : G, π g = 0 ↔ IsOfFinAddOrder g := by
    intro g
    rw [hπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmem]
  let b := Module.finBasis ℤ (G ⧸ Tor)
  set r := Module.finrank ℤ (G ⧸ Tor) with hr
  have hr1 : 1 ≤ r := by
    by_contra hlt
    have hr0 : Module.finrank ℤ (G ⧸ Tor) = 0 := by omega
    have hsub : Subsingleton (G ⧸ Tor) := Module.finrank_zero_iff.1 hr0
    exact hP₀ ((hπ0 P₀).1 (Subsingleton.elim _ _))
  have hH : ∀ g : G, g ∈ (nsmulAddMonoidHom (α := G) 2).range ↔ ∃ h : G, 2 • h = g := by
    intro g
    rfl
  let i0 : Fin r := ⟨0, by omega⟩
  obtain ⟨g0, hg0⟩ := Submodule.mkQ_surjective Tor (b i0)
  let F : Fin 4 × Fin 2 → G ⧸ (nsmulAddMonoidHom (α := G) 2).range := fun x =>
    QuotientAddGroup.mk (t x.1 + ((x.2 : ℕ) : ℤ) • g0)
  have hF : Function.Injective F := by
    rintro ⟨i, e0⟩ ⟨i', e0'⟩ hxy
    have hsub := QuotientAddGroup.eq_iff_sub_mem.1 hxy
    obtain ⟨h, hh⟩ := (hH _).1 hsub
    have hti : ∀ j, π (t j) = 0 := fun j =>
      (hπ0 _).2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, by norm_num, ht2 j⟩)
    dsimp only at hh
    have hg0' : π g0 = b i0 := hg0
    have hπeq : (((e0 : ℕ) : ℤ) - ((e0' : ℕ) : ℤ)) • b i0 = (2 : ℤ) • π h := by
      have h2h : (2 : ℤ) • h = 2 • h := by rw [two_zsmul, two_nsmul]
      have e1 : (2 : ℤ) • π h = π (2 • h) := by rw [← h2h, map_zsmul]
      rw [e1, hh]
      simp only [map_sub, map_add, map_zsmul, hti, hg0', zero_add, sub_smul]
    have hrepr := congrArg b.repr hπeq
    simp only [map_zsmul, b.repr_self] at hrepr
    have hc0 := DFunLike.congr_fun hrepr i0
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc0
    have he0 : e0 = e0' := by
      have := e0.isLt
      have := e0'.isLt
      apply Fin.ext
      omega
    subst he0
    have hdiff : 2 • h = t i - t i' := by
      rw [hh]
      abel
    have h4 : 2 • (2 • h) = 0 := by
      rw [hdiff, nsmul_sub, ht2, ht2, sub_zero]
    have hfin : IsOfFinAddOrder h :=
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨4, by norm_num, by
        rw [show 4 = 2 * 2 by norm_num, mul_nsmul]
        exact h4⟩
    have h2 : 2 • h = 0 := htors h hfin
    have hteq : t i = t i' := by
      rw [h2] at hdiff
      exact (sub_eq_zero.1 hdiff.symm)
    rw [ht hteq]
  have hle := Nat.card_le_card_of_injective F hF
  have hdom : Nat.card (Fin 4 × Fin 2) = 8 := by
    simp [Nat.card_eq_fintype_card]
  omega

/-! ## The four points -/

lemma nonsingular_two_torsion {x : ℚ} (h : x = 0 ∨ x = 1 ∨ x = -1) :
    (ratCurve (-1) 0 1).toAffine.Nonsingular x 0 := by
  rw [Affine.nonsingular_iff, twoTorsionCurve_equation]
  simp only [ratCurve, twoTorsionCurve]
  rcases h with rfl | rfl | rfl <;> norm_num

/-- The four points killed by `2`. -/
noncomputable def twoTorsion : Fin 4 → (ratCurve (-1) 0 1).toAffine.Point :=
  ![0, Point.some 0 0 (nonsingular_two_torsion (Or.inl rfl)),
    Point.some 1 0 (nonsingular_two_torsion (Or.inr (Or.inl rfl))),
    Point.some (-1) 0 (nonsingular_two_torsion (Or.inr (Or.inr rfl)))]

lemma pointToOption_twoTorsion : pointToOption ∘ twoTorsion =
    ![none, some ((0 : ℚ), (0 : ℚ)), some (1, 0), some (-1, 0)] := by
  funext i
  fin_cases i <;> rfl

lemma twoTorsion_injective : Function.Injective twoTorsion := by
  have hinj : Function.Injective (pointToOption ∘ twoTorsion) := by
    rw [pointToOption_twoTorsion]
    decide
  exact Function.Injective.of_comp hinj

lemma two_nsmul_twoTorsion (i : Fin 4) : 2 • twoTorsion i = 0 := by
  refine two_nsmul_eq_zero_of_pointY_eq_zero ?_
  fin_cases i <;> rfl

/-- **Every rational point of `y² = (x + 1) x (x − 1)` has finite order.** -/
theorem isOfFinAddOrder_one (P : (ratCurve (-1) 0 1).toAffine.Point) : IsOfFinAddOrder P := by
  by_contra hP
  haveI : AddGroup.FG (ratCurve (-1) 0 1).toAffine.Point := fg_congruent_one
  have h1 := card_quotient_one_le P hP
  have h2 := eight_le_card_quotient two_nsmul_eq_zero_of_isOfFinAddOrder twoTorsion
    twoTorsion_injective two_nsmul_twoTorsion P hP
  omega

lemma twoTorsion_surjective : Function.Surjective twoTorsion := by
  intro P
  have hy := pointY_eq_zero_of_isOfFinAddOrder P (isOfFinAddOrder_one P)
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · change y = 0 at hy
    subst hy
    have hE := (twoTorsionCurve_equation ..).1 h.1
    have hx : x = 0 ∨ x = 1 ∨ x = -1 := by
      have h0 : (x - (-1)) * (x - 0) * (x - 1) = 0 := by
        rw [← hE]
        norm_num
      rcases mul_eq_zero.1 h0 with h1 | h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

theorem card_point_ratCurve_one : Nat.card (ratCurve (-1) 0 1).toAffine.Point = 4 := by
  rw [← Nat.card_congr (Equiv.ofBijective twoTorsion ⟨twoTorsion_injective, twoTorsion_surjective⟩)]
  simp

end One

/-- **`y² = x³ − x` has exactly four rational points**, counting the point at infinity. -/
theorem card_point_curve_one :
    Nat.card ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).toAffine.Point) = 4 := by
  have h : ratCurve (-1) 0 1 = (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ) := by
    simp only [ratCurve, twoTorsionCurve]
    norm_num
  rw [← h]
  exact One.card_point_ratCurve_one

end BSD

end PartDescentCurveOne

theorem solution :
    Nat.card ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).toAffine.Point) = 4 :=
  BSD.card_point_curve_one
