-- Prove2me | solution 1 for CityOLDC.curve_decode
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:38:07.907065+00:00
-- url     : https://prove2.me/submissions/45d54a53-eb6a-4d1a-bc17-f16ef2afdf59

import Mathlib
import Definitions.hex_4b.hex_4d.Def_CityOLDC

-- ===== Decode =====
namespace CityOLDC

open Finset Polynomial

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The curve as a vector of univariate polynomials. -/
noncomputable def curvePoly {m e : ℕ} (a : Fin m → F) (c : Fin m → Fin e → F) (h : Fin m) : F[X] :=
  C (a h) + ∑ j : Fin e, C (c h j) * X ^ ((j : ℕ) + 1)

lemma curvePoly_natDegree {m e : ℕ} (a : Fin m → F) (c : Fin m → Fin e → F) (h : Fin m) :
    (curvePoly a c h).natDegree ≤ e := by
  unfold curvePoly
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  simp only [natDegree_X_pow]
  omega

lemma eval_curvePoly {m e : ℕ} (a : Fin m → F) (c : Fin m → Fin e → F) (t : F) :
    (fun h => (curvePoly a c h).eval t) = curve F a c t := by
  funext h
  simp [curvePoly, curve, eval_finsetSum]

lemma curvePoly_eval_zero {m e : ℕ} (a : Fin m → F) (c : Fin m → Fin e → F) :
    (fun h => (curvePoly a c h).eval 0) = a := by
  funext h
  simp [curvePoly, eval_finsetSum]

/-- `P ∘ curve` as a univariate polynomial. -/
noncomputable def compCurve {m e : ℕ} (P : MvPolynomial (Fin m) F) (a : Fin m → F)
    (c : Fin m → Fin e → F) : F[X] :=
  MvPolynomial.aeval (curvePoly a c) P

lemma eval_compCurve {m e : ℕ} (P : MvPolynomial (Fin m) F) (a : Fin m → F)
    (c : Fin m → Fin e → F) (t : F) :
    (compCurve P a c).eval t = MvPolynomial.eval (curve F a c t) P := by
  rw [← eval_curvePoly a c t]
  have : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval (curvePoly a c)).toRingHom =
      MvPolynomial.eval (fun h => (curvePoly a c h).eval t) := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp
  exact RingHom.congr_fun this P

lemma natDegree_compCurve {m e : ℕ} (P : MvPolynomial (Fin m) F) (a : Fin m → F)
    (c : Fin m → Fin e → F) : (compCurve P a c).natDegree ≤ P.totalDegree * e := by
  unfold compCurve
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ h ∈ s.support, ((curvePoly a c h) ^ s h).natDegree
      ≤ ∑ h ∈ s.support, s h * e := by
        refine sum_le_sum fun h _ => (natDegree_pow_le).trans ?_
        exact Nat.mul_le_mul_left _ (curvePoly_natDegree a c h)
    _ = (∑ h ∈ s.support, s h) * e := by rw [sum_mul]
    _ ≤ P.totalDegree * e := by
        apply Nat.mul_le_mul_right
        exact MvPolynomial.le_totalDegree hs

lemma lagrange0_eq {D : ℕ} (t : Fin (D + 1) → F) (ht : Function.Injective t) (l : Fin (D + 1)) :
    lagrange0 F t l = (Lagrange.basis univ t l).eval 0 := by
  unfold lagrange0 Lagrange.basis
  rw [eval_prod]
  refine prod_congr rfl fun j hj => ?_
  have hne : t l - t j ≠ 0 := sub_ne_zero.mpr (fun h => (ne_of_mem_erase hj) (ht h).symm)
  have hne' : t j - t l ≠ 0 := sub_ne_zero.mpr (fun h => (ne_of_mem_erase hj) (ht h))
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, zero_sub]
  field_simp
  ring

/-- Lagrange decoding of a polynomial of degree `≤ D` at `0`. -/
lemma lagrange0_sum {D : ℕ} (t : Fin (D + 1) → F) (ht : Function.Injective t) (g : F[X])
    (hg : g.natDegree ≤ D) : ∑ l, lagrange0 F t l * g.eval (t l) = g.eval 0 := by
  have hdeg : g.degree < (univ : Finset (Fin (D + 1))).card := by
    rw [card_univ, Fintype.card_fin]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hg)
  have := Lagrange.eq_interpolate_of_eval_eq (s := univ) (v := t) (r := fun l => g.eval (t l))
    (f := g) (ht.injOn) hdeg (fun _ _ => rfl)
  conv_rhs => rw [this, Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun l _ => ?_
  rw [eval_mul, eval_C, lagrange0_eq t ht]
  ring

theorem curve_decode' (m d e D : ℕ)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hD : d * e ≤ D)
    (a : Fin m → F) (c : Fin m → Fin e → F) (t : Fin (D + 1) → F)
    (ht : Function.Injective t) :
    ∑ l, lagrange0 F t l * MvPolynomial.eval (curve F a c (t l)) P = MvPolynomial.eval a P := by
  have hg : (compCurve P a c).natDegree ≤ D :=
    (natDegree_compCurve P a c).trans ((Nat.mul_le_mul_right e hP).trans hD)
  have := lagrange0_sum t ht (compCurve P a c) hg
  simp only [eval_compCurve] at this
  rw [this]
  have h0 : curve F a c 0 = a := by
    rw [← eval_curvePoly a c 0, curvePoly_eval_zero]
  rw [h0]

end CityOLDC

open CityOLDC in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] (m d e D : ℕ)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hD : d * e ≤ D)
    (a : Fin m → F) (c : Fin m → Fin e → F) (t : Fin (D + 1) → F)
    (ht : Function.Injective t) :
    ∑ l, lagrange0 F t l * MvPolynomial.eval (curve F a c (t l)) P = MvPolynomial.eval a P :=
  CityOLDC.curve_decode' m d e D P hP hD a c t ht
