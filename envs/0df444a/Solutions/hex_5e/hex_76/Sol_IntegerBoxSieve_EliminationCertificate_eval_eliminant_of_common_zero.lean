-- Prove2me | solution 1 for IntegerBoxSieve.EliminationCertificate.eval_eliminant_of_common_zero
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:19:10.449557+00:00
-- url     : https://prove2.me/submissions/fab685c2-756e-4773-8cf0-f69daf35a8be

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate
import Theorems.hex_51.hex_2d.Thm_IntegerBoxSieve_shearedPolynomial_map

set_option autoImplicit false


section



namespace IntegerBoxSieve

open MvPolynomial



@[simp] private theorem shearEquiv_X_zero {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    shearEquiv c (X 0) = X 0 := by simp [shearEquiv]

@[simp] private theorem shearEquiv_X_succ {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) (i : Fin n) :
    shearEquiv c (X i.succ) = X i.succ + C (c i) * X 0 := by simp [shearEquiv]









/-- Evaluating the sheared univariate polynomial is evaluation at the
corresponding point in the original coordinates. -/
private theorem shearedPolynomial_eval {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin n → R) (f : MvPolynomial (Fin (n+1)) R) (u : Fin n → R) (t : R) :
    ((shearedPolynomial c f).map (eval u)).eval t =
      f.eval (Fin.cases t (fun i => u i + c i*t)) := by
  let φ := (Polynomial.evalRingHom t).comp
    ((Polynomial.mapRingHom (eval u)).comp (shearedPolynomial c).toRingHom)
  have he : φ = eval (Fin.cases t (fun i => u i + c i*t)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ,shearedPolynomial,shearEquiv,finSuccEquiv_apply]
    · intro i
      cases i using Fin.cases <;> simp [φ,shearedPolynomial,finSuccEquiv_X_zero,finSuccEquiv_X_succ,
        finSuccEquiv_apply R n (C (c _))]
  exact RingHom.congr_fun he f





end IntegerBoxSieve

end

section



namespace IntegerBoxSieve

open MvPolynomial





/-- A common zero above the base point `u` forces the eliminant to
vanish there. This works over any specialization of the coefficients. -/
theorem _root_.solution {n : ℕ} {ι : Type*}
    {H : ι → MvPolynomial (Fin (n+1)) ℤ} {first : ι}
    (C₀ : EliminationCertificate H first) {R : Type*} [CommRing R]
    (g : ℤ →+* R) (u : Fin n → R) (t : R)
    (h : ∀ i, (map g (H i)).eval (Fin.cases t (fun j => u j + g (C₀.direction j)*t)) = 0) :
    (map g C₀.eliminant).eval u = 0 := by
  let φ := (Polynomial.evalRingHom t).comp
    ((Polynomial.mapRingHom (eval u)).comp (Polynomial.mapRingHom (map g)))
  have hJ : Ideal.span (Set.range fun i => shearedPolynomial C₀.direction (H i)) ≤
      RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change shearedPolynomial C₀.direction (H i) ∈ RingHom.ker φ
    rw [RingHom.mem_ker]
    change ((((shearedPolynomial C₀.direction (H i)).map (map g)).map (eval u)).eval t) = 0
    rw [shearedPolynomial_map,shearedPolynomial_eval]
    exact h i
  have he := hJ C₀.mem_span
  rw [RingHom.mem_ker] at he
  change (((Polynomial.C C₀.eliminant).map (map g)).map (eval u)).eval t = 0 at he
  simpa only [Polynomial.map_C,Polynomial.eval_C] using he





end IntegerBoxSieve

end
