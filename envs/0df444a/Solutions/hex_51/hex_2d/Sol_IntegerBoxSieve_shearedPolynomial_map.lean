-- Prove2me | solution 1 for IntegerBoxSieve.shearedPolynomial_map
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:56:29.184919+00:00
-- url     : https://prove2.me/submissions/f22b42d2-b8b5-4580-9f54-6c7bdd463c92

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear

set_option autoImplicit false


section



namespace IntegerBoxSieve

open MvPolynomial



@[simp] private theorem shearEquiv_X_zero {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    shearEquiv c (X 0) = X 0 := by simp [shearEquiv]

@[simp] private theorem shearEquiv_X_succ {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) (i : Fin n) :
    shearEquiv c (X i.succ) = X i.succ + C (c i) * X 0 := by simp [shearEquiv]







/-- The shear commutes with reduction of coefficients. -/
theorem _root_.solution {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (g : R →+* S) (c : Fin n → R) (f : MvPolynomial (Fin (n+1)) R) :
    (shearedPolynomial c f).map (map g) = shearedPolynomial (fun i => g (c i)) (map g f) := by
  let φ := (Polynomial.mapRingHom (map g)).comp (shearedPolynomial c).toRingHom
  let ψ := (shearedPolynomial (fun i => g (c i))).toRingHom.comp (map g)
  have he : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ,ψ,shearedPolynomial,shearEquiv,finSuccEquiv_apply]
    · intro i
      cases i using Fin.cases <;>
        simp [φ,ψ,shearedPolynomial,finSuccEquiv_X_zero,finSuccEquiv_X_succ,
          finSuccEquiv_apply R n (C (c _)),finSuccEquiv_apply S n (C (g (c _)))]
  exact RingHom.congr_fun he f







end IntegerBoxSieve

end
