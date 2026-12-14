-- Prove2me | solution 1 for IntegerBoxSieve.exists_eliminationCertificate
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:39:14.768087+00:00
-- url     : https://prove2.me/submissions/7ad1c379-ccfe-4039-b56a-d75544049555

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate
import Theorems.hex_82.hex_97.Thm_IntegerBoxSieve_exists_constant_mem_span
import Theorems.hex_23.hex_17.Thm_IntegerBoxSieve_exists_shear_constant_leadingCoeff
import Theorems.hex_51.hex_2d.Thm_IntegerBoxSieve_shearedPolynomial_map

set_option autoImplicit false


section



namespace IntegerBoxSieve

open MvPolynomial



/-- A polynomial family with no common nonconstant rational divisor
admits integral elimination data with a constant leading coefficient. -/
theorem _root_.solution {n : ℕ} {ι : Type*}
    (H : ι → MvPolynomial (Fin (n+1)) ℤ) (first : ι) (hfirst : H first ≠ 0)
    (hcoprime : ∀ d : MvPolynomial (Fin (n+1)) ℚ,
      (∀ i, d ∣ map (Int.castRingHom ℚ) (H i)) → IsUnit d) :
    Nonempty (EliminationCertificate H first) := by
  classical
  obtain ⟨c,a,ha,hl⟩ := exists_shear_constant_leadingCoeff (H first) hfirst
  let F (i : ι) := shearedPolynomial c (H i)
  let Q := shearedPolynomial (fun i => (c i : ℚ))
  let f := map (σ := Fin n) (Int.castRingHom ℚ)
  letI : NormalizedGCDMonoid (MvPolynomial (Fin n) ℤ) := Classical.arbitrary _
  have hdeg (d : Polynomial (MvPolynomial (Fin n) ℤ)) (h : ∀ i, d ∣ F i) :
      d.natDegree = 0 := by
    have hdiv (i : ι) : Q.symm (d.map f) ∣ map (Int.castRingHom ℚ) (H i) := by
      have hi := map_dvd Q.symm (map_dvd (Polynomial.mapRingHom f) (h i))
      change Q.symm (d.map f) ∣ Q.symm ((F i).map f) at hi
      rw [shearedPolynomial_map] at hi
      change Q.symm (d.map f) ∣ Q.symm (Q (map (Int.castRingHom ℚ) (H i))) at hi
      rwa [AlgEquiv.symm_apply_apply] at hi
    have hu : IsUnit (d.map f) := by
      simpa only [AlgEquiv.apply_symm_apply] using (hcoprime _ hdiv).map Q
    have hmap : (d.map f).natDegree = d.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (MvPolynomial.map_injective _ Int.cast_injective) _
    exact hmap ▸ Polynomial.natDegree_eq_zero_of_isUnit hu
  obtain ⟨E,hE,hmem⟩ := exists_constant_mem_span F
    ⟨first,(map_ne_zero_iff (shearedPolynomial c) (shearedPolynomial c).injective).mpr hfirst⟩ hdeg
  exact ⟨⟨c,E,hE,hmem,a,ha,hl⟩⟩







end IntegerBoxSieve

end
