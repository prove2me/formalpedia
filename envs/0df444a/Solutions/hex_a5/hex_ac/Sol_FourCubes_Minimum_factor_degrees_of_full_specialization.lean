-- Prove2me | solution 1 for FourCubes.Minimum.factor_degrees_of_full_specialization
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:43:50.49457+00:00
-- url     : https://prove2.me/submissions/eca2e156-50f3-4725-bd72-87b3872a055f

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Polynomial.GaussLemma

set_option autoImplicit false


section

namespace FourCubes.Minimum

open Polynomial

/-- If coefficient specialization preserves the full degree of a
nonzero product, it preserves the degree of each factor. -/
theorem _root_.solution
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) (a b : R[X])
    (hne : (a*b).map f ≠ 0)
    (hdeg : ((a*b).map f).natDegree = (a*b).natDegree) :
    (a.map f).natDegree = a.natDegree ∧ (b.map f).natDegree = b.natDegree := by
  have ham : a.map f ≠ 0 := by
    intro h
    apply hne
    simp [h]
  have hbm : b.map f ≠ 0 := by
    intro h
    apply hne
    simp [h]
  have ha : a ≠ 0 := by
    rintro rfl
    simp at ham
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hbm
  have hla : (a.map f).natDegree ≤ a.natDegree := natDegree_map_le
  have hlb : (b.map f).natDegree ≤ b.natDegree := natDegree_map_le
  rw [Polynomial.map_mul, natDegree_mul ham hbm, natDegree_mul ha hb] at hdeg
  omega







end FourCubes.Minimum

end
