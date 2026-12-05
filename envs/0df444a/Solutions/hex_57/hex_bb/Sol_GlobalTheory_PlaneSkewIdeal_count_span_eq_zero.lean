-- Prove2me | solution 1 for GlobalTheory.PlaneSkewIdeal.count_span_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T11:40:18.158082+00:00
-- url     : https://prove2.me/submissions/613e9b75-6592-45f2-a201-533e427d6713

import Mathlib
import Mathlib.RingTheory.DedekindDomain.Factorization

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem solution {r : 𝓞 E} (hr : r ∉ w.asIdeal) :
    FractionalIdeal.count E w
      (FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E r)) = 0 := by
  have hr0 : r ≠ 0 := by
    intro hr0
    apply hr
    simpa [hr0]
  have hfactor :
      (Associates.mk w.asIdeal).count
          ((Associates.mk (Ideal.span ({r} : Set (𝓞 E)))).factors) = 0 := by
    by_contra hne
    have hrspan : Ideal.span ({r} : Set (𝓞 E)) ≠ 0 := by
      rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact hr0
    have hdvd : w.asIdeal ∣ Ideal.span ({r} : Set (𝓞 E)) :=
      (Associates.count_ne_zero_iff_dvd
        hrspan w.irreducible).mp hne
    have hle : Ideal.span ({r} : Set (𝓞 E)) ≤ w.asIdeal :=
      (Ideal.dvd_iff_le).mp hdvd
    exact hr ((Ideal.span_singleton_le_iff_mem w.asIdeal).mp hle)
  have hspan : Ideal.span ({r} : Set (𝓞 E)) ≠ 0 := by
    rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hr0
  rw [← FractionalIdeal.coeIdeal_span_singleton]
  rw [FractionalIdeal.count_coe E w hspan]
  exact_mod_cast hfactor

#print axioms solution
