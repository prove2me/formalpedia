-- Prove2me | solution 1 for IntegerBoxSieve.exists_constant_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:53:46.923588+00:00
-- url     : https://prove2.me/submissions/d5de2958-dd4c-4178-8c50-ff7c7169d1d0

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.GaussLemma

set_option autoImplicit false


section



namespace IntegerBoxSieve

open Polynomial

/-- If every common divisor of a finite polynomial family has degree zero,
its ideal contains a nonzero constant. The coefficient ring only needs
the normalized gcd structure used by Gauss's lemma. -/
theorem _root_.solution {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] {ι : Type*} (f : ι → R[X]) (hn : ∃ i, f i ≠ 0)
    (hdiv : ∀ d : R[X], (∀ i, d ∣ f i) → d.natDegree = 0) :
    ∃ c : R, c ≠ 0 ∧ C c ∈ Ideal.span (Set.range f) := by
  classical
  let K := FractionRing R
  let g : ι → K[X] := fun i => (f i).map (algebraMap R K)
  let I := Ideal.span (Set.range g)
  let d := Submodule.IsPrincipal.generator I
  have hI : Ideal.span {d} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hdvd (i : ι) : d ∣ g i := Ideal.mem_span_singleton.mp (hI.symm ▸
    Ideal.subset_span (Set.mem_range_self i) : g i ∈ Ideal.span {d})
  obtain ⟨i, hi⟩ := hn
  have hi' : g i ≠ 0 := by
    exact Polynomial.map_ne_zero_iff (IsFractionRing.injective R K) |>.mpr hi
  have hd : d ≠ 0 := fun hz => hi' (zero_dvd_iff.mp (hz ▸ hdvd i))
  let a : R[X] := IsLocalization.integerNormalization (nonZeroDivisors R) d
  have ha' : a.primPart.IsPrimitive := isPrimitive_primPart a
  obtain ⟨c,hc,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) d
  have he' : a.map (algebraMap R K) = C (algebraMap R K c) * d := by
    simpa only [Algebra.smul_def, Polynomial.algebraMap_apply] using he
  have ha_div (j : ι) : a.primPart ∣ f j := by
    have hc' : IsUnit (C (algebraMap R K c) : K[X]) :=
      ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr
        (nonZeroDivisors.ne_zero hc)).isUnit.map C
    have hmap : a.primPart.map (algebraMap R K) ∣ g j := by
      have hl : a.primPart.map (algebraMap R K) ∣ a.map (algebraMap R K) :=
        map_dvd (Polynomial.mapRingHom _) (primPart_dvd a)
      rw [he', hc'.dvd_mul_left] at hl
      exact hl.trans (hdvd j)
    obtain ⟨q,hq⟩ := hmap
    have hq' : q ∈ lifts (algebraMap R K) := (ha'.map_mul_mem_lifts_iff.mp
      ⟨f j,hq⟩)
    obtain ⟨q₀,hq₀⟩ := hq'
    refine ⟨q₀, Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K) ?_⟩
    change q₀.map (algebraMap R K) = q at hq₀
    rw [Polynomial.map_mul, hq₀]
    exact hq
  have hdeg : a.primPart.natDegree = 0 := hdiv _ ha_div
  have hu : IsUnit a.primPart := by
    have h : a.primPart = C (a.primPart.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    have hcontent : (C (a.primPart.coeff 0) : R[X]).content = 1 := h ▸ ha'.content_eq_one
    rw [content_C] at hcontent
    rw [h]
    exact ((normalize_associated (a.primPart.coeff 0)).isUnit (hcontent.symm ▸ isUnit_one)).map C
  have hdu : IsUnit d := isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd hu
  have htop : I = ⊤ := hI.symm.trans (Ideal.span_singleton_eq_top.mpr hdu)
  letI := Polynomial.algebra R K
  letI := Polynomial.isLocalization (nonZeroDivisors R) K
  let J : Ideal R[X] := Ideal.span (Set.range f)
  have hmapJ : J.map (algebraMap R[X] K[X]) = I := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hm : (1 : K[X]) ∈ J.map (algebraMap R[X] K[X]) := by
    rw [hmapJ, htop]
    trivial
  have hm' : algebraMap R[X] K[X] 1 ∈ J.map (algebraMap R[X] K[X]) := by simpa using hm
  obtain ⟨b,hb,hbJ⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((nonZeroDivisors R).map (C : R →+* R[X])) K[X] J 1).mp hm'
  obtain ⟨b₀,hb₀,rfl⟩ := Submonoid.mem_map.mp hb
  exact ⟨b₀,nonZeroDivisors.ne_zero hb₀,by simpa using hbJ⟩

end IntegerBoxSieve

end
