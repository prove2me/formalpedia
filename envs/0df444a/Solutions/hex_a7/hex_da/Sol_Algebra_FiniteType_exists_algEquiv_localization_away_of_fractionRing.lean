-- Prove2me | solution 1 for Algebra.FiniteType.exists_algEquiv_localization_away_of_fractionRing
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:09:58.609289+00:00
-- url     : https://prove2.me/submissions/7912024c-6cf2-4c35-ae8f-788f59ee7967

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.FiniteType.exists_algEquiv_localization_away_of_fractionRing`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

open scoped nonZeroDivisors

private lemma q16oim_common_denom {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B']
    [IsDomain B'] [Algebra A B] [Algebra A B'] [Algebra.FiniteType A B]
    (φ : B →ₐ[A] FractionRing B') :
    ∃ g : B', g ≠ 0 ∧ ∀ x : B, ∃ (c : B') (n : ℕ),
      φ x * algebraMap B' (FractionRing B') g ^ n = algebraMap B' (FractionRing B') c := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  choose c d hd hcd using fun x : B => IsFractionRing.div_surjective (A := B') (φ x)
  have hdK : ∀ x, algebraMap B' (FractionRing B') (d x) ≠ 0 := fun x =>
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hd x)
  refine ⟨∏ x ∈ s, d x, Finset.prod_ne_zero_iff.mpr fun x _ => nonZeroDivisors.ne_zero (hd x), ?_⟩
  intro x
  have hx : x ∈ Algebra.adjoin A (s : Set B) := by rw [hs]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    refine ⟨c y * ∏ z ∈ s.erase y, d z, 1, ?_⟩
    rw [pow_one, ← Finset.mul_prod_erase s d hy, map_mul, map_mul, ← mul_assoc, ← hcd y,
      div_mul_cancel₀ _ (hdK y)]
  | algebraMap r =>
    refine ⟨algebraMap A B' r, 0, ?_⟩
    rw [pow_zero, mul_one, AlgHom.commutes, IsScalarTower.algebraMap_apply A B' (FractionRing B')]
  | add y z _ _ hy hz =>
    obtain ⟨c1, n1, h1⟩ := hy
    obtain ⟨c2, n2, h2⟩ := hz
    refine ⟨c1 * (∏ x ∈ s, d x) ^ n2 + c2 * (∏ x ∈ s, d x) ^ n1, n1 + n2, ?_⟩
    simp only [map_add, map_mul, map_pow, pow_add]
    rw [← h1, ← h2]
    ring
  | mul y z _ _ hy hz =>
    obtain ⟨c1, n1, h1⟩ := hy
    obtain ⟨c2, n2, h2⟩ := hz
    refine ⟨c1 * c2, n1 + n2, ?_⟩
    simp only [map_mul, pow_add]
    rw [← h1, ← h2]
    ring

private lemma q16oim_mem {R : Type u} [CommRing R] [IsDomain R] {s : R} (hs : s ≠ 0)
    (z : FractionRing R) :
    z ∈ Localization.subalgebra (FractionRing R) (Submonoid.powers s)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hs) ↔
      ∃ (a : R) (n : ℕ), z = algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) s ^ n := by
  change z ∈ {x | ∃ (a t : R) (ht : t ∈ Submonoid.powers s),
    x = IsLocalization.mk' (FractionRing R) a ⟨t, powers_le_nonZeroDivisors_of_noZeroDivisors hs ht⟩} ↔ _
  constructor
  · rintro ⟨a, t, ⟨n, rfl⟩, h⟩
    exact ⟨a, n, by rw [h, IsFractionRing.mk'_eq_div, map_pow]⟩
  · rintro ⟨a, n, h⟩
    exact ⟨a, s ^ n, ⟨n, rfl⟩, by rw [h, IsFractionRing.mk'_eq_div, map_pow]⟩

private lemma q16oim_map_mem {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B']
    [IsDomain B] [IsDomain B'] [Algebra A B] [Algebra A B']
    (e : FractionRing B ≃ₐ[A] FractionRing B')
    (h u : B) (g' v : B') (hh0 : h ≠ 0) (hu0 : u ≠ 0) (hg0 : g' ≠ 0) (hv0 : v ≠ 0) (k l : ℕ)
    (hu : e.symm (algebraMap B' (FractionRing B') g') * algebraMap B (FractionRing B) h ^ k =
      algebraMap B (FractionRing B) u)
    (hv : e (algebraMap B (FractionRing B) h) * algebraMap B' (FractionRing B') g' ^ l =
      algebraMap B' (FractionRing B') v)
    (hg' : ∀ x : B, ∃ (c : B') (n : ℕ),
      e (algebraMap B (FractionRing B) x) * algebraMap B' (FractionRing B') g' ^ n =
        algebraMap B' (FractionRing B') c)
    (z : FractionRing B)
    (hz : z ∈ Localization.subalgebra (FractionRing B) (Submonoid.powers (h * u))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hh0 hu0))) :
    e z ∈ Localization.subalgebra (FractionRing B') (Submonoid.powers (g' * v))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hg0 hv0)) := by
  have hg'K : algebraMap B' (FractionRing B') g' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B' (FractionRing B'))).mpr hg0
  have hvK : algebraMap B' (FractionRing B') v ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B' (FractionRing B'))).mpr hv0
  have hB' : ∀ y : B', algebraMap B' (FractionRing B') y ∈
      Localization.subalgebra (FractionRing B') (Submonoid.powers (g' * v))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hg0 hv0)) :=
    fun y => Subalgebra.algebraMap_mem _ y
  have hginv : (algebraMap B' (FractionRing B') g')⁻¹ ∈
      Localization.subalgebra (FractionRing B') (Submonoid.powers (g' * v))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hg0 hv0)) := by
    rw [q16oim_mem (mul_ne_zero hg0 hv0)]
    exact ⟨v, 1, by rw [pow_one, map_mul]; field_simp⟩
  have hvinv : (algebraMap B' (FractionRing B') v)⁻¹ ∈
      Localization.subalgebra (FractionRing B') (Submonoid.powers (g' * v))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hg0 hv0)) := by
    rw [q16oim_mem (mul_ne_zero hg0 hv0)]
    exact ⟨g', 1, by rw [pow_one, map_mul]; field_simp⟩
  have hehinv : (e (algebraMap B (FractionRing B) h))⁻¹ ∈
      Localization.subalgebra (FractionRing B') (Submonoid.powers (g' * v))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hg0 hv0)) := by
    have heh : e (algebraMap B (FractionRing B) h) =
        algebraMap B' (FractionRing B') v / algebraMap B' (FractionRing B') g' ^ l := by
      rw [eq_div_iff (pow_ne_zero _ hg'K), hv]
    rw [heh, inv_div, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hB' g') l) hvinv
  have heu : e (algebraMap B (FractionRing B) u) =
      algebraMap B' (FractionRing B') g' * e (algebraMap B (FractionRing B) h) ^ k := by
    rw [← hu, map_mul, map_pow, AlgEquiv.apply_symm_apply]
  have heuinv : (e (algebraMap B (FractionRing B) u))⁻¹ ∈
      Localization.subalgebra (FractionRing B') (Submonoid.powers (g' * v))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hg0 hv0)) := by
    rw [heu, mul_inv, ← inv_pow]
    exact Subalgebra.mul_mem _ hginv (Subalgebra.pow_mem _ hehinv k)
  have hea : ∀ a : B, e (algebraMap B (FractionRing B) a) ∈
      Localization.subalgebra (FractionRing B') (Submonoid.powers (g' * v))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hg0 hv0)) := by
    intro a
    obtain ⟨c, m, hc⟩ := hg' a
    have hrw : e (algebraMap B (FractionRing B) a) =
        algebraMap B' (FractionRing B') c * ((algebraMap B' (FractionRing B') g')⁻¹) ^ m := by
      rw [← hc, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg'K), mul_one]
    rw [hrw]
    exact Subalgebra.mul_mem _ (hB' c) (Subalgebra.pow_mem _ hginv m)
  obtain ⟨a, n, rfl⟩ := (q16oim_mem (mul_ne_zero hh0 hu0) z).mp hz
  rw [map_div₀, map_pow, map_mul, map_mul, div_eq_mul_inv, ← inv_pow, mul_inv]
  exact Subalgebra.mul_mem _ (hea a) (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ hehinv heuinv) n)

/-- Finitely generated domains with isomorphic fraction fields have isomorphic localizations -/
theorem _root_.solution
    {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B'] [IsDomain B] [IsDomain B']
    [Algebra A B] [Algebra A B'] [Algebra.FiniteType A B] [Algebra.FiniteType A B']
    (e : FractionRing B ≃ₐ[A] FractionRing B') :
    ∃ (b : B) (b' : B'), b ≠ 0 ∧ b' ≠ 0 ∧
      Nonempty (Localization.Away b ≃ₐ[A] Localization.Away b') := by
  obtain ⟨g', hg0, hg'⟩ := q16oim_common_denom (A := A)
    ((e : FractionRing B →ₐ[A] FractionRing B').comp (IsScalarTower.toAlgHom A B (FractionRing B)))
  obtain ⟨h, hh0, hh⟩ := q16oim_common_denom (A := A)
    ((e.symm : FractionRing B' →ₐ[A] FractionRing B).comp
      (IsScalarTower.toAlgHom A B' (FractionRing B')))
  have hg'' : ∀ x : B, ∃ (c : B') (n : ℕ),
      e (algebraMap B (FractionRing B) x) * algebraMap B' (FractionRing B') g' ^ n =
        algebraMap B' (FractionRing B') c := hg'
  have hh'' : ∀ x : B', ∃ (c : B) (n : ℕ),
      e.symm (algebraMap B' (FractionRing B') x) * algebraMap B (FractionRing B) h ^ n =
        algebraMap B (FractionRing B) c := hh
  have hg'K : algebraMap B' (FractionRing B') g' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B' (FractionRing B'))).mpr hg0
  have hhK : algebraMap B (FractionRing B) h ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).mpr hh0
  obtain ⟨u, k, hu⟩ := hh'' g'
  obtain ⟨v, l, hv⟩ := hg'' h
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hu
    rcases hu with hu | hu
    · exact hg'K ((map_eq_zero_iff _ e.symm.injective).mp hu)
    · exact hhK (pow_eq_zero_iff'.mp hu).1
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hv
    rcases hv with hv | hv
    · exact hhK ((map_eq_zero_iff _ e.injective).mp hv)
    · exact hg'K (pow_eq_zero_iff'.mp hv).1
  have hmap1 := q16oim_map_mem e h u g' v hh0 hu0 hg0 hv0 k l hu hv hg''
  have hmap2 := q16oim_map_mem e.symm g' v h u hg0 hv0 hh0 hu0 l k (by simpa using hv) hu hh''
  have heq : ((Localization.subalgebra (FractionRing B) (Submonoid.powers (h * u))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hh0 hu0))).restrictScalars A).map
        (e : FractionRing B →ₐ[A] FractionRing B') =
      (Localization.subalgebra (FractionRing B') (Submonoid.powers (g' * v))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hg0 hv0))).restrictScalars A := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hmap1 z hz
    · intro hw
      exact ⟨e.symm w, hmap2 w hw, by simp⟩
  refine ⟨h * u, g' * v, mul_ne_zero hh0 hu0, mul_ne_zero hg0 hv0, ⟨?_⟩⟩
  exact ((IsLocalization.algEquiv (Submonoid.powers (h * u)) (Localization.Away (h * u))
      (Localization.subalgebra (FractionRing B) (Submonoid.powers (h * u))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hh0 hu0)))).restrictScalars A).trans
    ((e.subalgebraMap _).trans ((Subalgebra.equivOfEq _ _ heq).trans
      ((IsLocalization.algEquiv (Submonoid.powers (g' * v)) (Localization.Away (g' * v))
        (Localization.subalgebra (FractionRing B') (Submonoid.powers (g' * v))
          (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hg0 hv0)))).symm.restrictScalars A)))

end
