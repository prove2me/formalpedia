-- Prove2me | solution 1 for WeilConjectures.Etale.isLocalization_adjoinRoot_map
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:57.472554+00:00
-- url     : https://prove2.me/submissions/ee91a76d-c3e3-4c62-82de-fac33b16f0b9

import Mathlib
import Theorems.hex_48.hex_63.Thm_WeilConjectures_Etale_adjoinRoot_map_mk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isLocalization_adjoinRoot_map`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial

namespace WeilConjectures.Etale

/-- Adjoining a root commutes with localization -/
theorem _root_.solution {R Rₘ : Type*} [CommRing R] [CommRing Rₘ] [Algebra R Rₘ]
    (M : Submonoid R) [IsLocalization M Rₘ] (p : R[X]) (hp : p.Monic)
    [Algebra (AdjoinRoot p) (AdjoinRoot (p.map (algebraMap R Rₘ)))]
    (halg : algebraMap (AdjoinRoot p) (AdjoinRoot (p.map (algebraMap R Rₘ))) =
      AdjoinRoot.map (algebraMap R Rₘ) p (p.map (algebraMap R Rₘ)) dvd_rfl) :
    IsLocalization (Algebra.algebraMapSubmonoid (AdjoinRoot p) M)
      (AdjoinRoot (p.map (algebraMap R Rₘ))) := by
  have hof : ∀ r : R, algebraMap (AdjoinRoot p) (AdjoinRoot (p.map (algebraMap R Rₘ)))
      (AdjoinRoot.of p r) = AdjoinRoot.of _ (algebraMap R Rₘ r) := fun r => by
    rw [halg, AdjoinRoot.map_of]
  refine ⟨?_, fun z => ?_, fun {x y} hxy => ?_⟩
  · rintro ⟨_, m, hm, rfl⟩
    show IsUnit (algebraMap _ _ (AdjoinRoot.of p m))
    rw [hof]
    exact (IsLocalization.map_units Rₘ ⟨m, hm⟩).map _
  · induction z using AdjoinRoot.induction_on with
    | ih q =>
      obtain ⟨b, hb⟩ := IsLocalization.integerNormalization_map_to_map M q
      refine ⟨⟨AdjoinRoot.mk p (IsLocalization.integerNormalization M q),
        ⟨AdjoinRoot.of p b, b, b.2, rfl⟩⟩, ?_⟩
      show AdjoinRoot.mk _ q * algebraMap _ _ (AdjoinRoot.of p (b : R)) =
        algebraMap _ _ (AdjoinRoot.mk p _)
      rw [hof, halg, adjoinRoot_map_mk, hb, ← AdjoinRoot.mk_C, ← map_mul, Algebra.smul_def,
        Polynomial.algebraMap_apply, mul_comm]
  · have hkey : ∀ z : AdjoinRoot p,
        algebraMap _ (AdjoinRoot (p.map (algebraMap R Rₘ))) z = 0 → ∃ m : M, (m : R) • z = 0 := by
      intro z hz
      by_cases hnt : Nontrivial Rₘ
      · have : Nontrivial R := (algebraMap R Rₘ).domain_nontrivial
        induction z using AdjoinRoot.induction_on with
        | ih q =>
          have hzr : AdjoinRoot.mk p (q %ₘ p) = AdjoinRoot.mk p q := by
            rw [AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div q p, sub_sub_cancel_left, dvd_neg]
            exact dvd_mul_right _ _
          rw [← hzr] at hz ⊢
          set r := q %ₘ p
          rw [halg, adjoinRoot_map_mk, AdjoinRoot.mk_eq_zero] at hz
          have hmon := hp.map (algebraMap R Rₘ)
          have hdeg : (r.map (algebraMap R Rₘ)).degree < (p.map (algebraMap R Rₘ)).degree :=
            (degree_map_le).trans_lt (by rw [hp.degree_map]; exact degree_modByMonic_lt q hp)
          have hr0 : r.map (algebraMap R Rₘ) = 0 := by
            rw [← modByMonic_eq_zero_iff_dvd hmon, (modByMonic_eq_self_iff hmon).2 hdeg] at hz
            exact hz
          have hc : ∀ i, ∃ m : M, (m : R) * r.coeff i = 0 := fun i => by
            have h1 : algebraMap R Rₘ (r.coeff i) = 0 := by
              rw [← coeff_map, hr0, coeff_zero]
            exact (IsLocalization.map_eq_zero_iff M Rₘ _).1 h1
          choose c hc using hc
          refine ⟨∏ i ∈ r.support, c i, ?_⟩
          rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← map_mul]
          rw [AdjoinRoot.mk_eq_zero]
          refine ⟨0, Polynomial.ext fun j => ?_⟩
          rw [mul_zero, coeff_zero, coeff_C_mul]
          by_cases hj : j ∈ r.support
          · rw [Submonoid.coe_finsetProd, ← Finset.prod_erase_mul _ _ hj, mul_assoc, hc, mul_zero]
          · rw [notMem_support_iff.1 hj, mul_zero]
      · have hsub : Subsingleton Rₘ := not_nontrivial_iff_subsingleton.1 hnt
        obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M Rₘ (1 : R)).1 (Subsingleton.elim _ _)
        refine ⟨m, ?_⟩
        rw [mul_one] at hm
        rw [hm, zero_smul]
    obtain ⟨m, hm⟩ := hkey (x - y) (by rw [map_sub, hxy, sub_self])
    refine ⟨⟨_, m, m.2, rfl⟩, ?_⟩
    rw [← sub_eq_zero, ← mul_sub, ← Algebra.smul_def]
    exact hm

end WeilConjectures.Etale

end
