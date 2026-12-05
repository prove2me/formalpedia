-- Prove2me | solution 1 for WeilConjectures.Etale.exists_C_mul_mem_of_map_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:33.40727+00:00
-- url     : https://prove2.me/submissions/9f4c9889-ea89-4d18-99cc-1d1aae0bc2c6

import Mathlib
import Theorems.hex_9b.hex_d4.Thm_WeilConjectures_Etale_mem_map_C_of_map_residueField_eq_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_C_mul_mem_of_map_mem_span`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial

namespace WeilConjectures.Etale

variable {R : Type} [CommRing R]

/-- Lifting divisibility from $\kappa(\mathfrak p)[X]$ -/
theorem _root_.solution (p : Ideal R) [p.IsPrime] (g f : R[X])
    (hf : f.map (algebraMap R p.ResidueField) ∈
      Ideal.span {g.map (algebraMap R p.ResidueField)}) :
    ∃ s : R, s ∉ p ∧ C s * f ∈ p.map C ⊔ Ideal.span {g} := by
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton.mp hf
  obtain ⟨⟨b, hb⟩, hbH⟩ := IsLocalization.integerNormalization_map_to_map
    (nonZeroDivisors (R ⧸ p)) H
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨h, hh⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    (IsLocalization.integerNormalization (nonZeroDivisors (R ⧸ p)) H)
  have hs : s ∉ p := fun hsp ↦ by
    have h0 : Ideal.Quotient.mk p s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hsp
    exact (nonZeroDivisors.ne_zero hb) h0
  refine ⟨s, hs, ?_⟩
  have key : (C s * f - g * h).map (algebraMap R p.ResidueField) = 0 := by
    have e1 : algebraMap R p.ResidueField =
        (algebraMap (R ⧸ p) p.ResidueField).comp (Ideal.Quotient.mk p) :=
      IsScalarTower.algebraMap_eq R (R ⧸ p) p.ResidueField
    have e2 : h.map (algebraMap R p.ResidueField) =
        C (algebraMap R p.ResidueField s) * H := by
      rw [e1, ← Polynomial.map_map, hh, hbH, Algebra.smul_def, Polynomial.algebraMap_apply]
      rfl
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C, hH, e2]
    ring
  have hmem := mem_map_C_of_map_residueField_eq_zero p key
  have : C s * f = (C s * f - g * h) + g * h := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hmem)
    (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g)))

end WeilConjectures.Etale
end

end
