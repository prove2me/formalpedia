-- Prove2me | solution 1 for WeilConjectures.Etale.isPrime_map_residueField_of_comap_C
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:00.026771+00:00
-- url     : https://prove2.me/submissions/f628e1f8-3fe4-45e2-b3a2-da51eaceec5d

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isPrime_map_residueField_of_comap_C`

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

/-- Primes of $R[X]$ over $\mathfrak p$ give primes of $\kappa(\mathfrak p)[X]$ -/
theorem _root_.solution (p : Ideal R) [p.IsPrime] (q : Ideal R[X])
    [q.IsPrime] (hq : q.comap C = p) :
    (q.map (mapRingHom (algebraMap R p.ResidueField))).IsPrime := by
  letI := (mapRingHom (algebraMap (R ⧸ p) p.ResidueField)).toAlgebra
  haveI := Polynomial.isLocalization (nonZeroDivisors (R ⧸ p)) p.ResidueField
  have hker : RingHom.ker (mapRingHom (Ideal.Quotient.mk p)) ≤ q := by
    intro f hf
    have hfp : f ∈ p.map C := by
      rw [Ideal.mem_map_C_iff]
      intro n
      have := congrArg (fun F : (R ⧸ p)[X] ↦ F.coeff n) (RingHom.mem_ker.mp hf)
      simp only [coe_mapRingHom, coeff_map, coeff_zero] at this
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    exact (Ideal.map_le_iff_le_comap.mpr hq.ge) hfp
  have hsurj : Function.Surjective (mapRingHom (Ideal.Quotient.mk p)) :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  haveI hqbar : (q.map (mapRingHom (Ideal.Quotient.mk p))).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj hker
  have hdisj : Disjoint (((nonZeroDivisors (R ⧸ p)).map (C : (R ⧸ p) →+* (R ⧸ p)[X]) :
      Submonoid (R ⧸ p)[X]) : Set (R ⧸ p)[X])
      (q.map (mapRingHom (Ideal.Quotient.mk p)) : Set (R ⧸ p)[X]) := by
    rw [Set.disjoint_left]
    rintro _ ⟨b, hb, rfl⟩ hbq
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨f, hfq, hf⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hbq
    have h1 : f - C s ∈ RingHom.ker (mapRingHom (Ideal.Quotient.mk p)) := by
      rw [RingHom.mem_ker, map_sub, hf, coe_mapRingHom, map_C, sub_self]
    have h2 : C s ∈ q := by
      have := Ideal.sub_mem _ hfq (hker h1)
      rwa [sub_sub_cancel] at this
    have h3 : s ∈ p := hq ▸ h2
    exact (nonZeroDivisors.ne_zero hb) (Ideal.Quotient.eq_zero_iff_mem.mpr h3)
  have hprime := IsLocalization.isPrime_of_isPrime_disjoint
    ((nonZeroDivisors (R ⧸ p)).map (C : (R ⧸ p) →+* (R ⧸ p)[X])) (p.ResidueField[X])
    _ hqbar hdisj
  have hcomp : (algebraMap (R ⧸ p)[X] p.ResidueField[X]).comp (mapRingHom (Ideal.Quotient.mk p)) =
      mapRingHom (algebraMap R p.ResidueField) := by
    rw [RingHom.algebraMap_toAlgebra, mapRingHom_comp]
    exact congrArg mapRingHom (IsScalarTower.algebraMap_eq R (R ⧸ p) p.ResidueField).symm
  rw [Ideal.map_map, hcomp] at hprime
  exact hprime

end WeilConjectures.Etale
end

end
