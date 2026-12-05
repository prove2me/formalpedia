-- Prove2me | solution 1 for WeilConjectures.Etale.exists_generator_of_prime_over_ne_map_C
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:00.005284+00:00
-- url     : https://prove2.me/submissions/eea014a5-665e-41dd-ad01-ef200e9ebd56

import Mathlib
import Theorems.hex_5a.hex_98.Thm_WeilConjectures_Etale_exists_C_mul_mem_of_map_mem_span
import Theorems.hex_7f.hex_ba.Thm_WeilConjectures_Etale_isPrime_map_residueField_of_comap_C
import Theorems.hex_9b.hex_d4.Thm_WeilConjectures_Etale_mem_map_C_of_map_residueField_eq_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_generator_of_prime_over_ne_map_C`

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

/-- Primes of $R[X]$ over $\mathfrak p$ other than $\mathfrak pR[X]$ -/
theorem _root_.solution (p : Ideal R) [p.IsPrime] (q : Ideal R[X])
    [q.IsPrime] (hq : q.comap C = p) (hne : q ≠ p.map C) :
    ∃ g ∈ q, (∀ f ∈ q, ∃ s : R, s ∉ p ∧ C s * f ∈ p.map C ⊔ Ideal.span {g}) ∧
      ∀ (q' : Ideal R[X]) [q'.IsPrime], q ≤ q' → q'.comap C = p → q' = q := by
  obtain ⟨g, hgq, hg⟩ := Ideal.exists_mem_span_singleton_map_residueField_eq p q
  have hpq : p.map C ≤ q := Ideal.map_le_iff_le_comap.mpr hq.ge
  have hmem : ∀ f ∈ q, f.map (algebraMap R p.ResidueField) ∈
      Ideal.span {g.map (algebraMap R p.ResidueField)} := by
    intro f hf
    rw [hg]
    exact Ideal.mem_map_of_mem (mapRingHom (algebraMap R p.ResidueField)) hf
  refine ⟨g, hgq, fun f hf ↦ exists_C_mul_mem_of_map_mem_span p g f (hmem f hf), ?_⟩
  intro q' _ hle hq'
  refine le_antisymm (fun f hf ↦ ?_) hle
  haveI hP := isPrime_map_residueField_of_comap_C p q hq
  haveI hP' := isPrime_map_residueField_of_comap_C p q' hq'
  have hbot : q.map (mapRingHom (algebraMap R p.ResidueField)) ≠ ⊥ := by
    intro h0
    apply hne
    refine le_antisymm (fun f hf ↦ ?_) hpq
    have : (mapRingHom (algebraMap R p.ResidueField)) f ∈
        q.map (mapRingHom (algebraMap R p.ResidueField)) := Ideal.mem_map_of_mem _ hf
    rw [h0, Ideal.mem_bot] at this
    exact mem_map_C_of_map_residueField_eq_zero p this
  haveI hmax : (q.map (mapRingHom (algebraMap R p.ResidueField))).IsMaximal :=
    hP.isMaximal hbot
  have heq : q.map (mapRingHom (algebraMap R p.ResidueField)) =
      q'.map (mapRingHom (algebraMap R p.ResidueField)) :=
    hmax.eq_of_le hP'.ne_top (Ideal.map_mono hle)
  have hf' : f.map (algebraMap R p.ResidueField) ∈
      Ideal.span {g.map (algebraMap R p.ResidueField)} := by
    rw [hg, heq]
    exact Ideal.mem_map_of_mem (mapRingHom (algebraMap R p.ResidueField)) hf
  obtain ⟨s, hs, hsf⟩ := exists_C_mul_mem_of_map_mem_span p g f hf'
  have hsq : C s * f ∈ q :=
    (sup_le hpq ((Ideal.span_singleton_le_iff_mem _).mpr hgq)) hsf
  have hCs : C s ∉ q := fun h ↦ hs (hq ▸ h)
  exact (Ideal.IsPrime.mem_or_mem inferInstance hsq).resolve_left hCs

end WeilConjectures.Etale
end

end
