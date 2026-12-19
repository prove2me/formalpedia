-- Prove2me | solution 1 for MeloHernandez2026.cor_identity
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:32:24.718831+00:00
-- url     : https://prove2.me/submissions/8deeb953-8c3e-46de-a523-e964f77193ae

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

open MonoidAlgebra MeloHernandez2026

theorem solution {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x) :
    (1 - x.coeff 1) * x.coeff 1 =
      ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g * x.coeff g⁻¹ := by
  have key : (x * x).coeff 1 = ∑ g, x.coeff g * x.coeff g⁻¹ := by
    rw [coeff_mul_antidiag x x 1 (Finset.univ.image fun g => (g, g⁻¹))]
    · rw [Finset.sum_image]
      intro a _ b _ h
      simpa using congrArg Prod.fst h
    · intro p
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨g, rfl⟩; simp
      · intro h
        exact ⟨p.1, by ext <;> simp [eq_inv_of_mul_eq_one_right h]⟩
  rw [hx] at key
  have split : ∑ g, x.coeff g * x.coeff g⁻¹ =
      ∑ g, (if (g ∈ H ∧ g ≠ 1) then x.coeff g * x.coeff g⁻¹ else 0) +
      ∑ g, (if g = 1 then x.coeff g * x.coeff g⁻¹ else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h1 : g = 1
    · subst h1; simp
    · by_cases hH : g ∈ H
      · simp [h1, hH]
      · simp [h1, hH, hsupp g hH]
  rw [split, Finset.sum_ite_eq', ← Finset.sum_filter] at key
  simp only [Finset.mem_univ, if_true, inv_one] at key
  linear_combination key
