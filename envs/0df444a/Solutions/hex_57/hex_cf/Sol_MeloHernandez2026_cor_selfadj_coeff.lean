-- Prove2me | solution 1 for MeloHernandez2026.cor_selfadj_coeff
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:34:00.644272+00:00
-- url     : https://prove2.me/submissions/d289e7b7-62f4-4604-9200-cb52a90670c0

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

open MonoidAlgebra MeloHernandez2026

theorem mh_p3_key {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x) :
    x.coeff 1 = (∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g * x.coeff g⁻¹)
      + x.coeff 1 * x.coeff 1 := by
  have key : (x * x).coeff 1 = ∑ g, x.coeff g * x.coeff g⁻¹ := by
    rw [MonoidAlgebra.coeff_mul_antidiag x x 1 (Finset.univ.image fun g => (g, g⁻¹))]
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
  exact key

theorem solution {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x) (hs : gStar x = x)
    (hidem : ∀ g ∈ H, x.coeff g * x.coeff g = x.coeff g) :
    ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g = 0 := by
  have hk := mh_p3_key H x hsupp hx
  have hinv : ∀ g, x.coeff g⁻¹ = x.coeff g := by
    intro g
    have := congrArg (fun y => y.coeff g) hs
    simpa [gStar, Finsupp.equivMapDomain_apply] using this
  have hsum : ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g * x.coeff g⁻¹ =
      ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g := by
    refine Finset.sum_congr rfl fun g hg => ?_
    simp only [Finset.mem_filter] at hg
    rw [hinv, hidem g hg.2.1]
  have h1 := hidem 1 H.one_mem
  linear_combination -hsum - hk - h1
