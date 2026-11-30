-- Prove2me | solution 1 for FourBlockIP.FPT.Supplement.block_dimensions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:55:10.347059+00:00
-- url     : https://prove2.me/submissions/7f748ae8-5985-4f67-9743-f06d5fa7744e

import Mathlib

open Finset

theorem FourBlockIP.FPT.Supplement.BDAux.card_mem_sets (k : ℕ) (v : Fin k) :
    ((univ : Finset (Finset (Fin k))).filter (fun T => v ∈ T)).card = 2 ^ (k - 1) := by
  have h : ((univ : Finset (Finset (Fin k))).filter (fun T => v ∈ T)) =
      ((univ.erase v).powerset).image (insert v) := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro hv
      refine ⟨T.erase v, fun x hx => ?_, insert_erase hv⟩
      simp only [mem_erase] at hx ⊢; exact ⟨hx.1, mem_univ _⟩
    · rintro ⟨S, _, rfl⟩; exact mem_insert_self _ _
  rw [h, card_image_of_injOn, card_powerset, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]
  intro S hS S' hS' e
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS hS'
  have h1 : v ∉ S := fun hv => by simpa using hS hv
  have h2 : v ∉ S' := fun hv => by simpa using hS' hv
  simpa [erase_insert h1, erase_insert h2] using congrArg (fun X => X.erase v) e

theorem FourBlockIP.FPT.Supplement.BDAux.pairs (k : ℕ) :
    ((univ : Finset (Finset (Fin k) × Fin k)).filter (fun Tv => Tv.2 ∈ Tv.1)).card =
      k * 2 ^ (k - 1) := by
  rw [card_filter, Fintype.sum_prod_type_right]
  simp only [← card_filter, FourBlockIP.FPT.Supplement.BDAux.card_mem_sets, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

open Finset in
theorem solution (k : ℕ) :
    ((univ : Finset (Finset (Fin k) × Fin k)).filter (fun Tv => Tv.2 ∈ Tv.1)).card + k =
        k * 2 ^ (k - 1) + k ∧
      (univ : Finset (Finset (Fin k))).card + k = 2 ^ k + k := by
  refine ⟨by rw [FourBlockIP.FPT.Supplement.BDAux.pairs], ?_⟩
  simp [Finset.card_univ, Fintype.card_finset]
