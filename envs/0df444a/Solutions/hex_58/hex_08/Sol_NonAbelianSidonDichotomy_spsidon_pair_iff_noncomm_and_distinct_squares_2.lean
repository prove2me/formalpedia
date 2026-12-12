-- Prove2me | solution 2 for NonAbelianSidonDichotomy.spsidon_pair_iff_noncomm_and_distinct_squares
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:01:01.07924+00:00
-- url     : https://prove2.me/submissions/85f9f898-fe93-4eb0-9ba1-133d122c893a

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_13.hex_15.Thm_NonAbelianSidonDichotomy_mul_right_cancel

open NonAbelianSidonDichotomy

theorem solution {G : Type} (Gops : GroupOps G)
    (x y : G) (hxy : x ≠ y) :
    IsSPSidon Gops (fun g => g = x ∨ g = y) ↔
      (Gops.mul x y ≠ Gops.mul y x ∧ Gops.mul x x ≠ Gops.mul y y) := by
  constructor
  · intro hSP
    refine ⟨?_, ?_⟩
    · intro hcomm
      have hres := hSP x y y x (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hcomm
      exact hxy hres.1
    · intro hsq
      have hres := hSP x x y y (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hsq
      exact hxy hres.1
  · rintro ⟨hnc, hsq⟩ a b c d ha hb hc hd heq
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hxy (mul_left_cancel Gops heq))
    · exact False.elim (hxy (mul_right_cancel Gops heq))
    · exact False.elim (hsq heq)
    · exact False.elim (hxy (mul_left_cancel Gops heq).symm)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hnc heq)
    · exact False.elim (hxy (mul_right_cancel Gops heq))
    · exact False.elim (hxy (mul_right_cancel Gops heq).symm)
    · exact False.elim (hnc heq.symm)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hxy (mul_left_cancel Gops heq))
    · exact False.elim (hsq heq.symm)
    · exact False.elim (hxy (mul_right_cancel Gops heq).symm)
    · exact False.elim (hxy (mul_left_cancel Gops heq).symm)
    · exact ⟨rfl, rfl⟩
