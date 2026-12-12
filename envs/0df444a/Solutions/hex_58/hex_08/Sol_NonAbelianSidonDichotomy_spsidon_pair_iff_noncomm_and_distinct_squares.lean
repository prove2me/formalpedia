-- Prove2me | solution 1 for NonAbelianSidonDichotomy.spsidon_pair_iff_noncomm_and_distinct_squares
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:00:00.799793+00:00
-- url     : https://prove2.me/submissions/ebaf0350-675a-4310-9175-a3baa0d4bdc1

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {G : Type} (Gops : GroupOps G)
    (x y : G) (hxy : x ≠ y) :
    IsSPSidon Gops (fun g => g = x ∨ g = y) ↔
      (Gops.mul x y ≠ Gops.mul y x ∧ Gops.mul x x ≠ Gops.mul y y) := by
  have mrc : ∀ {a b c : G}, Gops.mul a c = Gops.mul b c → a = b := by
    intro a b c h
    have h1 := congrArg (fun t => Gops.mul t (Gops.inv c)) h
    simp only [Gops.mul_assoc, Gops.mul_inv, Gops.mul_one] at h1
    exact h1
  constructor
  · intro h
    have H := fun a b c d (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) (hc : c = x ∨ c = y) (hd : d = x ∨ d = y) => h a b c d ha hb hc hd
    refine ⟨fun e => ?_, fun e => ?_⟩
    · exact hxy (H x y y x (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) e).1
    · exact hxy (H x x y y (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) e).1
  · rintro ⟨h1, h2⟩ a b c d ha hb hc hd e
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      rcases hd with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | exact absurd e (by assumption) | exact absurd e.symm (by assumption) | exact absurd (mul_left_cancel Gops e) (by assumption) | exact absurd (mul_left_cancel Gops e.symm) (by assumption) | exact absurd (mrc e) (by assumption) | exact absurd (mrc e.symm) (by assumption) | skip
