-- Prove2me | solution 1 for QSampVerif.lemma_3_19
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-02T17:12:50.410943+00:00
-- url     : https://prove2.me/submissions/1bbddb08-37b0-4fb4-9050-8e3794583ba0

import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates

set_option autoImplicit false

open QAlgorithms
open scoped Matrix Kronecker

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  have univ_eq : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [univ_eq, Finset.sum_pair (by decide)]

private lemma character_average (u v : ZMod 2) :
    (1 / 4 : ℂ) * (∑ r : ZMod 2, ∑ x : ZMod 2, (-1 : ℂ) ^ (r * u + x * v).val) =
      if u = 0 ∧ v = 0 then 1 else 0 := by
  simp only [sum_zmod_two, zero_mul, one_mul, zero_add, add_zero]
  have zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases zero_or_one u with rfl | rfl <;> rcases zero_or_one v with rfl | rfl <;>
    norm_num [show (2 : ZMod 2).val = 0 by decide, ZMod.val_one]

private lemma character_average_labels (p q : ZMod 2 × ZMod 2) :
    (1 / 4 : ℂ) * (∑ key : ZMod 2 × ZMod 2,
      (-1 : ℂ) ^ (key.1 * (p.1 + q.1) + key.2 * (p.2 + q.2)).val) =
      if p = q then 1 else 0 := by
  rw [Fintype.sum_prod_type, character_average]
  simp [CharTwo.add_eq_zero, Prod.ext_iff]

theorem solution {κ κ' κ₁ κ₂ : Type*} [Fintype κ] [Fintype κ'] [Fintype κ₁] [Fintype κ₂]
    (ρ : Matrix (Bool × κ) (Bool × κ') ℂ) (B : ZMod 2 → ZMod 2 → Matrix κ₁ κ ℂ)
    (C : ZMod 2 → ZMod 2 → Matrix κ₂ κ' ℂ) :
    (1 / 4 : ℂ) • ∑ r : ZMod 2, ∑ x : ZMod 2, ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ a' : ZMod 2,
      ∑ b' : ZMod 2, ((-1 : ℂ) ^ (r * (a + a') + x * (b + b')).val) •
        (((pauliX ^ a.val * pauliZ ^ b.val) ⊗ₖ B a b) * ρ *
          ((pauliX ^ a'.val * pauliZ ^ b'.val) ⊗ₖ C a' b')ᴴ) =
    ∑ a : ZMod 2, ∑ b : ZMod 2,
      ((pauliX ^ a.val * pauliZ ^ b.val) ⊗ₖ B a b) * ρ *
        ((pauliX ^ a.val * pauliZ ^ b.val) ⊗ₖ C a b)ᴴ := by
  let term (p q : ZMod 2 × ZMod 2) : Matrix (Bool × κ₁) (Bool × κ₂) ℂ :=
    ((pauliX ^ p.1.val * pauliZ ^ p.2.val) ⊗ₖ B p.1 p.2) * ρ *
      ((pauliX ^ q.1.val * pauliZ ^ q.2.val) ⊗ₖ C q.1 q.2)ᴴ
  let character (key p q : ZMod 2 × ZMod 2) : ℂ :=
    (-1 : ℂ) ^ (key.1 * (p.1 + q.1) + key.2 * (p.2 + q.2)).val
  suffices (1 / 4 : ℂ) • (∑ key, ∑ labels : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
      character key labels.1 labels.2 • term labels.1 labels.2) = ∑ p, term p p by
    simpa only [Fintype.sum_prod_type, character, term] using this
  -- Average the character at each fixed pair of Pauli labels.
  rw [Finset.sum_comm, Finset.smul_sum]
  calc
    _ = ∑ labels : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
        if labels.1 = labels.2 then term labels.1 labels.2 else 0 := by
      apply Finset.sum_congr rfl
      intro labels _
      rw [← Finset.sum_smul, smul_smul]
      simp only [character, character_average_labels]
      split <;> simp
    _ = ∑ p, term p p := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_ite_eq]
