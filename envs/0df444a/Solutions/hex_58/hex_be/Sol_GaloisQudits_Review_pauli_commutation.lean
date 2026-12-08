-- Prove2me | solution 1 for GaloisQudits.Review.pauli_commutation
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T13:52:48.451277+00:00
-- url     : https://prove2.me/submissions/586b0fac-50a0-4e34-848f-9fe7e6b89275

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace
import Definitions.hex_c1.hex_7c.Def_GaloisQudits_Review_Pauli

namespace GaloisQudits.Review

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

omit [Fintype F] [DecidableEq F] in
lemma gq_add_self (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) F) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  rw [← two_mul, h2, zero_mul]

omit [Fintype F] [DecidableEq F] in
lemma gq_chi_add (x y : F) : chi F (x + y) = chi F x * chi F y := by
  simp only [chi, map_add]
  generalize tr F x = a
  generalize tr F y = b
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> simp [h11, h10]

theorem gq_pauli_commutation {ι : Type} [Fintype ι] [DecidableEq ι] (β γ : ι → F) :
    pauliX β * pauliZ γ * pauliX β * pauliZ γ = chi F (β ⬝ᵥ γ) • (1 : Matrix (ι → F) (ι → F) ℂ) := by
  ext a b
  have hXZ : ∀ c, (pauliX β * pauliZ γ) a c = (if a = c + β then 1 else 0) * chi F (γ ⬝ᵥ c) := by
    intro c
    simp [pauliX, pauliZ, Matrix.mul_diagonal]
  have hXZX : (pauliX β * pauliZ γ * pauliX β) a b = (pauliX β * pauliZ γ) a (b + β) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (b + β)]
    · simp [pauliX]
    · intro k _ hk; simp [pauliX, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · have hbb : β + β = 0 := by ext i; exact gq_add_self _
    rw [hXZX, hXZ, add_assoc, hbb, add_zero]
    simp only [pauliZ, Matrix.diagonal_apply_eq]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h
    · rw [dotProduct_add, gq_chi_add, dotProduct_comm γ β]
      ring_nf
      have hsq : chi F (γ ⬝ᵥ b) ^ 2 = 1 := by
        unfold chi; split_ifs <;> norm_num
      rw [hsq]; ring
    · simp
  · intro k _ hk
    simp only [pauliZ]
    rw [Matrix.diagonal_apply_ne _ hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end GaloisQudits.Review

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (β γ : ι → F) :
    GaloisQudits.Review.pauliX β * GaloisQudits.Review.pauliZ γ * GaloisQudits.Review.pauliX β *
      GaloisQudits.Review.pauliZ γ =
      GaloisQudits.Review.chi F (β ⬝ᵥ γ) • (1 : Matrix (ι → F) (ι → F) ℂ) :=
  GaloisQudits.Review.gq_pauli_commutation β γ
