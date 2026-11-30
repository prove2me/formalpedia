-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.finite_places_residue_fields
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:07:40.645148+00:00
-- url     : https://prove2.me/submissions/27504de3-4878-4353-8c96-87044454ae69

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

namespace RamanujanLiftTower136.Tower.IP136
open RamanujanLiftTower136.Tower

theorem finite_index (R : Ideal OF) (hR : R ≠ ⊥) :
    Finite (OF ⧸ R) ∧ Ideal.absNorm R = Nat.card (OF ⧸ R) := by
  have h : Ideal.absNorm R = Nat.card (OF ⧸ R) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨?_, h⟩
  apply Nat.finite_of_card_ne_zero
  rw [← h, Ne, Ideal.absNorm_eq_zero_iff]; exact hR

theorem prime_iff_field (R : Ideal OF) (hR : R ≠ ⊥) : R.IsPrime ↔ IsField (OF ⧸ R) := by
  rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact ⟨fun h => h.isMaximal hR, fun h => h.isPrime⟩

theorem above_iff (R : Ideal OF) (hR : R.IsPrime) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    R.comap (Int.castRingHom OF) = Ideal.span {(ℓ : ℤ)} ↔ (ℓ : OF) ∈ R := by
  constructor
  · intro h
    have : (ℓ : ℤ) ∈ R.comap (Int.castRingHom OF) := by rw [h]; exact Ideal.mem_span_singleton_self _
    simpa using this
  · intro h
    have hmax : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hℓ).irreducible
    have hle : Ideal.span {(ℓ : ℤ)} ≤ R.comap (Int.castRingHom OF) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; simpa using h
    have hne : R.comap (Int.castRingHom OF) ≠ ⊤ := by
      intro htop
      have : (1 : ℤ) ∈ R.comap (Int.castRingHom OF) := by rw [htop]; trivial
      exact hR.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using this))
    exact (hmax.eq_of_le hne hle).symm

end RamanujanLiftTower136.Tower.IP136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ R : Ideal OF, R ≠ ⊥ → Finite (OF ⧸ R) ∧ Ideal.absNorm R = Nat.card (OF ⧸ R)) ∧
    (∀ R : Ideal OF, R ≠ ⊥ → (R.IsPrime ↔ IsField (OF ⧸ R))) ∧
    (∀ R : Ideal OF, R.IsPrime → ∀ ℓ : ℕ, ℓ.Prime →
      (R.comap (Int.castRingHom OF) = Ideal.span {(ℓ : ℤ)} ↔ (ℓ : OF) ∈ R)) :=
  ⟨fun R hR => RamanujanLiftTower136.Tower.IP136.finite_index R hR,
    fun R hR => RamanujanLiftTower136.Tower.IP136.prime_iff_field R hR,
    fun R hR ℓ hℓ => RamanujanLiftTower136.Tower.IP136.above_iff R hR ℓ hℓ⟩
