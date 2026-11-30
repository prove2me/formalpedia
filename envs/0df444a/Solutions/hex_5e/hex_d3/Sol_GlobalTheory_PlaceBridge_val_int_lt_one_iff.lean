-- Prove2me | solution 1 for GlobalTheory.PlaceBridge.val_int_lt_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:31:20.133046+00:00
-- url     : https://prove2.me/submissions/90838f88-8e3c-46c0-86a5-db9e69ab06d4

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PlaceBridge
namespace GlobalTheory.PlaceBridge
theorem _root_.solution {Ω : Type} [Field Ω] (B : ValuationSubring Ω) {l : ℕ} (hl : l.Prime)
    (h : B.valuation (l : Ω) < 1) (n : ℤ) : B.valuation (n : Ω) < 1 ↔ (l : ℤ) ∣ n := by
  have hint : ∀ m : ℤ, B.valuation (m : Ω) ≤ 1 := fun m =>
    (B.valuation_le_one_iff _).2 (intCast_mem B m)
  constructor
  · intro hn
    by_contra hd
    have hc : IsCoprime (l : ℤ) n :=
      ((Nat.prime_iff_prime_int.mp hl).irreducible.coprime_iff_not_dvd).2 hd
    obtain ⟨a, b, hab⟩ := hc
    have h1 : (a : Ω) * (l : Ω) + (b : Ω) * (n : Ω) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Ω) hab
    have h2 : B.valuation ((a : Ω) * (l : Ω) + (b : Ω) * (n : Ω)) < 1 := by
      apply Valuation.map_add_lt
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) h
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) hn
    rw [h1, map_one] at h2
    exact lt_irrefl _ h2
  · rintro ⟨m, rfl⟩
    push_cast
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint m)) h
end GlobalTheory.PlaceBridge
