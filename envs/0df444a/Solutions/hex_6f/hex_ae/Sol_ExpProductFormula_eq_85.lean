-- Prove2me | solution 1 for ExpProductFormula.eq_85
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:57.952498+00:00
-- url     : https://prove2.me/submissions/e26ff9aa-2957-4629-bf20-dc5399008e70

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

open ExpProductFormula

theorem solution {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸] :
    (∀ (A : 𝔸) (n : ℕ), ad 𝕜 (A ^ n) = lmul 𝕜 A ^ n - (lmul 𝕜 A - ad 𝕜 A) ^ n) ∧
    ∀ u : 𝔸ˣ,
      ((lmulUnit 𝕜 u : (𝔸 →L[𝕜] 𝔸)ˣ) : 𝔸 →L[𝕜] 𝔸) = lmul 𝕜 (u : 𝔸) ∧
      ((rmulUnit 𝕜 u : (𝔸 →L[𝕜] 𝔸)ˣ) : 𝔸 →L[𝕜] 𝔸) = lmul 𝕜 (u : 𝔸) - ad 𝕜 (u : 𝔸) ∧
      ∀ n : ℤ, ad 𝕜 ((u ^ n : 𝔸ˣ) : 𝔸) =
        ((lmulUnit 𝕜 u ^ n : (𝔸 →L[𝕜] 𝔸)ˣ) : 𝔸 →L[𝕜] 𝔸) -
          ((rmulUnit 𝕜 u ^ n : (𝔸 →L[𝕜] 𝔸)ˣ) : 𝔸 →L[𝕜] 𝔸) := by
  have hpow (A : 𝔸) (n : ℕ) :
      lmul 𝕜 (A ^ n) = lmul 𝕜 A ^ n ∧ rmul 𝕜 (A ^ n) = rmul 𝕜 A ^ n := by
    induction n with
    | zero => constructor <;> ext X <;> simp [lmul, rmul]
    | succ n ih =>
      rw [pow_succ, pow_succ, pow_succ', ← ih.1, ← ih.2]
      constructor <;> ext X <;> simp [lmul, rmul, mul_assoc]
  have hnat (A : 𝔸) (n : ℕ) : ad 𝕜 (A ^ n) = lmul 𝕜 A ^ n - rmul 𝕜 A ^ n := by
    rw [ad, (hpow A n).1, (hpow A n).2]
  have hr (A : 𝔸) : lmul 𝕜 A - ad 𝕜 A = rmul 𝕜 A := sub_sub_cancel _ _
  constructor
  · intro A n
    rw [hr, hnat]
  · intro u
    refine ⟨rfl, (hr _).symm, ?_⟩
    intro n
    cases n with
    | ofNat m =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
      exact hnat (u : 𝔸) m
    | negSucc m =>
      simp only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
      exact hnat ((u⁻¹ : 𝔸ˣ) : 𝔸) (m + 1)
