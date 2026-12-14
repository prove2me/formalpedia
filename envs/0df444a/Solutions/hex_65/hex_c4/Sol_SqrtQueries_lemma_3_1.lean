-- Prove2me | solution 1 for SqrtQueries.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:27.533867+00:00
-- url     : https://prove2.me/submissions/a29b9fd9-1857-4e54-bc9a-edafe24d145d

import Mathlib
import Definitions.hex_e6.hex_65.Def_MagnonCode_AQEDC_omega

open Matrix MagnonCode.AQEDC
open scoped Fin.NatCast

theorem solution (N : ℕ) [NeZero N] (U V : Matrix (Fin N) (Fin N) ℂ) (φ : ℂ) (hφ : ‖φ‖ = 1)
    (u : Fin N → Fin N → ℂ) (hu : ∀ j, u j ≠ 0)
    (hU : ∀ j, U *ᵥ u j = (φ * MagnonCode.AQEDC.omega N ^ (j : ℕ)) • u j) (hV : V * V = U) (μ : Fin N → ℂ)
    (hμ : ∀ j, V *ᵥ u j = μ j • u j) :
    ∃ jstar : Fin N, μ (jstar + 1) = -MagnonCode.AQEDC.omega (2 * N) * μ jstar := by
  have hsq (j : Fin N) : μ j ^ 2 = φ * omega N ^ (j : ℕ) := by
    apply smul_left_injective ℂ (hu j)
    dsimp only
    rw [← hU j, ← hV, ← mulVec_mulVec, hμ j, mulVec_smul, hμ j, smul_smul, sq]
  have hzero : μ 0 ≠ 0 := by
    intro h
    have hφ0 : φ = 0 := by simpa [h] using (hsq 0).symm
    simp [hφ0] at hφ
  let z := omega (2 * N)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hz2 : z ^ 2 = omega N := by
    unfold z omega
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hzN : z ^ N = -1 := by
    unfold z omega
    rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
  -- Lift the cyclic indices to natural numbers, including the closing edge.
  have hcyc (k : ℕ) : μ (k : Fin N) ^ 2 = φ * omega N ^ k := by
    rw [hsq, Fin.val_natCast]
    exact congrArg (φ * ·) (pow_eq_pow_of_modEq (Nat.mod_modEq k N)
      (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one)
  by_contra h
  have hstep (k : ℕ) : μ ((k + 1 : ℕ) : Fin N) = z * μ (k : Fin N) := by
    have he : μ ((k + 1 : ℕ) : Fin N) ^ 2 = (z * μ (k : Fin N)) ^ 2 := by
      rw [mul_pow, hz2, hcyc, hcyc, pow_succ]
      ring
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right ?_
    intro hneg
    apply h
    refine ⟨(k : Fin N), ?_⟩
    rw [Nat.cast_add, Nat.cast_one, ← neg_mul] at hneg
    exact hneg
  have hwalk (k : ℕ) : μ (k : Fin N) = z ^ k * μ 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [hstep, ih, pow_succ', mul_assoc]
  have hfull := hwalk N
  rw [Fin.natCast_self, hzN] at hfull
  have : (-1 : ℂ) = 1 := mul_right_cancel₀ hzero (hfull.symm.trans (one_mul _).symm)
  norm_num at this
