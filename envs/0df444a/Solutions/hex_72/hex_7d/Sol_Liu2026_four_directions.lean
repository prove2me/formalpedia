-- Prove2me | solution 1 for Liu2026.four_directions
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:44:19.110487+00:00
-- url     : https://prove2.me/submissions/6e214dec-f19e-4fa5-b6d9-e1e6865fa4eb

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem ct2 (a b c d : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      !![(starRingEnd ℂ) a, (starRingEnd ℂ) c; (starRingEnd ℂ) b, (starRingEnd ℂ) d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem smul2 (r a b c d : ℂ) :
    r • (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![r * a, r * b; r * c, r * d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem add2 (a b c d e f g h : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) + !![e, f; g, h] =
      !![a + e, b + f; c + g, d + h] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem eq2 {a b c d e f g h : ℂ} (h1 : a = e) (h2 : b = f) (h3 : c = g) (h4 : d = h) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![e, f; g, h] := by
  subst h1 h2 h3 h4; rfl

theorem U4_0 : U4 0 = !![1, 0; 0, 1] := by simp [U4, Matrix.one_fin_two]
theorem U4_1 : U4 1 = !![0, Complex.I; Complex.I, 0] := by
  simp [U4, σ1]
theorem U4_2 : U4 2 = !![0, 1; -1, 0] := by
  simp [U4, σ2]
theorem U4_3 : U4 3 = !![Complex.I, 0; 0, -Complex.I] := by
  simp [U4, σ3]


theorem pauli_avg (K : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ u, U4 u * K * (U4 u)ᴴ = (2 * K.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      K + σ1 * K * σ1 + σ2 * K * σ2 + σ3 * K * σ3 =
        (2 * K.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.eta_fin_two K]
  constructor
  · simp only [Fin.sum_univ_four, U4_0, U4_1, U4_2, U4_3, ct2, mul_fin_two, add2,
      Matrix.one_fin_two, smul2, trace_fin_two_of, map_zero, map_one, map_neg, Complex.conj_I]
    apply eq2 <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  · simp only [σ1, σ2, σ3, mul_fin_two, add2, Matrix.one_fin_two, smul2, trace_fin_two_of]
    apply eq2 <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem four_directions_arch (k : ℕ) (K : Matrix (Fin 2) (Fin 2) ℂ) (ht : K.trace = 0)
    (D : Matrix (Fin k) (Fin k) ℂ) (w : Matrix (Fin k) (Fin 2) ℂ) :
    ∑ u, (K * (w * U4 u)ᴴ * D * (w * U4 u)).trace = 0 := by
  have key : ∀ u, (K * (w * U4 u)ᴴ * D * (w * U4 u)).trace =
      ((U4 u * K * (U4 u)ᴴ) * (wᴴ * D * w)).trace := by
    intro u
    rw [conjTranspose_mul]
    calc (K * ((U4 u)ᴴ * wᴴ) * D * (w * U4 u)).trace
        = ((K * (U4 u)ᴴ) * (wᴴ * D * w * U4 u)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((wᴴ * D * w * U4 u) * (K * (U4 u)ᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = ((wᴴ * D * w) * (U4 u * K * (U4 u)ᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((U4 u * K * (U4 u)ᴴ) * (wᴴ * D * w)).trace := Matrix.trace_mul_comm _ _
  simp only [key]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, (pauli_avg K).1, ht]
  simp

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (k : ℕ) (K : Matrix (Fin 2) (Fin 2) ℂ) (ht : K.trace = 0)
    (D : Matrix (Fin k) (Fin k) ℂ) (w : Matrix (Fin k) (Fin 2) ℂ) :
    ∑ u, (K * (w * U4 u)ᴴ * D * (w * U4 u)).trace = 0 := by
  apply Liu2026.four_directions_arch <;> assumption
