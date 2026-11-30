-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.compression_opnorm_le_trace
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:11:26.105138+00:00
-- url     : https://prove2.me/submissions/b58559fb-3ae7-4f48-bf78-a5b66bddc786

import Mathlib
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.NTaux
theorem psd_norm_le_trace {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (hB : B.PosSemidef) : ‖B‖ ≤ B.trace.re := by
  have hH : B.IsHermitian := hB.isHermitian
  have htr : B.trace.re = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
  have hev : ∀ i, 0 ≤ hH.eigenvalues i := hB.eigenvalues_nonneg
  have hr : 0 ≤ B.trace.re := by rw [htr]; exact Finset.sum_nonneg fun i _ => hev i
  have hB0 : 0 ≤ B := hB.nonneg
  rw [CStarAlgebra.norm_le_iff_le_algebraMap B hr hB0]
  rw [le_algebraMap_iff_spectrum_le (IsSelfAdjoint.of_nonneg hB0)]
  intro x hx
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [htr]
  exact Finset.single_le_sum (fun j _ => hev j) (Finset.mem_univ i)
theorem compression_norm_le {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (V : Matrix n k ℂ) :
    ‖Vᴴ * ρ * V‖ ≤ (ρ * (V * Vᴴ)).trace.re ∧
      ‖(Vᴴ * ρ * V) * (Vᴴ * ρ * V)‖ ≤ (ρ * (V * Vᴴ)).trace.re ^ 2 := by
  have hP : (Vᴴ * ρ * V).PosSemidef := hρ.conjTranspose_mul_mul_same V
  have h1 : ‖Vᴴ * ρ * V‖ ≤ (ρ * (V * Vᴴ)).trace.re := by
    have e : (Vᴴ * ρ * V).trace = (ρ * (V * Vᴴ)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have := psd_norm_le_trace _ hP
    rw [e] at this
    exact this
  refine ⟨h1, ?_⟩
  set B := Vᴴ * ρ * V
  set r := (ρ * (V * Vᴴ)).trace.re
  have h0 : 0 ≤ ‖B‖ := norm_nonneg _
  have hm : ‖B * B‖ ≤ ‖B‖ * ‖B‖ := norm_mul_le B B
  have hsq : ‖B‖ * ‖B‖ ≤ r * r := mul_self_le_mul_self h0 h1
  rw [sq]
  exact hm.trans hsq
end QuantumOnePCA369.PauliPCA.NTaux
theorem solution :
    ∀ {N K : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ), ρ.PosSemidef → ∀ (V : Matrix (Fin N) (Fin K) ℂ), ‖Vᴴ * ρ * V‖ ≤ (ρ * (V * Vᴴ)).trace.re ∧ ‖(Vᴴ * ρ * V) * (Vᴴ * ρ * V)‖ ≤ (ρ * (V * Vᴴ)).trace.re ^ 2 := by
  intro N K ρ hρ V
  exact QuantumOnePCA369.PauliPCA.NTaux.compression_norm_le ρ hρ V
