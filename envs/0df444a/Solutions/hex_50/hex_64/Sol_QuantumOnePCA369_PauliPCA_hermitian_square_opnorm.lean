-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.hermitian_square_opnorm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:44:49.752435+00:00
-- url     : https://prove2.me/submissions/c5eb9a80-23b1-421b-8f2f-caf372966fc7

import Mathlib
import Theorems.hex_c0.hex_ba.Thm_QuantumOnePCA369_PauliPCA_psd_opnorm_le_trace
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.HSaux
open QuantumOnePCA369.PauliPCA
theorem sq_norm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (hB : B.PosSemidef) :
    ‖A * A‖ = ‖A‖ ^ 2 ∧ ‖B * B‖ ≤ B.trace.re ^ 2 := by
  have hsq : ∀ M : Matrix (Fin d) (Fin d) ℂ, M.IsHermitian → ‖M * M‖ = ‖M‖ ^ 2 := by
    intro M hM
    have h := l2_opNorm_conjTranspose_mul_self M
    rw [hM.eq] at h
    rw [h, sq]
  refine ⟨hsq A hA, ?_⟩
  rw [hsq B hB.isHermitian]
  have h1 := psd_opnorm_le_trace B hB
  have h0 : 0 ≤ ‖B‖ := norm_nonneg _
  nlinarith
end QuantumOnePCA369.PauliPCA.HSaux
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ), A.IsHermitian → B.PosSemidef → ‖A * A‖ = ‖A‖ ^ 2 ∧ ‖B * B‖ ≤ B.trace.re ^ 2 := by
  intro d A B hA hB
  exact QuantumOnePCA369.PauliPCA.HSaux.sq_norm A B hA hB
