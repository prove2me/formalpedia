-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.projected_pauli_frame
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:27:23.206487+00:00
-- url     : https://prove2.me/submissions/5cf79f08-049e-4e95-9891-d789fd2d8dea

import Mathlib
import Theorems.hex_17.hex_03.Thm_QuantumOnePCA369_PauliPCA_pauli_completeness
namespace QuantumOnePCA369.PauliPCA.PFaux
open QuantumOnePCA369.PauliPCA
theorem projected_frame {m : ℕ} (B L R : Matrix (Bits m) (Bits m) ℂ) :
    ∑ x : Bits m, ∑ z : Bits m, (B * pauli x z).trace • (L * pauli x z * R) =
      ((2 : ℂ) ^ m) • (L * B * R) := by
  have h := pauli_completeness B
  calc ∑ x : Bits m, ∑ z : Bits m, (B * pauli x z).trace • (L * pauli x z * R)
      = L * (∑ x : Bits m, ∑ z : Bits m, (B * pauli x z).trace • pauli x z) * R := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = ((2 : ℂ) ^ m) • (L * B * R) := by
        rw [h, Matrix.mul_smul, Matrix.smul_mul]
end QuantumOnePCA369.PauliPCA.PFaux
open QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {m : ℕ} (B L R : Matrix (Bits m) (Bits m) ℂ), ∑ x : Bits m, ∑ z : Bits m, (B * pauli x z).trace • (L * pauli x z * R) = ((2 : ℂ) ^ m) • (L * B * R) := by
  intro m B L R
  exact QuantumOnePCA369.PauliPCA.PFaux.projected_frame B L R
