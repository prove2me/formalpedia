-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.psd_opnorm_eq_top_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:06:02.23041+00:00
-- url     : https://prove2.me/submissions/54f17efe-c4d1-404b-b86c-4c5494393b6a

import Mathlib
import Theorems.hex_80.hex_a5.Thm_QuantumOnePCA369_PauliPCA_hermitian_opnorm_eq_max_abs_eigenvalue
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.OPaux
open QuantumOnePCA369.PauliPCA
theorem opnorm_psd {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hpsd : A.PosSemidef)
    (h0 : 0 < Fintype.card n) : ‖A‖ = hpsd.isHermitian.eigenvalues₀ ⟨0, h0⟩ := by
  have : Nonempty n := Fintype.card_pos_iff.1 h0
  obtain ⟨hle, i, hi⟩ := hermitian_opnorm_eq_max_abs_eigenvalue A hpsd.isHermitian
  have hnn : ∀ j, 0 ≤ hpsd.isHermitian.eigenvalues₀ j := by
    intro j
    have h := hpsd.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) j)
    simpa [Matrix.IsHermitian.eigenvalues] using h
  have hmono : hpsd.isHermitian.eigenvalues₀ i ≤ hpsd.isHermitian.eigenvalues₀ ⟨0, h0⟩ :=
    hpsd.isHermitian.eigenvalues₀_antitone (Fin.le_def.2 (Nat.zero_le _))
  apply le_antisymm
  · rw [hi, abs_of_nonneg (hnn i)]; exact hmono
  · have := hle ⟨0, h0⟩
    rwa [abs_of_nonneg (hnn _)] at this
end QuantumOnePCA369.PauliPCA.OPaux
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef) (h0 : 0 < Fintype.card n), ‖A‖ = hA.isHermitian.eigenvalues₀ ⟨0, h0⟩ := by
  intro n _ _ A hA h0
  exact QuantumOnePCA369.PauliPCA.OPaux.opnorm_psd A hA h0
