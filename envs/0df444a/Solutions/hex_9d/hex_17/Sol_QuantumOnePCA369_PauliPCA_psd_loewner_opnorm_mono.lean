-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.psd_loewner_opnorm_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:05:09.115136+00:00
-- url     : https://prove2.me/submissions/7dcca7af-70d0-48f8-974c-02162141f6f5

import Mathlib
import Theorems.hex_d6.hex_c7.Thm_QuantumOnePCA369_PauliPCA_eigenvalue_loewner_monotone
import Theorems.hex_8e.hex_66.Thm_QuantumOnePCA369_PauliPCA_psd_opnorm_eq_top_eigenvalue
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.LWaux
open QuantumOnePCA369.PauliPCA
theorem mono {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) (hA : A.PosSemidef)
    (hAB : (B - A).PosSemidef) : B.PosSemidef ∧ ‖A‖ ≤ ‖B‖ := by
  have hB : B.PosSemidef := by
    have := hA.add hAB
    rwa [add_sub_cancel] at this
  refine ⟨hB, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | h0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.1 h0
    have hA0 : A = 0 := Subsingleton.elim _ _
    rw [hA0, norm_zero]; exact norm_nonneg _
  · rw [psd_opnorm_eq_top_eigenvalue A hA h0, psd_opnorm_eq_top_eigenvalue B hB h0]
    exact eigenvalue_loewner_monotone A B hA.isHermitian hB.isHermitian hAB ⟨0, h0⟩
end QuantumOnePCA369.PauliPCA.LWaux
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ), A.PosSemidef → (B - A).PosSemidef → B.PosSemidef ∧ ‖A‖ ≤ ‖B‖ := by
  intro n _ _ A B hA hAB
  exact QuantumOnePCA369.PauliPCA.LWaux.mono A B hA hAB
