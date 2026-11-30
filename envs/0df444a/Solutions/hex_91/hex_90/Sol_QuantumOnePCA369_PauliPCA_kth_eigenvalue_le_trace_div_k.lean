-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.kth_eigenvalue_le_trace_div_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:58:06.321454+00:00
-- url     : https://prove2.me/submissions/78f5f24c-a0fd-4f25-9498-8740557bb3b3

import Mathlib
open scoped ComplexOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.KEaux
theorem kth_eigenvalue_le {d : ℕ} (ν : Matrix (Fin d) (Fin d) ℂ) (hν : ν.PosSemidef)
    (i : Fin (Fintype.card (Fin d))) :
    ((i : ℕ) + 1 : ℝ) * hν.isHermitian.eigenvalues₀ i ≤ ν.trace.re := by
  set hH := hν.isHermitian
  set f := hH.eigenvalues₀
  set e := Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin d))) (β := Fin d)
    (Fintype.card_fin _)
  have hf : ∀ j, hH.eigenvalues (e j) = f j := by
    intro j; simp [IsHermitian.eigenvalues, f, e]
  have hf0 : ∀ j, 0 ≤ f j := fun j => (hf j) ▸ hν.eigenvalues_nonneg (e j)
  have htr : ν.trace.re = ∑ j, f j := by
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun j _ => hf j
  rw [htr]
  calc ((i : ℕ) + 1 : ℝ) * f i = ∑ _j ∈ Finset.Iic i, f i := by
        rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ j ∈ Finset.Iic i, f j :=
        Finset.sum_le_sum fun j hj => hH.eigenvalues₀_antitone (Finset.mem_Iic.1 hj)
    _ ≤ ∑ j, f j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hf0 j
end QuantumOnePCA369.PauliPCA.KEaux
theorem solution :
    ∀ {d : ℕ} (ν : Matrix (Fin d) (Fin d) ℂ) (hν : ν.PosSemidef) (i : Fin (Fintype.card (Fin d))), ((i : ℕ) + 1 : ℝ) * hν.isHermitian.eigenvalues₀ i ≤ ν.trace.re := by
  intro d ν hν i
  exact QuantumOnePCA369.PauliPCA.KEaux.kth_eigenvalue_le ν hν i
