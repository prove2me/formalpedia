-- Prove2me | solution 1 for UnitaryProducts.Prose.subdivided_eigenvalue_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:21.599877+00:00
-- url     : https://prove2.me/submissions/11c9281a-45c2-40d2-9951-2d08c7e3a29c

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion
public import Theorems.hex_89.hex_6d.Thm_UnitaryProducts_Paper_scaled_eigenvalue
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose
open UnitaryProducts.Paper
namespace UnitaryProducts.Prose
theorem _root_.solution {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {n : ℕ} (hn : 0 < n) (p q : Fin d) :
    ∃ i j, (Separation.isHermitian_real_smul hA (n : ℝ)⁻¹).eigenvalues p -
      (Separation.isHermitian_real_smul hA (n : ℝ)⁻¹).eigenvalues q =
        (hA.eigenvalues i - hA.eigenvalues j) / n ∧
      |(Separation.isHermitian_real_smul hA (n : ℝ)⁻¹).eigenvalues p -
        (Separation.isHermitian_real_smul hA (n : ℝ)⁻¹).eigenvalues q| =
        |hA.eigenvalues i - hA.eigenvalues j| / n := by
  obtain ⟨i, hi⟩ := scaled_eigenvalue hA (n : ℝ)⁻¹ p
  obtain ⟨j, hj⟩ := scaled_eigenvalue hA (n : ℝ)⁻¹ q
  have hdiff : (Separation.isHermitian_real_smul hA (n : ℝ)⁻¹).eigenvalues p -
      (Separation.isHermitian_real_smul hA (n : ℝ)⁻¹).eigenvalues q =
      (hA.eigenvalues i - hA.eigenvalues j) / n := by
    rw [hi, hj, ← mul_sub, div_eq_mul_inv, mul_comm]
  refine ⟨i, j, hdiff, ?_⟩
  rw [hdiff, abs_div, abs_of_pos (show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr hn)]
end UnitaryProducts.Prose
