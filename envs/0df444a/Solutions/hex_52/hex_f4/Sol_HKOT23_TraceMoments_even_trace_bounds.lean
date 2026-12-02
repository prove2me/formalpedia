-- Prove2me | solution 1 for HKOT23.TraceMoments.even_trace_bounds
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:38:41.042154+00:00
-- url     : https://prove2.me/submissions/183a19f7-b084-4645-b19c-85b451ba0b62

import Mathlib
import Theorems.hex_98.hex_4f.Thm_HKOT23_TraceMoments_operator_norm_eigenvalues
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.TraceMoments

theorem trace_power_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (q : ℕ) :
    (Matrix.trace (A^q)).re=∑ i, (hA.eigenvalues i)^q := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow]
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.diagonal_pow, Matrix.trace, Function.comp_def, ← Complex.ofReal_pow]









end HKOT23.TraceMoments

end
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.TraceMoments
end HKOT23.TraceMoments
open HKOT23.TraceMoments
theorem solution {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (p : ℕ) :
    norm A^(2*p) ≤ (Matrix.trace (A^(2*p))).re ∧
      (Matrix.trace (A^(2*p))).re ≤ (n:ℝ)*norm A^(2*p) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have heven (x : ℝ) : |x|^(2*p)=x^(2*p) := by rw [pow_mul, sq_abs, ← pow_mul]
  have hpos (i : Fin n) : 0 ≤ (hA.eigenvalues i)^(2*p) := by rw [pow_mul]; positivity
  rw [HKOT23.TraceMoments.trace_power_eigenvalues A hA, HKOT23.TraceMoments.operator_norm_eigenvalues A hA]
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => |hA.eigenvalues i|) Finset.univ_nonempty
  have hmaxnorm : ‖hA.eigenvalues‖=|hA.eigenvalues i| := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      intro j
      exact hmax j (Finset.mem_univ _)
    · simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i
  constructor
  · rw [hmaxnorm,heven]
    exact Finset.single_le_sum (fun j _ => hpos j) hi
  · calc
      _ ≤ ∑ _i : Fin n, ‖hA.eigenvalues‖^(2*p) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← heven]
        exact pow_le_pow_left₀ (abs_nonneg (hA.eigenvalues j))
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues j) _
      _ = _ := by simp
