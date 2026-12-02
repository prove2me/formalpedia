-- Prove2me | solution 1 for HKOT23.TraceMoments.operator_norm_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:13.038157+00:00
-- url     : https://prove2.me/submissions/67584da7-e4b2-4b1f-a96e-5dc112edc8eb

import Mathlib
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.TraceMoments
end HKOT23.TraceMoments
open HKOT23.TraceMoments
theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) : norm A=‖hA.eigenvalues‖ := by
  change ‖A‖=‖hA.eigenvalues‖
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Complex.norm_real] using norm_le_pi_norm hA.eigenvalues i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Complex.norm_real] using
      norm_le_pi_norm (fun i => (hA.eigenvalues i : ℂ)) i
