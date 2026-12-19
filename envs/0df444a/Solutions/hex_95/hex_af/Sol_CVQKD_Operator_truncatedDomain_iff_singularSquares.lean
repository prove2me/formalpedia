-- Prove2me | solution 1 for CVQKD.Operator.truncatedDomain_iff_singularSquares
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:09.354701+00:00
-- url     : https://prove2.me/submissions/8c41fe9e-2669-4bbc-9d9e-747774136454

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private theorem nonneg_pair_iff_sum_prod (x y : ℝ) :
    (0 ≤ x ∧ 0 ≤ y) ↔ (0 ≤ x+y ∧ 0 ≤ x*y) := by
  constructor
  · rintro ⟨hx,hy⟩; exact ⟨add_nonneg hx hy,mul_nonneg hx hy⟩
  · rintro ⟨hs,hp⟩
    rcases mul_nonneg_iff.mp hp with h | h
    · exact h
    · constructor <;> linarith [h.1,h.2]

private theorem posSemidef_two_iff_trace_det {A : ParameterMatrix} (hA : A.IsHermitian) :
    A.PosSemidef ↔ 0 ≤ A.trace.re ∧ 0 ≤ A.det.re := by
  have ht : A.trace.re = hA.eigenvalues 0+hA.eigenvalues 1 := by
    rw [hA.trace_eq_sum_eigenvalues, Fin.sum_univ_two]; simp
  have hd : A.det.re = hA.eigenvalues 0*hA.eigenvalues 1 := by
    rw [hA.det_eq_prod_eigenvalues, Fin.prod_univ_two]; norm_cast
  rw [hA.posSemidef_iff_eigenvalues_nonneg, ht, hd, ← nonneg_pair_iff_sum_prod]
  constructor
  · intro h; exact ⟨h 0,h 1⟩
  · rintro ⟨h0,h1⟩ i; fin_cases i <;> assumption

private theorem det_scalar_sub_two (η : ℂ) (B : ParameterMatrix) :
    (η • (1:ParameterMatrix)-B).det = η^2-η*B.trace+B.det := by
  simp [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.trace, Fin.sum_univ_two]
  ring

private theorem det_scalar_defect_singularSquares (η : ℝ) (A : ParameterMatrix) :
    (((η:ℂ) • (1:ParameterMatrix) - A*A.conjTranspose).det).re =
      (η-singularSquareX A)*(η-singularSquareY A) := by
  rw [det_scalar_sub_two, trace_self_mul_conjTranspose_singularSquares,
    det_self_mul_conjTranspose_singularSquares]
  norm_cast
  ring
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (η : ℝ) (A : ParameterMatrix) :
    A ∈ truncatedDomain η ↔ singularSquareX A ≤ η ∧ singularSquareY A ≤ η := by
  rw [truncatedDomain, mem_ofPred_eq,
    posSemidef_two_iff_trace_det ((Matrix.isHermitian_one.smul
      (show IsSelfAdjoint (η:ℂ) from by change star (η:ℂ) = (η:ℂ); simp)).sub
        (Matrix.isHermitian_mul_conjTranspose_self A)),
    trace_scalar_defect_singularSquares, det_scalar_defect_singularSquares,
    ← nonneg_pair_iff_sum_prod]
  exact and_congr sub_nonneg sub_nonneg
