-- Prove2me | solution 1 for CVQKD.Resolution.matrixBall_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:57.280978+00:00
-- url     : https://prove2.me/submissions/215ff7f6-73ab-4d53-a040-d0398a240a16

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem phase_mul_conjTranspose (z : ℂ) (A : ParameterMatrix) :
    (z • A) * (z • A).conjTranspose = ‖z‖ ^ 2 • (A * A.conjTranspose) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  congr 1
  simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj z
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (A : ParameterMatrix) (hA : A ∈ matrixBall)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : z • A ∈ matrixBall := by
  by_cases hz0 : z = 0
  · subst z
    simpa [matrixBall] using (Matrix.PosDef.one : (1 : ParameterMatrix).PosDef)
  have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have hnonneg : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdef := (hA.smul hpos).add_posSemidef (Matrix.PosSemidef.one.smul hnonneg)
  change (1 - (z • A) * (z • A).conjTranspose).PosDef
  rw [phase_mul_conjTranspose]
  convert hdef using 1
  simp only [smul_sub, sub_smul, one_smul]
  module
