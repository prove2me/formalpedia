-- Prove2me | solution 1 for CVQKD.Discrete.radialContraction_spec
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:58.845207+00:00
-- url     : https://prove2.me/submissions/08aabd33-b04f-4a2a-93cf-6e7f02486bec

import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_c6.hex_ce.Def_CVQKD_Discrete_Synthesis_Contraction
import Theorems.hex_4b.hex_33.Thm_CVQKD_Discrete_radialMatrix_bound

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {K q : ℕ}

theorem solution (S : H →L[ℂ] H)
    (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H) (g : Fin K × Fin q → ℂ) :
    ‖radialContraction S g‖ ≤ 1 ∧
    (radialSize g : ℂ) • radialContraction S g = radialMatrix S g := by
  have he := radialMatrix_bound S hs g
  unfold radialContraction
  by_cases h : radialSize g = 0
  · rw [h] at he
    simp [norm_le_zero_iff.mp he]
  have hp := lt_of_le_of_ne (show 0 ≤ radialSize g from Real.sqrt_nonneg _) (Ne.symm h)
  constructor
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,← div_eq_inv_mul]
    exact (div_le_one hp).mpr he
  · exact smul_inv_smul₀ (by exact_mod_cast h : (radialSize g : ℂ) ≠ 0) _
