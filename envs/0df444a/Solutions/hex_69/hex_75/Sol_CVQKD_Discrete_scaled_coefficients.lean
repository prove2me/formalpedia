-- Prove2me | solution 1 for CVQKD.Discrete.scaled_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:25.433525+00:00
-- url     : https://prove2.me/submissions/9aaaed6b-9014-403a-b54f-f9955de85993

import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_a6.hex_73.Thm_CVQKD_Discrete_cutoff_coercivity
import Theorems.hex_13.hex_3a.Thm_CVQKD_Operator_truncatedOperator_diagonal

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
open CVQKD.Invariant
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {K q : ℕ} {η : ℝ}

theorem solution (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n K η < 1) {v : PhysicalSpace n} (hv : v ∈ pairCutoff n K) :
    (∫ X, ‖expansionCoeff v X‖ ^ 2 ∂truncatedMeasure n η) ≤
      ‖truncatedOperator n η v‖^2 / (1 - errorBound n K η) := by
  have he : (∫ X, ‖expansionCoeff v X‖ ^ 2 ∂truncatedMeasure n η) =
      (inner ℂ v (truncatedOperator n η v)).re := by
    rw [truncatedOperator_diagonal n (by omega) h1]
    simp only [expansionCoeff, norm_inner_symm v]
  have hu := (Complex.re_le_norm (inner ℂ v (truncatedOperator n η v))).trans
    (norm_inner_le_norm _ _)
  rw [he]
  refine hu.trans ((le_div_iff₀ (sub_pos.mpr herr)).mpr ?_)
  by_cases hz : v = 0
  · simp [hz]
  have hb : (1 - errorBound n K η) * ‖v‖ ≤ ‖truncatedOperator n η v‖ := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    exact (le_of_eq (by ring : ‖v‖ * ((1 - errorBound n K η) * ‖v‖) =
      (1 - errorBound n K η) * ‖v‖^2)).trans ((cutoff_coercivity hn h0 h1 hv).trans hu)
  nlinarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg (truncatedOperator n η v))]
