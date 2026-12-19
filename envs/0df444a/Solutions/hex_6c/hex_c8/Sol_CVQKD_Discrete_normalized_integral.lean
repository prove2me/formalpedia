-- Prove2me | solution 1 for CVQKD.Discrete.normalized_integral
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:37.001528+00:00
-- url     : https://prove2.me/submissions/69f25508-36c5-4a11-a46b-bb173f220d3a

import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Theorems.hex_10.hex_5e.Thm_CVQKD_Operator_normalizingMass_pos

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
variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1
omit [CompleteSpace H]

theorem solution (b : ParameterMatrix → ℂ) (f : ParameterMatrix → H)
    (G : Set ParameterMatrix) (hg : MeasurableSet G) :
    (∫ Λ, rescaled n η b Λ • G.indicator f Λ ∂normalizedMeasure n η) =
      ∫ Λ in G, b Λ • f Λ ∂truncatedMeasure n η := by
  have ht := normalizingMass_pos n hn h0 h1
  have he (Λ : ParameterMatrix) : rescaled n η b Λ • G.indicator f Λ =
      normalizingMass n η • G.indicator (fun X => b X • f X) Λ := by
    by_cases h : Λ ∈ G
    · simp only [Set.indicator_of_mem h,rescaled,← Complex.coe_smul,mul_smul]
    · simp [h]
  simp_rw [he]
  rw [normalizedMeasure,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal ht.le,
    integral_smul,inv_smul_smul₀ ht.ne',integral_indicator hg]
