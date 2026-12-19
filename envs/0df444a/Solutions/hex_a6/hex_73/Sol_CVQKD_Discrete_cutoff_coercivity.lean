-- Prove2me | solution 1 for CVQKD.Discrete.cutoff_coercivity
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:48:32.377315+00:00
-- url     : https://prove2.me/submissions/a6197346-920b-492d-9119-47d109bcd306

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra
import Definitions.hex_89.hex_c8.Def_CVQKD_Invariant_PolynomialGeneration
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_63.hex_67.Thm_CVQKD_Operator_finiteEnergyOperatorDomination
import Theorems.hex_13.hex_3a.Thm_CVQKD_Operator_truncatedOperator_diagonal

noncomputable section

/-! Exact synthesis of the canonical vector via the inverse of the finite
cutoff restriction of the full coherent mixture. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
open CVQKD.Invariant CVQKD.TraceClass
variable {n K : ℕ} {η : ℝ}

theorem solution (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    {v : PhysicalSpace n} (hv : v ∈ pairCutoff n K) :
    (1 - errorBound n K η) * ‖v‖ ^ 2 ≤ (inner ℂ v (truncatedOperator n η v)).re := by
  have h := ((finiteEnergyOperatorDomination n hn K h0 h1).2 v).2
  rw [pairCutoffProjection, (pairCutoff n K).starProjection_eq_self_iff.mpr hv] at h
  rw [truncatedOperator_diagonal n (by omega) h1]
  simpa only [norm_inner_symm v] using h
