-- Prove2me | solution 1 for CVQKD.Discrete.marginal_power_sum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:21:21.969021+00:00
-- url     : https://prove2.me/submissions/87ac544d-083a-4a92-b861-54d57afce53c

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_d8.hex_d5.Def_CVQKD_Discrete_Moment_Thermal
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Theorems.hex_2d.hex_dd.Thm_CVQKD_Discrete_product_power_sum
import Theorems.hex_f9.hex_0f.Thm_CVQKD_Discrete_two_thermal_power_sum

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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (n : ℕ)
include hΛ

theorem solution {z : ℝ} (hz : 0 < z) :
    HasSum (fun i => (finiteUnconditionalWeight n Λ i)^z) (marginalPower n Λ z) :=
  product_power_sum n (unconditionalWeight_nonneg Λ hΛ)
    (two_thermal_power_sum (unconditionalFirstRatio_nonneg Λ hΛ)
      (unconditionalFirstRatio_lt_one Λ hΛ) (unconditionalSecondRatio_nonneg Λ hΛ)
      (unconditionalSecondRatio_lt_one Λ hΛ) hz)
