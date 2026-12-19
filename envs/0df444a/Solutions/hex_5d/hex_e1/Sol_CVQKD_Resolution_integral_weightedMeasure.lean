-- Prove2me | solution 1 for CVQKD.Resolution.integral_weightedMeasure
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:20.68935+00:00
-- url     : https://prove2.me/submissions/f4217ab0-4ed3-40b9-9ac6-f7198c8511f0

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution {n : ℕ} (hn : 4 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ParameterMatrix → E) :
    (∫ A, f A ∂weightedMeasure n) = ∫ A in matrixBall, weightedDensity n A • f A := by
  unfold weightedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_weightedDensity n).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with A hA
  rw [ENNReal.toReal_ofReal (weightedDensity_nonneg hn hA)]
