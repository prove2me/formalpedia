-- Prove2me | solution 1 for CVQKD.Resolution.weightedMeasure_finite
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:30.311027+00:00
-- url     : https://prove2.me/submissions/69fb4031-0ea0-4063-bc04-71f310fc589a

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_06.hex_19.Thm_CVQKD_Resolution_matrixBall_subset_closedBall

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem integrableOn_weightedDensity (n : ℕ) :
    IntegrableOn (weightedDensity n) matrixBall volume := by
  exact ((continuous_weightedDensity n).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ParameterMatrix) 1)).mono_set matrixBall_subset_closedBall
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution {n : ℕ} (hn : 4 ≤ n) :
    IsFiniteMeasure (weightedMeasure n) := by
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable
    (continuous_weightedDensity n).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_matrixBall] with A hA
        exact weightedDensity_nonneg hn hA)).mpr (integrableOn_weightedDensity n)
