-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities.Hpk_det_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:46:34.006181+00:00
-- url     : https://prove2.me/submissions/37f754d9-fb66-43ac-86f7-d8c58085fc51

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_db.hex_75.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_MuSHaar
import Definitions.hex_3e.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_SquareIntegrableSiegelDomain
import Theorems.hex_d1.hex_b9.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_Hpk_sq__6ebec18cd744

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities
theorem _root_.solution (k r : ℕ) : IsUnit (Hpk k r).det := by
  exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, Hpk_sq', Matrix.det_one])
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities
