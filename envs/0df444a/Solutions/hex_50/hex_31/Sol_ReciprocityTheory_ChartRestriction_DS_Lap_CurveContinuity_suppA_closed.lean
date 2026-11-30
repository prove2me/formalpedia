-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.suppA_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:24:09.773744+00:00
-- url     : https://prove2.me/submissions/f0bdc7f4-5da2-4626-bca8-78e29f5df2fb

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
import Definitions.hex_91.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_InHolds
import Definitions.hex_b2.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_JSIntFin
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
import Theorems.hex_3b.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_continuous_first_matrix
import Theorems.hex_7d.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_continuous_second_matrix
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {μW μN : Measure (Mt k r)}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
theorem _root_.solution : IsClosed (suppA k r z) :=
  IsClosed.inter (IsClosed.preimage continuous_first_matrix (Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z).closed)
    (IsClosed.preimage continuous_second_matrix (Formalism.FourierDecayAlt.P.unipotent_radical_closed k r).closed)
end ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
