-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.tmA_one_le_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:23:13.861498+00:00
-- url     : https://prove2.me/submissions/640d11d5-e836-4b82-8deb-e3258d8814e8

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_03.hex_32.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TmASmSum
import Definitions.hex_92.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmAContDiffMulLeft
import Theorems.hex_4b.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_one_le_col

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution {g : Matrix (Fin n) (Fin n) ℂ} (hg : Formalism.REAL.inUJ ε g) (a : Fin n) : 1 ≤ frob g := by
  unfold frob
  rw [Real.one_le_sqrt]
  refine (tmA_one_le_col hg a).trans ?_
  rw [Finset.sum_comm]
  exact Finset.single_le_sum (f := fun j => ∑ i, ‖g i j‖ ^ 2)
    (fun j _ => Finset.sum_nonneg fun i _ => by positivity) (Finset.mem_univ a)
end ReciprocityTheory.ChartRestriction.DS.Lap
