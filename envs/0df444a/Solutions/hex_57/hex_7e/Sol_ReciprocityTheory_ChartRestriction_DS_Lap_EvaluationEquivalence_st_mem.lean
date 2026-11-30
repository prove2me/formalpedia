-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.st_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:25:41.650157+00:00
-- url     : https://prove2.me/submissions/63f528ec-b06d-4d96-adfd-3ae5b63fc461

import Definitions.hex_31.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_BlockEmbeddingSkewHermitian
import Definitions.hex_bd.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_LFSingleNe
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_92.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_isAdjB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {k r : ℕ}
open scoped Matrix.Norms.Operator
namespace ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
theorem _root_.solution {Z : Mat k r} (h : Z ∈ levF (levB k r) 0) : Hpk k r * Zᴴ * Hpk k r ∈ levF (levB k r) 0 :=
  isAdjB.mem Z h
end ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
