-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fdc_hc_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T17:12:08.183412+00:00
-- url     : https://prove2.me/submissions/cd265171-5dd3-4715-9750-a449bcad5798

import Definitions.hex_45.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ThmFD
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer
import Definitions.hex_4c.hex_d3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RangeDatumEmbedding
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_21.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsDSSigLam
import Definitions.hex_05.hex_0d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_Imports
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_1d.hex_88.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_ImportsAlt
import Definitions.hex_8a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_StdGapOfGapLap
import Definitions.hex_e6.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PsiMExpPmat
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_9d.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdConsA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {μ : Fin n → ℝ} {s : Fin n} (hμ : IsHCParam μ) (hs : StrictAnti (μ + Pi.single s 1)) :
    IsHCParam (μ + Pi.single s 1) := by
  refine ⟨hs, fun a => ?_⟩
  obtain ⟨m, hm⟩ := hμ.2 a
  by_cases has : a = s
  · subst has
    refine ⟨m + 1, ?_⟩
    rw [Pi.add_apply, Pi.single_eq_same]
    push_cast
    linarith
  · refine ⟨m, ?_⟩
    rw [Pi.add_apply, Pi.single_eq_of_ne has, add_zero]
    exact hm
end ReciprocityTheory.ChartRestriction.DS
