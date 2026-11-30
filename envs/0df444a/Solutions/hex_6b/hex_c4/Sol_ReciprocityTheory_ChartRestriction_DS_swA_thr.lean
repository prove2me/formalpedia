-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.swA_thr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T17:08:04.157305+00:00
-- url     : https://prove2.me/submissions/370bb0f4-7ddc-4ab5-b3ea-39842e08801f

import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CcARatioZero
import Definitions.hex_fd.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Weighted
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_21.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsDSSigLam
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_79.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PsiPos
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer
import Definitions.hex_78.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_Integr
import Definitions.hex_cf.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandG
import Definitions.hex_0c.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiMExpFormula
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExistsMu
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_7f.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_SandwichA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {h : ℝ} (hth : thrStar ε < h) :
    (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h ∧
      16 * (n : ℝ) * (S7.q0 ε : ℝ) + 8 * Real.sqrt (2 * (S7.q0 ε : ℝ)) < h :=
  ⟨lt_of_le_of_lt (le_max_left _ _) hth, lt_of_le_of_lt (le_max_right _ _) hth⟩
end ReciprocityTheory.ChartRestriction.DS
