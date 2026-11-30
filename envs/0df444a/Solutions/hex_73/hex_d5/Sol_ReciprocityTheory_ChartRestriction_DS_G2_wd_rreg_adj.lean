-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.wd_rreg_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:48:28.054355+00:00
-- url     : https://prove2.me/submissions/92787bca-b334-4e21-a355-49b5f87f59cc

import Definitions.hex_29.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_WeightedA
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_93.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_WeightedB
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (g : Formalism.REAL.UJ ε) (a b : L2 ε) :
    inner ℂ (rreg ε (Formalism.MainNotions.S.umat g) a) b = inner ℂ a (rreg ε (Formalism.MainNotions.S.umat g⁻¹) b) := by
  have hinv : rreg ε (Formalism.MainNotions.S.umat g) (rreg ε (Formalism.MainNotions.S.umat g⁻¹) b) = b := by
    rw [← ContinuousLinearMap.comp_apply, ← (rreg_isURepOn ε).1.2 _ g.2 _ (g⁻¹).2]
    show rreg ε (Formalism.MainNotions.S.umat (g * g⁻¹)) b = b
    rw [mul_inv_cancel, show Formalism.MainNotions.S.umat (1 : Formalism.REAL.UJ ε) = 1 from rfl, (rreg_isURepOn ε).1.1]
    rfl
  let Lk : L2 ε →ₗᵢ[ℂ] L2 ε :=
    ⟨(rreg ε (Formalism.MainNotions.S.umat g)).toLinearMap, fun z => (rreg_isURepOn ε).2.1 _ g.2 z⟩
  conv_lhs => rw [← hinv]
  exact Lk.inner_map_map a _
end ReciprocityTheory.ChartRestriction.DS.G2
