-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.tensorForm_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:10:37.376843+00:00
-- url     : https://prove2.me/submissions/0a7843c7-f994-4a73-b49c-b359f443c3d3

import Definitions.hex_87.hex_4a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SignedActionTensor
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_78.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBasic
import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
import Theorems.hex_f2.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_tform_conj
import Theorems.hex_3f.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_tform_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (c : ℂ) (y y' : TensorProduct ℂ M (Fock n)) :
    tform (c • y) y' = star c * tform y y' := by
  rw [← tform_conj y' (c • y), tform_smul_right, star_mul', tform_conj]
end ReciprocityTheory.ChartRestriction.DS.TRGap
