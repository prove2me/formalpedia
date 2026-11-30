-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.tensorCoeff_diagAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:24:03.565956+00:00
-- url     : https://prove2.me/submissions/203889ee-a131-4d5f-aa47-babdab42ccc3

import Definitions.hex_88.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CoordSpan
import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_87.hex_4a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SignedActionTensor
import Theorems.hex_aa.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_signedAction_tensor
import Theorems.hex_ec.hex_1d.Thm_ReciprocityTheory_ChartRestriction_DS_coord_comp_sg
import Theorems.hex_f6.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_tcoef_lTensor
import Theorems.hex_cb.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_tcoef_map_left
import Theorems.hex_0d.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_tcoef_smul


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
theorem _root_.solution (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (a : Fin n)
    (s : Finset (Fin (n * n))) (z : TensorProduct ℂ M (Fock n)) :
    tcoef ((fockBasis n).coord s) (diagE ε (eT E) cpT cmT a a z) =
      E a a (tcoef ((fockBasis n).coord s) z) + ((fockWt ε s a : ℝ) : ℂ) • tcoef ((fockBasis n).coord s) z := by
  rw [diagE, LinearMap.add_apply, map_add, signedAction_tensor, eT, tcoef_map_left, tcoef_lTensor, coord_comp_sg, tcoef_smul]
end ReciprocityTheory.ChartRestriction.DS.TRGap
