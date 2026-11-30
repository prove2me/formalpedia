-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.ffMat_empty_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:46:33.258394+00:00
-- url     : https://prove2.me/submissions/b9b03bfe-0599-4776-a9da-3d776d01807a

import Definitions.hex_cd.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle
import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Theorems.hex_06.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_algebraMapInv_ff
import Theorems.hex_de.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_repr_empty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (k : Matrix (Fin n) (Fin n) ℂ) (T : Finset (Fin (n * n))) :
    ffMat ε k ∅ T = if T = ∅ then 1 else 0 := by
  rw [ffMat, LinearMap.toMatrix_apply, AlgHom.toLinearMap_apply, repr_empty, algebraMapInv_ff, ← repr_empty,
    Module.Basis.repr_self, Finsupp.single_apply]
end ReciprocityTheory.ChartRestriction.DS.TRGap
