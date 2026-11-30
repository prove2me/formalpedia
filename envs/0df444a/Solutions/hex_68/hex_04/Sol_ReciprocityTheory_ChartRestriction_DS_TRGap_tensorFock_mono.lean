-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.tensorFock_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:26:42.957738+00:00
-- url     : https://prove2.me/submissions/194b910f-efe7-4ef2-a94c-0e4ea731ea13

import Definitions.hex_87.hex_4a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SignedActionTensor
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_78.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBasic
import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
import Theorems.hex_f7.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_mem_tensorFock_of_coeffs
import Theorems.hex_c7.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_tcoef_mem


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
variable {N : Type*} [AddCommGroup N] [Module ℂ N]
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {S T : Submodule ℂ N} (h : S ≤ T) : tensFock (n := n) S ≤ tensFock T := by
  intro y hy
  exact mem_tensorFock_of_coeffs fun s => h (tcoef_mem hy _)
end ReciprocityTheory.ChartRestriction.DS.TRGap
