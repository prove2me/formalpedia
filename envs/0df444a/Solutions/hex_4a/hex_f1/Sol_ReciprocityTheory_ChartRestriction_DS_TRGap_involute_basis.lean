-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.involute_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:01:01.090004+00:00
-- url     : https://prove2.me/submissions/3ed69f9b-0759-47c9-9fd6-101289e2ba6a

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Definitions.hex_44.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteFfMapsTo
import Theorems.hex_91.hex_c5.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_involute__Multi_c477582b2101
import Theorems.hex_e7.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_fockBasis_eq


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
theorem _root_.solution (S : Finset (Fin (n * n))) :
    CliffordAlgebra.involute (fockBasis n S) = ((-1 : ℂ) ^ S.card) • fockBasis n S := by
  rw [fockBasis_eq, involute_ιMulti]
end ReciprocityTheory.ChartRestriction.DS.TRGap
