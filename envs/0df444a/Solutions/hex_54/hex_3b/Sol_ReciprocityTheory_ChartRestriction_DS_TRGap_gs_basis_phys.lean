-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.gs_basis_phys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:43:31.274046+00:00
-- url     : https://prove2.me/submissions/6ff8481a-5e90-4b94-8b5f-548ce8a61ff6

import Definitions.hex_44.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FockWeights
import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
import Theorems.hex_97.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cm_basis_of_not_mem
import Theorems.hex_1c.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_lf_mem_phys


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
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {ε : Fin n → Bool} {S : Finset (Fin (n * n))} (hS : S ⊆ lfPhysModes ε) :
    fockBasis n S ∈ physFock ε := by
  simp only [physFock, Submodule.mem_iInf, LinearMap.mem_ker]
  intro i a hia
  exact lf_cm_basis_of_not_mem (x := (i, a)) fun h => hia ((lf_mem_phys ε i a).1 (hS h))
end ReciprocityTheory.ChartRestriction.DS.TRGap
