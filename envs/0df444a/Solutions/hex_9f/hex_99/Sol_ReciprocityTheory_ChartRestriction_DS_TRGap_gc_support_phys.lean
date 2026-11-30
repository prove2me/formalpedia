-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.gc_support_phys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:15.194699+00:00
-- url     : https://prove2.me/submissions/85c1401a-bf64-43a9-91f2-4ef6645c0707

import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Theorems.hex_11.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gc_coord_num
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
theorem _root_.solution {ε : Fin n → Bool} {f : Fock n} (hf : f ∈ physFock ε) {s : Finset (Fin (n * n))}
    (hs : (fockBasis n).coord s f ≠ 0) : s ⊆ lfPhysModes ε := by
  intro m hm
  by_contra hnot
  obtain ⟨x, rfl⟩ := finProdFinEquiv.surjective m
  have hx : ¬ (ε x.1 = true ∧ ε x.2 = false) := fun h => hnot ((lf_mem_phys ε x.1 x.2).2 h)
  have h0 : cmFock x.1 x.2 f = 0 := by
    simp only [physFock, Submodule.mem_iInf, LinearMap.mem_ker] at hf
    exact hf x.1 x.2 hx
  have h := LinearMap.congr_fun (gc_coord_num x s) f
  simp only [LinearMap.comp_apply, h0, map_zero, if_pos hm, one_smul] at h
  exact hs h.symm
end ReciprocityTheory.ChartRestriction.DS.TRGap
