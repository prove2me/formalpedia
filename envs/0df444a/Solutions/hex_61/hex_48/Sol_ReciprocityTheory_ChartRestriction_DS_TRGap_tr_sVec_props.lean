-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.tr_sVec_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:11.238129+00:00
-- url     : https://prove2.me/submissions/413f8aa4-8cc9-42e2-8de5-04c16d836bd5

import Definitions.hex_44.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FockWeights
import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
import Theorems.hex_c9.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sIdx_eq
import Theorems.hex_54.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gs_basis_phys
import Theorems.hex_2c.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sVec_eq_basis
import Theorems.hex_14.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_lowerWedge_killed_by_lowering
import Theorems.hex_9a.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_lowerWedge_weight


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
theorem _root_.solution (ε : Fin n → Bool) :
    sVec ε ∈ physFock ε ∧ sVec ε ≠ 0 ∧
      (∀ a, sgE ε cpFock cmFock a a (sVec ε) = (((rhoHol ε - rhoN ε) a : ℝ) : ℂ) • sVec ε) ∧
      ∀ a b, b < a → ε a = ε b → sgE ε cpFock cmFock a b (sVec ε) = 0 := by
  obtain ⟨c, hc, e⟩ := sVec_eq_basis ε
  rw [e, sIdx_eq]
  refine ⟨Submodule.smul_mem _ _ (gs_basis_phys (lowerWedgeAlt ε).2),
    smul_ne_zero hc ((fockBasis n).ne_zero _), fun a => ?_, fun a b hba he => ?_⟩
  · rw [map_smul, lowerWedge_weight, smul_comm]
  · rw [map_smul, lowerWedge_killed_by_lowering ε hba he, smul_zero]
end ReciprocityTheory.ChartRestriction.DS.TRGap
