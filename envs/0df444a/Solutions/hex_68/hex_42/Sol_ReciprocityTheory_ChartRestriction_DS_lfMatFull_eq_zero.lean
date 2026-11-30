-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lfMatFull_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:31:00.748958+00:00
-- url     : https://prove2.me/submissions/1e7b7d06-c684-416f-a21f-8a0270bb7138

import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Theorems.hex_b1.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cpcm_repr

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (a b : Fin n) {S T : Finset (Fin (n * n))}
    (hS : S ⊆ lfPhysModes ε) (hT : ¬ T ⊆ lfPhysModes ε) : lfMatFull ε a b T S = 0 := by
  rw [lfMatFull, LinearMap.toMatrix_apply]
  unfold sgE
  split_ifs with h1 h2
  · simp only [LinearMap.sum_apply, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    exact lf_cpcm_repr b x ⟨h1.1, by simpa [minusIdx] using hx⟩ hS hT
  · simp only [LinearMap.neg_apply, LinearMap.sum_apply, map_neg, map_sum, Finsupp.coe_neg, Pi.neg_apply,
      Finsupp.coe_finset_sum, Finset.sum_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    exact lf_cpcm_repr i a ⟨by simpa [plusIdx] using hi, h2.2⟩ hS hT
  · simp
end ReciprocityTheory.ChartRestriction.DS
