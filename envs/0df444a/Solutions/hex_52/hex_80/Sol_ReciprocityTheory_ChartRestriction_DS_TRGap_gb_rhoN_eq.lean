-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.gb_rhoN_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:43:25.659256+00:00
-- url     : https://prove2.me/submissions/907d9f08-55b6-47e8-9823-00de424dd757

import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_68.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma
import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_98.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FockWeightWedgeLowerModes
import Theorems.hex_43.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_lfD_cnt
import Theorems.hex_f5.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_lfD_single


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
theorem _root_.solution (ε : Fin n → Bool) {a b : Fin n} (hab : a < b) (he : ε a = ε b)
    (hc : ∀ c, a < c → c < b → ε c = ε a) : rhoN ε a = rhoN ε b := by
  have h := lfD_cnt (fun c => ε c ≠ ε a) hab
  have h1 : (univ.filter fun c => c = a ∧ ε c ≠ ε a).card = 0 := by
    rw [lfD_single]; simp
  have h2 : (univ.filter fun c => c = b ∧ ε c ≠ ε a).card = 0 := by
    rw [lfD_single]; simp [he]
  have h3 : (univ.filter fun c => a < c ∧ c < b ∧ ε c ≠ ε a).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c _ hc'
    exact hc'.2.2 (hc c hc'.1 hc'.2.1)
  simp only [rhoN, ← he]
  rw [h1, h2, h3] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at h'
  linarith
end ReciprocityTheory.ChartRestriction.DS.TRGap
