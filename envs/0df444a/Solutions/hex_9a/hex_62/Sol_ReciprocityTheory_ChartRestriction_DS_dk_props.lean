-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.dk_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:43:22.854503+00:00
-- url     : https://prove2.me/submissions/709b0be4-30fa-418c-b45b-667ce0802a9b

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Theorems.hex_fb.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_dk_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open CompactHaarProbability
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) :
    IsProbabilityMeasure (dk ε) ∧ (∀ k : KG ε, Measure.map (fun x => k * x) (dk ε) = dk ε) ∧
      (∀ k : KG ε, Measure.map (fun x => x * k) (dk ε) = dk ε) ∧
      Measure.map (fun x : KG ε => x⁻¹) (dk ε) = dk ε := by
  refine ⟨inferInstance, fun k => map_mul_left_eq_self (dk ε) k, fun k => map_mul_right_eq_self (dk ε) k,
    dk_inv ε⟩
end ReciprocityTheory.ChartRestriction.DS
