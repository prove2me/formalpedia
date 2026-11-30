-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability.cont_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:33:18.287534+00:00
-- url     : https://prove2.me/submissions/890c33ab-e115-4987-ac9f-1796c87e3127

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Theorems.hex_28.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_cont_op
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
open ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability
theorem _root_.solution (T : KType ε Λ) (P : T.V →L[ℂ] T.V) :
    Continuous fun k : KG ε => T.op k * P * T.op k⁻¹ := ((cont_op T).mul continuous_const).mul ((cont_op T).comp continuous_inv)
end ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability
