-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership.actM_mem_clo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:26:42.752399+00:00
-- url     : https://prove2.me/submissions/4e20acdf-102c-495a-9736-bfddf876428c

import Definitions.hex_c3.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CapValA
import Definitions.hex_aa.hex_b7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CapVal
import Theorems.hex_8e.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_sig_mem_clo
import Theorems.hex_fa.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_mem_of_hasDerivAt
import Theorems.hex_9c.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_inUJ_exp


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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {V : Submodule ℂ D} {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : inG ε X) {x : D} (hx : (x : H) ∈ clo V ε σ) : ((actM E X x : D) : H) ∈ clo V ε σ :=
  mem_of_hasDerivAt (Submodule.isClosed_topologicalClosure _) (hD.deriv X hX x)
    fun t => sig_mem_clo hσ (inUJ_exp ε hX t) hx
end ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
