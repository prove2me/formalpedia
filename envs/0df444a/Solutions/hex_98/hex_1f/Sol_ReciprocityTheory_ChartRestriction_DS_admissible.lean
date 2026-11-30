-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:58:30.459988+00:00
-- url     : https://prove2.me/submissions/345a45bf-76ed-4f37-9a5c-a1908bccabdb

import Definitions.hex_5d.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBound
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Theorems.hex_7b.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_khw_mem_layer
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer
import Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_layer_le_genSub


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {lam : Fin n → ℝ} {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hgap : StdGap ε lam) (μ : Fin n → ℝ) :
    ∃ S : Submodule ℂ M, FiniteDimensional ℂ S ∧ S ≤ genSub E V ∧ IsKStableSub ε E S ∧
      ∀ w ∈ genSub E V, IsKHWVec ε E μ w → w ∈ S := by
  obtain ⟨k, hk⟩ := khw_mem_layer hE hU hV hc hgap μ
  exact ⟨layer ε E V k, finiteDimensional_layer hV.1 k, layer_le_genSub k,
    layer_kStable hE hV.2.1 k, hk⟩
end ReciprocityTheory.ChartRestriction.DS
