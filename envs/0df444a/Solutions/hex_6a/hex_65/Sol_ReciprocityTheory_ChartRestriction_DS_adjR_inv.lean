-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.adjR_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:52:02.860306+00:00
-- url     : https://prove2.me/submissions/fbd9c121-ab27-43da-b292-fe7da6a6f1a5

import Definitions.hex_7f.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjA
import Definitions.hex_e7.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDTensKStable
import Definitions.hex_49.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjB
import Theorems.hex_f4.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_adjSg_mul_self
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner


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
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable {ε : Fin n → Bool} {M : Submodule ℂ X} {ps : (Fin n → X) →ₗ[ℂ] X}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {x : X} {u : Fin n → X} (h : adjR ε M ps x u) (c : Fin n) {y : X} (hy : y ∈ M) :
    inner ℂ x (ps (Pi.single c y)) = adjSg ε c * inner ℂ (u c) y := by
  rw [h.2 c y hy, ← mul_assoc, adjSg_mul_self, one_mul]
end ReciprocityTheory.ChartRestriction.DS
