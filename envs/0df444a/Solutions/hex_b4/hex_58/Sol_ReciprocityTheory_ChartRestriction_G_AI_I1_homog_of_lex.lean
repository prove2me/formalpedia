-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.homog_of_lex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:45:11.061949+00:00
-- url     : https://prove2.me/submissions/d1d16635-4182-437d-8810-5edb70ea1d4a

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
import Theorems.hex_39.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_lexDeg_injective
import Theorems.hex_4e.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_weight_lex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {x : MRingOver F ι} {l : Lex (Fin (Fintype.card K) → ℕ)}
    (hx : x ∈ weightedHomogeneousSubmodule F (fun p => lexDeg (mw (ι := ι) p)) l) :
    ∃ d, x ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) d := by
  rw [mem_weightedHomogeneousSubmodule] at hx
  by_cases h : ∃ m, coeff m x ≠ 0
  · obtain ⟨m₀, hm₀⟩ := h
    refine ⟨Finsupp.weight (mw (ι := ι)) m₀, ?_⟩
    rw [mem_weightedHomogeneousSubmodule]
    intro m hm
    exact lexDeg_injective (by rw [← weight_lex, ← weight_lex, hx hm, hx hm₀])
  · push_neg at h
    refine ⟨0, ?_⟩
    rw [mem_weightedHomogeneousSubmodule]
    intro m hm
    exact absurd (h m) hm
end ReciprocityTheory.ChartRestriction.G.AI.I1
