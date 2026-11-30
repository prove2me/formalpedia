-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_isMultiHomog_comp_9552d548a170
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:07:55.494526+00:00
-- url     : https://prove2.me/submissions/c5f40b9b-a931-4f16-90dc-f8028a26b774

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Theorems.hex_39.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_isMultiHomog_iff_a95f2f56ff67
import Theorems.hex_85.hex_81.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_coeff_comp_a4b4085910da

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
theorem _root_.solution (u : MRing ι) (m : K →₀ ℕ) : IsMultiHomog (comp u m) ⇑m := by
  rw [isMultiHomog_iff]
  intro e he
  rw [mem_support_iff, coeff_comp] at he
  by_contra h
  exact he (if_neg h)
end GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
