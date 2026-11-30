-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_MUcSmooth_smoothRepConj_smooth_of_da247b3854f8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:21:06.91238+00:00
-- url     : https://prove2.me/submissions/0a4901dc-e88a-4277-9ca4-1c4604eab121

import Mathlib
import Definitions.hex_9e.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcSmooth
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_8a.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcSmooth
import Theorems.hex_60.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_smoothRep_smooth_of_e71d8fa1ff90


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.NineStatements.MUcSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.NineStatements.MUcSmooth
theorem _root_.solution {P : Ideal (MRing ι)} {A Z : HermLine ι} (ha : Z.a = A.a) (hZ : IsSmoothHerm Z)
    (hh : ∀ z ∈ mcPts P, Z.h z = A.h z) : IsSmoothHerm (smoothRepConj P A) := by
  classical
  unfold smoothRepConj
  split_ifs with h
  · exact h.choose_spec.2.1
  · exact TopNPoly.smoothRep_smooth_of ha hZ hh
end GroundTheory.Heights₂.Heights.NineStatements.MUcSmooth
