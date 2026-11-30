-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_chart_97af3de256a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:56:07.513137+00:00
-- url     : https://prove2.me/submissions/a2addf3e-331f-4172-a8a5-34651933611d

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
theorem _root_.solution (A : FinHolAtlas 1 U) {f : U → ℂ} {c : Fin A.n} {x : U}
    (hx : x ∈ (A.chart c).source) (h : ContinuousAt (f ∘ (A.chart c).symm) (A.chart c x)) :
    ContinuousAt f x := by
  have h2 : ContinuousAt ((f ∘ (A.chart c).symm) ∘ A.chart c) x :=
    h.comp ((A.chart c).continuousAt hx)
  refine h2.congr ?_
  filter_upwards [(A.chart c).eventually_left_inverse hx] with y hy
  simp [hy]
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
