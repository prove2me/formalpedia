-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_continuousAt_9b24ac37b5c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:23:00.913152+00:00
-- url     : https://prove2.me/submissions/b090052e-5852-4a06-8bf2-7ac8e5e2522e

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
import Theorems.hex_b1.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_chart_97af3de256a4
import Theorems.hex_9d.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_analyticAt_1245377bcad7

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
variable {X : EmbDatum 1} (Z : ZeroDatum X)
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
theorem _root_.solution (Q : ℂ → ℂ) (j c : Fin X.A.n) {x : X.U}
    (hxj : x ∈ (X.A.chart j).source) (hxc : x ∈ (X.A.chart c).source)
    (hQ : AnalyticAt ℂ Q (coordFin1 (X.A.chart c x))) : ContinuousAt (locQ X Q j c) x := by
  have hl := (X.A.chart c).left_inv hxc
  have := locQ_analyticAt Q j c c ((X.A.chart c).map_source hxc) (by rw [hl]; exact hxj)
    (by rw [hl]; exact hxc) (by rw [hl]; exact hQ)
  exact continuousAt_of_chart X.A hxc this.continuousAt
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
