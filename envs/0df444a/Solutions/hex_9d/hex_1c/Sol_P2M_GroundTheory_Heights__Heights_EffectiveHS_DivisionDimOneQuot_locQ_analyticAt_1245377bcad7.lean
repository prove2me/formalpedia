-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_analyticAt_1245377bcad7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:14:10.695289+00:00
-- url     : https://prove2.me/submissions/09836b26-69c3-49cd-8907-60b975149aa9

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
import Theorems.hex_cd.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_jac_comp_analyticAt_18b3e4768b8e
import Theorems.hex_62.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_MulTower_Raises_pow_f43fcada5b6c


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
theorem _root_.solution (Q : ℂ → ℂ) (j c i : Fin X.A.n) {y : Fin 1 → ℂ}
    (hy : y ∈ (X.A.chart i).target) (hj : (X.A.chart i).symm y ∈ (X.A.chart j).source)
    (hc : (X.A.chart i).symm y ∈ (X.A.chart c).source)
    (hQ : AnalyticAt ℂ Q (coordFin1 (X.A.chart c ((X.A.chart i).symm y)))) :
    AnalyticAt ℂ (locQ X Q j c ∘ (X.A.chart i).symm) y := by
  have h1 := jac_comp_analyticAt X.A j c i hy hj hc
  have h2 : AnalyticAt ℂ (X.L₂.g j c ∘ (X.A.chart i).symm) y := X.L₂.holo j c i y ⟨hy, hj, hc⟩
  have h3 : AnalyticAt ℂ (X.L.g j c ∘ (X.A.chart i).symm) y := X.L.holo j c i y ⟨hy, hj, hc⟩
  have h4 : AnalyticAt ℂ (X.A.chart c ∘ (X.A.chart i).symm) y := X.A.holo i c y ⟨hy, hc⟩
  have h5 : AnalyticAt ℂ (fun y => Q (coordFin1 (X.A.chart c ((X.A.chart i).symm y)))) y :=
    hQ.comp_of_eq (((coordFin1 : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _).comp h4) rfl
  exact ((h1.mul h2).mul (h3.pow _)).mul h5
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
