-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_exResOnto_96dab8ac38c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:52:26.706143+00:00
-- url     : https://prove2.me/submissions/e344cba7-ca02-43a0-b8eb-d9a227dc7b20

import Mathlib
import Definitions.hex_ba.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Statements
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants
import Theorems.hex_0c.hex_91.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_exSJac_adc158195b77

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
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution : ResOnto exZ exSpace := by
  intro g
  refine ⟨g 0 • exOne, ?_, fun x hx => ?_⟩
  · show g 0 • exOne ∈ exV 0
    simp only [exV, ↓reduceIte]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · have hx' : x ∈ zeroSet (flatAtlas 1) (fun i => lin exE (exC i)) := hx
    rw [exZero, mem_singleton_iff] at hx'
    subst hx'
    show (g 0 • exOne) _ 0 / sJac (flatAtlas 1) (fun i => lin exE (exC i)) _ 0 = g 0
    rw [exSJac]
    simp [exOne]
end GroundTheory.Heights₂.Heights.EffectiveHS
