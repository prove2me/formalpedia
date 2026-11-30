-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_esum_pos_3b3b4f782b6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:08:15.453819+00:00
-- url     : https://prove2.me/submissions/d192ce91-17b7-4678-8481-692619c15195

import Mathlib
import Definitions.hex_6b.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionSkodaStep
import Definitions.hex_4e.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtNonIntChart
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Theorems.hex_87.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_mem_source_chartIdx_b8ae685a8174
import Theorems.hex_df.hex_51.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_e_transform_b3ac942d1f16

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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}
variable (X : EmbDatum D)
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
theorem _root_.solution (j : Fin X.A.n) (x : X.U) (hx : x ∈ (X.A.chart j).source) :
    0 < ∑ k, ‖X.e k j x‖ ^ 2 := by
  obtain ⟨k, hk⟩ := X.gen x
  have hc := mem_source_chartIdx X.A x
  have hg := X.L.ne_zero j (chartIdx X.A x) x ⟨hx, hc⟩
  have hne : X.e k j x ≠ 0 := by
    rw [e_transform X k j (chartIdx X.A x) x ⟨hx, hc⟩]; exact mul_ne_zero hg hk
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun k => ‖X.e k j x‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ k))
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
