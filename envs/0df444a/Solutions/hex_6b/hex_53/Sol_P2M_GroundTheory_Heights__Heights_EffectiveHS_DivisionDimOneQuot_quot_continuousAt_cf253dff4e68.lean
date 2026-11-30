-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_continuousAt_cf253dff4e68
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:42:52.614641+00:00
-- url     : https://prove2.me/submissions/47b8d3f4-2b8b-4f1c-a5d6-3d54086f7a86

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
import Theorems.hex_68.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_mem_zeroSet_of_d0518780b2e5
import Theorems.hex_ff.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_chart_data_eda563a0276b
import Theorems.hex_46.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_continuousAt_9b24ac37b5c3
import Theorems.hex_9d.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_eventuallyEq_20e193e81ce1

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
theorem _root_.solution {m : ℕ} {F : Fin X.A.n → X.U → ℂ}
    (hF : F ∈ topSections X.A X.L₂ X.L (1 + (m + 1))) (hfil : IsFil X.A Z.s F m)
    {j : Fin X.A.n} {x : X.U} (hxj : x ∈ (X.A.chart j).source) (hs0 : Z.s 0 j x = 0) :
    ContinuousAt (quot X (Z.s 0) F m j) x := by
  have hz := mem_zeroSet_of Z hxj hs0
  obtain ⟨Q, hQ, hFQ, hne⟩ := chart_data Z hF hfil hz
  have heq := quot_eventuallyEq Z hF hxj hQ hFQ hne hs0
  have hxc : x ∈ (X.A.chart (chartIdx X.A x)).source := Classical.choose_spec (X.A.cover x)
  exact (locQ_continuousAt Q j _ hxj hxc hQ).congr heq.symm
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
