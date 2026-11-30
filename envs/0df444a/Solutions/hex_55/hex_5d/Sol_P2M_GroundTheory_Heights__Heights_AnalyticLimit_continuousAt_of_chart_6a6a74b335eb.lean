-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousAt_of_chart_6a6a74b335eb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:13:25.303132+00:00
-- url     : https://prove2.me/submissions/dfdcaabe-2dc7-4b25-b00b-2a2806c30955

import Mathlib
import Definitions.hex_8e.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailLog
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_dd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailLog
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection logNormSec)
variable {D : ℕ} {X : Type*} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {β : Type*} [TopologicalSpace β] (A : FinHolAtlas D X) {f : X → β}
    {U : Set X} (hU : IsOpen U) {z : X} (hz : z ∈ U) (j : Fin A.n) (hzj : z ∈ (A.chart j).source)
    (hf : ContinuousOn (f ∘ (A.chart j).symm) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U)) :
    ContinuousAt f z := by
  set c := A.chart j
  have hmem : c z ∈ c.target ∩ c.symm ⁻¹' U := ⟨c.map_source hzj, by simpa [c.left_inv hzj] using hz⟩
  have h1 : ContinuousAt (f ∘ c.symm) (c z) :=
    hf.continuousAt ((c.isOpen_inter_preimage_symm hU).mem_nhds hmem)
  have h2 : ContinuousAt (f ∘ c.symm ∘ c) z := h1.comp (c.continuousAt hzj)
  refine h2.congr ?_
  filter_upwards [c.open_source.mem_nhds hzj] with y hy
  simp [c.left_inv hy]
end GroundTheory.Heights₂.Heights.AnalyticLimit
