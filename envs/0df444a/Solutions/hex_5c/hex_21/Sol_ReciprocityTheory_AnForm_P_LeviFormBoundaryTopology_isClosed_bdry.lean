-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.isClosed_bdry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:43:59.382749+00:00
-- url     : https://prove2.me/submissions/9e6b2329-b942-423e-9908-262030d3d288

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Theorems.hex_f2.hex_01.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_continuousAt_of_holoOn
import Theorems.hex_e7.hex_1c.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_bdry_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {L : LocPot X}
    {s : X → X → ℂ} (hS : IsSection A L s) : IsClosed (bdry s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  have hc : ContinuousAt (s y) y := continuousAt_of_holoOn A (hS.1 y) (L.mem_U y)
  have h1 : ∀ᶠ z in 𝓝 y, s y z ≠ 0 := hc.eventually_ne hy
  filter_upwards [h1, (L.isOpen_U y).mem_nhds (L.mem_U y)] with z hz hzU
  exact fun hb => hz ((bdry_iff hS hzU).1 hb)
end ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
