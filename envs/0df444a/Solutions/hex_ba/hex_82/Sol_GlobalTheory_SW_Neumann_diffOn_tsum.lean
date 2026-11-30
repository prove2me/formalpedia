-- Prove2me | solution 1 for GlobalTheory.SW.Neumann.diffOn_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:31:41.131874+00:00
-- url     : https://prove2.me/submissions/802ad5ba-ebce-437f-8261-d1d6c7b00fdd

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsOpenFrames
import Theorems.hex_fa.hex_53.Thm_GlobalTheory_SCV_differentiableOn_tsum_of_locally_normal
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical Topology
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Neumann
noncomputable section
namespace GlobalTheory.SW.Neumann
theorem _root_.solution {H ι : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    {U : Set H} (hU : IsOpen U) {w : H → ℝ} (hw : ContinuousOn w U) {g : ι → H → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (g i) U) {u : ι → ℝ} (hu : Summable u) (hu0 : ∀ i, 0 ≤ u i)
    (hb : ∀ i, ∀ x ∈ U, ‖g i x‖ ≤ u i * w x) :
    DifferentiableOn ℂ (fun x => ∑' i, g i x) U := by
  refine GlobalTheory.SCV.differentiableOn_tsum_of_locally_normal hU hg fun x hx => ?_
  have h1 : ∀ᶠ z in 𝓝 x, w z < w x + 1 :=
    (hw.continuousAt (hU.mem_nhds hx)).eventually (gt_mem_nhds (by linarith))
  refine ⟨_, Filter.inter_mem (hU.mem_nhds hx) h1, fun i => u i * (w x + 1), hu.mul_right _,
    fun i z hz => (hb i z hz.1).trans (mul_le_mul_of_nonneg_left (le_of_lt hz.2) (hu0 i))⟩
end GlobalTheory.SW.Neumann
