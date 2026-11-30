-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TopPi.inv_mem_UWset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:50:39.55871+00:00
-- url     : https://prove2.me/submissions/112dbe94-e4b5-4139-b390-05356ef82616

import Definitions.hex_a7.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_SIntShiftEqSmul
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_9f.hex_3f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_IsClosedUWset
import Theorems.hex_b3.hex_2c.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_inv_mem_UH__b57cdb61b494
import Theorems.hex_49.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_UH_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TopPi
open ReciprocityTheory.ChartRestriction.DS.Lap
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TopPi
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {g : Mat k r} (hg : g ∈ Formalism.QuantumDeterminants.UWset k r z) :
    g⁻¹ ∈ Formalism.QuantumDeterminants.UWset k r z := by
  obtain ⟨hgH, hfix, hz⟩ := hg
  have hinv : g⁻¹ * g = 1 := ReciprocityTheory.ChartRestriction.DS.Xi.StepA.UH_inv_mul k r hgH
  have key : ∀ y, g *ᵥ y = y → g⁻¹ *ᵥ y = y := by
    intro y hy
    calc g⁻¹ *ᵥ y = g⁻¹ *ᵥ (g *ᵥ y) := by rw [hy]
      _ = (g⁻¹ * g) *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = y := by rw [hinv, Matrix.one_mulVec]
  exact ⟨inv_mem_UH' hgH, fun a => ⟨key _ (hfix a).1, key _ (hfix a).2⟩, key _ hz⟩
end ReciprocityTheory.ChartRestriction.DS.Lap.TopPi
