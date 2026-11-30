-- Prove2me | solution 1 for PositivityTheory.RgHe3.CommutantSmoothMaps.smooth_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T14:31:52.696157+00:00
-- url     : https://prove2.me/submissions/8e1eb530-28ce-490e-a7a6-c96d26db2755

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_51.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CommutantLemma_CommutantHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.CommutantSmoothMaps
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace PositivityTheory.RgHe3.CommutantSmoothMaps
theorem _root_.solution (T : H →L[ℂ] H) (hT : ∀ g ∈ UJset ε, Commute T (ρ g)) {v : H} (hv : IsSmoothVecU ε ρ v) :
    IsSmoothVecU ε ρ (T v) := by
  letI : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℂ) := Matrix.normedSpace
  intro g₀ hg₀
  obtain ⟨U, F, hU, hgU, hF, hfe⟩ := hv g₀ hg₀
  refine ⟨U, (T.restrictScalars ℝ) ∘ F, hU, hgU, (T.restrictScalars ℝ).contDiff.comp_contDiffOn hF,
    fun g hg hgJ => ?_⟩
  have hc := congrArg (fun S : H →L[ℂ] H => S v) (hT g hgJ)
  change ρ g (T v) = T (F g)
  rw [← hfe g hg hgJ]
  exact hc.symm
end PositivityTheory.RgHe3.CommutantSmoothMaps
