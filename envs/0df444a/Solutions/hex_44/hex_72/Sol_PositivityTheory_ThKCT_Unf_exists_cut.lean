-- Prove2me | solution 1 for PositivityTheory.ThKCT.Unf.exists_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:03:08.937731+00:00
-- url     : https://prove2.me/submissions/5c34fc35-3657-4403-a7a4-2e9b8e42c5e3

import Definitions.hex_7d.hex_13.Def_Development_WeilBound_ThetaLifts_SmallCones_RightOfCompact
import Definitions.hex_6e.hex_76.Def_Development_WeilBound_CoreStatements_ThetaDilations_Nuabs
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_d3.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfAbs
import Theorems.hex_da.hex_52.Thm_GlobalTheory_FundDomDiscrete_exists_measurable_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set
open scoped ENNReal NNReal Pointwise
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N : Type} [TopologicalSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
variable {μN : Measure N} [SigmaFinite μN] [IsFiniteMeasureOnCompacts μN] {nn : N → G} {ι : H →* G} {mm : T →* G} {χ : T →* ℝ≥0}
  (ν : Measure G) [ν.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure] (μT : Measure T) [μT.IsHaarMeasure]
omit [T2Space G] [LocallyCompactSpace G]
namespace PositivityTheory.ThKCT.Unf
theorem _root_.solution (Q : Subgroup G) [Countable Q] [DiscreteTopology Q] :
    ∃ 𝓖 : Set G, MeasurableSet 𝓖 ∧ (∀ x, ∑' q : Q, 𝓖.indicator (1 : G → ℝ≥0∞) (q.1 * x) = 1) ∧
      ∀ μ : Measure G, IsFundamentalDomain Q 𝓖 μ := by
  obtain ⟨𝓖, h1, h2⟩ := GlobalTheory.FundDomDiscrete.exists_measurable_section Q
  refine ⟨𝓖, h1, fun x => ?_, fun μ => IsFundamentalDomain.mk' h1.nullMeasurableSet h2⟩
  obtain ⟨q, hq, hu⟩ := h2 x
  exact (tsum_eq_single q fun q' h => indicator_of_notMem (fun h' => h (hu q' h')) _).trans (indicator_of_mem hq _)
end PositivityTheory.ThKCT.Unf
