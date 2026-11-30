-- Prove2me | solution 1 for PositivityTheory.PlacePermOperatorBicommutantSpan.sb_sum
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T19:47:56.131845+00:00
-- url     : https://prove2.me/submissions/d65ba26e-c436-4121-ad62-cdcc2d8a1127

import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_ThetaDilations_IsOpenCoset
import Theorems.hex_e5.hex_40.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_add
import Theorems.hex_9c.hex_41.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set
open scoped ENNReal ComplexConjugate
noncomputable section
open PositivityTheory PositivityTheory.PlacePermOperatorBicommutantSpan
open GlobalTheory.CompanionTheory.SW.Core
variable {V : Type} [AddCommGroup V] [TopologicalSpace V]
omit [AddCommGroup V]
namespace PositivityTheory.PlacePermOperatorBicommutantSpan
theorem _root_.solution {α : Type} (s : Finset α) {f : α → V → ℂ} (h : ∀ a ∈ s, SB (f a)) : SB (∑ a ∈ s, f a) :=
  Finset.sum_induction _ SB (fun _ _ => sb_add) sb_zero h
end PositivityTheory.PlacePermOperatorBicommutantSpan
