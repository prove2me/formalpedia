-- Prove2me | solution 1 for GlobalTheory.exists_finset_iSup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:53:31.05525+00:00
-- url     : https://prove2.me/submissions/c4bdbeb9-bf39-4fe2-aae5-0ffb3399f71d

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}}
variable {L M : LB X}
namespace GlobalTheory
theorem _root_.solution [CompactSpace X] (U : X → X.Opens) (hU : ∀ x, x ∈ U x) :
    ∃ T : Finset X, ⨆ x : T, U x = ⊤ := by
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set X)) (fun y => (U y).isOpen)
    (fun y _ => Set.mem_iUnion.2 ⟨y, hU y⟩)
  refine ⟨T, top_le_iff.1 fun y _ => ?_⟩
  obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ y))
  exact Opens.mem_iSup.2 ⟨⟨a, ha⟩, h⟩
end GlobalTheory
