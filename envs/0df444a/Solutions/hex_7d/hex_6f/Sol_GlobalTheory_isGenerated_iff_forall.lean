-- Prove2me | solution 1 for GlobalTheory.isGenerated_iff_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:11:47.854602+00:00
-- url     : https://prove2.me/submissions/9c9ecb0b-dfa4-4e6d-ba15-ac8ff26eaf39

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Theorems.hex_3d.hex_a0.Thm_GlobalTheory_isGenerated_of_finite
import Theorems.hex_49.hex_f6.Thm_GlobalTheory_exists_finset_iSup_eq_top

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
theorem _root_.solution [CompactSpace X] : IsGenerated L ↔ ∀ x : X, ∃ s : L.Sec, x ∈ nonzeroLocus s := by
  refine ⟨fun h => h.exists_mem, fun h => ?_⟩
  choose s hs using h
  obtain ⟨T, hT⟩ := exists_finset_iSup_eq_top (fun x => nonzeroLocus (s x)) hs
  exact isGenerated_of_finite (fun x : T => s x) hT
end GlobalTheory
