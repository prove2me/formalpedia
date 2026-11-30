-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_chartSec_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:50.2748+00:00
-- url     : https://prove2.me/submissions/9e20aa19-e208-4f5d-92ab-c04e24736589

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_97.hex_24.Thm_GlobalTheory_nonzeroLocus_chartSec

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
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {A' : LB Y'} {A : LB Y} {h : Y' ⟶ Y}
namespace GlobalTheory
theorem _root_.solution {B B' : LB Y} (a : ChartPull B' B (𝟙 Y)) (s : B.Sec)
    (hc : ∀ (y : Y) j, y ∈ B.U j → ∃ i, y ∈ B'.U i) : nonzeroLocus (chartSec a s) = nonzeroLocus s := by
  rw [nonzeroLocus_chartSec a s hc]
  exact SetLike.ext fun _ => Iff.rfl
end GlobalTheory
