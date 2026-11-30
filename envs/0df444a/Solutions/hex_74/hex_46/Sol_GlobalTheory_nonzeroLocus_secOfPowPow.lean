-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_secOfPowPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:48:41.146729+00:00
-- url     : https://prove2.me/submissions/f4adf760-8911-4249-b79e-279f5c9bbdc0

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_91.hex_a2.Thm_GlobalTheory_nonzeroLocus_chartSec_id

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
variable {L : LB X} {m n : ℕ}
namespace GlobalTheory
theorem _root_.solution (s : (lbPow (lbPow L m) n).Sec) : nonzeroLocus (secOfPowPow s) = nonzeroLocus s := nonzeroLocus_chartSec_id _ s fun _ j hy => ⟨j PUnit.unit, mem_powChart.1 hy⟩
end GlobalTheory
