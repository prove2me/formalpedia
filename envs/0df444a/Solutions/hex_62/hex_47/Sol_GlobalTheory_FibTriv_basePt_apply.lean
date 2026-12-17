-- Prove2me | solution 1 for GlobalTheory.FibTriv.basePt_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:17:54.270103+00:00
-- url     : https://prove2.me/submissions/d7ff9450-671b-4011-af17-91a62aff1e40

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableProdPt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.LineForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.FibTriv
namespace GlobalTheory.FibTriv
theorem _root_.solution {d : ℕ} (v : V (d + 1)) (a : Fin d) : basePt v a = v a.castSucc := rfl
end GlobalTheory.FibTriv
