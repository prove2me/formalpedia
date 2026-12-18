-- Prove2me | solution 1 for GlobalTheory.T.OmegaSpanStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T01:22:25.926644+00:00
-- url     : https://prove2.me/submissions/ef007c1d-3c93-49d2-b9db-57a09f7bee28

import Mathlib
import Definitions.hex_ce.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaSpanStatement
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_b8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaSpanStatementStatement
import Theorems.hex_6c.hex_bd.Thm_GlobalTheory_OmegaHT_SpanLoc_spanSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.OmegaHT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.OmegaHT.SpanSt := by
  first | exact @GlobalTheory.OmegaHT.SpanLoc.spanSt | exact GlobalTheory.OmegaHT.SpanLoc.spanSt | (intros; apply GlobalTheory.OmegaHT.SpanLoc.spanSt <;> assumption)
end _root_.GlobalTheory.T
