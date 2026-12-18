-- Prove2me | solution 1 for GlobalTheory.T.OmegaRootStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:55:03.700064+00:00
-- url     : https://prove2.me/submissions/a6279eb7-057e-44a2-97a5-c19c28b0b222

import Mathlib
import Definitions.hex_4e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRootStatement
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_2a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRootStatementStatement
import Theorems.hex_82.hex_3c.Thm_GlobalTheory_OmegaHT_exists_cover_root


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
theorem _root_.solution : GlobalTheory.OmegaHT.RootSt := by
  first | exact @GlobalTheory.OmegaHT.exists_cover_root | exact GlobalTheory.OmegaHT.exists_cover_root | (intros; apply GlobalTheory.OmegaHT.exists_cover_root <;> assumption)
end _root_.GlobalTheory.T
