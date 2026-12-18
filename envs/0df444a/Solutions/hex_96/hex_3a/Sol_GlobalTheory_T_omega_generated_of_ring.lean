-- Prove2me | solution 1 for GlobalTheory.T.omega_generated_of_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:55:04.882258+00:00
-- url     : https://prove2.me/submissions/fb0c7a30-f493-49a6-8a19-53457628deea

import Mathlib
import Definitions.hex_3e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaGeneratedOfRing
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_33.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaGeneratedOfRingStatement
import Theorems.hex_3a.hex_74.Thm_GlobalTheory_OmegaHT_genSt_of_ringSt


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
theorem _root_.solution : GlobalTheory.OmegaHT.RingSt → GlobalTheory.OmegaHT.GenSt := by
  first | exact @GlobalTheory.OmegaHT.genSt_of_ringSt | exact GlobalTheory.OmegaHT.genSt_of_ringSt | (intros; apply GlobalTheory.OmegaHT.genSt_of_ringSt <;> assumption)
end _root_.GlobalTheory.T
