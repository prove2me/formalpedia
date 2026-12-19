-- Prove2me | solution 1 for GlobalTheory.T.system_cover_of_chains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T13:10:18.372567+00:00
-- url     : https://prove2.me/submissions/6ce2618a-8ffb-4be2-884a-baa9a1423ce4

import Mathlib
import Definitions.hex_c9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SystemCoverOfChains
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_ec.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SystemCoverOfChainsStatement
import Theorems.hex_fa.hex_f2.Thm_GlobalTheory_ChainPts_SysB_sysCoverSt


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
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.PrismaticDieudonnePerfd → GlobalTheory.GroupBplus.GroupAllSt → GlobalTheory.RingChain.ExistsSt → GlobalTheory.RingChain.MapSt → GlobalTheory.ChainPts.SysCoverSt :=
  GlobalTheory.ChainPts.SysB.sysCoverSt
end _root_.GlobalTheory.T
