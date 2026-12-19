-- Prove2me | solution 1 for GlobalTheory.MixedLocalChains.chainSt_of_pts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T13:45:31.703158+00:00
-- url     : https://prove2.me/submissions/a0035cae-cd30-45e3-9ff6-27a254b9c9e8

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicityDifferentEq
import Definitions.hex_8b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOpnOfSpecializes
import Definitions.hex_21.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupStructureOfPublishedInputsStatement
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantChainPointsHypStatement
import Definitions.hex_d4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPointsOfEqualChainsStatement
import Definitions.hex_a1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPointsReadLieStatement
import Definitions.hex_d5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPointsOmegaStableStatement
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainStatementOfPrismatic
import Theorems.hex_28.hex_a1.Thm_GlobalTheory_MixedLocalChains_hasChain_of_pts
import Theorems.hex_31.hex_84.Thm_GlobalTheory_ShFam_Pad_vDiff_spec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.MixedLocalChains
namespace GlobalTheory.MixedLocalChains
theorem _root_.solution (h1 : ChainPtsSt) (h2 : ReadsLieSt) (h3 : ReadsOmSt) : ChainSt :=
  fun D O hO p _ h₂ hu hl W hW jc hj z o =>
    hasChain_of_pts z jc o ((GlobalTheory.ShFam.Pad.vDiff_spec D p).2.1 hu) (h1 D O hO p h₂ hu hl W hW jc hj z o)
      (h2 D O hO p W hW jc hj z) (h3 D O hO p W hW jc hj z)
end GlobalTheory.MixedLocalChains
