-- Prove2me | solution 1 for GlobalTheory.PairTerm.termWSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T07:33:52.445559+00:00
-- url     : https://prove2.me/submissions/751f360e-eb91-462e-9101-767412d8086d

import Mathlib
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_ac.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairStatementOfHeightAlterationStatement
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TerminalChainOfHyp
import Theorems.hex_77.hex_f7.Thm_GlobalTheory_PairTerm_termWSt_of_pairSt
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_4d.hex_b8.Thm_GlobalTheory_T_pair_statement_of_height_alteration
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairTerm
namespace GlobalTheory.PairTerm
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.RegularAlteration →
    GlobalTheory.Published.ScholzeWeinsteinB → GlobalTheory.Published.PrismaticDieudonnePerfd → TermWSt :=
  fun h2 hH hA _ _ => termWSt_of_pairSt (GlobalTheory.T.pair_statement_of_height_alteration h2 hH hA)
end GlobalTheory.PairTerm
