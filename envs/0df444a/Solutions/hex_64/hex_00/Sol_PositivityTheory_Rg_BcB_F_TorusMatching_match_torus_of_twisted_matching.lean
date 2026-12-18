-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.TorusMatching.match_torus_of_twisted_matching
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:29:36.40061+00:00
-- url     : https://prove2.me/submissions/916ea618-c51d-4dc4-bca2-e05c346b9ceb

import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_f3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgEqZeroOfInfiniteRange
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
import Definitions.hex_93.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetMultiplication
import Definitions.hex_b7.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchTorusOfTwistedMatching
import Theorems.hex_80.hex_46.Thm_PositivityTheory_Rg_BcB_F_TorusMatching_matchLin2
import Theorems.hex_dc.hex_73.Thm_PositivityTheory_Rg_BcB_F_TorusMatching_matchTOf2
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_54.hex_dc.Thm_GlobalTheory_CompanionTheory_DcosProduct_dcosMul
import Theorems.hex_28.hex_f2.Thm_GlobalTheory_CompanionTheory_FUMulPf_fuMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.TorusMatching
namespace PositivityTheory.Rg.BcB.F.TorusMatching
theorem _root_.solution (h : M4) : MatchT :=
  matchTOf2 h GlobalTheory.CompanionTheory.FUMulPf.fuMul GlobalTheory.CompanionTheory.DcosProduct.dcosMul matchLin2
end PositivityTheory.Rg.BcB.F.TorusMatching
