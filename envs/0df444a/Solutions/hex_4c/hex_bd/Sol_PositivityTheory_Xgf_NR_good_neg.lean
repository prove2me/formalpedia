-- Prove2me | solution 1 for PositivityTheory.Xgf.NR.good_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:10:05.621904+00:00
-- url     : https://prove2.me/submissions/5f4b357b-fa89-493c-950f-22f8b9291cfb

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9b.hex_02.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RatProductFormula
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.NR
namespace PositivityTheory.Xgf.NR
theorem _root_.solution {x : ℚ} (hx : Good x) : Good (-x) := by
  simpa [Good] using hx
end PositivityTheory.Xgf.NR
