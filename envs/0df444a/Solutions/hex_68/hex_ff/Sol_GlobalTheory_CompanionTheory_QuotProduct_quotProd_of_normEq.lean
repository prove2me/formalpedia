-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotProduct.quotProd_of_normEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:08:32.505518+00:00
-- url     : https://prove2.me/submissions/9d733d52-5001-4cc0-8032-321b6ddd8642

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_d0.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralProdSubgroup
import Theorems.hex_e7.hex_80.Thm_GlobalTheory_CompanionTheory_QuotProduct_quotProd_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotProduct
namespace GlobalTheory.CompanionTheory.QuotProduct
theorem _root_.solution : PositivityTheory.Rg.BcB.D4.NormEq → PositivityTheory.Rg.BcB.D4.QuotProd :=
  fun _ => quotProd_holds
end GlobalTheory.CompanionTheory.QuotProduct
