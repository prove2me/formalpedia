-- Prove2me | solution 1 for GlobalTheory.CovTest.SwapLine.swapR_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:08:53.883182+00:00
-- url     : https://prove2.me/submissions/85893bc7-9e17-41f6-8ca0-6b064b0f881c

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSumSwap
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapRAevalIsHomogeneousFiveVars
import Theorems.hex_8a.hex_aa.Thm_GlobalTheory_CovTest_SwapLine_swapPow_coeff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open MvPolynomial GlobalTheory.ArInt
open GlobalTheory GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine
namespace GlobalTheory.CovTest.SwapLine
theorem _root_.solution (d : ℕ) (a b : ℤ) (i : ℕ) : (swapR d a b i).IsHomogeneous (d + 2 - 2 * i) :=
  (swapPow_coeff a b (d + 2) i).1
end GlobalTheory.CovTest.SwapLine
