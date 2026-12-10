-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R.Ac2.shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:15:06.196595+00:00
-- url     : https://prove2.me/submissions/dc0dbb7d-ab84-42d6-b7b8-2571f1beb0cb

import Definitions.hex_ef.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_NeZeroOne
import Definitions.hex_98.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_OrderAsym
import Definitions.hex_78.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_AbsCount2
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R UpperTheory.ConvolutionTheory.R.Ac2
open PositivityTheory.RgJS UpperTheory.ConvolutionTheory.Rs
namespace UpperTheory.ConvolutionTheory.R.Ac2
theorem _root_.solution (q : ℕ) (hq : 2 ≤ q) (s t : ℝ) :
    (q : ℂ) ^ (-(s : ℂ)) * (q : ℂ) ^ (-((-t : ℝ) : ℂ)) = (q : ℂ) ^ (-((s - t : ℝ) : ℂ)) := by
  rw [← Complex.cpow_add _ _ (by exact_mod_cast (by omega : q ≠ 0))]
  congr 1
  push_cast
  ring
end UpperTheory.ConvolutionTheory.R.Ac2
