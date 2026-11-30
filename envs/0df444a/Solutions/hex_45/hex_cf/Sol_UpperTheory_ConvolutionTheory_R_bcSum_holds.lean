-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R.bcSum_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:34:14.535455+00:00
-- url     : https://prove2.me/submissions/67e4dfae-c3c6-4ad5-b092-c6eb05f34f51

import Definitions.hex_98.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_OrderAsym
import Definitions.hex_1a.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_BcSumD
import Theorems.hex_6f.hex_18.Thm_UpperTheory_ConvolutionTheory_R_bcSumD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgJS
open scoped ComplexConjugate
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R
namespace UpperTheory.ConvolutionTheory.R
theorem _root_.solution : BCSum := fun l W W' q q' u f c hl hq hC A B A' B' _ _ _ _ α β ξ ζ σ h1 h2 h3 =>
  bcSumD l W W' q q' u f c hl hq hC A B A' B' α β ξ ζ σ h1 h2 h3
end UpperTheory.ConvolutionTheory.R
