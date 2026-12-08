-- Prove2me | solution 2 for Formalism.MainNotions.TestSideCounting.restCloudB_of_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:58:01.448496+00:00
-- url     : https://prove2.me/submissions/d3859b6c-1a6a-4374-8c08-4b948c5211a4

import Definitions.hex_7f.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoTopStepOfPair
import Definitions.hex_e8.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfThree
import Theorems.hex_26.hex_40.Thm_Formalism_MainNotions_TestSideCounting_restPairTop_of
import Theorems.hex_7d.hex_0b.Thm_Formalism_MainNotions_TestSideCounting_restCloudB_of_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hop : RestTSOp D CLa Ck Crk Cdeg) (hsz : RestSize)
    (hon : OntoAll) : RestCloudB D CLa Ck Crk Cdeg :=
  restCloudB_of_pair D CLa Ck Crk Cdeg (restPairTop_of D CLa Ck Crk Cdeg hop hsz hon)
end Formalism.MainNotions.TestSideCounting
