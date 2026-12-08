-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.restXi_of_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:07:28.690216+00:00
-- url     : https://prove2.me/submissions/d5156333-7604-4759-9490-5bc74295cfbf

import Definitions.hex_2d.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormalDegreeZeroMul
import Definitions.hex_8e.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestNDOfAdm
import Theorems.hex_a7.hex_2c.Thm_Formalism_MainNotions_TestSideCounting_restND_of_adm
import Theorems.hex_06.hex_7c.Thm_Formalism_MainNotions_TestSideCounting_restXi_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.L2.G.Model (Lin)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CH CE C6 C18 : ℝ)
    (hN : RestXiN D CLa Ck Crk Cdeg CH CE C6 C18) : RestXi D CLa Ck Crk Cdeg CH CE C6 C18 :=
  fun hA h14b => restXi_of D CLa Ck Crk Cdeg CH CE C6 C18 hN (restND_of_adm D CLa Ck Crk Cdeg hA) hA h14b
end Formalism.MainNotions.TestSideCounting
