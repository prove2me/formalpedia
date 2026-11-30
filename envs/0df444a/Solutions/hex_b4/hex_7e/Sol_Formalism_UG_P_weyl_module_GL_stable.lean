-- Prove2me | solution 1 for Formalism.UG.P.weyl_module_GL_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T13:03:38.653354+00:00
-- url     : https://prove2.me/submissions/37b9acd9-3f8e-41b6-8fea-de1b55dfcbf0

import Definitions.hex_2a.hex_90.Def_Formalism_SatakeDualWeyl_StatementW
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Theorems.hex_01.hex_72.Thm_Formalism_UG_P_wlocal_global

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.UG Formalism.UG.P
open Formalism.GradedWeylDivisibility
namespace Formalism.UG.P
theorem _root_.solution : Formalism.UG.WeylGLStable := wlocal_global
end Formalism.UG.P
