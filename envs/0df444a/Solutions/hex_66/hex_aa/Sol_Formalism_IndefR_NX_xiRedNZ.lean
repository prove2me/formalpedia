-- Prove2me | solution 1 for Formalism.IndefR.NX.xiRedNZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:36:06.496157+00:00
-- url     : https://prove2.me/submissions/47242e51-f0f4-40bb-8256-c475e80c8be3

import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Theorems.hex_6c.hex_3e.Thm_Formalism_IndefR_NX_xiRed_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable (D : D7)
namespace Formalism.IndefR.NX
theorem _root_.solution (D : D7) : XiRedNZ D :=
  fun kv => xiRed_ne_zero D kv
end Formalism.IndefR.NX
