-- Prove2me | solution 1 for Formalism.IndefR.NX.xiRed_isXiRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:18:30.614202+00:00
-- url     : https://prove2.me/submissions/b66829b9-4a26-484e-a1b0-2cec3eb4fd24

import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Theorems.hex_78.hex_76.Thm_Formalism_IndefR_NX_xiRed_cond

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
theorem _root_.solution (kv : Σ k : Fin 2, D.nd.PlG k) : IsXiRes D kv (xiRed D kv) := by
  have hP := xiRed_cond D kv
  have hx : xiRed D kv = hP.choose := by
    unfold Formalism.L2.NX.xiRed
    rw [dif_pos hP]
  rw [hx]
  exact hP.choose_spec
end Formalism.IndefR.NX
