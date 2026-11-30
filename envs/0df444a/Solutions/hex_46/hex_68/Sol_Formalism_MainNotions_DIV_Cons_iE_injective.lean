-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Cons.iE_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:42.445061+00:00
-- url     : https://prove2.me/submissions/e5478f3a-857f-47a0-b5d4-55ef84beb55e

import Mathlib
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Theorems.hex_1e.hex_3f.Thm_Formalism_MainNotions_DIV_Cons_oEOs_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Cons
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
variable (D : D7) (hinj : Function.Injective D.what₂.OtoLL)
namespace Formalism.MainNotions.DIV.Cons
theorem _root_.solution (B : WeightFamilies.Prov D) : Function.Injective (iE D hinj B) :=
  B.eO.symm.injective.comp (oEOs_injective D hinj)
end Formalism.MainNotions.DIV.Cons
