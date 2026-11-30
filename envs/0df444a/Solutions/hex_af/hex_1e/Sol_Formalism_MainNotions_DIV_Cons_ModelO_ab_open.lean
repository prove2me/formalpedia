-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Cons.ModelO.ab_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:16.729273+00:00
-- url     : https://prove2.me/submissions/6abe963b-8738-4f76-b8a7-965459550528

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_d5.hex_cf.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_AbelianAt
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Cons
attribute [instance] SCF.fld SCF.ultra SCF.ac SCF.cpl SCF.ch0
namespace Formalism.MainNotions.DIV.Cons
namespace ModelO
theorem _root_.solution {O : Type} [CommRing O] (M : ModelO O) : ∀ x ∈ M.U, AbelianAt M.G x :=
  fun x hx => ((M.U_iff x).1 hx).2
end ModelO
end Formalism.MainNotions.DIV.Cons
