-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_coefficient_field_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:08:15.089463+00:00
-- url     : https://prove2.me/submissions/5050b54a-0fa3-46e2-ad39-8fa184c1ee3b

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.MainNotions.ModuliIntegralCharts
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (p : ℕ) (hp : p.Prime) : Nonempty (CF p) :=
  haveI : Fact p.Prime := ⟨hp⟩
  ⟨cfPadic p⟩
end Formalism.MainNotions.DIV.Inh
