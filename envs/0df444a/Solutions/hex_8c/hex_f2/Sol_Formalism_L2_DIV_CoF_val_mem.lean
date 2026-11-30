-- Prove2me | solution 1 for Formalism.L2.DIV.CoF.val_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T20:19:10.815019+00:00
-- url     : https://prove2.me/submissions/f7c82bc6-54c6-4d36-b0b0-021fe3cd6e50

import Mathlib
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_98.hex_56.Def_Formalism_LocalToGlobal_UnitaryNorms_IotaABijective
import Definitions.hex_23.hex_3c.Def_Formalism_QuotientMetricDivisors_RatHermLcvTwist
import Definitions.hex_fa.hex_ad.Def_Formalism_LocalToGlobal_Divisibility_ConjugationAtDistinguishedPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.L2.Host Formalism.DivisionValues
open Formalism.L2.DIV.CoF
variable (ι : Qb →+* ℂ) (LL : Fld)
namespace Formalism.L2.DIV.CoF
theorem _root_.solution (x : CoF ι LL) : val ι LL x ∈ LL := (show LL from x).property
end Formalism.L2.DIV.CoF
