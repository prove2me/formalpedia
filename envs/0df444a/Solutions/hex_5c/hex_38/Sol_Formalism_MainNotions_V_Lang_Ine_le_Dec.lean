-- Prove2me | solution 1 for Formalism.MainNotions.V.Lang.Ine_le_Dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:46:30.569602+00:00
-- url     : https://prove2.me/submissions/cdbaac91-39bd-4e8f-9b91-6a4fe7ff9d8e

import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Lang
open Formalism.ConjugateSelfDual
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
namespace Formalism.MainNotions.V.Lang
theorem _root_.solution (A : ValuationSubring (Ω)) : Ine (F := F) A ≤ Dec (F := F) A :=
  fun _ h => h.1
end Formalism.MainNotions.V.Lang
