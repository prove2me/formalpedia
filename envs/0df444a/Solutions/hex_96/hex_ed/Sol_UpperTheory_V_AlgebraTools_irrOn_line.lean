-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.irrOn_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:24.744321+00:00
-- url     : https://prove2.me/submissions/f8a8a771-2de4-49e9-9a44-74b5ba19397c

import Mathlib
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IsIrreducibleIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution (ρ : Representation k G k) (H : Subgroup G) : IrrOn ρ H :=
  fun W _ => Ideal.eq_bot_or_top W
end UpperTheory.V.AlgebraTools
