-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.red_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:40:46.500145+00:00
-- url     : https://prove2.me/submissions/ce7fd47b-1a48-42c2-883d-bf24305612d8

import Mathlib
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
open Module PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {R : Type} [AddCommGroup R] [Module O R]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
theorem _root_.solution (k c : ℕ) (l : O) (a : PowerSeries O) :
    red k c l (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := rfl
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
