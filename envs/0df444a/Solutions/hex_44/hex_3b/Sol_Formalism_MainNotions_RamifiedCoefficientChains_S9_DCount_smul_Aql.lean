-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.smul_Aql
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:04:43.611775+00:00
-- url     : https://prove2.me/submissions/5acd3bf4-c3cc-4f06-b2bf-9baed6d52d21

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
theorem _root_.solution (k c : ℕ) (l a : O) (y : Aql O k c l) :
    a • y = Ideal.Quotient.mk _ (C a) * y := by
  rw [Algebra.smul_def]; rfl
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
