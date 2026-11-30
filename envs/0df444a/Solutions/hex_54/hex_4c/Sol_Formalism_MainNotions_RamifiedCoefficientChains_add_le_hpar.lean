-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.add_le_hpar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:42:30.764327+00:00
-- url     : https://prove2.me/submissions/a1a06813-2c57-4590-b9c6-59079d1ee7be

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (n : ℕ) [NeZero n] (b : ZMod n → ℕ) (S : ℕ) (i : ZMod n) :
    b i + S ≤ hpar n b S :=
  Nat.add_le_add_right (Finset.le_sup (f := b) (Finset.mem_univ i)) S
end Formalism.MainNotions.RamifiedCoefficientChains
