-- Prove2me | solution 1 for UpperTheory.V.TR.expU_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:28:40.607504+00:00
-- url     : https://prove2.me/submissions/97336ac8-3ff8-4a04-be8a-00e4f6561f44

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable {ι : Type} [Fintype ι]
omit [Fintype ι]
namespace UpperTheory.V.TR
theorem _root_.solution (z : ι → ℝ) (i : ι) : (expU z).val i = Real.exp (z i) := rfl
end UpperTheory.V.TR
