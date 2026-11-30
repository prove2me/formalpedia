-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.hform_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:25:18.30116+00:00
-- url     : https://prove2.me/submissions/2b1c384f-c53d-45eb-a596-582e8ddc8f1a

import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Mathlib
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_ce.hex_96.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LengthInverseBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (x x' y : Fin n → E) : hform σ J (x + x') y = hform σ J x y + hform σ J x' y := by
  simp only [Formalism.UG.hform, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
end Formalism.L2.GlobalTheoryTheory.Br
