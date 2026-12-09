-- Prove2me | solution 1 for Formalism.L2.Col.twZrExt_inX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:41:28.546624+00:00
-- url     : https://prove2.me/submissions/ff5f7d21-b511-4fcd-9b0b-4fa5df9e2d19

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Theorems.hex_f5.hex_2f.Thm_Formalism_L2_Col_twZrExt_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [Field k] {n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (g : (Fin n → k) ≃ₗ[k] (Fin n → k)) (x : Fin n → k) :
    twZrExt (c := c) g (Loc.inX k n c x) = Loc.inX k n c (g x) := by
  rw [twZrExt_apply, twZrMap_apply, twZrPr_inX, sub_self, add_zero]
  rfl
end Formalism.L2.Col
