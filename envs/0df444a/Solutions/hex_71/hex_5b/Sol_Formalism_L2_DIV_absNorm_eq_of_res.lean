-- Prove2me | solution 1 for Formalism.L2.DIV.absNorm_eq_of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:01:25.15539+00:00
-- url     : https://prove2.me/submissions/2a12d14e-bedf-48c8-b0cc-431d5a1cf826

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
variable (D : Formalism.BasicNotions.D7)
namespace Formalism.L2.DIV
theorem _root_.solution {PP : Pl D.host.E} {n : ℕ} (r : kP PP ≃+* ZMod n) [NeZero n] : Ideal.absNorm PP.asIdeal = n := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr r.toEquiv, Nat.card_zmod]
end Formalism.L2.DIV
