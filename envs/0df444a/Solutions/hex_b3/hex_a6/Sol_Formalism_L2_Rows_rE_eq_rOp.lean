-- Prove2me | solution 1 for Formalism.L2.Rows.rE_eq_rOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:48:56.863239+00:00
-- url     : https://prove2.me/submissions/f4a34413-0ad6-432d-a1c4-b85bd9c54a5d

import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef
variable (D : D7) {Gp : Type} [Group Gp] [Fintype Gp] {Pl0 T : Type} {m : ℕ}
  (A : FamIn D.what₂.LL Gp Pl0 T m)
namespace Formalism.L2.Rows
theorem _root_.solution (P : Subgroup Gp) (ψ : P →* D.what₂.LLˣ) (t : T) :
    rE D A P ψ t = rOp D A P ψ t (idemOf A.X) := rfl
end Formalism.L2.Rows
