-- Prove2me | solution 2 for Formalism.L2.Rows.rE_eq_rOp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:17:53.220625+00:00
-- url     : https://prove2.me/submissions/fd69ba9e-abda-4286-9877-edb0b074b465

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
theorem solution (P : Subgroup Gp) (ψ : P →* D.what₂.LLˣ) (t : T) :
    rE D A P ψ t = rOp D A P ψ t (idemOf A.X) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
