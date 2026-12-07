-- Prove2me | solution 2 for Formalism.L2.G.Pend.kapG_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:13:52.916628+00:00
-- url     : https://prove2.me/submissions/9749826a-1d00-486b-8b22-c32a99a38f1c

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
theorem solution (j : ℕ) (c : X.Lv.comp j) (γ : (X.Lv.lev j c).Γ) :
    kapG X Kc j c γ = chiC X Kc j c γ * cA X Kc j (gamAt X j c γ) * pP X Kc j (gamAt X j c γ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
