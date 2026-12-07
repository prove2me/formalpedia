-- Prove2me | solution 2 for Formalism.REAL.word_action_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:24.456877+00:00
-- url     : https://prove2.me/submissions/80857ca7-56ba-45f2-bdae-1df868c8e45d

import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_53.hex_32.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactCasimirHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Finset
noncomputable section
open Formalism Formalism.REAL
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} {ε : Fin n → Bool}
  {F : Fin n → Fin n → Module.End ℂ V}
theorem solution (p : Fin n × Fin n) (w : List (Fin n × Fin n)) (x : V) :
    ew F (p :: w) x = F p.1 p.2 (ew F w x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
