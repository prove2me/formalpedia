-- Prove2me | solution 2 for Formalism.L2.SG.Pf.smul_O
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:07.17456+00:00
-- url     : https://prove2.me/submissions/14e760c4-64a5-4375-a171-0a5b4a087934

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V)
theorem solution (s : 𝓞 E) (x : S.V) : s • x = ((s : E)) • x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
