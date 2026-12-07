-- Prove2me | solution 2 for Formalism.L2.SG.Saturated.latSpan_aaS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:37:00.172581+00:00
-- url     : https://prove2.me/submissions/9493558a-afac-441e-a2b7-f250886fe7dd

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
theorem solution {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) : latSpan (aaS D) F0.e = XS D F0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
