-- Prove2me | solution 2 for Formalism.WeaklyAdmissibleFiltrations.exwa_finrank
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:29.953573+00:00
-- url     : https://prove2.me/submissions/97daa221-0331-4510-ab34-59a4702787ec

import Definitions.hex_43.hex_98.Def_Formalism_WeaklyAdmissibleFiltrations_CocyclesFunctorial
import Definitions.hex_d9.hex_3e.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_ExwaFiltrationNegOneEqSpanSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations
open Module
variable {LL : Type} [Field LL] {n : ℕ} [NeZero n]
theorem solution : finrank LL (ZMod n → LL) = n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
