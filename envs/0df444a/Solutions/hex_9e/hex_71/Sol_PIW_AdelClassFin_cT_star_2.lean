-- Prove2me | solution 2 for PIW.AdelClassFin.cT_star
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:19.945487+00:00
-- url     : https://prove2.me/submissions/b09a3199-92bb-4fff-a448-a8e3d2e57689

import Mathlib
import Definitions.hex_15.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_HformSelfStar
import Definitions.hex_a9.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_HformSingleLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.AdelClassFin
open Formalism.UG
open scoped Matrix
variable {E : Type} [Field E] [StarRing E]
theorem solution {a b : Type} (A : Matrix a b E) : cT (starRingEnd E) A = Aᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
