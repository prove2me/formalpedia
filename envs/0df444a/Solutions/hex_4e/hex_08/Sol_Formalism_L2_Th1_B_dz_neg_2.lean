-- Prove2me | solution 2 for Formalism.L2.Th1.B.dz_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:13:19.153529+00:00
-- url     : https://prove2.me/submissions/1d66e077-00d0-44ab-ae72-f83c77854eca

import Mathlib
import Definitions.hex_ef.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementA
import Definitions.hex_06.hex_ed.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_WeierstrassReducedEquations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B
open PowerSeries
variable {K : Type} [Field K] [CharZero K]
theorem solution (f : PowerSeries K) : dz (-f) = -dz f := by 
  first | rfl | exact map_neg _ _
