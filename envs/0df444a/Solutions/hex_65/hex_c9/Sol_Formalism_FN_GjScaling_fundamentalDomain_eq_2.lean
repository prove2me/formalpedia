-- Prove2me | solution 2 for Formalism.FN.GjScaling.fundamentalDomain_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:30.128011+00:00
-- url     : https://prove2.me/submissions/3647e0a0-5e47-4256-b406-812db955edbe

import Definitions.hex_46.hex_e9.Def_Formalism_SuccessiveMinima_DefsMink
import Definitions.hex_fb.hex_01.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_GjScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module Metric Set
open scoped Pointwise ENNReal
noncomputable section
open Formalism Formalism.FN
open Formalism.FN.GjScaling
variable {ι : Type*} [Fintype ι]
theorem solution : ZSpan.fundamentalDomain (Pi.basisFun ℝ ι) = Qv ι := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
