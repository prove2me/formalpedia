-- Prove2me | solution 2 for Formalism.ZF.perron_continuous_mxS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:25:51.458392+00:00
-- url     : https://prove2.me/submissions/eb8b917a-7bff-4381-b407-4d1a25c582e8

import Mathlib
import Definitions.hex_56.hex_ef.Def_Formalism_ZeroFreeRegion_SmallHeightLogDeriv
import Definitions.hex_85.hex_33.Def_Formalism_ZetaNonvanishing_MellinSgen
import Definitions.hex_87.hex_96.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_Perron
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory Set Filter Topology ArithmeticFunction
open scoped LSeries.notation
noncomputable section
open Formalism Formalism.ZF
theorem solution (n : ℕ) : Continuous (Formalism.mxS n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Formalism.mxS; first | fun_prop | continuity | measurability | simp_all | aesop)
