-- Prove2me | solution 3 for Formalism.FN.GjScaling.fundamentalDomain_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:49.317135+00:00
-- url     : https://prove2.me/submissions/31718db5-7c16-4171-a76d-c9d1cdcf3292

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ZSpan.fundamentalDomain; try unfold Pi.basisFun; first | rfl | ring | abel | norm_num | simp_all | grind)
