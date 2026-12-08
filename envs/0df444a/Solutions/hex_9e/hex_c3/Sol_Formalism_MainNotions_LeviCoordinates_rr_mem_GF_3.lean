-- Prove2me | solution 3 for Formalism.MainNotions.LeviCoordinates.rr_mem_GF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:20.934712+00:00
-- url     : https://prove2.me/submissions/31b0f0f2-6787-4d3f-be83-0939b239fbdc

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix
open scoped TensorProduct
open Formalism.MainNotions.S
theorem solution (I : AutInst) (x : I.GA) : x ∈ rr_GF I ↔ x ∈ I.GFset := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold rr_GF; try unfold I.GFset; first | tauto | simp_all | grind | aesop)
