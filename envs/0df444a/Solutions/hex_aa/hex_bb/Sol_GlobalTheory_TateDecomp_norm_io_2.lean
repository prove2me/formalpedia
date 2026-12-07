-- Prove2me | solution 2 for GlobalTheory.TateDecomp.norm_io
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:42.715352+00:00
-- url     : https://prove2.me/submissions/b114c520-0db7-48c1-85b2-fe2cf28c5718

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_f7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersEqSumZetaPowStatement
import Definitions.hex_b0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDecompositionCompletedCyclotomicIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.TateDecomp
variable {l : ℕ} [Fact l.Prime]
theorem solution (x : Om l) : ‖io l x‖ = ‖x‖ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
