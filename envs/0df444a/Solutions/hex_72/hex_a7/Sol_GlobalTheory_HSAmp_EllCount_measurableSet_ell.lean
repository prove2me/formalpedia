-- Prove2me | solution 1 for GlobalTheory.HSAmp.EllCount.measurableSet_ell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:13:34.248326+00:00
-- url     : https://prove2.me/submissions/9eed0d33-3b31-4e02-960f-0f5be5d20b1c

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_05.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqLintegral
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.EllCount
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.HSAmp.EllCount
theorem _root_.solution (A : Matrix ι ι ℝ) (c : ℝ) : MeasurableSet {x : ι → ℝ | bf A x x ≤ c} := by
  refine measurableSet_le ?_ measurable_const
  unfold bf
  fun_prop
end GlobalTheory.HSAmp.EllCount
