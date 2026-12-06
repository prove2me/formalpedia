-- Prove2me | solution 1 for GlobalTheory.FamCont.smul_mem_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:48:19.531902+00:00
-- url     : https://prove2.me/submissions/548ea6d5-8102-4b81-b9c3-5a1794f052c2

import Mathlib
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientContinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.Chamber Finset
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.FamCont
namespace GlobalTheory.FamCont
theorem _root_.solution {k : ℕ} {l : A0 k} (hl : l ∈ generic k) {t : ℝ} (ht : t ≠ 0) : t • l ∈ generic k := by
  intro P hP R hR u hu
  rw [real_inner_smul_left]
  exact mul_ne_zero ht (hl P hP R hR u hu)
end GlobalTheory.FamCont
