-- Prove2me | solution 1 for GlobalTheory.CxForm.bas_single_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:12:21.481574+00:00
-- url     : https://prove2.me/submissions/fbb273b6-0755-4e37-b0cf-95733dbe0024

import Mathlib
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTorusActionRot
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BasSingleMulSelf
import Theorems.hex_0e.hex_57.Thm_GlobalTheory_CxForm_bas_singleton
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm
namespace GlobalTheory.CxForm
theorem _root_.solution {n : ℕ} (a : Fin (n + n)) : bas n {a} * bas n {a} = 0 := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective a
  rw [bas_singleton]
  exact ExteriorAlgebra.ι_sq_zero _
end GlobalTheory.CxForm
