-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Model.stepPot_pos_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:56:06.217912+00:00
-- url     : https://prove2.me/submissions/edcc6d47-ffdd-4528-a0f8-a241b9c34a34

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Theorems.hex_f8.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_det_head_one
import Theorems.hex_f5.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_det_head_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.Model
theorem _root_.solution (z : ℂ) :
    stepPot 2 2 0 !![1, 0; z, 1] = (1 / 2) * Real.log (1 + ‖z‖ ^ 2) := by
  have : stepPot 2 2 0 !![1, 0; z, 1]
      = gramLog (sigForm 2 2) 1 !![1, 0; z, 1] - gramLog (sigForm 2 2) 0 !![1, 0; z, 1] := by
    simp [stepPot]
  have h : gramOf (sigForm 2 2) !![1, 0; z, 1] 0 0 = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp [gramOf, sigForm, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, Complex.conj_mul']
  rw [this, gramLog, gramLog, det_head_one, det_head_zero, h, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  simp
end GlobalTheory.CompanionTheory.Ar.PB.Model
