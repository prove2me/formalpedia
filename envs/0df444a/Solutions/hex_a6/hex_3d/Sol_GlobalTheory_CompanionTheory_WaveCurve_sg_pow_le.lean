-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.sg_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:29:52.755807+00:00
-- url     : https://prove2.me/submissions/8333bad5-7776-4ec9-8fe6-57f9e62d917b

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Theorems.hex_8c.hex_51.Thm_GlobalTheory_CompanionTheory_WaveCurve_sg_norm_sq
import Theorems.hex_ae.hex_1d.Thm_GlobalTheory_CompanionTheory_WaveCurve_pow_le_one_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve
open PositivityTheory.RgBcC.Fc
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))
namespace GlobalTheory.CompanionTheory.WaveCurve
theorem _root_.solution (y : ℝ) {k N : ℕ} (hk : k ≤ 4 * N) : ‖sg(y)‖ ^ k ≤ (1 + y ^ 2) ^ N := by
  have h := pow_le_one_add ‖sg(y)‖ (norm_nonneg _) hk
  have h4 : ‖sg(y)‖ ^ 4 = y ^ 2 := by
    have : ‖sg(y)‖ ^ 4 = (‖sg(y)‖ ^ 2) ^ 2 := by ring
    rw [this, sg_norm_sq, sq_abs]
  rwa [h4] at h
end GlobalTheory.CompanionTheory.WaveCurve
