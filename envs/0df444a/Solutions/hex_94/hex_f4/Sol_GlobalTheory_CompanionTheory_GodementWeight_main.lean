-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementWeight.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:00.178686+00:00
-- url     : https://prove2.me/submissions/beb6d39f-206e-4f87-8009-8760850ed35a

import Mathlib
import Definitions.hex_ac.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_StSmooth
import Definitions.hex_56.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealWhittakerInverse
import Theorems.hex_56.hex_2a.Thm_GlobalTheory_CompanionTheory_GodementWeight_measurable_weight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
namespace GlobalTheory.CompanionTheory.GodementWeight
theorem _root_.solution : ∀ k : ℕ, Measurable (fun h : Ad3.LR.M22 => Ad3.LR.Wm k (Matrix.of h)⁻¹ * Ad3.LR.sg (Matrix.of h).det * ((|(Matrix.of h).det| ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) :=
  GlobalTheory.CompanionTheory.GodementWeight.measurable_weight
end GlobalTheory.CompanionTheory.GodementWeight
