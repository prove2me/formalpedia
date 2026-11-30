-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.pow_le_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:06:08.858949+00:00
-- url     : https://prove2.me/submissions/20b4fa14-c372-49a4-a424-47f2b47ab47c

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve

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
theorem _root_.solution (a : ℝ) (ha : 0 ≤ a) {k N : ℕ} (hk : k ≤ 4 * N) :
    a ^ k ≤ (1 + a ^ 4) ^ N := by
  rcases le_total a 1 with h | h
  · calc a ^ k ≤ 1 := pow_le_one₀ ha h
      _ ≤ (1 + a ^ 4) ^ N := one_le_pow₀ (by nlinarith [pow_nonneg ha 4])
  · calc a ^ k ≤ a ^ (4 * N) := pow_le_pow_right₀ h hk
      _ = (a ^ 4) ^ N := pow_mul a 4 N
      _ ≤ (1 + a ^ 4) ^ N := by
        apply pow_le_pow_left₀ (pow_nonneg ha 4); linarith
end GlobalTheory.CompanionTheory.WaveCurve
