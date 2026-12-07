-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSUnram.norm_hs_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T10:01:04.213415+00:00
-- url     : https://prove2.me/submissions/78c2dba0-3db3-43a4-b661-1654aa3df279

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d2.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedCharacterEquivariance
import Definitions.hex_06.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedDiagonalAction
import Definitions.hex_32.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnramifiedGaugeEstimate
import Definitions.hex_30.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeEsymmLMulSchur
import Definitions.hex_50.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnram
theorem solution {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (n : ℕ) :
    ‖hs α β n‖ ≤ (n : ℝ) + 1 := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    simp only [hs, Nat.cast_add, Nat.cast_one]
    calc
      ‖α ^ (n + 1) + β * hs α β n‖ ≤ ‖α ^ (n + 1)‖ + ‖β * hs α β n‖ := norm_add_le _ _
      _ = 1 + ‖hs α β n‖ := by rw [norm_pow, hα, one_pow, norm_mul, hβ, one_mul]
      _ ≤ (n : ℝ) + 1 + 1 := by linarith
