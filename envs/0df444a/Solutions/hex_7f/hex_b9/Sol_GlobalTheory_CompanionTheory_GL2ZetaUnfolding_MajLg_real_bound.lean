-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg.real_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:49:59.081669+00:00
-- url     : https://prove2.me/submissions/c6f211e6-199c-4bad-966c-04b1b2927fe8

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_6c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_fd.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBoundOnBoundedRows
import Definitions.hex_84.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIntegralDominatedBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2ZetaUnfolding
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2ZetaUnfolding GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
theorem _root_.solution {u v m w C τ δ : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : w ≤ C * m ^ δ) :
    u⁻¹ * (w * (u * v ^ 2) ^ (τ + 1 / 2)) ≤ v * C * (m ^ δ * u ^ (τ - 1 / 2) * v ^ (2 * τ)) := by
  have e1 : (u * v ^ 2) ^ (τ + 1 / 2) = u ^ (τ - 1 / 2) * u * (v ^ (2 * τ) * v) := by
    rw [Real.mul_rpow hu.le (by positivity), ← Real.rpow_natCast v 2, ← Real.rpow_mul hv.le]
    have a1 : u ^ (τ + 1 / 2) = u ^ (τ - 1 / 2) * u := by
      rw [← Real.rpow_add_one hu.ne']; congr 1; ring
    have a2 : v ^ (((2 : ℕ) : ℝ) * (τ + 1 / 2)) = v ^ (2 * τ) * v := by
      rw [← Real.rpow_add_one hv.ne']; congr 1; push_cast; ring
    rw [a1, a2]
  have hP : 0 ≤ u ^ (τ - 1 / 2) * (v ^ (2 * τ) * v) := by positivity
  have e2 : u⁻¹ * (w * (u * v ^ 2) ^ (τ + 1 / 2)) = w * (u ^ (τ - 1 / 2) * (v ^ (2 * τ) * v)) := by
    rw [e1]; field_simp
  have e3 : v * C * (m ^ δ * u ^ (τ - 1 / 2) * v ^ (2 * τ)) =
      C * m ^ δ * (u ^ (τ - 1 / 2) * (v ^ (2 * τ) * v)) := by ring
  rw [e2, e3]
  exact mul_le_mul_of_nonneg_right hw hP
end GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
