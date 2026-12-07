-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealWeil.rWR_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:20:25.862195+00:00
-- url     : https://prove2.me/submissions/d549accc-6cdd-4300-b3b7-cc37b648da46

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolution
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
import Theorems.hex_50.hex_5c.Thm_GlobalTheory_CompanionTheory_RealWeil_ee_add
import Theorems.hex_2e.hex_6d.Thm_GlobalTheory_CompanionTheory_RealWeil_rWR_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Ad3.K Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealWeil
namespace GlobalTheory.CompanionTheory.RealWeil
theorem _root_.solution (a b d : ℝ) {c : ℝ} (hc : c ≠ 0) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR a b c d Φ z = Complex.I * sgR (-c) * ((|c|⁻¹ : ℝ) : ℂ) * (ee (a / c * Complex.normSq z) *
      Fr (fun u => ee (d / c * Complex.normSq u) * Φ u) (((-c⁻¹ : ℝ) : ℂ) * z)) := by
  rw [rWR_ne a b d hc, Fr, ← integral_const_mul (μ := volC) (ee (a / c * Complex.normSq z))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have e : (a * Complex.normSq z + d * Complex.normSq u - 2 * (conj z * u).re) / c =
      a / c * Complex.normSq z + (2 * (conj (((-c⁻¹ : ℝ) : ℂ) * z) * u).re + d / c * Complex.normSq u) := by
    have : (conj (((-c⁻¹ : ℝ) : ℂ) * z) * u).re = -c⁻¹ * (conj z * u).re := by
      rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
    rw [this]
    field_simp
    ring
  show ee _ * Φ u = ee _ * (ee _ * (ee _ * Φ u))
  rw [e, ee_add, ee_add]
  ring
end GlobalTheory.CompanionTheory.RealWeil
