-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalInt.det_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:37:52.175278+00:00
-- url     : https://prove2.me/submissions/2446a524-2aa0-4e92-905e-54da7000028c

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_56.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealWhittakerInverse
import Definitions.hex_d2.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUnipotentFourierIntegral
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_0e.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegralBoundOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Ad3 Ad3.LR Ad3.LR.C Ad3.LR.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalInt
namespace GlobalTheory.CompanionTheory.PrimalInt
theorem _root_.solution (A c2 σ : ℝ) (hA : 0 < A) (hc : 0 ≤ c2) :
    A ^ (-(1 : ℝ) / 2) * (A⁻¹ ^ (1 / 2 - σ) * (c2 / A ^ 2) ^ ((2 * σ - 1) / 2)) =
      A ^ (-σ) * c2 ^ ((2 * σ - 1) / 2) := by
  have h1 : A⁻¹ ^ (1 / 2 - σ) = A ^ (σ - 1 / 2) := by
    rw [Real.inv_rpow hA.le, ← Real.rpow_neg hA.le]
    congr 1
    ring
  have h2 : (A ^ 2) ^ ((2 * σ - 1) / 2) = A ^ (2 * σ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    congr 1
    push_cast
    ring
  have h4 : (c2 / A ^ 2) ^ ((2 * σ - 1) / 2) = c2 ^ ((2 * σ - 1) / 2) * A ^ (-(2 * σ - 1)) := by
    rw [Real.div_rpow hc (by positivity), h2, Real.rpow_neg hA.le, div_eq_mul_inv]
  rw [h1, h4]
  have h3 : A ^ (-(1 : ℝ) / 2) * (A ^ (σ - 1 / 2) * (c2 ^ ((2 * σ - 1) / 2) * A ^ (-(2 * σ - 1)))) =
      (A ^ (-(1 : ℝ) / 2) * A ^ (σ - 1 / 2) * A ^ (-(2 * σ - 1))) * c2 ^ ((2 * σ - 1) / 2) := by ring
  rw [h3, ← Real.rpow_add hA, ← Real.rpow_add hA]
  congr 2
  ring
end GlobalTheory.CompanionTheory.PrimalInt
