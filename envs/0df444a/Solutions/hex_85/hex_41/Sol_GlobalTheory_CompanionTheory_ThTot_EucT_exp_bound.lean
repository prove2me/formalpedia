-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTot.EucT.exp_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:21:34.569119+00:00
-- url     : https://prove2.me/submissions/6e5e10bc-3d8d-418d-b592-f7a75818d1d4

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_86.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuclideanTotal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.EucT
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
namespace GlobalTheory.CompanionTheory.ThTot.EucT
theorem _root_.solution (a b : ℝ) (ha : 0 < a) (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Real.exp (b * r - a * r ^ 2) ≤
      ((n.factorial : ℝ) * Real.exp (1 + (1 + b) ^ 2 / (4 * a))) * (1 + r) ^ (-(n : ℝ)) := by
  have h1 : (1 + r) ^ n / (n.factorial : ℝ) ≤ Real.exp (1 + r) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have h1' : (1 + r) ^ n ≤ (n.factorial : ℝ) * Real.exp (1 + r) := by
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h2 : (1 + r) + (b * r - a * r ^ 2) ≤ 1 + (1 + b) ^ 2 / (4 * a) := by
    have e : (1 + b) ^ 2 / (4 * a) - ((1 + b) * r - a * r ^ 2) = (1 + b - 2 * a * r) ^ 2 / (4 * a) := by
      field_simp
      ring
    have h3 : 0 ≤ (1 + b - 2 * a * r) ^ 2 / (4 * a) := by positivity
    nlinarith
  have hp : 0 < (1 + r) ^ n := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hp]
  calc Real.exp (b * r - a * r ^ 2) * (1 + r) ^ n
      ≤ Real.exp (b * r - a * r ^ 2) * ((n.factorial : ℝ) * Real.exp (1 + r)) := by gcongr
    _ = (n.factorial : ℝ) * Real.exp ((1 + r) + (b * r - a * r ^ 2)) := by
        rw [Real.exp_add (1 + r) (b * r - a * r ^ 2)]; ring
    _ ≤ _ := by gcongr
end GlobalTheory.CompanionTheory.ThTot.EucT
