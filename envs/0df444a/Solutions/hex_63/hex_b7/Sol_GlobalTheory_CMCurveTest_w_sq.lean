-- Prove2me | solution 1 for GlobalTheory.CMCurveTest.w_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:34.516417+00:00
-- url     : https://prove2.me/submissions/7170a88c-6d39-46fb-908f-cdfe954e2c0e

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.CMCurveTest
namespace GlobalTheory.CMCurveTest
theorem _root_.solution {d : ℕ} (h4 : d % 4 = 3) {w : ℂ} (hw : w = (1 + Complex.I * √d) / 2) :
    w ^ 2 + (((1 + d) / 4 : ℕ) : ℂ) = w := by
  have h : ((((1 + d) / 4 : ℕ) : ℂ)) * 4 = 1 + d := by
    have : (1 + d) / 4 * 4 = 1 + d := by omega
    exact_mod_cast this
  have h2 : ((√d : ℝ) : ℂ) ^ 2 = d := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    simp
  rw [hw]
  linear_combination h / 4 + Complex.I ^ 2 * h2 / 4 + (d : ℂ) * Complex.I_sq / 4
end GlobalTheory.CMCurveTest
