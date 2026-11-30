-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.leviV_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:24:04.106258+00:00
-- url     : https://prove2.me/submissions/cc7cef6b-d897-4fda-84d4-8be254efd5e0

import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
import Definitions.hex_4f.hex_a9.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ImportsAlt
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution (g : V n → ℂ) (z : V n) (t : ℝ) (ξ : Fin n → ℂ) :
    (leviV n g z (fun j => (t : ℂ) * ξ j)).re = t ^ 2 * (leviV n g z ξ).re := by
  have h : leviV n g z (fun j => (t : ℂ) * ξ j) = ((t ^ 2 : ℝ) : ℂ) * leviV n g z ξ := by
    simp only [leviV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [h, Complex.re_ofReal_mul]
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
