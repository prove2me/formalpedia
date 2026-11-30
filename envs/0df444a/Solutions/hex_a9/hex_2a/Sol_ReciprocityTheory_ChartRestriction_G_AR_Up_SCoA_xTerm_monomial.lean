-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA.xTerm_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:48:25.897224+00:00
-- url     : https://prove2.me/submissions/8f1c7349-ee93-4f4e-875e-bb8a132327d5

import Mathlib
import Definitions.hex_60.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
open MvPolynomial
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*} [Fintype ι]
  {K : Type*} [CommSemiring K] (σ : K →+* ℂ)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
theorem _root_.solution {R : Type*} [CommSemiring R] (ψ : MvPolynomial ι K →+* R) (s : R) (i : ι)
    (n : ℕ) (c : MvPolynomial ι K) : xTerm ψ s i (Polynomial.monomial n c) = ψ (pderiv i c) * s ^ n := by
  unfold xTerm
  exact Polynomial.sum_monomial_index _ _ (by simp)
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
