-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.coeff_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:50:48.329683+00:00
-- url     : https://prove2.me/submissions/de783aa1-3803-4818-80cd-259b4f85510e

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.LF ReciprocityTheory.ChartRestriction.G.LF.InvFun
variable {σ R : Type} [CommRing R]
variable [Fintype σ] [DecidableEq σ] (φ : σ → MvPowerSeries σ R) (L M : Matrix σ σ R)
  (hnl : ∀ i, 2 ≤ (nl φ L i).order)
namespace ReciprocityTheory.ChartRestriction.G.LF.InvFun
theorem _root_.solution (i : σ) (e : σ →₀ ℕ) : coeff e (lim φ L M i) = coeff e (it φ L M e.degree i) := rfl
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
