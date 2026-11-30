-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.lin_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:58:40.961882+00:00
-- url     : https://prove2.me/submissions/5b09f306-6c55-4425-b81a-aa23dfbdf2cb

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
variable [Fintype σ] [DecidableEq σ]
namespace ReciprocityTheory.ChartRestriction.G.LF.InvFun
theorem _root_.solution (A : Matrix σ σ R) (f g : σ → MvPowerSeries σ R) (i : σ) :
    lin A f i - lin A g i = lin A (fun j => f j - g j) i := by
  simp only [lin, ← Finset.sum_sub_distrib, mul_sub]
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
