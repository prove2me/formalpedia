-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD.sumL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:06:44.878149+00:00
-- url     : https://prove2.me/submissions/a17c0439-7924-494f-89a9-6d7cbd55ef99

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfN
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_37.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfD
import Theorems.hex_55.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivD_pnorm_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (x0 : Frame X.Ψ r) (bb : ℝ)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD
theorem _root_.solution {z : V (nd X)} (hz : z ∈ OmF X x0) {N : ℕ} (P : Fin N → Frame X.Ψ r → ℂ) :
    ∑ k, X.pnorm Xa.L (P k) (cpt X x0 z) ^ 2 =
      Real.exp (-phla X Xa.L (cpt X x0 z)) * ∑ k, ‖P k (cpt X x0 z)‖ ^ 2 := by
  have hx : cpt X x0 z ∈ X.dom := hz
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pnorm_sq X hx]
  ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD
