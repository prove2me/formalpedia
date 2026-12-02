-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SchubertCoordinates.cpt_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:02:17.863259+00:00
-- url     : https://prove2.me/submissions/bff20230-f364-4cb6-8404-18c20011b5cc

import Definitions.hex_d9.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_Bridge
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_12.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfG
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.T0 ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates
noncomputable section
open ReciprocityTheory.ChartRestriction.G.AR.Up.SchubertCoordinates
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem _root_.solution (X : FD.Data E r) (x : Frame X.Ψ r) : cpt X x 0 = x  := by
  unfold ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt ReciprocityTheory.ChartRestriction.G.FD.rmul
  funext τ a b
  have h : ReciprocityTheory.ChartRestriction.G.FD.mat (ReciprocityTheory.ChartRestriction.G.AR.Inst.nmat X 0) τ = 1 := by
    ext i j
    simp [ReciprocityTheory.ChartRestriction.G.FD.mat, ReciprocityTheory.ChartRestriction.G.AR.Inst.nmat, Matrix.one_apply]
    intro hji
    rw [if_neg (ne_of_gt hji)]
    first | rfl | exact PiLp.zero_apply _ | simp [PiLp.zero_apply]
  show (ReciprocityTheory.ChartRestriction.G.FD.mat x τ * ReciprocityTheory.ChartRestriction.G.FD.mat (ReciprocityTheory.ChartRestriction.G.AR.Inst.nmat X 0) τ) a b = x τ a b
  rw [h, Matrix.mul_one]
  rfl

