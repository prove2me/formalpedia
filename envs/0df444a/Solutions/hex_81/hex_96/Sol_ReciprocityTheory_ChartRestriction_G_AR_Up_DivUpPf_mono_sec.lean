-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.DivUpPf.mono_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:00:03.193563+00:00
-- url     : https://prove2.me/submissions/4b8bf8f2-cb8e-414c-9a10-94e2b907d52a

import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_57.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStartPf
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_b6.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivCoreUpPf
import Theorems.hex_d1.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_sec_pow
import Theorems.hex_65.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_sec_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
open scoped ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ReciprocityTheory.ChartRestriction.G.AR.Up.DivUpPf
variable {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.DivUpPf
theorem _root_.solution {Xa : ArchInM X} (Fl : FlatM X Xa) (α : Fin (nd X) → ℕ) :
    X.IsSec ((∑ k, α k) • Xa.L) (monoM X Fl.s α) := by
  have h := DivSt.sec_prod X Finset.univ (fun k => α k • Xa.L)
    (fun k _ => DivSt.sec_pow X (Fl.s_van k).1.1.1 (α k))
  rw [Finset.sum_smul]
  exact h
end ReciprocityTheory.ChartRestriction.G.AR.Up.DivUpPf
