-- Prove2me | solution 1 for GlobalTheory.Up.DivMetricPf.divMetric_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:07.171911+00:00
-- url     : https://prove2.me/submissions/5ccbbf8b-f5e4-4d0b-a5e8-4df4d911ecfc

import Mathlib
import Definitions.hex_68.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_SumNormSqWPos
import Definitions.hex_58.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PnormInvStatement
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_0e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OfRealRpowNegLe
import Theorems.hex_d4.hex_96.Thm_GlobalTheory_Up_DivMetricPf_measurable_Wdiv
import Theorems.hex_28.hex_bb.Thm_GlobalTheory_Up_DivMetricPf_Wdiv_rmul
import Theorems.hex_83.hex_f6.Thm_GlobalTheory_Up_DivMetricPf_Wdiv_lact
import Theorems.hex_8a.hex_e1.Thm_GlobalTheory_Up_DivMetricPf_Wdiv_lower
import Theorems.hex_0d.hex_74.Thm_GlobalTheory_Up_Wdiv_eq_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.DivMetricPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (Xa : ArchInM X) (Fl : FlatM X Xa) (n : ℕ)
namespace GlobalTheory.Up.DivMetricPf
theorem _root_.solution :
    (NfacRmulStatement (E := E) ∧ NfacLactStatement (E := E) ∧ PnormInvStatement (E := E)) →
      GlobalTheory.Up.DivMetric (E := E) := by
  intro h r X Xa Fl n hn
  exact ⟨⟨measurable_Wdiv Xa Fl n, fun x hx b hb => Wdiv_rmul Xa Fl n h.1 hx hb,
    fun γ hγ x hx => Wdiv_lact Xa Fl n h.2.1 hγ hx⟩, Wdiv_lower Xa Fl n hn,
    fun x hx hs => Wdiv_eq_exp Xa Fl n hx hs⟩
end GlobalTheory.Up.DivMetricPf
