-- Prove2me | solution 1 for GlobalTheory.OrbitSum.finite_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:28:49.844532+00:00
-- url     : https://prove2.me/submissions/f801102a-5fb0-4cc5-a336-f04264ab4f84

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_90.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralInvariantChartSetLeMulFundamentalSet
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsMixedProj
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_88.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumExpPotentialUniformBound
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_Up_IsPole_rmul
import Theorems.hex_c2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cont_cpt
import Theorems.hex_b1.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_orth_mem_dom
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal Matrix
open GlobalTheory GlobalTheory.OrbitSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.OrbitSum
theorem _root_.solution (X : Data E r) {x0 : Frame X.Ψ r} (h0 : IsOrth X x0) (hPD : PropDisc X) :
    ∃ ρ : ℝ, 0 < ρ ∧ {γ : GL (Fin r) E | γ ∈ X.Γ ∧ ∃ z ∈ Metric.ball (0 : V (nd X)) ρ,
      ∃ z' ∈ Metric.ball (0 : V (nd X)) ρ, ∃ b ∈ Bor X.Ψ r,
        lact γ (cpt X x0 z) = rmul (cpt X x0 z') b}.Finite := by
  have hd := IW.orth_mem_dom X x0 h0
  obtain ⟨U, hU, U', hU', hfin⟩ := hPD x0 hd x0 hd
  have hc := (FundSetPf.cont_cpt X x0).continuousAt (x := 0)
  rw [ContinuousAt, IW.cpt_zero] at hc
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (hc (Filter.inter_mem hU hU'))
  refine ⟨ρ, hρ, hfin.subset ?_⟩
  rintro γ ⟨hγ, z, hz, z', hz', b, hb, e⟩
  exact ⟨hγ, _, (hball hz).1, _, (hball hz').2, b, hb, e⟩
end GlobalTheory.OrbitSum
