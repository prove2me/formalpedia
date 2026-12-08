-- Prove2me | solution 1 for GlobalTheory.ThetaRecordCompare.side_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:02:13.716872+00:00
-- url     : https://prove2.me/submissions/b6496d9b-c073-4d84-bfcc-70934fdeb683

import Mathlib
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_b0.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaWeightedNorm
import Definitions.hex_be.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CfwMOfExtraBounds
import Definitions.hex_01.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BasePsiLeviLowerBound
import Definitions.hex_cb.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameThetaConstPos
import Theorems.hex_db.hex_67.Thm_GlobalTheory_FrameThetaCompare_T_pos
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_FrameThetaCompare_bdd_of_upper
import Theorems.hex_24.hex_eb.Thm_GlobalTheory_FrameThetaCompare_card_pos
import Theorems.hex_42.hex_93.Thm_GlobalTheory_FrameThetaCompare_chart_smooth
import Theorems.hex_e3.hex_ce.Thm_GlobalTheory_FrameThetaCompare_curvDe_eq_omRh
import Theorems.hex_ab.hex_b9.Thm_GlobalTheory_FrameThetaCompare_curvDe_nonneg
import Theorems.hex_f4.hex_88.Thm_GlobalTheory_FrameThetaCompare_curv_lin
import Theorems.hex_a2.hex_5b.Thm_GlobalTheory_FrameThetaCompare_frame_theta_const_pos
import Theorems.hex_41.hex_50.Thm_GlobalTheory_FrameThetaCompare_lower_iff
import Theorems.hex_40.hex_17.Thm_GlobalTheory_FrameThetaCompare_mem_SS_iff
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_FrameThetaCompare_smooth_of_chart
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_FrameThetaCompare_transfer
import Theorems.hex_3c.hex_a4.Thm_GlobalTheory_FrameThetaCompare_upper_iff
import Theorems.hex_0a.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_upper_iff
import Theorems.hex_0d.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_FD_IsotropicThreshold_c_pos
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos
import Theorems.hex_20.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_TwoSidedBoostBounds_c_pos
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates Topology
open scoped ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightedNorm
open GlobalTheory.FrameThetaCompare (transfer curv_lin diagForm chart_smooth smooth_of_chart mem_SS_iff lower_iff
  upper_iff bdd_of_upper curvDe_eq_omRh curvDe_nonneg card_pos)
open GlobalTheory GlobalTheory.ThetaRecordCompare
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {X : Data E r}
namespace GlobalTheory.ThetaRecordCompare
theorem _root_.solution (A : ArchInM X) : Side A ↔ ∃ RR dp qp η, Explicit A RR dp qp η := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, ⟨η, h7, h8⟩, h9⟩
    obtain ⟨ca, ε, hca, hε, hl⟩ := A.p1
    have hT := T_pos A.n_ge A.T_ge
    have hc := A.c_pos
    have hc1 := A.frame_theta_const_pos
    obtain ⟨d, hd, hd2⟩ : ∃ d : ℝ, 0 < d ∧ d ^ 2 = 1 / (4 * ca) :=
      ⟨Real.sqrt (1 / (4 * ca)), by positivity, Real.sq_sqrt (by positivity)⟩
    refine ⟨1, d, 2 * A.c1 / (A.T * A.c * d ^ 2), η, h1, h2, h3, h4, h5, h6, h7, h8, h9, le_rfl, hd,
      by positivity, by field_simp, ⟨ε, hε, fun x hx hlt => (le_of_eq ?_).trans (hl x hx hlt)⟩,
      fun x hx => ?_⟩
    · rw [hd2, ← div_div]
      congr 1
      field_simp
    · have e : 2 * A.c1 / (A.T * A.c * d ^ 2) * d ^ 2 / (2 * X.la1 x ^ 2) =
          A.c1 / X.la1 x ^ 2 / (A.T * A.c) := by
        rw [← div_div, div_right_comm A.c1]
        congr 1
        field_simp
      rw [e, le_div_iff₀ (by positivity), mul_comm]
      exact A.p2 x hx
  · rintro ⟨RR, dp, qp, η, h⟩
    exact ⟨h.p0_pos, h.p0_lt, h.de, h.rr, h.marginA, h.marginB, ⟨η, h.η_pos, h.cut⟩, h.onto⟩
end GlobalTheory.ThetaRecordCompare
