-- Prove2me | solution 2 for GlobalTheory.InterpCompare.ineq_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:52:06.042123+00:00
-- url     : https://prove2.me/submissions/d44259d9-eae6-49fe-8bd7-a83aecdff046

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_cd.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfA
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_cd.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfL
import Definitions.hex_11.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfO
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_9f.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradFPfA
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_de.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_InterpolationPeaks
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddInvFirstMinimumLeOfMajorants
import Definitions.hex_8b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeviFormWeightMetricOrthonormalDiagonal
import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BorelDiagNeZero
import Definitions.hex_7a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PhlaBlockWtCpt
import Definitions.hex_20.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SqLeQyOfLeFirstMinimum
import Definitions.hex_2f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsInvariantGe
import Definitions.hex_be.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CfwMOfExtraBounds
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableChart
import Theorems.hex_5e.hex_b6.Thm_GlobalTheory_InterpCompare_continuousAt_levi
import Theorems.hex_c1.hex_02.Thm_GlobalTheory_InterpCompare_levi_transport
import Theorems.hex_e5.hex_1a.Thm_GlobalTheory_InterpCompare_frequently_overlap
import Theorems.hex_db.hex_5f.Thm_GlobalTheory_FJCompare_SignDecayOn_mono
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_43.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_two_le_inf
import Theorems.hex_4a.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_phla_cpt_cdAt
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InterpCompare
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open MeasureTheory Topology
open scoped ContDiff ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.InterpCompare
theorem _root_.solution (X : Data E r) {x0 x1 : Frame X.Ψ r} (h0 : IsOrth X x0) (h1 : IsOrth X x1)
    (la la' : Wt X.Ψ r) (c : ℝ) {ψ : Frame X.Ψ r → ℝ} (hψ : IsInvFn X ψ)
    (hs : ∀ x, IsOrth X x → ContDiffOn ℝ ∞ (fun z => ψ (cpt X x z)) (OmF X x))
    (h : ∀ z ∈ OmF X x1, ∀ ξ, c * leviM X (phla X la') x1 z ξ ≤ leviM X (phla X la) x1 z ξ + leviM X ψ x1 z ξ) :
    ∀ z ∈ OmF X x0, ∀ ξ, c * leviM X (phla X la') x0 z ξ ≤ leviM X (phla X la) x0 z ξ + leviM X ψ x0 z ξ := by
  intro z hz ξ
  have hfr : ∃ᶠ w in 𝓝 z, c * leviM X (phla X la') x0 w ξ ≤
      leviM X (phla X la) x0 w ξ + leviM X ψ x0 w ξ := by
    refine (frequently_overlap X h0 h1 hz).mono ?_
    rintro w ⟨hw, z1, hz1, b, hb, e⟩
    obtain ⟨ξ', e1, e2⟩ := levi_transport X h1 hw hz1 hb e ξ
    rw [e1, e1, e2 ψ hψ (((hs x1 h1).contDiffAt ((ExF.isOpen_OmF X x1).mem_nhds hz1)).of_le HE.two_le_inf)]
    exact h z1 hz1 ξ'
  have c1 := continuousAt_levi (IW.phla_cpt_cdAt X x0 hz la') ξ
  have c2 := continuousAt_levi (IW.phla_cpt_cdAt X x0 hz la) ξ
  have c3 := continuousAt_levi ((hs x0 h0).contDiffAt ((ExF.isOpen_OmF X x0).mem_nhds hz)) ξ
  by_contra hn
  have := (c2.add c3).eventually_lt ((continuousAt_const (y := c)).mul c1) (not_le.1 hn)
  obtain ⟨w, a, b⟩ := (hfr.and_eventually this).exists
  exact absurd a (not_le.2 b)
end GlobalTheory.InterpCompare
