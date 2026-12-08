-- Prove2me | solution 1 for PositivityTheory.jumpWindows.InverseDerivativeContinuity.dd_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:40:41.108154+00:00
-- url     : https://prove2.me/submissions/6b00a903-2d79-4b35-8ef7-482b26510928

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_22.hex_b4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_InverseDerivativeContinuity
import Theorems.hex_c9.hex_52.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_norm_mulL
import Theorems.hex_29.hex_21.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_chart_inv
import Theorems.hex_9e.hex_70.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_fderiv_chart
import Theorems.hex_65.hex_9c.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_lip
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.InverseDerivativeContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
namespace PositivityTheory.jumpWindows.InverseDerivativeContinuity
theorem _root_.solution {f : GA E a → ℂ} (hf : f ∈ Sm E a) {K K2 Q r : ℝ} (hK : 0 ≤ K) (hK2 : 0 ≤ K2)
    (hb1 : ∀ Z h, ‖lieD Z f h‖ ≤ K * ‖Z‖) (hb2 : ∀ Y Z h, ‖lieD Z (lieD Y f) h‖ ≤ K2 * ‖Y‖ * ‖Z‖)
    (hr : Metric.ball (oneL E a) r ⊆ invSet E a) (hQ : ∀ x ∈ Metric.ball (oneL E a) r, ‖invL x‖ ≤ Q)
    (g : GA E a) {x : Lie E a} (hx : x ∈ Metric.ball (oneL E a) r) :
    ‖fderiv ℝ (chart f g) x - fderiv ℝ (chart f g) (oneL E a)‖ ≤
      K * a * ‖invL x - oneL E a‖ + K2 * a * Q * ‖x - oneL E a‖ := by
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ x hx)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
  obtain ⟨h, hh⟩ := chart_inv g (hr hx)
  rw [_root_.sub_apply, fderiv_chart hf g (hr hx), hh]
  have e1 : fderiv ℝ (chart f g) (oneL E a) Y = lieD Y f g := rfl
  have e2 : lieD (toL ((Matrix.of x)⁻¹ * Matrix.of Y)) f h - lieD Y f h =
      lieD (toL (Matrix.of (invL x - oneL E a) * Matrix.of Y)) f h := by
    rw [lieD, lieD, lieD, ← map_sub]
    congr 1
    show (toL ((Matrix.of x)⁻¹ * Matrix.of Y) : Lie E a) - toL (Matrix.of Y) =
      toL (((Matrix.of x)⁻¹ - 1) * Matrix.of Y)
    rw [Matrix.sub_mul, Matrix.one_mul]
    rfl
  have e3 : lieD Y f h = chart (lieD Y f) g x := (hh _).symm
  have hl := lip (lieD_mem_Sm Y hf) (by positivity : 0 ≤ K2 * ‖Y‖) (fun Z h => hb2 Y Z h) hr hQ g hx
  rw [e1, show lieD (toL ((Matrix.of x)⁻¹ * Matrix.of Y)) f h - lieD Y f g =
    (lieD (toL ((Matrix.of x)⁻¹ * Matrix.of Y)) f h - lieD Y f h) + (lieD Y f h - lieD Y f g) by ring, e2, e3]
  calc _ ≤ ‖lieD (toL (Matrix.of (invL x - oneL E a) * Matrix.of Y)) f h‖ +
        ‖chart (lieD Y f) g x - lieD Y f g‖ := norm_add_le _ _
    _ ≤ K * (a * ‖invL x - oneL E a‖ * ‖Y‖) + K2 * ‖Y‖ * (a * Q) * ‖x - oneL E a‖ :=
        add_le_add ((hb1 _ _).trans (mul_le_mul_of_nonneg_left (norm_mulL _ _) hK)) hl
    _ = _ := by ring
end PositivityTheory.jumpWindows.InverseDerivativeContinuity
