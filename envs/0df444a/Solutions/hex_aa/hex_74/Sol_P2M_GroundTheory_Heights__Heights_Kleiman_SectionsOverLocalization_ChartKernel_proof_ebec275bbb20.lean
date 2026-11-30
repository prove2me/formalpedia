-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_proof_ebec275bbb20
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:44:06.181186+00:00
-- url     : https://prove2.me/submissions/66f43d1d-b142-4581-b51e-463f9c4c4465

import Mathlib
import Definitions.hex_97.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerFurther
import Definitions.hex_5a.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockDegLeTotalDegree
import Theorems.hex_da.hex_38.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_blockDeg_le_totalDegree_d0d9a8369410
import Theorems.hex_cf.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_mConeMapOver_homog_a3055f95e4c1
import Theorems.hex_e5.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_aeval_homog_1a5857678e9a
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ChartKernel
theorem _root_.solution : ChartKernel.Statement := by
  intro S _ K _ _ ι Ω _ _ y Ω' _ _ y' hle c hc g hg
  classical
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k h0 => hc k (by
    have hm : (X ⟨k, c k⟩ : MvPolynomial (Σ k, ι k) S) ∈ mIdealOver S y := by
      change mConeMapOver S y (X _) = 0
      simp [mConeMapOver, h0]
    have h' : mConeMapOver S y' (X ⟨k, c k⟩) = 0 := hle hm
    simpa [mConeMapOver, X_ne_zero] using h')
  have hD := ChartKernel.blockDeg_le_totalDegree g
  have h1 : aeval y (ChartKernel.homog c g.totalDegree g) = 0 := by
    rw [ChartKernel.aeval_homog y hyc hD, hg, mul_zero]
  have h2 : ChartKernel.homog c g.totalDegree g ∈ mIdealOver S y := by
    change mConeMapOver S y _ = 0
    rw [ChartKernel.mConeMapOver_homog y c hD, h1, map_zero, zero_mul]
  have h3 : mConeMapOver S y' (ChartKernel.homog c g.totalDegree g) = 0 := hle h2
  rw [ChartKernel.mConeMapOver_homog y' c hD] at h3
  have h4 : aeval y' (ChartKernel.homog c g.totalDegree g) = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact C_eq_zero.mp h
    · exact absurd h (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (X_ne_zero k))
  rw [ChartKernel.aeval_homog y' hc hD] at h4
  exact (mul_eq_zero.mp h4).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k))
end ChartKernel
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
