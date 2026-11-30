-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.stmtFTT_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:00:34.471291+00:00
-- url     : https://prove2.me/submissions/73aecfce-a69f-4276-bb84-af0c749227e4

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_98.hex_32.Thm_Formalism_MainNotions_G_TopChoiceBounds_stmtTTc_proved
import Theorems.hex_78.hex_b0.Thm_Formalism_MainNotions_G_TopChoiceBounds_stmtTT_proved
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : CornerGLContinuity.FamilyMaximaChoiceBound Fm := by
  rintro ⟨xa, hT⟩ hM ⟨Cb, hCb, xb, h32⟩
  obtain ⟨i0⟩ := Fm.Ix_zero
  have heps : 0 < eps := by
    have := (Fm.L 0 i0).sc.eps_pos
    rwa [Fm.L_eps] at this
  have key : ∀ x ≥ max (max xa xb) (max (max (Fm.x1 + 1) 4) ((16 * Cb + 1) ^ (3 / (2 * eps)))), ∀ i : Fm.Ix x,
      CornerGLContinuity.SegmentEndpointChoiceExists (Fm.D x i) (Fm.L x i) ∧ 16 ≤ (Fm.L x i).sc.delta1 * (Fm.D x i).R.n ∧
      16 * Cb * (Fm.L x i).sc.x ^ ((Fm.L x i).sc.eps / 3) ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps ∧
      CornerGLContinuity.BadPrimeBound (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Cb := by
    intro x hx i
    have hxa : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hxb : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hx1 : Fm.x1 < x := by
      have := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
      linarith
    have hx4 : (4 : ℝ) ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
    have hxc : (16 * Cb + 1) ^ (3 / (2 * eps)) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    have hx0 : 0 < x := by linarith
    refine ⟨hT x hxa i, ?_, ?_, h32 x hxb i⟩
    · have hN := (Fm.sizes x hx1 i).1.1
      unfold szTh at hN
      unfold Scale.delta1
      rw [Fm.L_x x i hx1, Fm.L_eps] at hN ⊢
      have h1 : x ^ (-(eps / 8)) * x ^ (2 + 8 * eps - eps / 100) ≤ x ^ (-(eps / 8)) * ((Fm.D x i).R.n : ℝ) :=
        mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hx0.le _)
      rw [← Real.rpow_add hx0] at h1
      have h2 : x ^ (2 : ℝ) ≤ x ^ (-(eps / 8) + (2 + 8 * eps - eps / 100)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h3 : (16 : ℝ) ≤ x ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      linarith
    · rw [Fm.L_x x i hx1, Fm.L_eps]
      have hb : (0 : ℝ) < 16 * Cb + 1 := by linarith
      have h1 : 16 * Cb + 1 ≤ x ^ (2 * eps / 3) := by
        calc 16 * Cb + 1 = ((16 * Cb + 1) ^ (3 / (2 * eps))) ^ (2 * eps / 3) := by
              rw [← Real.rpow_mul hb.le]
              have : 3 / (2 * eps) * (2 * eps / 3) = 1 := by field_simp
              rw [this, Real.rpow_one]
          _ ≤ x ^ (2 * eps / 3) := Real.rpow_le_rpow (by positivity) hxc (by positivity)
      have h2 : x ^ eps = x ^ (2 * eps / 3) * x ^ (eps / 3) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _)
  refine ⟨⟨Cb, hCb, max (max xa xb) (max (max (Fm.x1 + 1) 4) ((16 * Cb + 1) ^ (3 / (2 * eps)))), fun x hx i => ?_⟩,
    ⟨max (max xa xb) (max (max (Fm.x1 + 1) 4) ((16 * Cb + 1) ^ (3 / (2 * eps)))), fun x hx i => ?_⟩⟩
  · obtain ⟨a, b, _, d⟩ := key x hx i
    exact stmtTTc_proved Cb (Fm.Gx x i) ⟨a, b, d⟩
  · obtain ⟨a, b, c, d⟩ := key x hx i
    exact stmtTT_proved Cb (Fm.Gx x i) ⟨a, hM x i, b, hCb, c, d⟩
end Formalism.MainNotions.G.TopChoiceBounds
