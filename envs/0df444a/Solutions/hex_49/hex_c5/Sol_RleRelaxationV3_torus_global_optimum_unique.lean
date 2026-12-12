-- Prove2me | solution 1 for RleRelaxationV3.torus_global_optimum_unique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:01:17.361314+00:00
-- url     : https://prove2.me/submissions/1a0d63fd-d8a1-41fe-ba2c-1e44bf184ec4

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_28.hex_07.Thm_RleRelaxationV3_qLe_max_left
import Theorems.hex_2d.hex_7d.Thm_RleRelaxationV3_qLe_max_right
import Theorems.hex_a1.hex_ea.Thm_RleRelaxationV3_qLe_trans
import Theorems.hex_24.hex_66.Thm_RleRelaxationV3_torus_region_rectangle
import Theorems.hex_36.hex_28.Thm_RleRelaxationV3_torus_region_u_ge_7_10
import Theorems.hex_57.hex_2b.Thm_RleRelaxationV3_torus_region_u_le_16_25
import Theorems.hex_de.hex_4f.Thm_RleRelaxationV3_torus_region_v_ge_neg_1_5
import Theorems.hex_53.hex_02.Thm_RleRelaxationV3_torus_region_v_le_neg_2_5

open RleRelaxationV3

theorem solution (u v : Q)
    (hu0 : qLe qZero u) (hu1 : qLe u qOne)
    (hv0 : qLe (qNeg qOne) v) (hv1 : qLe v qOne)
    (heq : qEq ⟨2, 25, by decide⟩ (h2dBound u v)) :
    qEq u ⟨7, 10, by decide⟩ ∧ qEq v ⟨-2, 5, by decide⟩ := by
  have _ := hu1; have _ := hv0
  have hle_all : ∀ x : Q, qLe x (h2dBound u v) → qLe x ⟨2, 25, by decide⟩ := by
    intro x hx
    have h1 : qLe (h2dBound u v) ⟨2, 25, by decide⟩ := by dsimp only [qEq, qLe] at heq ⊢; omega
    exact qLe_trans hx h1
  have hs0_le : qLe (s0Poly u) ⟨2, 25, by decide⟩ := hle_all _ (qLe_max_left _ _)
  have hm2s0_le : qLe (qMul (qOfInt (-2)) (s0Poly u)) ⟨2, 25, by decide⟩ :=
    hle_all _ (qLe_trans (qLe_max_left _ _) (qLe_max_right _ _))
  have hs2d_le : qLe (s2dPoly v) ⟨2, 25, by decide⟩ :=
    hle_all _ (qLe_trans (qLe_max_left _ _) (qLe_trans (qLe_max_right _ _) (qLe_max_right _ _)))
  have hm2s2d_le : qLe (qMul (qOfInt (-2)) (s2dPoly v)) ⟨2, 25, by decide⟩ :=
    hle_all _ (qLe_trans (qLe_max_left _ _) (qLe_trans (qLe_max_right _ _) (qLe_trans (qLe_max_right _ _) (qLe_max_right _ _))))
  have hnk_le : qLe (qNeg (k2dPoly u v)) ⟨2, 25, by decide⟩ :=
    hle_all _ (qLe_trans (qLe_max_right _ _) (qLe_trans (qLe_max_right _ _) (qLe_trans (qLe_max_right _ _) (qLe_max_right _ _))))
  -- Exclude Region II (u <= 16/25) and Region IV (v >= -1/5) by strict > 2/25!
  have hu_gt_16 : ¬ qLe u ⟨16, 25, by decide⟩ := by
    intro h2; have hlt := torus_region_u_le_16_25 u hu0 h2; dsimp only [qLt, qLe] at hlt hs0_le; omega
  have hv_lt_m15 : ¬ qLe ⟨-1, 5, by decide⟩ v := by
    intro h4; have hlt := torus_region_v_ge_neg_1_5 v h4 hv1; dsimp only [qLt, qLe] at hlt hs2d_le; omega
  have hu_lo : qLe ⟨16, 25, by decide⟩ u := by dsimp only [qLe] at hu_gt_16 ⊢; omega
  have hv_hi : qLe v ⟨-1, 5, by decide⟩ := by dsimp only [qLe] at hv_lt_m15 ⊢; omega
  -- From Regions I & III, u <= 7/10 and v >= -2/5 (with equality forced if boundary hit)
  have hu_hi : qLe u ⟨7, 10, by decide⟩ := by
    by_cases h1 : qLe ⟨7, 10, by decide⟩ u
    · have ⟨hge, huniq⟩ := torus_region_u_ge_7_10 u h1
      have heq1 : qEq ⟨2, 25, by decide⟩ (qMul (qOfInt (-2)) (s0Poly u)) := by
        dsimp only [qEq, qLe] at hge hm2s0_le ⊢; omega
      have hu7 := huniq heq1; dsimp only [qEq, qLe] at hu7 ⊢; omega
    · dsimp only [qLe] at h1 ⊢; omega
  have hv_lo : qLe ⟨-2, 5, by decide⟩ v := by
    by_cases h3 : qLe v ⟨-2, 5, by decide⟩
    · have ⟨hge, huniq⟩ := torus_region_v_le_neg_2_5 v h3
      have heq3 : qEq ⟨2, 25, by decide⟩ (qMul (qOfInt (-2)) (s2dPoly v)) := by
        dsimp only [qEq, qLe] at hge hm2s2d_le ⊢; omega
      have hv2 := huniq heq3; dsimp only [qEq, qLe] at hv2 ⊢; omega
    · dsimp only [qLe] at h3 ⊢; omega
  -- Now (u, v) lies inside the rectangle [16/25, 7/10] x [-2/5, -1/5]!
  have ⟨hge_r, huniq_r⟩ := torus_region_rectangle u v hu_lo hu_hi hv_lo hv_hi
  have heq_r : qEq ⟨2, 25, by decide⟩ (qNeg (k2dPoly u v)) := by
    dsimp only [qEq, qLe] at hge_r hnk_le ⊢; omega
  exact huniq_r heq_r
