-- Prove2me | solution 1 for RandPurIso.Completion.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:08:43.313766+00:00
-- url     : https://prove2.me/submissions/a0d5d796-00d2-43fc-9254-b7ef265f718a

import Definitions.hex_47.hex_12.Def_RandPurIso_Completion_IsContraction
import Definitions.hex_5e.hex_35.Def_RandPurIso_Completion_opNorm

open Matrix RandPurIso.Completion
open scoped Matrix.Norms.L2Operator

private theorem p2m_opNorm_eq_l2 {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] (K : Matrix Y X ℂ) : opNorm K = ‖K‖ := by
  rfl

private theorem p2m_partial_norm_le_one {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] (K : Matrix Y X ℂ) (hK : IsPartialIsometry K) : ‖K‖ ≤ 1 := by
  classical
  have hp : IsStarProjection (Kᴴ * K) :=
    ⟨hK.2, hK.1.isSelfAdjoint⟩
  have hp_norm : ‖Kᴴ * K‖ ≤ 1 := IsStarProjection.norm_le _ hp
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hp_norm
  nlinarith [norm_nonneg K]

theorem solution :
    (∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
      (V1 V2 : Matrix Z Y ℂ) (W1 W2 : Matrix Y X ℂ),
      IsPartialIsometry V1 → IsPartialIsometry V2 → IsPartialIsometry W1 → IsPartialIsometry W2 →
      opNorm (V1 * W1 - V2 * W2) ≤ opNorm (V1 - V2) + opNorm (W1 - W2)) ∧
    (∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
      (V1 V2 W1 W2 : Matrix Y X ℂ),
      IsPartialIsometry V1 → IsPartialIsometry V2 → IsPartialIsometry W1 → IsPartialIsometry W2 →
      opNorm ((V1 + V2) - (W1 + W2)) ≤ opNorm (V1 - W1) + opNorm (V2 - W2)) ∧
    (∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (V1 : Matrix Y X ℂ), IsPartialIsometry V1 → opNorm V1 = opNorm V1ᴴ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z _ _ _ _ _ V1 V2 W1 W2 hV1 hV2 hW1 hW2
    simp only [p2m_opNorm_eq_l2]
    have hV2_norm : ‖V2‖ ≤ 1 := p2m_partial_norm_le_one V2 hV2
    have hW1_norm : ‖W1‖ ≤ 1 := p2m_partial_norm_le_one W1 hW1
    have hsplit : V1 * W1 - V2 * W2 = (V1 - V2) * W1 + V2 * (W1 - W2) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hsplit]
    calc
      ‖(V1 - V2) * W1 + V2 * (W1 - W2)‖ ≤
          ‖(V1 - V2) * W1‖ + ‖V2 * (W1 - W2)‖ := norm_add_le _ _
      _ ≤ ‖V1 - V2‖ * ‖W1‖ + ‖V2‖ * ‖W1 - W2‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ ‖V1 - V2‖ * 1 + 1 * ‖W1 - W2‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_left hW1_norm (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hV2_norm (norm_nonneg _))
      _ = ‖V1 - V2‖ + ‖W1 - W2‖ := by simp
  · intro X Y _ _ _ V1 V2 W1 W2 hV1 hV2 hW1 hW2
    simp only [p2m_opNorm_eq_l2]
    have hsplit : (V1 + V2) - (W1 + W2) = (V1 - W1) + (V2 - W2) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  · intro X Y _ _ _ _ V1 hV1
    simp only [p2m_opNorm_eq_l2]
    exact (Matrix.l2_opNorm_conjTranspose V1).symm

