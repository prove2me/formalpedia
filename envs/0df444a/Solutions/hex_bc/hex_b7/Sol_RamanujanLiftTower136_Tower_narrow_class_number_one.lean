-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.narrow_class_number_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:55:37.668708+00:00
-- url     : https://prove2.me/submissions/e4857582-7784-4a45-be9d-80af2bc5b0b9

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
lemma norm_cover (s t : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ a b : ℤ, |(s - a)^2 + (s - a)*(t - b) - 4*(t - b)^2| < 1 := by
  rcases le_total s (1/2:ℚ) with hx0a | hx0b <;> rcases le_total t (1/2:ℚ) with hy0a | hy0b
  · rcases le_total s (1/4:ℚ) with hx1a | hx1b <;> rcases le_total t (1/4:ℚ) with hy1a | hy1b
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hy1a) (sub_nonneg.2 hy1a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx1b), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hy1a) (sub_nonneg.2 hy1a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx1b), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
  · rcases le_total s (1/4:ℚ) with hx2a | hx2b <;> rcases le_total t (3/4:ℚ) with hy2a | hy2b
    · rcases le_total s (1/8:ℚ) with hx3a | hx3b <;> rcases le_total t (5/8:ℚ) with hy3a | hy3b
      · exact ⟨-1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy3a) (sub_nonneg.2 hy3a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨-1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy2a) (sub_nonneg.2 hy2a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨-1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx3b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy3a) (sub_nonneg.2 hy3a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
      · exact ⟨-1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx3b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy2a) (sub_nonneg.2 hy2a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx2b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy2a) (sub_nonneg.2 hy2a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx2b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
  · rcases le_total s (3/4:ℚ) with hx4a | hx4b <;> rcases le_total t (1/4:ℚ) with hy4a | hy4b
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hy4a) (sub_nonneg.2 hy4a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hy4a) (sub_nonneg.2 hy4a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · rcases le_total s (7/8:ℚ) with hx5a | hx5b <;> rcases le_total t (3/8:ℚ) with hy5a | hy5b
      · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy5a) (sub_nonneg.2 hy5a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hx5b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy5a) (sub_nonneg.2 hy5a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hx5b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
  · rcases le_total s (3/4:ℚ) with hx6a | hx6b <;> rcases le_total t (3/4:ℚ) with hy6a | hy6b
    · exact ⟨1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy6a) (sub_nonneg.2 hy6a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hx6b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy6a) (sub_nonneg.2 hy6a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hx6b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma F_inv_nat' (k : ℕ) (hk : k ≠ 0) : ((k : F))⁻¹ = ⟨1/k, 0⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp; field_simp

lemma omega_eq' : omega = ⟨1/2, 1/2⟩ := by
  unfold omega r; rw [div_eq_mul_inv]
  have := F_inv_nat' 2 (by norm_num); push_cast at this; rw [this]
  ext <;> simp

lemma omega_integral : IsIntegral ℤ omega := by
  refine ⟨X^2 - X - C 4, ?_, ?_⟩
  · monicity!
  · simp [omega_eq']
    ext <;> simp [pow_two] <;> norm_num

def omegaO : OF := ⟨omega, omega_integral⟩

lemma coe_omegaO : ((omegaO : OF) : F) = ⟨1/2, 1/2⟩ := omega_eq'

lemma norm_isInt (z : OF) : ∃ n : ℤ, ((n : ℚ)) = QuadraticAlgebra.norm (z : F) := by
  have h1 : IsIntegral ℤ (star (z : F)) :=
    z.2.map (RingHom.toIntAlgHom (starRingEnd F))
  have h2 : IsIntegral ℤ ((z : F) * star (z : F)) := z.2.mul h1
  rw [← algebraMap_norm_eq_mul_star] at h2
  have h3 : IsIntegral ℤ (QuadraticAlgebra.norm (z : F)) := by
    have hinj : Function.Injective (RingHom.toIntAlgHom (algebraMap ℚ F)) :=
      (algebraMap ℚ F).injective
    exact (isIntegral_algHom_iff _ hinj).mp h2
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  exact ⟨n, by simpa using hn⟩

lemma norm_ne_zero' (x : F) (hx : x ≠ 0) : QuadraticAlgebra.norm x ≠ 0 := by
  intro h
  have := algebraMap_norm_eq_mul_star x
  rw [h, map_zero] at this
  have hs : star x ≠ 0 := by
    intro h'; apply hx; simpa using congrArg star h'
  exact mul_ne_zero hx hs this.symm


lemma norm_mk (p q : ℚ) : QuadraticAlgebra.norm (⟨p, q⟩ : F) = p^2 - 17*q^2 := by
  rw [norm_def]; simp; ring

lemma coe_lin (A B : ℤ) : (((A : OF) + (B : OF) * omegaO : OF) : F) = ⟨A + B/2, B/2⟩ := by
  push_cast [coe_omegaO]
  ext <;> simp <;> ring

lemma euclid_step (q : F) : ∃ w : OF, |QuadraticAlgebra.norm (q - (w : F))| < 1 := by
  obtain ⟨p, qq⟩ := q
  set s' : ℚ := p - qq
  set t' : ℚ := 2*qq
  obtain ⟨a, b, hab⟩ := norm_cover (s' - ⌊s'⌋) (t' - ⌊t'⌋) (by linarith [Int.floor_le s'])
    (by linarith [Int.lt_floor_add_one s']) (by linarith [Int.floor_le t'])
    (by linarith [Int.lt_floor_add_one t'])
  refine ⟨((⌊s'⌋ + a : ℤ) : OF) + ((⌊t'⌋ + b : ℤ) : OF) * omegaO, ?_⟩
  rw [coe_lin]
  have : (⟨p, qq⟩ - ⟨((⌊s'⌋ + a : ℤ) : ℚ) + ((⌊t'⌋ + b : ℤ) : ℚ)/2, ((⌊t'⌋ + b : ℤ) : ℚ)/2⟩ : F)
      = ⟨p - (((⌊s'⌋ + a : ℤ) : ℚ) + ((⌊t'⌋ + b : ℤ) : ℚ)/2), qq - ((⌊t'⌋ + b : ℤ) : ℚ)/2⟩ := by
    ext <;> simp
  rw [this, norm_mk]
  convert hab using 2
  simp only [s', t']; push_cast; ring

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

noncomputable def intNorm (z : OF) : ℤ := (norm_isInt z).choose
lemma intNorm_spec (z : OF) : ((intNorm z : ℤ) : ℚ) = QuadraticAlgebra.norm (z : F) :=
  (norm_isInt z).choose_spec

lemma natAbs_intNorm (z : OF) : (((intNorm z).natAbs : ℕ) : ℚ) = |QuadraticAlgebra.norm (z : F)| := by
  rw [Nat.cast_natAbs, Int.cast_abs, intNorm_spec]

lemma principal_of_ne_bot (I : Ideal OF) (hI : I ≠ ⊥) : ∃ y : OF, y ≠ 0 ∧ I = Ideal.span {y} := by
  have hex : ∃ n : ℕ, ∃ y ∈ I, y ≠ 0 ∧ (intNorm y).natAbs = n := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨_, y, hy, hy0, rfl⟩
  obtain ⟨y, hyI, hy0, hyn⟩ := Nat.find_spec hex
  refine ⟨y, hy0, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).2 hyI)⟩
  intro x hx
  have hyF : (y : F) ≠ 0 := by
    intro h; apply hy0; exact_mod_cast h
  obtain ⟨w, hw⟩ := euclid_step ((x : F) / (y : F))
  have hz : x - w * y ∈ I := I.sub_mem hx (I.mul_mem_left w hyI)
  by_cases hz0 : x - w * y = 0
  · rw [Ideal.mem_span_singleton']; exact ⟨w, by linear_combination -hz0⟩
  · exfalso
    have hlt : (intNorm (x - w * y)).natAbs < Nat.find hex := by
      rw [← hyn]
      have hzF : ((x - w * y : OF) : F) = (y : F) * ((x : F) / (y : F) - (w : F)) := by
        push_cast; field_simp
      have : (((intNorm (x - w * y)).natAbs : ℕ) : ℚ) < (((intNorm y).natAbs : ℕ) : ℚ) := by
        rw [natAbs_intNorm, natAbs_intNorm, hzF, map_mul, abs_mul]
        have hpos : 0 < |QuadraticAlgebra.norm (y : F)| := abs_pos.2 (norm_ne_zero' _ hyF)
        calc |QuadraticAlgebra.norm (y : F)| * |QuadraticAlgebra.norm ((x : F) / (y : F) - (w : F))|
            < |QuadraticAlgebra.norm (y : F)| * 1 := by gcongr
          _ = _ := mul_one _
      exact_mod_cast this
    exact Nat.find_min hex hlt ⟨_, hz, hz0, rfl⟩


lemma sqrt17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

lemma tauPlus_mul (x y : F) : tauPlus (x * y) = tauPlus x * tauPlus y := by
  unfold tauPlus; simp only [re_mul, im_mul]; push_cast
  linear_combination (-((x.im : ℝ) * y.im)) * sqrt17_sq

lemma tauMinus_mul (x y : F) : tauMinus (x * y) = tauMinus x * tauMinus y := by
  unfold tauMinus; simp only [re_mul, im_mul]; push_cast
  linear_combination (-((x.im : ℝ) * y.im)) * sqrt17_sq

lemma tau_prod (x : F) : tauPlus x * tauMinus x = ((QuadraticAlgebra.norm x : ℚ) : ℝ) := by
  unfold tauPlus tauMinus; rw [norm_def]; push_cast
  linear_combination (-((x.im : ℝ) * x.im)) * sqrt17_sq

lemma tau_mk (a b : ℚ) : tauPlus (⟨a, b⟩ : F) = a + b * Real.sqrt 17 ∧
    tauMinus (⟨a, b⟩ : F) = a - b * Real.sqrt 17 := ⟨rfl, rfl⟩

lemma four_lt_sqrt17 : (4 : ℝ) < Real.sqrt 17 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

noncomputable def epsO : OF := ((3 : ℤ) : OF) + ((2 : ℤ) : OF) * omegaO
noncomputable def epsInv : OF := ((-5 : ℤ) : OF) + ((2 : ℤ) : OF) * omegaO

lemma coe_epsO : ((epsO : OF) : F) = ⟨4, 1⟩ := by
  unfold epsO; rw [coe_lin]; ext <;> norm_num

lemma coe_epsInv : ((epsInv : OF) : F) = ⟨-4, 1⟩ := by
  unfold epsInv; rw [coe_lin]; ext <;> norm_num

lemma epsO_unit : IsUnit epsO := by
  have h : epsO * epsInv = 1 := by
    apply NumberField.RingOfIntegers.ext
    push_cast [coe_epsO, coe_epsInv]
    ext <;> simp <;> norm_num
  exact ⟨⟨epsO, epsInv, h, by rw [mul_comm]; exact h⟩, rfl⟩

lemma idealAsModule_span (y u : OF) (hu : IsUnit u) :
    idealAsModule (Ideal.span {y}) = principalIdeal ((u : F) * (y : F)) := by
  unfold idealAsModule principalIdeal
  have h1 : (algebraMap OF F '' (Ideal.span {y} : Set OF)) =
      (Algebra.linearMap OF F) '' (Submodule.span OF {y} : Set OF) := rfl
  rw [h1, Submodule.span_image, Submodule.span_eq, Submodule.map_span, Set.image_singleton]
  have h2 : (u : F) * (y : F) = u • (Algebra.linearMap OF F y) := by
    rw [Algebra.smul_def]; rfl
  rw [h2, Submodule.span_singleton_smul_eq hu]

theorem ncn_one : narrowClassOne := by
  intro I hI
  obtain ⟨y, hy0, rfl⟩ := principal_of_ne_bot I hI
  have hyF : (y : F) ≠ 0 := by
    intro h; apply hy0; exact_mod_cast h
  have hN : tauPlus (y : F) * tauMinus (y : F) ≠ 0 := by
    rw [tau_prod]; exact_mod_cast norm_ne_zero' _ hyF
  have hp : tauPlus (y : F) ≠ 0 := left_ne_zero_of_mul hN
  have hm : tauMinus (y : F) ≠ 0 := right_ne_zero_of_mul hN
  have hs := four_lt_sqrt17
  rcases hp.lt_or_gt with hp | hp <;> rcases hm.lt_or_gt with hm | hm
  · refine ⟨((-1 : OF) : F) * (y : F), ?_, idealAsModule_span y (-1) isUnit_one.neg⟩
    have e : ((-1 : OF) : F) = ⟨-1, 0⟩ := by push_cast; ext <;> simp
    rw [e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨((-epsO : OF) : F) * (y : F), ?_, idealAsModule_span y (-epsO) epsO_unit.neg⟩
    have e : ((-epsO : OF) : F) = ⟨-4, -1⟩ := by push_cast [coe_epsO]; ext <;> simp
    rw [e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨((epsO : OF) : F) * (y : F), ?_, idealAsModule_span y epsO epsO_unit⟩
    rw [coe_epsO]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨((1 : OF) : F) * (y : F), ?_, idealAsModule_span y 1 isUnit_one⟩
    rw [show ((1 : OF) : F) = 1 from rfl, one_mul]; exact ⟨hp, hm⟩

end RamanujanLiftTower136.Tower

theorem solution : RamanujanLiftTower136.Tower.narrowClassOne := RamanujanLiftTower136.Tower.ncn_one
