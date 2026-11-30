-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.computing_generators
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:31:36.222133+00:00
-- url     : https://prove2.me/submissions/6fb395e6-57d8-4109-86ab-7e57c31653af
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals
import Definitions.hex_91.hex_43.Def_RamanujanLiftTower136_Tower_Computation
import Theorems.hex_33.hex_1f.Thm_RamanujanLiftTower136_Tower_norm_generators
import Theorems.hex_69.hex_68.Thm_RamanujanLiftTower136_Tower_balanced_generator_arithmetic
import Theorems.hex_bf.hex_e6.Thm_RamanujanLiftTower136_Tower_generators_algorithm

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma F_inv_nat (k : ℕ) (hk : k ≠ 0) : ((k : F))⁻¹ = ⟨1/k, 0⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp; field_simp

lemma omega_eq : omega = ⟨1/2, 1/2⟩ := by
  unfold omega r; rw [div_eq_mul_inv]
  have := F_inv_nat 2 (by norm_num); push_cast at this; rw [this]
  ext <;> simp

lemma fc_eq (m : Fin 8 → ℤ) : fromCoordinates m =
   ⟨⟨m 0 + m 1/2 + 5*m 4/4 + 11*m 5/4 - 17*m 7/4, m 1/2 + m 4/4 + 3*m 5/4 - m 6/2 - m 7/4⟩,
    ⟨5*m 2/2 + 11*m 3/2 + m 6/2 + m 7/4, m 2/2 + 3*m 3/2 + m 7/4⟩,
    ⟨5*m 4/4 + 11*m 5/4 + 17*m 7/12, m 4/4 + 3*m 5/4 + m 6/6 + m 7/12⟩,
    ⟨m 6/6 + m 7/12, m 7/12⟩⟩ := by
  have h6 : (1/6 : F) = ⟨1/6, 0⟩ := by
    have := F_inv_nat 6 (by norm_num); push_cast at this; rw [one_div, this]
  have h2 : (1/2 : F) = ⟨1/2, 0⟩ := by
    have := F_inv_nat 2 (by norm_num); push_cast at this; rw [one_div, this]
  simp only [fromCoordinates, Fin.sum_univ_eight, integerBasis, eta, omega_eq, qu, qv, h6, h2,
    scalar, r, qi, qj, qk]
  ext <;> simp <;> ring


end RamanujanLiftTower136.Tower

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

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma int_of_17sq (q : ℚ) (K : ℤ) (h : 17 * q^2 = K) : ∃ k : ℤ, (k : ℚ) = q := by
  have hI : IsIntegral ℤ (17 * q) := by
    have e : (17 * q)^2 = algebraMap ℤ ℚ (17 * K) := by
      simp; linear_combination 17 * h
    exact IsIntegral.of_pow (n := 2) two_pos (by rw [e]; exact isIntegral_algebraMap)
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hI
  simp at hk
  have hk2 : k^2 = 17 * K := by
    have : ((k^2 : ℤ) : ℚ) = ((17 * K : ℤ) : ℚ) := by push_cast; rw [hk, ← h]; ring
    exact_mod_cast this
  have hd : (17 : ℤ) ∣ k := by
    have hp : Prime (17 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
    exact hp.dvd_of_dvd_pow (n := 2) ⟨K, hk2⟩
  obtain ⟨j, rfl⟩ := hd
  exact ⟨j, by push_cast at hk; linarith⟩

lemma trace_isInt (z : OF) : ∃ m : ℤ, (m : ℚ) = 2 * (z : F).re := by
  have h1 : IsIntegral ℤ (star (z : F)) :=
    z.2.map (RingHom.toIntAlgHom (starRingEnd F))
  have h2 : IsIntegral ℤ ((z : F) + star (z : F)) := z.2.add h1
  have he : (z : F) + star (z : F) = algebraMap ℚ F (2 * (z : F).re) := by
    ext <;> simp <;> ring
  rw [he] at h2
  have h3 : IsIntegral ℤ (2 * (z : F).re) := by
    have hinj : Function.Injective (RingHom.toIntAlgHom (algebraMap ℚ F)) :=
      (algebraMap ℚ F).injective
    exact (isIntegral_algHom_iff _ hinj).mp h2
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  exact ⟨n, by simpa using hn⟩

lemma OF_coords (z : OF) : ∃ u v : ℤ, (z : F) = ⟨u + v/2, v/2⟩ := by
  obtain ⟨m, hm⟩ := trace_isInt z
  obtain ⟨n, hn⟩ := norm_isInt z
  rw [norm_def] at hn; simp at hn
  obtain ⟨k, hk⟩ := int_of_17sq (2 * (z : F).im) (m^2 - 4*n) (by push_cast; rw [hm, hn]; ring)
  have hrel : m^2 - 17 * k^2 = 4 * n := by
    have : ((m^2 - 17*k^2 : ℤ) : ℚ) = ((4*n : ℤ) : ℚ) := by push_cast; rw [hm, hk, hn]; ring
    exact_mod_cast this
  obtain ⟨j, hj⟩ : ∃ j, m - k = 2 * j := by
    rcases Int.emod_two_eq_zero_or_one (m - k) with h | h
    · exact ⟨(m - k) / 2, by omega⟩
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, m - k = 2 * j + 1 := ⟨(m - k) / 2, by omega⟩
      have hm' : m = k + 2*j + 1 := by omega
      subst hm'
      have h' : 4*(j*k + j^2 + j - 4*k^2) + 2*k + 1 = 4*n := by linear_combination hrel
      generalize j*k + j^2 + j - 4*k^2 = A at h'
      omega
  refine ⟨j, k, ?_⟩
  ext
  · simp; have : (m : ℚ) - k = 2 * j := by exact_mod_cast hj
    linarith
  · simp; linarith


noncomputable def cu (z : OF) : ℤ := (OF_coords z).choose
noncomputable def cv (z : OF) : ℤ := (OF_coords z).choose_spec.choose
lemma c_spec (z : OF) : (z : F) = ⟨cu z + cv z / 2, cv z / 2⟩ :=
  (OF_coords z).choose_spec.choose_spec

lemma coords_eq (z : OF) (u v : ℤ) (h : (z : F) = ⟨u + v/2, v/2⟩) : cu z = u ∧ cv z = v := by
  have h' := (c_spec z).symm.trans h
  rw [QuadraticAlgebra.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have e2 : (cv z : ℚ) = v := by linarith
  have e1 : (cu z : ℚ) = u := by linarith
  exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩

lemma coe_mk_OF (u v : ℤ) : (((u : OF) + (v : OF) * omegaO : OF) : F) = ⟨u + v/2, v/2⟩ := by
  rw [coe_lin]

lemma OF_eq_lin (z : OF) : z = (cu z : OF) + (cv z : OF) * omegaO := by
  apply NumberField.RingOfIntegers.ext; rw [coe_lin, c_spec]

lemma cu_add (z w : OF) : cu (z + w) = cu z + cu w ∧ cv (z + w) = cv z + cv w := by
  apply coords_eq; rw [show ((z + w : OF) : F) = (z : F) + (w : F) from rfl, c_spec z, c_spec w]
  ext <;> simp <;> ring

lemma cu_mul (z w : OF) : cu (z * w) = cu z * cu w + 4 * cv z * cv w ∧
    cv (z * w) = cu z * cv w + cv z * cu w + cv z * cv w := by
  apply coords_eq; rw [show ((z * w : OF) : F) = (z : F) * (w : F) from rfl, c_spec z, c_spec w]
  ext <;> simp <;> ring

lemma cu_one : cu 1 = 1 ∧ cv 1 = 0 := by
  apply coords_eq; ext <;> simp

lemma cu_zero : cu 0 = 0 ∧ cv 0 = 0 := by
  apply coords_eq; ext <;> simp

noncomputable def toZMod (p : ℕ) (s : ZMod p) (hs : s^2 - s - 4 = 0) : OF →+* ZMod p where
  toFun z := (cu z : ZMod p) + (cv z : ZMod p) * s
  map_one' := by simp [cu_one.1, cu_one.2]
  map_zero' := by simp [cu_zero.1, cu_zero.2]
  map_add' z w := by simp [(cu_add z w).1, (cu_add z w).2]; ring
  map_mul' z w := by
    simp [(cu_mul z w).1, (cu_mul z w).2]
    linear_combination (-(cv z : ZMod p) * cv w) * hs

lemma toZMod_apply (p : ℕ) (s : ZMod p) (hs : s^2 - s - 4 = 0) (z : OF) :
    toZMod p s hs z = (cu z : ZMod p) + (cv z : ZMod p) * s := rfl

lemma norm_coords (z : OF) : QuadraticAlgebra.norm (z : F) = (cu z)^2 + cu z * cv z - 4 * (cv z)^2 := by
  rw [c_spec z, norm_mk]; ring

lemma isUnit_of_mul_one (z w : OF) (h : z * w = 1) : IsUnit z :=
  ⟨⟨z, w, h, by rw [mul_comm]; exact h⟩, rfl⟩

lemma isUnit_of_norm (z : OF) (h : QuadraticAlgebra.norm (z : F) = 1 ∨ QuadraticAlgebra.norm (z : F) = -1) :
    IsUnit z := by
  let w : OF := ((cu z + cv z : ℤ) : OF) + ((-cv z : ℤ) : OF) * omegaO
  have hw : (z : F) * (w : F) = ⟨QuadraticAlgebra.norm (z : F), 0⟩ := by
    rw [norm_coords, coe_lin, c_spec z]; ext <;> simp <;> ring
  rcases h with h | h
  · refine isUnit_of_mul_one z w ?_
    apply NumberField.RingOfIntegers.ext; rw [show ((z * w : OF) : F) = (z : F) * (w : F) from rfl, hw, h]; rfl
  · refine isUnit_of_mul_one z (-w) ?_
    apply NumberField.RingOfIntegers.ext
    rw [show ((z * -w : OF) : F) = -((z : F) * (w : F)) by push_cast; ring, hw, h]
    ext <;> simp

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower

def gramQ (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : ℚ := (2:ℚ)*x0*x0 + (2:ℚ)*x0*x1 + (5:ℚ)*x0*x4 + (11:ℚ)*x0*x5 + (-17:ℚ)*x0*x7 + (9:ℚ)*x1*x1 + (11:ℚ)*x1*x4 + (31:ℚ)*x1*x5 + (-17:ℚ)*x1*x6 + (-17:ℚ)*x1*x7 + (21:ℚ)*x2*x2 + (106:ℚ)*x2*x3 + (5:ℚ)*x2*x6 + (11:ℚ)*x2*x7 + (137:ℚ)*x3*x3 + (11:ℚ)*x3*x6 + (31:ℚ)*x3*x7 + (21:ℚ)*x4*x4 + (106:ℚ)*x4*x5 + (137:ℚ)*x5*x5 + (12:ℚ)*x6*x6 + (12:ℚ)*x6*x7 + (54:ℚ)*x7*x7

lemma gram_0 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x0^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x0^2 = (97:ℚ)*((1:ℚ)*x0 + (49/97:ℚ)*x1 + (245/194:ℚ)*x4 + (539/194:ℚ)*x5 + (-833/194:ℚ)*x7)^2 + (40376/97:ℚ)*((1:ℚ)*x1 + (411/824:ℚ)*x4 + (617/412:ℚ)*x5 + (-1649/1648:ℚ)*x6 + (-51/103:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (476/3:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (635089/824:ℚ)*((1:ℚ)*x4 + (32720/12961:ℚ)*x5 + (6987/25922:ℚ)*x6 + (10574/12961:ℚ)*x7)^2 + (6155037/51844:ℚ)*((1:ℚ)*x5 + (12359/14778:ℚ)*x6 + (-7565/7389:ℚ)*x7)^2 + (114023/14778:ℚ)*((1:ℚ)*x6 + (4639/4654:ℚ)*x7)^2 + (4165/18616:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x0^2 := by rw [h]; positivity
  linarith

lemma gram_1 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x1^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x1^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (831/2:ℚ)*((1:ℚ)*x1 + (833/1662:ℚ)*x4 + (833/554:ℚ)*x5 + (-833/831:ℚ)*x6 + (-833/1662:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (476/3:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (641116/831:ℚ)*((1:ℚ)*x4 + (66039/26168:ℚ)*x5 + (14161/52336:ℚ)*x6 + (21199/26168:ℚ)*x7)^2 + (6225009/52336:ℚ)*((1:ℚ)*x5 + (4165/4982:ℚ)*x6 + (-7463/7473:ℚ)*x7)^2 + (31801/4982:ℚ)*((1:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (833/24:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x1^2 := by rw [h]; positivity
  linarith

lemma gram_2 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x2^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x2^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (833/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (1028:ℚ)*((1:ℚ)*x2 + (2597/1028:ℚ)*x3 + (245/2056:ℚ)*x6 + (539/2056:ℚ)*x7)^2 + (156555/1028:ℚ)*((1:ℚ)*x3 + (-559/2130:ℚ)*x6 + (3301/6390:ℚ)*x7)^2 + (3087/4:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (119:ℚ)*((1:ℚ)*x5 + (5/6:ℚ)*x6 + (-1:ℚ)*x7)^2 + (32291/4260:ℚ)*((1:ℚ)*x6 + (423/659:ℚ)*x7)^2 + (193256/5931:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x2^2 := by rw [h]; positivity
  linarith

lemma gram_3 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x3^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x3^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (833/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (473/3:ℚ)*((1:ℚ)*x3 + (-119/473:ℚ)*x6 + (238/473:ℚ)*x7)^2 + (3087/4:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (119:ℚ)*((1:ℚ)*x5 + (5/6:ℚ)*x6 + (-1:ℚ)*x7)^2 + (45997/5676:ℚ)*((1:ℚ)*x6 + (3413/6571:ℚ)*x7)^2 + (676396/19713:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x3^2 := by rw [h]; positivity
  linarith

lemma gram_4 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x4^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x4^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (833/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (476/3:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (3083/4:ℚ)*((1:ℚ)*x4 + (7791/3083:ℚ)*x5 + (833/3083:ℚ)*x6 + (2499/3083:ℚ)*x7)^2 + (347214/3083:ℚ)*((1:ℚ)*x5 + (4131/4724:ℚ)*x6 + (-3808/3543:ℚ)*x7)^2 + (43561/9448:ℚ)*((1:ℚ)*x6 + (2034/889:ℚ)*x7)^2 + (1309/1524:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x4^2 := by rw [h]; positivity
  linarith

lemma gram_5 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x5^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x5^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (833/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (476/3:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (3087/4:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (118:ℚ)*((1:ℚ)*x5 + (595/708:ℚ)*x6 + (-119/118:ℚ)*x7)^2 + (31717/4248:ℚ)*((1:ℚ)*x6 + (2988/4531:ℚ)*x7)^2 + (588931/18124:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x5^2 := by rw [h]; positivity
  linarith

lemma gram_6 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x6^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x6^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (833/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (476/3:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (3087/4:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (119:ℚ)*((1:ℚ)*x5 + (5/6:ℚ)*x6 + (-1:ℚ)*x7)^2 + (43/6:ℚ)*((1:ℚ)*x6 + (49/86:ℚ)*x7)^2 + (35525/1032:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x6^2 := by rw [h]; positivity
  linarith

lemma gram_7 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x7^2 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x7^2 = (98:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (833/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (1029:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (476/3:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (3087/4:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (119:ℚ)*((1:ℚ)*x5 + (5/6:ℚ)*x6 + (-1:ℚ)*x7)^2 + (49/6:ℚ)*((1:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (809/24:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ 49 * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x7^2 := by rw [h]; positivity
  linarith

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma re_nrd_fc (m : Fin 8 → ℤ) : 2 * (nrd (fromCoordinates m)).re =
    gramQ (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) := by
  rw [fc_eq]; simp only [nrd, gramQ]; simp [pow_two]; ring

lemma tau_sum (x : F) : tauPlus x + tauMinus x = 2 * (x.re : ℝ) := by
  unfold tauPlus tauMinus; ring

lemma coeff_bound (p : ℕ) (m : Fin 8 → ℤ) (h : tauPlus (nrd (fromCoordinates m)) +
    tauMinus (nrd (fromCoordinates m)) ≤ 2 * Real.sqrt 17 * Real.sqrt p) (s : Fin 8) :
    |m s| ≤ coefficientBound p := by
  have hQ : ((m s : ℚ))^2 ≤ 49 * gramQ (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) := by
    fin_cases s
    · exact gram_0 _ _ _ _ _ _ _ _
    · exact gram_1 _ _ _ _ _ _ _ _
    · exact gram_2 _ _ _ _ _ _ _ _
    · exact gram_3 _ _ _ _ _ _ _ _
    · exact gram_4 _ _ _ _ _ _ _ _
    · exact gram_5 _ _ _ _ _ _ _ _
    · exact gram_6 _ _ _ _ _ _ _ _
    · exact gram_7 _ _ _ _ _ _ _ _
  rw [← re_nrd_fc] at hQ
  have hR : ((m s : ℝ))^2 ≤ 49 * (2 * Real.sqrt 17 * Real.sqrt p) := by
    have h1 : ((m s : ℝ))^2 ≤ 49 * (2 * ((nrd (fromCoordinates m)).re : ℝ)) := by exact_mod_cast hQ
    rw [← tau_sum] at h1; linarith
  have h17 : Real.sqrt 17 < 4.13 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hq : Real.sqrt (Real.sqrt p) ^ 2 = Real.sqrt p := Real.sq_sqrt hsp
  have hR2 : ((m s : ℝ))^2 ≤ (21 * Real.sqrt (Real.sqrt p))^2 := by
    rw [mul_pow, hq]; nlinarith
  have hR3 : |(m s : ℝ)| ≤ 21 * Real.sqrt (Real.sqrt p) :=
    abs_le_of_sq_le_sq' hR2 (by positivity) |> fun h => abs_le.2 h
  have hc : 21 * Real.sqrt (Real.sqrt p) ≤ (coefficientBound p : ℝ) := Nat.le_ceil _
  have : |(m s : ℝ)| ≤ (coefficientBound p : ℝ) := hR3.trans hc
  exact_mod_cast this

lemma mem_box (p : ℕ) (m : Fin 8 → ℤ) (h : ∀ s, |m s| ≤ coefficientBound p) : m ∈ coordinateBox p := by
  unfold coordinateBox
  rw [Finset.mem_image]
  refine ⟨fun s => ⟨(m s + coefficientBound p).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
  · have := abs_le.1 (h s); omega
  · funext s; have := abs_le.1 (h s); simp; omega


lemma smul_OF_D (a : OF) (x : D) : a • x = (a : F) • x := by
  rw [← algebraMap_smul F a x]

lemma coe_OF_lin (c : OF) : (c : F) = ((cu c : ℤ) : F) + ((cv c : ℤ) : F) * omega := by
  conv_lhs => rw [OF_eq_lin c]
  push_cast; rfl

lemma OF_smul (c : OF) (v : D) : c • v = ((cu c : ℤ) : F) • v + ((cv c : ℤ) : F) • (omega • v) := by
  rw [smul_OF_D, coe_OF_lin, add_smul, mul_smul]

lemma fc_mem (m : Fin 8 → ℤ) : fromCoordinates m ∈ baseLattice := by
  have hb : ∀ k, baseBasis k ∈ baseLattice := fun k => Submodule.subset_span ⟨k, rfl⟩
  have hint : ∀ (a : ℤ) (v : D), v ∈ baseLattice → ((a : F)) • v ∈ baseLattice := by
    intro a v hv
    have : ((a : F)) • v = ((a : OF)) • v := by rw [smul_OF_D]; push_cast; rfl
    rw [this]; exact Submodule.smul_mem _ _ hv
  have hom : ∀ v : D, v ∈ baseLattice → omega • v ∈ baseLattice := by
    intro v hv
    have : omega • v = omegaO • v := by rw [smul_OF_D]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hv
  unfold fromCoordinates
  apply Submodule.sum_mem
  intro s _
  apply hint
  fin_cases s
  · exact hb 0
  · exact hom _ (hb 0)
  · exact hb 1
  · show (omega * eta) • qi ∈ baseLattice
    rw [mul_smul]; exact hom _ (hb 1)
  · exact hb 2
  · show (omega * eta) • qu ∈ baseLattice
    rw [mul_smul]; exact hom _ (hb 2)
  · exact hb 3
  · exact hom _ (hb 3)

lemma baseLattice_fc (x : D) (hx : x ∈ baseLattice) : ∃ m : Fin 8 → ℤ, x = fromCoordinates m := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun OF).1 hx
  refine ⟨![cu (c 0), cv (c 0), cu (c 1), cv (c 1), cu (c 2), cv (c 2), cu (c 3), cv (c 3)], ?_⟩
  simp only [Fin.sum_univ_four, OF_smul, fromCoordinates, Fin.sum_univ_eight, integerBasis, baseBasis]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_smul]
  abel

def conjMap (m : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![m 0 + 2*m 4 + 4*m 5 + m 6 - 8*m 7, m 1 + m 4 + 3*m 5 - 2*m 6 - m 7, -m 2, -m 3, -m 4, -m 5, -m 6, -m 7]

lemma conj_fc (m : Fin 8 → ℤ) : conjugate (fromCoordinates m) = fromCoordinates (conjMap m) := by
  rw [fc_eq, fc_eq]; simp only [conjugate, conjMap]
  ext <;> simp <;> ring

lemma fc_neg (m : Fin 8 → ℤ) : fromCoordinates (-m) = -fromCoordinates m := by
  rw [fc_eq, fc_eq]; ext <;> simp <;> ring

lemma fc_inj {m m' : Fin 8 → ℤ} (h : fromCoordinates m = fromCoordinates m') : m = m' := by
  rw [fc_eq, fc_eq] at h
  simp only [QuaternionAlgebra.mk.injEq, QuadraticAlgebra.mk.injEq] at h
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := h
  have e7 : (m 7 : ℚ) = m' 7 := by linarith
  have e6 : (m 6 : ℚ) = m' 6 := by linarith
  have e5 : (m 5 : ℚ) = m' 5 := by linarith
  have e4 : (m 4 : ℚ) = m' 4 := by linarith
  have e3 : (m 3 : ℚ) = m' 3 := by linarith
  have e2 : (m 2 : ℚ) = m' 2 := by linarith
  have e1 : (m 1 : ℚ) = m' 1 := by linarith
  have e0 : (m 0 : ℚ) = m' 0 := by linarith
  funext s; fin_cases s <;> simp <;> assumption_mod_cast

lemma nrd_conj (x : D) : nrd (conjugate x) = nrd x := by simp [nrd, conjugate]
lemma nrd_neg (x : D) : nrd (-x) = nrd x := by simp [nrd]

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma positiveSign_or (m : Fin 8 → ℤ) (hm : m ≠ 0) : positiveSign m ∨ positiveSign (-m) := by
  have hS : (Finset.univ.filter (fun s => m s ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply hm; funext s; simpa using h (Finset.mem_univ s)
  set s0 := (Finset.univ.filter (fun s => m s ≠ 0)).min' hS
  have hs0 : m s0 ≠ 0 := by
    have := Finset.min'_mem _ hS
    simp only [Finset.mem_filter] at this; exact this.2
  have hlt : ∀ k, k < s0 → m k = 0 := by
    intro k hk
    by_contra hne
    have : s0 ≤ k := Finset.min'_le _ k (by simp [hne])
    exact absurd hk (not_lt.2 this)
  rcases lt_or_gt_of_ne hs0 with h | h
  · right; exact ⟨s0, by simp; linarith, fun k hk => by simp [hlt k hk]⟩
  · left; exact ⟨s0, h, hlt⟩

lemma not_both_sign (m : Fin 8 → ℤ) (h1 : positiveSign m) (h2 : positiveSign (-m)) : False := by
  obtain ⟨s1, p1, q1⟩ := h1
  obtain ⟨s2, p2, q2⟩ := h2
  rcases lt_trichotomy s1 s2 with h | h | h
  · have := q2 s1 h; simp at this; omega
  · subst h; simp at p2; omega
  · have := q1 s2 h; simp at p2; omega

lemma vectorLex_total (m l : Fin 8 → ℤ) : (vectorLex m l || vectorLex l m) = true := by
  by_cases he : m = l
  · simp [vectorLex, he]
  have hS : (Finset.univ.filter (fun s => m s ≠ l s)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply he; funext s; simpa using h (Finset.mem_univ s)
  set s0 := (Finset.univ.filter (fun s => m s ≠ l s)).min' hS
  have hs0 : m s0 ≠ l s0 := by
    have := Finset.min'_mem _ hS
    simp only [Finset.mem_filter] at this; exact this.2
  have hlt : ∀ k, k < s0 → m k = l k := by
    intro k hk
    by_contra hne
    have : s0 ≤ k := Finset.min'_le _ k (by simp [hne])
    exact absurd hk (not_lt.2 this)
  rcases lt_or_gt_of_ne hs0 with h | h
  · simp only [vectorLex, Bool.or_eq_true, decide_eq_true_eq]
    left; right; exact ⟨s0, h, hlt⟩
  · simp only [vectorLex, Bool.or_eq_true, decide_eq_true_eq]
    right; right; exact ⟨s0, h, fun k hk => (hlt k hk).symm⟩

lemma vectorLex_trans (a b c : Fin 8 → ℤ) (h1 : vectorLex a b = true) (h2 : vectorLex b c = true) :
    vectorLex a c = true := by
  simp only [vectorLex, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with rfl | ⟨s1, l1, e1⟩
  · exact h2
  rcases h2 with rfl | ⟨s2, l2, e2⟩
  · right; exact ⟨s1, l1, e1⟩
  right
  rcases lt_trichotomy s1 s2 with h | h | h
  · exact ⟨s1, by rw [← e2 s1 h]; exact l1, fun k hk => (e1 k hk).trans (e2 k (hk.trans h))⟩
  · subst h; exact ⟨s1, l1.trans l2, fun k hk => (e1 k hk).trans (e2 k hk)⟩
  · exact ⟨s2, by rw [e1 s2 h]; exact l2, fun k hk => (e1 k (hk.trans h)).trans (e2 k hk)⟩


lemma mem_labels (p : ℕ) (m : Fin 8 → ℤ) : m ∈ labels p ↔
    m ∈ coordinateBox p ∧ nrd (fromCoordinates m) = primeGenerator p ∧ positiveSign m := by
  unfold labels; rw [List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter]

lemma labels_nodup (p : ℕ) : (labels p).Nodup := by
  unfold labels; exact (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

lemma labels_sorted (p : ℕ) : (labels p).Pairwise (fun m l => vectorLex m l = true ∧ m ≠ l) := by
  have h1 : (labels p).Pairwise (fun m l => vectorLex m l = true) := by
    unfold labels
    exact List.pairwise_mergeSort vectorLex_trans vectorLex_total _
  exact h1.and (labels_nodup p)

lemma fc_zero : fromCoordinates 0 = 0 := by
  unfold fromCoordinates; simp

section
variable (p : ℕ) (hbal : tauPlus (primeGenerator p) + tauMinus (primeGenerator p) ≤ 2 * Real.sqrt 17 * Real.sqrt p)
  (hπ0 : primeGenerator p ≠ 0)
include hbal hπ0

lemma rep_label (x : D) (hx : x ∈ baseLattice) (hn : nrd x = primeGenerator p) :
    ∃ m ∈ labels p, x = fromCoordinates m ∨ x = -fromCoordinates m := by
  obtain ⟨m0, rfl⟩ := baseLattice_fc x hx
  have hm0 : m0 ≠ 0 := by
    rintro rfl; rw [fc_zero] at hn; apply hπ0; rw [← hn]; simp [nrd]
  have hb : ∀ s, |m0 s| ≤ coefficientBound p := coeff_bound p m0 (by rw [hn]; exact hbal)
  rcases positiveSign_or m0 hm0 with h | h
  · exact ⟨m0, (mem_labels p m0).2 ⟨mem_box p m0 hb, hn, h⟩, Or.inl rfl⟩
  · refine ⟨-m0, (mem_labels p (-m0)).2 ⟨mem_box p (-m0) (fun s => by simpa using hb s), ?_, h⟩, Or.inr ?_⟩
    · rw [fc_neg, nrd_neg, hn]
    · rw [fc_neg, neg_neg]

omit hbal hπ0 in
lemma uniq_label (m m' : Fin 8 → ℤ) (hm : m ∈ labels p) (hm' : m' ∈ labels p)
    (h : fromCoordinates m = fromCoordinates m' ∨ fromCoordinates m = -fromCoordinates m') : m = m' := by
  rcases h with h | h
  · exact fc_inj h
  · rw [← fc_neg] at h
    have := fc_inj h
    exfalso
    have p1 := ((mem_labels p m).1 hm).2.2
    have p2 := ((mem_labels p m').1 hm').2.2
    rw [this] at p1
    exact not_both_sign m' p2 (by simpa using p1)

omit hbal hπ0 in
lemma gen_mem (j : Label p) : (labels p).get j ∈ labels p := List.get_mem _ _

omit hbal hπ0 in
lemma gen_nrd (j : Label p) : nrd (generator p j) = primeGenerator p :=
  ((mem_labels p _).1 (gen_mem p j)).2.1

omit hbal hπ0 in
lemma gen_inj (j j' : Label p) (h : generator p j = generator p j' ∨ generator p j = -generator p j') :
    j = j' := by
  have := uniq_label p _ _ (gen_mem p j) (gen_mem p j') h
  exact (labels_nodup p).get_inj_iff.1 this

lemma exists_label (x : D) (hx : x ∈ baseLattice) (hn : nrd x = primeGenerator p) :
    ∃ j : Label p, x = generator p j ∨ x = -generator p j := by
  obtain ⟨m, hm, hx'⟩ := rep_label p hbal hπ0 x hx hn
  obtain ⟨k, hk⟩ := List.get_of_mem hm
  exact ⟨k, by unfold generator; rw [hk]; exact hx'⟩

lemma conj_mem (j : Label p) : conjugate (generator p j) ∈ baseLattice := by
  unfold generator; rw [conj_fc]; exact fc_mem _

lemma reverse_spec (j : Label p) : conjugate (generator p j) = generator p (reverse p j) ∨
    conjugate (generator p j) = -generator p (reverse p j) := by
  have hex : ∃ m ∈ labels p, (decide (fromCoordinates m = conjugate (generator p j) ∨
      fromCoordinates m = -conjugate (generator p j))) = true := by
    obtain ⟨m, hm, h⟩ := rep_label p hbal hπ0 _ (conj_mem p hbal hπ0 j) (by rw [nrd_conj, gen_nrd])
    refine ⟨m, hm, ?_⟩
    rw [decide_eq_true_eq]
    rcases h with h | h
    · left; exact h.symm
    · right; rw [h, neg_neg]
  have hlt := List.findIdx_lt_length_of_exists hex
  have hspec := List.findIdx_getElem (w := hlt)
  rw [decide_eq_true_eq] at hspec
  have hrev : reverse p j = ⟨_, hlt⟩ := by
    unfold reverse; simp only; rw [dif_pos hlt]
  rw [hrev]
  rcases hspec with h | h
  · left; exact h.symm
  · right
    have h' : generator p ⟨_, hlt⟩ = -conjugate (generator p j) := h
    rw [h', neg_neg]

end

lemma conj_neg' (x : D) : conjugate (-x) = -conjugate x := by simp [conjugate]
lemma conj_conj' (x : D) : conjugate (conjugate x) = x := by simp [conjugate]

lemma eqvGen_sign (π : F) (x y : normSolution π) (h : Relation.EqvGen (signRelation π) x y) :
    x.val = y.val ∨ x.val = -y.val := by
  induction h with
  | rel a b h => exact h
  | refl a => left; rfl
  | symm a b _ ih => rcases ih with h | h
                     · left; exact h.symm
                     · right; rw [h, neg_neg]
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
    · left; rw [h1, h2]
    · right; rw [h1, h2]
    · right; rw [h1, h2]
    · left; rw [h1, h2, neg_neg]

theorem normalized_of (p : ℕ) (hp : admissible p)
    (htest : generatorTest p (smallerRoot p) (balancedCoordinates p (smallerRoot p)))
    (hcount : Nat.card (SignClass (primeGenerator p)) = p + 1) : normalizedGenerators p := by
  set a := (balancedCoordinates p (smallerRoot p)).1
  set b := (balancedCoordinates p (smallerRoot p)).2
  have ht : generatorTest p (smallerRoot p) (a, b) := htest
  obtain ⟨hN, hpos, hsq, -⟩ := ht
  simp only at hN hpos hsq
  have hπ : primeGenerator p = ⟨a + b/2, b/2⟩ := by
    unfold primeGenerator; rw [omega_eq']; ext <;> simp <;> ring
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hbal : tauPlus (primeGenerator p) + tauMinus (primeGenerator p) ≤ 2 * Real.sqrt 17 * Real.sqrt p := by
    rw [tau_sum, hπ]
    have e : 2 * (((a : ℚ) + b/2 : ℚ) : ℝ) = ((2 * a + b : ℤ) : ℝ) := by push_cast; ring
    simp only; rw [e]
    have hsq' : ((2 * a + b : ℤ) : ℝ)^2 ≤ (2 * Real.sqrt 17 * Real.sqrt p)^2 := by
      rw [mul_pow, mul_pow, sqrt17_sq, Real.sq_sqrt hpR.le]
      have : (((2 * a + b)^2 : ℤ) : ℝ) ≤ ((68 * p : ℤ) : ℝ) := by exact_mod_cast hsq
      push_cast at this ⊢; linarith
    exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2
  have hπ0 : primeGenerator p ≠ 0 := by
    intro h0
    rw [hπ] at h0
    have h1 := congrArg QuadraticAlgebra.im h0
    have h2 := congrArg QuadraticAlgebra.re h0
    simp at h1 h2
    have hb : b = 0 := by exact_mod_cast h1
    rw [hb] at h2 hN; simp at h2
    have ha : a = 0 := by exact_mod_cast h2
    rw [ha] at hN; simp at hN
    exact hp.1.ne_zero (by exact_mod_cast hN.symm)
  -- bijection with sign classes
  let f : Label p → SignClass (primeGenerator p) := fun j =>
    Quot.mk _ ⟨generator p j, fc_mem _, gen_nrd p j⟩
  have hf : Function.Bijective f := by
    constructor
    · intro j j' hjj
      have := eqvGen_sign _ _ _ (Quot.eqvGen_exact hjj)
      exact gen_inj p j j' this
    · intro c
      induction c using Quot.ind with
      | mk x =>
        obtain ⟨j, hj⟩ := exists_label p hbal hπ0 x.val x.2.1 x.2.2
        refine ⟨j, Quot.sound ?_⟩
        rcases hj with h | h
        · left; exact h.symm
        · right; show generator p j = -x.val; rw [h, neg_neg]
  have hlen : (labels p).length = p + 1 := by
    have := Nat.card_eq_of_bijective f hf
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    rw [this, hcount]
  refine ⟨hlen, labels_nodup p, ?_, reverse_spec p hbal hπ0, ?_, labels_sorted p⟩
  · intro x hx hn
    obtain ⟨j, hj⟩ := exists_label p hbal hπ0 x hx hn
    refine ⟨j, hj, fun j' hj' => gen_inj p j' j ?_⟩
    rcases hj with h | h <;> rcases hj' with h' | h'
    · left; rw [← h', h]
    · right; rw [← neg_neg (generator p j'), ← h', h]
    · right; rw [← h', h]
    · left; rw [← neg_neg (generator p j'), ← h', h, neg_neg]
  · intro j
    apply gen_inj p
    have h1 := reverse_spec p hbal hπ0 j
    have h2 := reverse_spec p hbal hπ0 (reverse p j)
    have e : generator p (reverse p j) = conjugate (generator p j) ∨
        generator p (reverse p j) = -conjugate (generator p j) := by
      rcases h1 with h | h
      · left; exact h.symm
      · right; rw [h, neg_neg]
    rcases e with e | e <;> rcases h2 with h | h
    · left; rw [← h, e, conj_conj']
    · right; rw [← neg_neg (generator p (reverse p (reverse p j))), ← h, e, conj_conj']
    · right; rw [← h, e, conj_neg', conj_conj']
    · left; rw [← neg_neg (generator p (reverse p (reverse p j))), ← h, e, conj_neg', conj_conj', neg_neg]

end RamanujanLiftTower136.Tower

open RamanujanLiftTower136.Tower in
theorem solution :
  generatorsAlgorithm ∧ ∀ p : ℕ, admissible p → normalizedGenerators p := by
  refine ⟨generators_algorithm, fun p hp => ?_⟩
  obtain ⟨htp, hprin, -, htest⟩ := balanced_generator_arithmetic p hp
  exact normalized_of p hp htest (norm_generators p hp (primeGenerator p) htp hprin).1
