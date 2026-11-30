-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.gram_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:02:05.924638+00:00
-- url     : https://prove2.me/submissions/483606e8-4309-4b67-b8dc-96ee8b56b04b

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic

namespace RamanujanLiftTower136.Tower.GC136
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



def gramQ (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : ℚ := (2:ℚ)*x0*x0 + (2:ℚ)*x0*x1 + (5:ℚ)*x0*x4 + (11:ℚ)*x0*x5 + (-17:ℚ)*x0*x7 + (9:ℚ)*x1*x1 + (11:ℚ)*x1*x4 + (31:ℚ)*x1*x5 + (-17:ℚ)*x1*x6 + (-17:ℚ)*x1*x7 + (21:ℚ)*x2*x2 + (106:ℚ)*x2*x3 + (5:ℚ)*x2*x6 + (11:ℚ)*x2*x7 + (137:ℚ)*x3*x3 + (11:ℚ)*x3*x6 + (31:ℚ)*x3*x7 + (21:ℚ)*x4*x4 + (106:ℚ)*x4*x5 + (137:ℚ)*x5*x5 + (12:ℚ)*x6*x6 + (12:ℚ)*x6*x7 + (54:ℚ)*x7*x7

lemma re_nrd_fc (m : Fin 8 → ℤ) : 2 * (nrd (fromCoordinates m)).re =
    gramQ (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) := by
  rw [fc_eq]; simp only [nrd, gramQ]; simp [pow_two]; ring


lemma gc_0 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x0^2 ≤ (828/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : (828/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x0^2 = (7452/17:ℚ)*((1:ℚ)*x1 + (11/18:ℚ)*x4 + (31/18:ℚ)*x5 + (-17/18:ℚ)*x6 + (-17/18:ℚ)*x7 + (1/9:ℚ)*x0)^2 + (17388/17:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (1104/7:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (14605/17:ℚ)*((1:ℚ)*x4 + (1567/635:ℚ)*x5 + (187/635:ℚ)*x6 + (187/635:ℚ)*x7 + (68/635:ℚ)*x0)^2 + (89424/635:ℚ)*((1:ℚ)*x5 + (17/27:ℚ)*x6 + (17/27:ℚ)*x7 + (-11/36:ℚ)*x0)^2 + (1978/51:ℚ)*((1:ℚ)*x6 + (-535/86:ℚ)*x7 + (51/43:ℚ)*x0)^2 + (42849/86:ℚ)*((1:ℚ)*x7 + (-34/207:ℚ)*x0)^2 := by unfold gramQ; ring
  have g : 0 ≤ (828/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x0^2 := by rw [h]; positivity
  linarith

lemma gc_1 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x1^2 ≤ (184/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : (184/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x1^2 = (368/17:ℚ)*((1:ℚ)*x0 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7 + (1/2:ℚ)*x1)^2 + (3864/17:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (736/21:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (3289/17:ℚ)*((1:ℚ)*x4 + (369/143:ℚ)*x5 + (85/143:ℚ)*x7 + (34/143:ℚ)*x1)^2 + (4416/143:ℚ)*((1:ℚ)*x5 + (-17/12:ℚ)*x7 + (5/8:ℚ)*x1)^2 + (2116/17:ℚ)*((1:ℚ)*x6 + (1/2:ℚ)*x7 + (-17/23:ℚ)*x1)^2 + (23/3:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ (184/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x1^2 := by rw [h]; positivity
  linarith

lemma gc_2 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x2^2 ≤ (137/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : (137/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x2^2 = (274/17:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (137/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (18769/17:ℚ)*((1:ℚ)*x3 + (11/274:ℚ)*x6 + (31/274:ℚ)*x7 + (53/137:ℚ)*x2)^2 + (8631/68:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (137/7:ℚ)*((1:ℚ)*x5 + (5/6:ℚ)*x6 + (-1:ℚ)*x7)^2 + (733/204:ℚ)*((1:ℚ)*x6 + (-475/733:ℚ)*x7 + (612/733:ℚ)*x2)^2 + (18769/2199:ℚ)*((1:ℚ)*x7 + (-33/137:ℚ)*x2)^2 := by unfold gramQ; ring
  have g : 0 ≤ (137/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x2^2 := by rw [h]; positivity
  linarith

lemma gc_3 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x3^2 ≤ (21/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : (21/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x3^2 = (42/17:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (21/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (441/17:ℚ)*((1:ℚ)*x2 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7 + (53/21:ℚ)*x3)^2 + (1323/68:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (3:ℚ)*((1:ℚ)*x5 + (5/6:ℚ)*x6 + (-1:ℚ)*x7)^2 + (31/68:ℚ)*((1:ℚ)*x6 + (-27/31:ℚ)*x7 + (-68/31:ℚ)*x3)^2 + (49/31:ℚ)*((1:ℚ)*x7 + (5/7:ℚ)*x3)^2 := by unfold gramQ; ring
  have g : 0 ≤ (21/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x3^2 := by rw [h]; positivity
  linarith

lemma gc_4 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x4^2 ≤ (822/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : (822/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x4^2 = (1644/17:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7 + (5/4:ℚ)*x4)^2 + (411:ℚ)*((1:ℚ)*x1 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7 + (1/2:ℚ)*x4)^2 + (17262/17:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (1096/7:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (168921/34:ℚ)*((1:ℚ)*x5 + (17/137:ℚ)*x6 + (119/411:ℚ)*x7 + (53/137:ℚ)*x4)^2 + (2331/34:ℚ)*((1:ℚ)*x6 + (-1201/777:ℚ)*x7 + (-374/777:ℚ)*x4)^2 + (18769/259:ℚ)*((1:ℚ)*x7 + (17/137:ℚ)*x4)^2 := by unfold gramQ; ring
  have g : 0 ≤ (822/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x4^2 := by rw [h]; positivity
  linarith

lemma gc_5 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x5^2 ≤ (126/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : (126/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x5^2 = (252/17:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (-17/4:ℚ)*x7 + (11/4:ℚ)*x5)^2 + (63:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7 + (3/2:ℚ)*x5)^2 + (2646/17:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (24:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (3969/34:ℚ)*((1:ℚ)*x4 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7 + (53/21:ℚ)*x5)^2 + (467/34:ℚ)*((1:ℚ)*x6 + (-489/467:ℚ)*x7 + (510/467:ℚ)*x5)^2 + (3969/467:ℚ)*((1:ℚ)*x7 + (-17/63:ℚ)*x5)^2 := by unfold gramQ; ring
  have g : 0 ≤ (126/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x5^2 := by rw [h]; positivity
  linarith

lemma gc_6 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x6^2 ≤ (108/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : (108/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x6^2 = (216/17:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (54:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1/2:ℚ)*x7 + (-1:ℚ)*x6)^2 + (2268/17:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (11/42:ℚ)*x7 + (5/42:ℚ)*x6)^2 + (144/7:ℚ)*((1:ℚ)*x3 + (1/2:ℚ)*x7 + (-1/4:ℚ)*x6)^2 + (1701/17:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/21:ℚ)*x7 + (17/63:ℚ)*x6)^2 + (108/7:ℚ)*((1:ℚ)*x5 + (-1:ℚ)*x7 + (5/6:ℚ)*x6)^2 + (81/17:ℚ)*((1:ℚ)*x7 + (1/9:ℚ)*x6)^2 := by unfold gramQ; ring
  have g : 0 ≤ (108/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x6^2 := by rw [h]; positivity
  linarith

lemma gc_7 (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : x7^2 ≤ (24/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 := by
  have h : (24/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x7^2 = (48/17:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (12:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (504/17:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (32/7:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (378/17:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (24/7:ℚ)*((1:ℚ)*x5 + (5/6:ℚ)*x6 + (-1:ℚ)*x7)^2 + (4/17:ℚ)*((1:ℚ)*x6 + (1/2:ℚ)*x7)^2 := by unfold gramQ; ring
  have g : 0 ≤ (24/17:ℚ) * gramQ x0 x1 x2 x3 x4 x5 x6 x7 - x7^2 := by rw [h]; positivity
  linarith

lemma gram_sos (x0 x1 x2 x3 x4 x5 x6 x7 : ℚ) : gramQ x0 x1 x2 x3 x4 x5 x6 x7 = (2:ℚ)*((1:ℚ)*x0 + (1/2:ℚ)*x1 + (5/4:ℚ)*x4 + (11/4:ℚ)*x5 + (-17/4:ℚ)*x7)^2 + (17/2:ℚ)*((1:ℚ)*x1 + (1/2:ℚ)*x4 + (3/2:ℚ)*x5 + (-1:ℚ)*x6 + (-1/2:ℚ)*x7)^2 + (21:ℚ)*((1:ℚ)*x2 + (53/21:ℚ)*x3 + (5/42:ℚ)*x6 + (11/42:ℚ)*x7)^2 + (68/21:ℚ)*((1:ℚ)*x3 + (-1/4:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (63/4:ℚ)*((1:ℚ)*x4 + (53/21:ℚ)*x5 + (17/63:ℚ)*x6 + (17/21:ℚ)*x7)^2 + (17/7:ℚ)*((1:ℚ)*x5 + (5/6:ℚ)*x6 + (-1:ℚ)*x7)^2 + (1/6:ℚ)*((1:ℚ)*x6 + (1/2:ℚ)*x7)^2 + (17/24:ℚ)*((1:ℚ)*x7)^2 := by unfold gramQ; ring


theorem H_identity (m : Fin 8 → ℤ) :
    2 * (nrd (fromCoordinates m)).re = (1 / 2 : ℚ) * ∑ s, ∑ t, (m s : ℚ) *
      ((!![4, 2, 0, 0, 5, 11, 0, -17; 2, 18, 0, 0, 11, 31, -17, -17; 0, 0, 42, 106, 0, 0, 5, 11; 0, 0, 106, 274, 0, 0, 11, 31; 5, 11, 0, 0, 42, 106, 0, 0; 11, 31, 0, 0, 106, 274, 0, 0; 0, -17, 5, 11, 0, 0, 24, 12; -17, -17, 11, 31, 0, 0, 12, 108] : Matrix (Fin 8) (Fin 8) ℚ) s t) * m t := by
  rw [re_nrd_fc]
  simp only [Fin.sum_univ_eight]
  simp [gramQ]
  ring

theorem coord_bound (m : Fin 8 → ℤ) (s : Fin 8) :
    (m s : ℚ) ^ 2 ≤ (![828/17, 184/17, 137/17, 21/17, 822/17, 126/17, 108/17, 24/17] : Fin 8 → ℚ) s * (2 * (nrd (fromCoordinates m)).re) := by
  rw [re_nrd_fc]
  fin_cases s
  · simpa using gc_0 _ _ _ _ _ _ _ _
  · simpa using gc_1 _ _ _ _ _ _ _ _
  · simpa using gc_2 _ _ _ _ _ _ _ _
  · simpa using gc_3 _ _ _ _ _ _ _ _
  · simpa using gc_4 _ _ _ _ _ _ _ _
  · simpa using gc_5 _ _ _ _ _ _ _ _
  · simpa using gc_6 _ _ _ _ _ _ _ _
  · simpa using gc_7 _ _ _ _ _ _ _ _

theorem pos_def (m : Fin 8 → ℤ) (hm : m ≠ 0) : 0 < 2 * (nrd (fromCoordinates m)).re := by
  obtain ⟨s, hs⟩ : ∃ s, m s ≠ 0 := by
    by_contra h; push Not at h; exact hm (funext h)
  have h1 := coord_bound m s
  have h2 : (0 : ℚ) < (m s : ℚ) ^ 2 := by positivity
  have h3 : (0 : ℚ) < (![828/17, 184/17, 137/17, 21/17, 822/17, 126/17, 108/17, 24/17] : Fin 8 → ℚ) s := by fin_cases s <;> norm_num
  by_contra h; push Not at h
  have : (![828/17, 184/17, 137/17, 21/17, 822/17, 126/17, 108/17, 24/17] : Fin 8 → ℚ) s * (2 * (nrd (fromCoordinates m)).re) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h3.le h
  linarith

end RamanujanLiftTower136.Tower.GC136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ m : Fin 8 → ℤ, 2 * (nrd (fromCoordinates m)).re = (1 / 2 : ℚ) * ∑ s, ∑ t, (m s : ℚ) *
      ((!![4, 2, 0, 0, 5, 11, 0, -17; 2, 18, 0, 0, 11, 31, -17, -17; 0, 0, 42, 106, 0, 0, 5, 11; 0, 0, 106, 274, 0, 0, 11, 31; 5, 11, 0, 0, 42, 106, 0, 0; 11, 31, 0, 0, 106, 274, 0, 0; 0, -17, 5, 11, 0, 0, 24, 12; -17, -17, 11, 31, 0, 0, 12, 108] : Matrix (Fin 8) (Fin 8) ℚ) s t) * m t) ∧
    (∀ m : Fin 8 → ℤ, m ≠ 0 → 0 < 2 * (nrd (fromCoordinates m)).re) ∧
    (∀ (m : Fin 8 → ℤ) (s : Fin 8),
      (m s : ℚ) ^ 2 ≤ (![828/17, 184/17, 137/17, 21/17, 822/17, 126/17, 108/17, 24/17] : Fin 8 → ℚ) s * (2 * (nrd (fromCoordinates m)).re)) :=
  ⟨RamanujanLiftTower136.Tower.GC136.H_identity, RamanujanLiftTower136.Tower.GC136.pos_def,
    RamanujanLiftTower136.Tower.GC136.coord_bound⟩
