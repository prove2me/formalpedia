-- Prove2me | solution 1 for HunterOddResolution.symmetric_block_asym_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:50:58.863624+00:00
-- url     : https://prove2.me/submissions/318806fb-ca1d-4b54-8108-75aa9b9b9914

theorem solution (b c a r k : Int)
    (hb : 0 < b) (hca : c ≤ a) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    b + r * (c - a) < (2 * k - 2) * b := by
  have hca0 : c - a ≤ 0 := by
    have h := Int.sub_le_sub_right hca a
    rwa [Int.sub_self] at h
  have hr0 : 0 ≤ r := Int.le_trans (by decide : (0 : Int) ≤ 1) hr
  have hrc : r * (c - a) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hr0 hca0
  have hstep1 : b + r * (c - a) ≤ b := by
    have := Int.add_le_add_left hrc b
    simpa [Int.add_zero] using this
  have hk2 : (2 : Int) ≤ 2 * k - 2 := by
    have h4 : (4 : Int) ≤ 2 * k := Int.mul_le_mul_of_nonneg_left hk (by decide : (0 : Int) ≤ 2)
    exact Int.sub_le_sub_right h4 2
  have h2b : 2 * b ≤ (2 * k - 2) * b := Int.mul_le_mul_of_nonneg_right hk2 (Int.le_of_lt hb)
  have hb_lt_2b : b < 2 * b := by
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    exact Int.lt_add_of_pos_right b hb
  exact Int.lt_of_le_of_lt hstep1 (Int.lt_of_lt_of_le hb_lt_2b h2b)
