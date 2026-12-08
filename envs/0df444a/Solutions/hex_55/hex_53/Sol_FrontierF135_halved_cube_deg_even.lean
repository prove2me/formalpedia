-- Prove2me | solution 1 for FrontierF135.halved_cube_deg_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:28:19.73916+00:00
-- url     : https://prove2.me/submissions/cb75c9ec-9f32-441c-8b58-30c384581fb8

theorem solution (d : Nat) :
    2 ∣ d * (d - 1) := by
  rcases Nat.mod_two_eq_zero_or_one d with h | h
  · refine ⟨(d / 2) * (d - 1), ?_⟩
    have hd : d = 2 * (d / 2) := by omega
    calc
      d * (d - 1) = (2 * (d / 2)) * (d - 1) := congrArg (· * (d - 1)) hd
      _ = 2 * ((d / 2) * (d - 1)) := Nat.mul_assoc 2 (d / 2) (d - 1)
  · refine ⟨d * ((d - 1) / 2), ?_⟩
    have hd : d - 1 = 2 * ((d - 1) / 2) := by omega
    calc
      d * (d - 1) = d * (2 * ((d - 1) / 2)) := congrArg (d * ·) hd
      _ = 2 * (d * ((d - 1) / 2)) := Nat.mul_left_comm d 2 ((d - 1) / 2)
