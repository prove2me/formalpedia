-- Prove2me | solution 1 for ssc_d1_grid_fraction
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:06.686506+00:00
-- url     : https://prove2.me/submissions/c873cf2f-c0f4-4e4e-8fab-455af847c81e

import Definitions.hex_0f.hex_bd.Def_SscFractionSize


theorem solution (N : ℕ) (n v : ℤ) (hn : n.natAbs≤N) (hv : v.natAbs≤N) :
    (((n:ℚ)/(v:ℚ)).den ∣ N.factorial) ∧ |(n:ℚ)/(v:ℚ)| ≤ N := by
  by_cases zero : v=0
  · simp [zero]
  have pos : 0<v.natAbs := Int.natAbs_pos.mpr zero
  have hd : (Rat.divInt n v).den ∣ v.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Rat.den_dvd n v))
  have den := hd.trans (Nat.dvd_factorial pos hv)
  have intLower : (1:ℤ)≤|v| := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast (show 1≤v.natAbs from pos)
  have lower : (1:ℚ)≤|(v:ℚ)| := by exact_mod_cast intLower
  have intUpper : |n|≤(N:ℤ) := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast hn
  have upper : |(n:ℚ)|≤(N:ℚ) := by exact_mod_cast intUpper
  exact ⟨by simpa only [Rat.divInt_eq_div] using den,
    (abs_div (n:ℚ) (v:ℚ)).le.trans ((div_le_self (abs_nonneg _) lower).trans upper)⟩
