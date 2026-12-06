-- Prove2me | solution 1 for ssc_d1_integer_degree
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:15.971419+00:00
-- url     : https://prove2.me/submissions/85ab304e-65bd-469e-81f4-9875c11a870e

import Definitions.hex_ed.hex_95.Def_SscGreedySchedule
namespace TenthDegreeProof

private theorem least (target n : ℕ) (upper : target≤n^10) (k : ℕ) :
    Ssc.D1.tenthCeiling target n≤k ↔ target≤k^10 := by
  induction n with
  | zero =>
    have h : target=0 := by simpa using upper
    simp [h,Ssc.D1.tenthCeiling]
  | succ n ih =>
    by_cases h : target≤n^10
    · simpa [Ssc.D1.tenthCeiling,h] using ih h
    · rw [Ssc.D1.tenthCeiling,if_neg h]
      constructor
      · intro le
        exact upper.trans (Nat.pow_le_pow_left le _)
      · intro hit
        by_contra! small
        exact h (hit.trans (Nat.pow_le_pow_left (by omega : k≤n) _))

end TenthDegreeProof

theorem solution (s : ℕ) : Ssc.D1.integerDegreeLimit s=Ssc.D1.degreeLimit s ∧
    ∀ k : ℕ, Ssc.D1.integerDegreeLimit s≤k ↔ s^9≤k^10 := by
  have upper : s^9≤s^10 := by
    cases s with
    | zero => decide
    | succ s => exact Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have least := TenthDegreeProof.least (s^9) s upper
  have root : ((s:ℝ)^(9/10:ℝ))^(10:ℕ)=(s:ℝ)^(9:ℕ) := by
    calc
      _ = (s:ℝ)^((9/10:ℝ)*(10:ℕ)) := (Real.rpow_mul_natCast (Nat.cast_nonneg s) _ 10).symm
      _ = _ := by norm_num
  have threshold (j : ℕ) : s^9≤j^10 ↔ Ssc.D1.degreeLimit s≤j := by
    rw [Ssc.D1.degreeLimit,Nat.ceil_le,←pow_le_pow_iff_left₀ (by positivity : 0≤(s:ℝ)^(9/10:ℝ)) (Nat.cast_nonneg j) (by decide : (10:ℕ)≠0),root]
    exact_mod_cast Iff.rfl
  refine ⟨le_antisymm ((least _).2 ((threshold _).2 le_rfl)) ((threshold _).1 ((least _).1 le_rfl)),least⟩
