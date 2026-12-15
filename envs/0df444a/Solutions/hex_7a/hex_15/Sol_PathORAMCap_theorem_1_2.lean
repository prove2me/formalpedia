-- Prove2me | solution 1 for PathORAMCap.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:14:38.654363+00:00
-- url     : https://prove2.me/submissions/39d904a2-6bac-4e60-bc21-19a0df0cc8a2

import Theorems.hex_50.hex_95.Thm_PathORAMCap_proposition_4_1

set_option autoImplicit false
open PathORAMCap OAI.TreeEdit.FiniteProbability

/-- Apply the exponential moment at the first integer in the strict tail. -/
theorem solution (N : ℕ) (hN : 1 ≤ N) (s : ℕ) (hs : 1 ≤ s) (α : Fin s → Fin N) (R : ℕ) :
    probability (fun ω : Labels N s => R < stashSize 4 α ω s) ≤ 23 / 28 * (5 / 7 : ℝ) ^ R ∧
      23 / 28 * (5 / 7 : ℝ) ^ R ≤ Real.exp (-(R * Real.log (7 / 5))) := by
  classical
  let u : ℝ := 7/5
  have hu : 0 < u := by norm_num [u]
  have hinv : (5 / 7 : ℝ) ^ R = (u ^ R)⁻¹ := by rw [← inv_pow]; norm_num [u]
  constructor
  · let S := fun ω : Labels N s => stashSize 4 α ω s
    let I := fun ω => if R < S ω then (1 : ℝ) else 0
    have pt (ω) : u ^ (R+1) * I ω ≤ u ^ (S ω) := by
      by_cases h : R < S ω
      · rw [show I ω = 1 by simp [I,h], mul_one]
        exact pow_le_pow_right₀ (by norm_num [u]) h
      · simp only [I, if_neg h, mul_zero]
        exact (pow_pos hu _).le
    have h : u ^ (R+1) * mean I ≤ 23/20 := by
      apply le_trans _ (proposition_4_1 N hN s hs α)
      unfold mean
      rw [mul_left_comm, Finset.mul_sum (a := u ^ (R+1))]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => pt ω) (by positivity)
    have prob : probability (fun ω => R < S ω) = mean I := by
      unfold probability
      congr 1
      funext ω
      by_cases hw : R < S ω <;> simp [I,hw]
    change probability (fun ω => R < S ω) ≤ _
    rw [prob, hinv, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hu R)]
    rw [pow_succ, show u = 7/5 by rfl] at h
    dsimp [u]; linarith
  · rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hu, hinv]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
