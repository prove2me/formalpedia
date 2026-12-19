-- Prove2me | solution 1 for AutobidInapprox.claim_A_1_constants_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:48:44.459732+00:00
-- url     : https://prove2.me/submissions/cc5b0ca4-207d-4080-b871-fd774e32a9cb

import Mathlib
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules

noncomputable section
open Classical ENNReal

namespace CAS

/-- `(1+s)^d ≤ 1 + d s + 3^d s²` for `s ∈ [0,1]`. -/
lemma pow_upper (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∀ d : ℕ, (1 + s) ^ d ≤ 1 + d * s + 3 ^ d * s ^ 2 := by
  intro d
  induction d with
  | zero => simp; positivity
  | succ n ih =>
    have h3 : (n : ℝ) ≤ 3 ^ n := by
      have := one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) n
      norm_num at this; linarith
    have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith
    have hp : (0 : ℝ) ≤ 3 ^ n := by positivity
    rw [pow_succ, pow_succ]
    push_cast
    have h1s : 0 ≤ 1 + s := by linarith
    calc (1 + s) ^ n * (1 + s) ≤ (1 + n * s + 3 ^ n * s ^ 2) * (1 + s) :=
          mul_le_mul_of_nonneg_right ih h1s
      _ = 1 + (n + 1) * s + (n * s ^ 2 + 3 ^ n * s ^ 2 + 3 ^ n * s ^ 3) := by ring
      _ ≤ 1 + (n + 1) * s + 3 ^ n * 3 * s ^ 2 := by
          have := mul_le_mul_of_nonneg_left hs3 hp
          have := mul_le_mul_of_nonneg_right h3 (sq_nonneg s)
          nlinarith

/-- Small positive step. -/
lemma small_s (a b c ms M : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hms : 0 < ms)
    (h2 : ms < M) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / (b + 1) ∧ s ≤ a / 2 / b ∧
      c * s * ms ≤ M - ms := by
  refine ⟨min (1 / (b + 1)) (min (a / 2 / b) ((M - ms) / (c * ms))), ?_, min_le_left _ _,
    le_trans (min_le_right _ _) (min_le_left _ _), ?_⟩
  · apply lt_min (by positivity) (lt_min (by positivity) (div_pos (by linarith) (by positivity)))
  · have : min (1 / (b + 1)) (min (a / 2 / b) ((M - ms) / (c * ms))) ≤ (M - ms) / (c * ms) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith

end CAS

open AutobidInapprox in
theorem solution (ms M : ℝ) (h1 : 1 ≤ ms) (h2 : ms < M) :
    (∀ (d : ℕ) (c : ℝ), (d : ℝ) < c → ¬ IsSafeUpdate M ms c (psiPoly ms M d)) ∧
    (∀ η c : ℝ, 0 ≤ η → η < c → ¬ IsSafeUpdate M ms c (psiExp ms M η)) := by
  have hof : ∀ s : ℝ, 0 < s → ¬ (ENNReal.ofReal (1 + s) < 1) := by
    intro s hs h
    rw [ENNReal.ofReal_lt_one] at h; linarith
  have hofT : ∀ s : ℝ, ENNReal.ofReal (1 + s) ≠ ⊤ := fun s => ENNReal.ofReal_ne_top
  have hofR : ∀ s : ℝ, 0 < s → (ENNReal.ofReal (1 + s)).toReal = 1 + s := by
    intro s hs; rw [ENNReal.toReal_ofReal (by linarith)]
  have hms : 0 < ms := by linarith
  constructor
  · intro d c hc hsafe
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hcp : 0 < c := by linarith
    have hK : (0 : ℝ) < 3 ^ d := by positivity
    obtain ⟨s, hs0, hs1, hs2, hs3⟩ :=
      CAS.small_s (c - d) (3 ^ d) c ms M (by linarith) hK hcp hms h2
    have hsle1 : s ≤ 1 := le_trans hs1 (by
      rw [div_le_one (by linarith)]; linarith)
    have hg := hsafe.2.2.2 s hs0
    unfold psiPoly at hg
    rw [if_neg (hof s hs0), if_neg (hofT s), hofR s hs0] at hg
    have hmin : min M ((1 + c * s) * ms) = (1 + c * s) * ms := min_eq_right (by nlinarith)
    rw [hmin] at hg
    have hup := CAS.pow_upper s hs0.le hsle1 d
    have hle := le_trans hg (min_le_right _ _)
    -- 3^d s ≤ (c-d)/2
    have hks : 3 ^ d * s ≤ (c - d) / 2 := by
      rw [le_div_iff₀ hK] at hs2; linarith
    have hlt : 3 ^ d * s ^ 2 < (c - d) * s := by
      have : 3 ^ d * s ^ 2 = (3 ^ d * s) * s := by ring
      rw [this]; nlinarith
    have : ms * (1 + s) ^ d < (1 + c * s) * ms := by nlinarith
    linarith
  · intro η c hη hc hsafe
    have hcp : 0 < c := by linarith
    have hK : (0 : ℝ) < η ^ 2 + 1 := by positivity
    obtain ⟨s, hs0, hs1, hs2, hs3⟩ :=
      CAS.small_s (c - η) (η ^ 2 + 1) c ms M (by linarith) hK hcp hms h2
    have hg := hsafe.2.2.2 s hs0
    unfold psiExp at hg
    rw [if_neg (hof s hs0), if_neg (hofT s), hofR s hs0] at hg
    have hmin : min M ((1 + c * s) * ms) = (1 + c * s) * ms := min_eq_right (by nlinarith)
    rw [hmin] at hg
    have hle := le_trans hg (min_le_right _ _)
    have e : η * (1 + s - 1) = η * s := by ring
    rw [e] at hle
    -- η s ≤ 1
    have hηs : η * s ≤ 1 := by
      have h' : s * (η + 1) ≤ 1 := by
        have := hs1; rw [le_div_iff₀ (by linarith)] at this
        nlinarith [mul_nonneg hs0.le (sq_nonneg (η - 1 / 2))]
      nlinarith
    have habs : |η * s| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact hηs
    have hexp := Real.abs_exp_sub_one_sub_id_le habs
    have hexp' : Real.exp (η * s) ≤ 1 + η * s + (η * s) ^ 2 := by
      have := le_abs_self (Real.exp (η * s) - 1 - η * s); linarith
    have hks : (η ^ 2 + 1) * s ≤ (c - η) / 2 := by
      rw [le_div_iff₀ hK] at hs2; linarith
    have hlt : (η * s) ^ 2 < (c - η) * s := by
      have : (η * s) ^ 2 = (η ^ 2 * s) * s := by ring
      rw [this]; nlinarith
    have : ms * Real.exp (η * s) < (1 + c * s) * ms := by nlinarith
    linarith
