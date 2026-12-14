-- Prove2me | solution 1 for QCloneFan.eq_203
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:34.95112+00:00
-- url     : https://prove2.me/submissions/115707f1-eb08-4cbc-90b7-554227947be7

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

theorem solution (d : ℕ) (hd : 2 ≤ d) :
    let F : ℝ → ℝ → ℝ := fun α β =>
      1 / d + α * β * Real.sqrt (2 * (d - 1)) / d + β ^ 2 * (d - 2) / (2 * d)
    let D : ℝ := Real.sqrt ((d : ℝ) ^ 2 + 4 * d - 4)
    let Fopt : ℝ := 1 / d + (d - 2 + D) / (4 * d)
    let α₀ : ℝ := Real.sqrt (1 / 2 - (d - 2) / (2 * D))
    let β₀ : ℝ := Real.sqrt (1 / 2 + (d - 2) / (2 * D))
    IsGreatest {x | ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ x = F α β} Fopt ∧
    α₀ ^ 2 + β₀ ^ 2 = 1 ∧ F α₀ β₀ = Fopt := by
  intro F D Fopt α₀ β₀
  let s : ℝ := 2 * Real.sqrt (2 * (d - 1))
  let t : ℝ := d - 2
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := by linarith
  have ht : 0 ≤ t := sub_nonneg.mpr hd'
  have hrad : 0 < (d : ℝ) ^ 2 + 4 * d - 4 := by linarith [sq_nonneg (d : ℝ)]
  have hD : 0 < D := Real.sqrt_pos.mpr hrad
  have hD2 : D ^ 2 = s ^ 2 + t ^ 2 := by
    unfold D s t
    rw [Real.sq_sqrt hrad.le, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * ((d : ℝ) - 1))]
    ring
  -- The variable part of the fidelity is a dot product with a unit vector.
  have unit (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
      (2 * a * b) ^ 2 + (b ^ 2 - a ^ 2) ^ 2 = 1 := by
    calc
      _ = (a ^ 2 + b ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h, one_pow]
  have fidelity (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
      F a b = 1 / d + (t + (s * (2 * a * b) + t * (b ^ 2 - a ^ 2))) / (4 * d) := by
    unfold F s t
    field_simp
    linear_combination 2 * ((d : ℝ) - 2) * h
  have bound (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) : s * u + t * v ≤ D := by
    refine le_of_sq_le_sq ?_ hD.le
    calc
      _ ≤ (s * u + t * v) ^ 2 + (s * v - t * u) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = (s ^ 2 + t ^ 2) * (u ^ 2 + v ^ 2) := by ring
      _ = D ^ 2 := by rw [h, mul_one, hD2]
  -- At the proposed parameters the unit vector is precisely (s/D, t/D).
  have htD : t ≤ D := le_of_sq_le_sq (by rw [hD2]; exact le_add_of_nonneg_left (sq_nonneg _)) hD.le
  have ha : α₀ ^ 2 = 1 / 2 - t / (2 * D) := by
    apply Real.sq_sqrt
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2 * D)).mpr (by linarith only [htD]))
  have hb : β₀ ^ 2 = 1 / 2 + t / (2 * D) := by
    apply Real.sq_sqrt
    positivity
  have hn : α₀ ^ 2 + β₀ ^ 2 = 1 := by rw [ha, hb]; ring
  have hv : (β₀ ^ 2 - α₀ ^ 2) * D = t := by
    rw [ha, hb]
    field_simp
    ring
  have hu : (2 * α₀ * β₀) * D = s := by
    refine (sq_eq_sq₀ (by unfold α₀ β₀; positivity) (by unfold s; positivity)).mp ?_
    rw [mul_pow, eq_sub_of_add_eq (unit _ _ hn), sub_mul, one_mul, ← mul_pow, hv, hD2,
      add_sub_cancel_right]
  have heq : s * (2 * α₀ * β₀) + t * (β₀ ^ 2 - α₀ ^ 2) = D := by
    apply mul_right_cancel₀ hD.ne'
    rw [add_mul, mul_assoc s, mul_assoc t, hu, hv, ← sq, ← sq, ← hD2, sq]
  have hopt : F α₀ β₀ = Fopt := by rw [fidelity _ _ hn, heq]
  refine ⟨⟨⟨α₀, β₀, hn, hopt.symm⟩, ?_⟩, hn, hopt⟩
  rintro x ⟨a, b, h, rfl⟩
  rw [fidelity _ _ h]
  unfold Fopt
  gcongr
  exact bound _ _ (unit _ _ h)
