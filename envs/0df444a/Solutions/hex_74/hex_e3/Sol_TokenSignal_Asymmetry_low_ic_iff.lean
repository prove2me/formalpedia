-- Prove2me | solution 1 for TokenSignal.Asymmetry.low_ic_iff
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:44:11.694336+00:00
-- url     : https://prove2.me/submissions/3787ac65-8e90-45f6-ade4-fc404f71b72e

import Mathlib
import Definitions.hex_fe.hex_d5.Def_TokenSignal_Asymmetry_Model

open TokenSignal.Asymmetry

namespace TokenSignalLowICAux

open MeasureTheory ProbabilityTheory

/-- The revenue law of type `i` is the Gaussian with mean `μ_i` and a variance parameter whose
real value is `σ ^ 2`. -/
theorem revLaw_eq (P : Params) :
    ∃ v : NNReal, (v : ℝ) = P.σ ^ 2 ∧ ∀ i, revLaw P i = gaussianReal (P.μ i) v :=
  ⟨⟨P.σ ^ 2, sq_nonneg _⟩, rfl, fun _ => rfl⟩

/-- Expected revenue share: `ER j = μ_j / 4`. -/
theorem ER_eq (P : Params) (j : Ty) : ER P j = P.μ j / 4 := by
  obtain ⟨v, -, hrev⟩ := revLaw_eq P
  unfold ER
  rw [hrev, integral_div, integral_id_gaussianReal]

/-- The Gaussian moment generating function, written as an integral. -/
theorem mgf_eval (m : ℝ) (v : NNReal) (s : ℝ) :
    ∫ x, Real.exp (s * x) ∂gaussianReal m v = Real.exp (m * s + v * s ^ 2 / 2) :=
  congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) s

/-- Closed form of the CARA expected utility: `U = γ⁻¹ - γ⁻¹ exp (-γ (V - C - I))`, where `V` is
the mean-variance certainty equivalent. -/
theorem U_eq (P : Params) (i j : Ty) (a : ℝ) :
    U P i j a = P.γ⁻¹ - P.γ⁻¹ * Real.exp (-(P.γ * (V P i j a - P.C - P.I))) := by
  obtain ⟨v, hv, hrev⟩ := revLaw_eq P
  unfold U cara
  rw [ER_eq, hrev]
  have hfun : ∀ x : ℝ,
      P.γ⁻¹ - P.γ⁻¹ * Real.exp (-(P.γ * (a * (P.μ j / 4) + (1 - a) * (x / 4) - P.C - P.I)))
      = P.γ⁻¹ - P.γ⁻¹ * (Real.exp (-(P.γ * (a * (P.μ j / 4) - P.C - P.I))) *
          Real.exp (-(P.γ * (1 - a) / 4) * x)) := by
    intro x
    rw [← Real.exp_add]
    congr 3
    ring
  simp_rw [hfun]
  have hint : Integrable (fun x => Real.exp (-(P.γ * (1 - a) / 4) * x))
      (gaussianReal (P.μ i) v) :=
    integrable_exp_mul_gaussianReal _
  rw [integral_sub (integrable_const _) ((hint.const_mul _).const_mul _)]
  rw [integral_const_mul, integral_const_mul]
  rw [mgf_eval, ← Real.exp_add, hv]
  rw [integral_const, probReal_univ, one_smul]
  congr 3
  unfold V
  ring

/-- Since `γ > 0`, comparing expected utilities is the same as comparing certainty equivalents. -/
theorem U_le_iff (P : Params) (hγ : 0 < P.γ) (i j i' j' : Ty) (a a' : ℝ) :
    U P i j a ≤ U P i' j' a' ↔ V P i j a ≤ V P i' j' a' := by
  rw [U_eq, U_eq]
  have hγi : 0 < P.γ⁻¹ := inv_pos.mpr hγ
  constructor
  · intro h
    have h1 : P.γ⁻¹ * Real.exp (-(P.γ * (V P i' j' a' - P.C - P.I))) ≤
        P.γ⁻¹ * Real.exp (-(P.γ * (V P i j a - P.C - P.I))) := by linarith
    have h2 := le_of_mul_le_mul_left h1 hγi
    rw [Real.exp_le_exp, neg_le_neg_iff] at h2
    have h3 := le_of_mul_le_mul_left h2 hγ
    linarith
  · intro h
    have h3 : P.γ * (V P i j a - P.C - P.I) ≤ P.γ * (V P i' j' a' - P.C - P.I) :=
      mul_le_mul_of_nonneg_left (by linarith) hγ.le
    have h2 : Real.exp (-(P.γ * (V P i' j' a' - P.C - P.I))) ≤
        Real.exp (-(P.γ * (V P i j a - P.C - P.I))) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact h3
    have h1 := mul_le_mul_of_nonneg_left h2 hγi.le
    linarith

/-- At or below the smaller root `(D + s - √(D (D + 2 s))) / s`, the quadratic
`s (1 - a) ^ 2 - 2 D a` is nonnegative. -/
theorem key_of_le {D s a : ℝ} (hs : 0 < s)
    (ha : a ≤ (D + s - Real.sqrt (D * (D + 2 * s))) / s) :
    2 * D * a ≤ s * (1 - a) ^ 2 := by
  rw [le_div_iff₀ hs] at ha
  have hsq : Real.sqrt (D * (D + 2 * s)) ≤ D + s * (1 - a) := by linarith
  obtain ⟨-, h2⟩ := Real.sqrt_le_iff.mp hsq
  have h3 : s * (2 * D * a) ≤ s * (s * (1 - a) ^ 2) := by linarith
  exact le_of_mul_le_mul_left h3 hs

/-- For `a < 1`, nonnegativity of the quadratic `s (1 - a) ^ 2 - 2 D a` forces `a` to be at or
below the smaller root `(D + s - √(D (D + 2 s))) / s`. -/
theorem le_of_key {D s a : ℝ} (hD : 0 < D) (hs : 0 < s) (ha1 : a < 1)
    (h : 2 * D * a ≤ s * (1 - a) ^ 2) :
    a ≤ (D + s - Real.sqrt (D * (D + 2 * s))) / s := by
  rw [le_div_iff₀ hs]
  have h1a : 0 < 1 - a := by linarith
  have hpos : 0 ≤ D + s * (1 - a) := by positivity
  have h3 : s * (2 * D * a) ≤ s * (s * (1 - a) ^ 2) := mul_le_mul_of_nonneg_left h hs.le
  have hsq : Real.sqrt (D * (D + 2 * s)) ≤ D + s * (1 - a) :=
    Real.sqrt_le_iff.mpr ⟨hpos, by linarith⟩
  linarith

end TokenSignalLowICAux

theorem solution (P : Params) (hS : P.Standing) (m : Method) (t : ℝ)
    (htH : αbar P m .H ≤ t) (ht1 : t < 1) :
    LowIC P m t ↔ t ≤ αStar P := by
  obtain ⟨hγ, hσ, hμ, hC, hI, hIle⟩ := hS
  have hD : 0 < 4 * P.μH - 4 * P.μL := by linarith
  have hs : 0 < P.σ ^ 2 * P.γ := mul_pos (pow_pos hσ 2) hγ
  -- the low type's certainty equivalent under belief `L` never exceeds `μL / 4` ...
  have hVLL : ∀ a : ℝ, V P .L .L a ≤ P.μL / 4 := by
    intro a
    have h0 : 0 ≤ P.γ * (1 - a) ^ 2 * P.σ ^ 2 / 32 := by positivity
    simp only [V, Params.μ]
    linarith
  -- ... and equals it at full sale `a = 1`
  have hVLL1 : V P .L .L 1 = P.μL / 4 := by
    simp only [V, Params.μ]
    ring
  -- mimicking `H` at `a` is no better than `μL / 4` iff the quadratic inequality holds
  have hVLH : ∀ a : ℝ, V P .L .H a ≤ P.μL / 4 ↔
      2 * (4 * P.μH - 4 * P.μL) * a ≤ P.σ ^ 2 * P.γ * (1 - a) ^ 2 := by
    intro a
    simp only [V, Params.μ]
    constructor <;> intro h <;> linarith
  have hstar : αStar P = (4 * P.μH - 4 * P.μL + P.σ ^ 2 * P.γ -
      Real.sqrt ((4 * P.μH - 4 * P.μL) * (4 * P.μH - 4 * P.μL + 2 * (P.σ ^ 2 * P.γ)))) /
      (P.σ ^ 2 * P.γ) := by
    unfold αStar
    rw [mul_assoc 2 (P.σ ^ 2) P.γ]
  rw [hstar]
  unfold LowIC
  constructor
  · -- necessity: test the deviation `α' = t`
    rintro ⟨a, -, ha⟩
    have h1 := ha t ⟨htH, le_refl t⟩
    rw [TokenSignalLowICAux.U_le_iff P hγ] at h1
    have h2 : V P .L .H t ≤ P.μL / 4 := h1.trans (hVLL a)
    rw [hVLH] at h2
    exact TokenSignalLowICAux.le_of_key hD hs ht1 h2
  · -- sufficiency: the low type sells everything, `α = 1`
    intro ht
    refine ⟨1, ⟨?_, ht1, le_refl 1⟩, ?_⟩
    · have hER : ER P .L = P.μL / 4 := TokenSignalLowICAux.ER_eq P .L
      cases m
      · show P.I / (ER P .L - P.C) ≤ 1
        rw [hER, div_le_one (by linarith)]
        exact hIle
      · show P.I / ER P .L ≤ 1
        rw [hER, div_le_one (by linarith)]
        linarith
    · intro a' ha'
      rw [TokenSignalLowICAux.U_le_iff P hγ, hVLL1, hVLH]
      exact TokenSignalLowICAux.key_of_le hs (ha'.2.trans ht)
