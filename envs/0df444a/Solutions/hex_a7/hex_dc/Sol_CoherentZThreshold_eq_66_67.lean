-- Prove2me | solution 1 for CoherentZThreshold.eq_66_67
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:01:47.288485+00:00
-- url     : https://prove2.me/submissions/91045dc1-6926-49bc-84e6-dae54a912dff

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology
open CoherentZThreshold

private lemma deltaTh_eq : deltaTh 4 2 = 1 / (Real.exp 1 * (6 * Real.exp 1 + 7)) := by
  unfold deltaTh
  congr 2
  push_cast
  ring

private lemma deltaTh_bounds : 0.0155 ≤ deltaTh 4 2 ∧ deltaTh 4 2 < 0.0158 := by
  rw [deltaTh_eq]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp 1 * (6 * Real.exp 1 + 7) := by positivity
  constructor
  · rw [le_div_iff₀ hpos]
    nlinarith
  · rw [div_lt_iff₀ hpos]
    nlinarith

/-- `|tan (2θ)| < δ ↔ |θ| < ½ arctan δ` for `|θ| < π/4`. -/
private lemma tan_iff (θ δ : ℝ) (hθ : |θ| < Real.pi / 4) :
    |Real.tan (2 * θ)| < δ ↔ |θ| < 1 / 2 * Real.arctan δ := by
  have h2 : |2 * θ| < Real.pi / 2 := by rw [abs_mul]; norm_num; linarith
  have habs : |Real.tan (2 * θ)| = Real.tan |2 * θ| := by
    rcases le_or_gt 0 θ with h | h
    · have h2θ : 0 ≤ 2 * θ := by linarith
      rw [abs_of_nonneg h2θ, abs_of_nonneg]
      apply Real.tan_nonneg_of_nonneg_of_le_pi_div_two h2θ
      rw [abs_of_nonneg h2θ] at h2; linarith
    · have h2θ : 2 * θ < 0 := by linarith
      rw [abs_of_neg h2θ, abs_of_nonpos, Real.tan_neg]
      have : 0 ≤ Real.tan (-(2 * θ)) := by
        apply Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith)
        rw [abs_of_neg h2θ] at h2; linarith
      rw [Real.tan_neg] at this
      linarith
  rw [habs]
  have hlo : -(Real.pi / 2) < |2 * θ| := by have := abs_nonneg (2 * θ); linarith [Real.pi_pos]
  constructor
  · intro h
    have := Real.arctan_strictMono h
    rw [Real.arctan_tan hlo h2, abs_mul] at this
    norm_num at this
    linarith
  · intro h
    have h' : |2 * θ| < Real.arctan δ := by rw [abs_mul]; norm_num; linarith
    have := Real.arctan_strictMono.lt_iff_lt.mpr
      (show |2 * θ| < Real.arctan δ from h')
    have h3 : Real.arctan (Real.tan |2 * θ|) < Real.arctan δ := by
      rw [Real.arctan_tan hlo h2]; exact h'
    exact Real.arctan_strictMono.lt_iff_lt.mp h3

/-- **Eqs. (66)–(67)** (p. 7). For `(r, c) = (4, 2)`: `∆₀ = c(r − 1) = 6` and
`δ_th = 1/(e(6e + 7)) ≈ 1.6 × 10⁻²` (66); for angles in `(−π/4, π/4)` the condition
`max_j |tan 2θ_j| < δ_th` is equivalent to `max_j |θ_j| < ½ arctan δ_th ≈ 2.5 × 10⁻³ π` (67).
`≈` is read as the two-significant-digit rounding intervals. -/
theorem solution :
    (2 * (4 - 1) = 6 ∧ deltaTh 4 2 = 1 / (Real.exp 1 * (6 * Real.exp 1 + 7))) ∧
    (0.0155 ≤ deltaTh 4 2 ∧ deltaTh 4 2 < 0.0165) ∧
    (∀ (n : ℕ) (θ : Fin n → ℝ), (∀ j, |θ j| < Real.pi / 4) →
      (deltaMax θ < deltaTh 4 2 ↔ ⨆ j : Fin n, |θ j| < 1 / 2 * Real.arctan (deltaTh 4 2))) ∧
    (0.00245 * Real.pi ≤ 1 / 2 * Real.arctan (deltaTh 4 2) ∧
      1 / 2 * Real.arctan (deltaTh 4 2) < 0.00255 * Real.pi) := by
  obtain ⟨hb1, hb2⟩ := deltaTh_bounds
  have hδpos : 0 < deltaTh 4 2 := by linarith
  refine ⟨⟨by norm_num, deltaTh_eq⟩, ⟨hb1, by linarith⟩, ?_, ?_⟩
  · intro n θ hθ
    unfold deltaMax
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [Real.iSup_of_isEmpty, Real.iSup_of_isEmpty]
      have : 0 < Real.arctan (deltaTh 4 2) := Real.arctan_pos.mpr hδpos
      constructor <;> intro _ <;> linarith
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hb1' : BddAbove (Set.range fun j : Fin n => |Real.tan (2 * θ j)|) :=
        (Set.finite_range _).bddAbove
      have hb2' : BddAbove (Set.range fun j : Fin n => |θ j|) := (Set.finite_range _).bddAbove
      constructor
      · intro h
        obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin n => |θ j|)
        rw [← hj₀]
        apply (tan_iff (θ j₀) _ (hθ j₀)).mp
        exact lt_of_le_of_lt (le_ciSup hb1' j₀) h
      · intro h
        obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin n => |Real.tan (2 * θ j)|)
        rw [← hj₀]
        apply (tan_iff (θ j₀) _ (hθ j₀)).mpr
        exact lt_of_le_of_lt (le_ciSup hb2' j₀) h
  · have hpi1 := Real.pi_gt_d4
    have hpi2 := Real.pi_lt_d4
    constructor
    · -- lower bound via tan y ≤ δ for y = 0.0049 π
      set y : ℝ := 0.0049 * Real.pi with hy
      have hy0 : 0 < y := by positivity
      have hy1 : y < Real.pi / 2 := by rw [hy]; linarith
      have hcos : 1 - y ^ 2 / 2 ≤ Real.cos y := Real.one_sub_sq_div_two_le_cos
      have hcospos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy1⟩
      have hsin : Real.sin y ≤ y := Real.sin_le hy0.le
      have hyub : y ≤ 0.0154 := by rw [hy]; linarith
      have htan : Real.tan y ≤ deltaTh 4 2 := by
        rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcospos]
        have : y ≤ 0.0155 * (1 - y ^ 2 / 2) := by nlinarith
        nlinarith
      have hmono : Real.arctan (Real.tan y) ≤ Real.arctan (deltaTh 4 2) :=
        Real.arctan_strictMono.monotone htan
      rw [Real.arctan_tan (by linarith) hy1] at hmono
      rw [hy] at hmono
      linarith
    · have hat : Real.arctan (deltaTh 4 2) < deltaTh 4 2 := by
        have h0 : 0 < Real.arctan (deltaTh 4 2) := Real.arctan_pos.mpr hδpos
        have := Real.lt_tan h0 (Real.arctan_lt_pi_div_two _)
        rwa [Real.tan_arctan] at this
      nlinarith
