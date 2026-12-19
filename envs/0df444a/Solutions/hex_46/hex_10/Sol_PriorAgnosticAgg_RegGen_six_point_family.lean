-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_six_point_family
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:15:12.229135+00:00
-- url     : https://prove2.me/submissions/a21b721c-1006-4f76-8294-434e7ca50686

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_70.hex_b1.Thm_PriorAgnosticAgg_RegGen_finite_structure_ge

universe u

namespace PriorAgnosticAgg

namespace SixD

noncomputable def M0 (p q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => p / 2 | 1, 1 => p / 2 | 2, 4 => q / 2 | 3, 5 => q / 2 | 4, 2 => q / 2 | 5, 3 => q / 2
  | _, _ => 0

noncomputable def M1 (p q : ℝ) : ℕ → ℕ → ℝ
  | 0, 3 => q / 2 | 1, 2 => q / 2 | 2, 1 => q / 2 | 3, 0 => q / 2 | 4, 5 => p / 2 | 5, 4 => p / 2
  | _, _ => 0

noncomputable def W (p q : ℝ) : Bool → Fin 6 → Fin 6 → ℝ := fun b i j =>
  if b then M1 p q i.val j.val else M0 p q i.val j.val

lemma W_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : ∀ b i j, 0 ≤ W p q b i j := by
  intro b i j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [W, M0, M1] <;> linarith

lemma W_sum {p q : ℝ} (h : 2 * p + 4 * q = 1) : ∑ b, ∑ i, ∑ j, W p q b i j = 1 := by
  simp [Fin.sum_univ_six, W, M0, M1]
  linarith

set_option maxRecDepth 10000 in
lemma value (f : ℝ → ℝ → ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∑ i, ∑ j, (W p q false i j + W p q true i j) *
        (f ((∑ j', W p q true i j') / ∑ j', (W p q false i j' + W p q true i j'))
           ((∑ i', W p q true i' j) / ∑ i', (W p q false i' j + W p q true i' j))
          - W p q true i j / (W p q false i j + W p q true i j)) ^ 2)
      = p * f (q / (p + q)) (q / (p + q)) ^ 2 + q * (f (q / (p + q)) (1 / 2) - 1) ^ 2
        + q * (f (1 / 2) (q / (p + q)) - 1) ^ 2 + q * f (1 / 2) (p / (p + q)) ^ 2
        + q * f (p / (p + q)) (1 / 2) ^ 2 + p * (f (p / (p + q)) (p / (p + q)) - 1) ^ 2 := by
  have hp2 : p / 2 ≠ 0 := by positivity
  have hq2 : q / 2 ≠ 0 := by positivity
  have e1 : q / 2 / (p / 2 + q / 2) = q / (p + q) := by field_simp
  have e2 : p / 2 / (q / 2 + p / 2) = p / (p + q) := by field_simp; ring
  have e3 : q / 2 / (q / 2 + q / 2) = 1 / 2 := by field_simp; ring
  have e4 : p / 2 / (p / 2 + q / 2) = p / (p + q) := by field_simp
  have e5 : q / 2 / (q / 2 + p / 2) = q / (p + q) := by field_simp; ring
  have e6 : q / 2 / q = 2⁻¹ := by field_simp
  simp [W, Fin.sum_univ_six, M0, M1, hp2, hq2, e1, e2, e6]
  ring

lemma tent_val (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1 / 4) :
    (1 / 4 : ℝ) < (1 + 2 * d) / (6 - 4 * d) * (1 / 2 - d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (1 / 2 - d - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (1 / 2 - d - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (1 / 2 + d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (1 / 2 + d) ^ 2
        + (1 + 2 * d) / (6 - 4 * d) * (1 / 2 + d - 1) ^ 2 := by
  have h6 : 0 < 6 - 4 * d := by linarith
  have e : (1 + 2 * d) / (6 - 4 * d) * (1 / 2 - d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (1 / 2 - d - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (1 / 2 - d - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (1 / 2 + d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (1 / 2 + d) ^ 2
        + (1 + 2 * d) / (6 - 4 * d) * (1 / 2 + d - 1) ^ 2
        = (2 * (1 + 2 * d) * (1 / 2 - d) ^ 2 + 4 * (1 - 2 * d) * (1 / 2 + d) ^ 2) / (6 - 4 * d) := by
    field_simp; ring
  rw [e, lt_div_iff₀ h6]
  have : 0 < d * (1 - 3 * d - 2 * d ^ 2) := mul_pos hd0 (by nlinarith)
  nlinarith

end SixD

/-- **A one-parameter family of six-point lower bounds.** For `0 < d < 1/2` put
`L = 1/2 - d`, `H = 1/2 + d`, `p = (1+2d)/(6-4d)`, `q = (1-2d)/(6-4d)`. For every aggregator `f`,
`p f(L,L)^2 + q(f(L,1/2)-1)^2 + q(f(1/2,L)-1)^2 + q f(1/2,H)^2 + q f(H,1/2)^2 + p(f(H,H)-1)^2`
is a lower bound for both `Reg_{0,1}(f)` and `R_Gen(f)`. -/
theorem RegGen_six_point_family_aux (f : ℝ → ℝ → ℝ) (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    (((1 + 2 * d) / (6 - 4 * d) * f (1 / 2 - d) (1 / 2 - d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (f (1 / 2 - d) (1 / 2) - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (f (1 / 2) (1 / 2 - d) - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * f (1 / 2) (1 / 2 + d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * f (1 / 2 + d) (1 / 2) ^ 2
        + (1 + 2 * d) / (6 - 4 * d) * (f (1 / 2 + d) (1 / 2 + d) - 1) ^ 2 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    (((1 + 2 * d) / (6 - 4 * d) * f (1 / 2 - d) (1 / 2 - d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (f (1 / 2 - d) (1 / 2) - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (f (1 / 2) (1 / 2 - d) - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * f (1 / 2) (1 / 2 + d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * f (1 / 2 + d) (1 / 2) ^ 2
        + (1 + 2 * d) / (6 - 4 * d) * (f (1 / 2 + d) (1 / 2 + d) - 1) ^ 2 : ℝ) : EReal)
      ≤ RegGen.{u} f := by
  set p := (1 + 2 * d) / (6 - 4 * d) with hpd
  set q := (1 - 2 * d) / (6 - 4 * d) with hqd
  have h6 : 0 < 6 - 4 * d := by linarith
  have hp : 0 < p := div_pos (by linarith) h6
  have hq : 0 < q := div_pos (by linarith) h6
  have h6' := h6.ne'
  have hs : 2 * p + 4 * q = 1 := by
    rw [hpd, hqd, show 2 * ((1 + 2 * d) / (6 - 4 * d)) + 4 * ((1 - 2 * d) / (6 - 4 * d))
      = (6 - 4 * d) / (6 - 4 * d) by ring, div_self h6']
  have hL : q / (p + q) = 1 / 2 - d := by
    rw [hpd, hqd, ← add_div, div_div_div_cancel_right₀ h6.ne']
    field_simp; ring
  have hH : p / (p + q) = 1 / 2 + d := by
    rw [hpd, hqd, ← add_div, div_div_div_cancel_right₀ h6.ne']
    field_simp; ring
  have H := RegGen_finite_structure_ge.{u} f 6 6 (SixD.W p q) (SixD.W_nonneg hp.le hq.le)
    (SixD.W_sum hs)
  rw [SixD.value f hp hq, hL, hH] at H
  exact H

set_option maxHeartbeats 2000000 in
/-- **The simple average sits on the boundary of the minimax set.** For every `τ ∈ (0, 1/8]` there is
a continuous aggregator within `τ` of the simple average (in sup norm), mapping `[0,1]²` into `[0,1]`
and satisfying the diagonal band, whose two-expert and general worst-case regrets exceed `1/4`. -/
theorem RegGen_average_not_interior_aux (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 8) :
    ∃ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
      (∀ x y : ℝ, |f x y - (x + y) / 2| ≤ τ) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, f x y ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x : ℝ, min (1 / 2) (2 * x - 1 / 2) ≤ f x x ∧ f x x ≤ max (1 / 2) (2 * x - 1 / 2)) ∧
      ((1 / 4 : ℝ) : EReal) < Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
      ((1 / 4 : ℝ) : EReal) < RegGen.{u} f := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun Y => max 0 (min Y (2 * τ - Y)) + min 0 (max Y (-2 * τ - Y)) :=
    ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun x y => (x + y) / 2 + s ((x + y) / 2 - 1 / 2) :=
    ⟨_, rfl⟩
  have hsb : ∀ Y, |s Y| ≤ τ := by
    intro Y; rw [abs_le]; simp only [hs]
    constructor <;> · simp only [max_def, min_def]; split_ifs <;> linarith
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf, hs]; fun_prop
  · intro x y
    simp only [hf]
    rw [show (x + y) / 2 + s ((x + y) / 2 - 1 / 2) - (x + y) / 2 = s ((x + y) / 2 - 1 / 2) by ring]
    exact hsb _
  · intro x hx y hy
    obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hy0, hy1⟩ := hy
    simp only [hf, hs, Set.mem_Icc]
    constructor <;> · simp only [max_def, min_def]; split_ifs <;> linarith
  · intro x
    simp only [hf, hs]
    constructor <;> · simp only [max_def, min_def]; split_ifs <;> linarith
  · obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 * τ := ⟨_, rfl⟩
    have hd0 : 0 < d := by linarith
    have hd1 : d < 1 / 2 := by linarith
    have s1 : s (-d) = 0 := by
      simp only [hs, hd]; simp only [max_def, min_def]; split_ifs <;> linarith
    have s2 : s (-τ) = -τ := by
      simp only [hs]; simp only [max_def, min_def]; split_ifs <;> linarith
    have s3 : s τ = τ := by
      simp only [hs]; simp only [max_def, min_def]; split_ifs <;> linarith
    have s4 : s d = 0 := by
      simp only [hs, hd]; simp only [max_def, min_def]; split_ifs <;> linarith
    have hfv : ∀ x y, f x y = (x + y) / 2 + s ((x + y) / 2 - 1 / 2) := by intro x y; rw [hf]
    have v1 : f (1 / 2 - d) (1 / 2 - d) = 1 / 2 - d := by
      have h := hfv (1 / 2 - d) (1 / 2 - d)
      rw [show (1 / 2 - d + (1 / 2 - d)) / 2 - 1 / 2 = -d by linarith, s1] at h; linarith
    have v2 : f (1 / 2 - d) (1 / 2) = 1 / 2 - d := by
      have h := hfv (1 / 2 - d) (1 / 2)
      rw [show (1 / 2 - d + 1 / 2) / 2 - 1 / 2 = -τ by linarith, s2] at h; linarith
    have v3 : f (1 / 2) (1 / 2 - d) = 1 / 2 - d := by
      have h := hfv (1 / 2) (1 / 2 - d)
      rw [show (1 / 2 + (1 / 2 - d)) / 2 - 1 / 2 = -τ by linarith, s2] at h; linarith
    have v4 : f (1 / 2) (1 / 2 + d) = 1 / 2 + d := by
      have h := hfv (1 / 2) (1 / 2 + d)
      rw [show (1 / 2 + (1 / 2 + d)) / 2 - 1 / 2 = τ by linarith, s3] at h; linarith
    have v5 : f (1 / 2 + d) (1 / 2) = 1 / 2 + d := by
      have h := hfv (1 / 2 + d) (1 / 2)
      rw [show (1 / 2 + d + 1 / 2) / 2 - 1 / 2 = τ by linarith, s3] at h; linarith
    have v6 : f (1 / 2 + d) (1 / 2 + d) = 1 / 2 + d := by
      have h := hfv (1 / 2 + d) (1 / 2 + d)
      rw [show (1 / 2 + d + (1 / 2 + d)) / 2 - 1 / 2 = d by linarith, s4] at h; linarith
    have H := RegGen_six_point_family_aux.{u} f d hd0 hd1
    rw [v1, v2, v3, v4, v5, v6] at H
    have hv := SixD.tent_val d hd0 (by linarith)
    exact ⟨lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hv) H.1, lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hv) H.2⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    (((1 + 2 * d) / (6 - 4 * d) * f (1 / 2 - d) (1 / 2 - d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (f (1 / 2 - d) (1 / 2) - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (f (1 / 2) (1 / 2 - d) - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * f (1 / 2) (1 / 2 + d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * f (1 / 2 + d) (1 / 2) ^ 2
        + (1 + 2 * d) / (6 - 4 * d) * (f (1 / 2 + d) (1 / 2 + d) - 1) ^ 2 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    (((1 + 2 * d) / (6 - 4 * d) * f (1 / 2 - d) (1 / 2 - d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (f (1 / 2 - d) (1 / 2) - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * (f (1 / 2) (1 / 2 - d) - 1) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * f (1 / 2) (1 / 2 + d) ^ 2
        + (1 - 2 * d) / (6 - 4 * d) * f (1 / 2 + d) (1 / 2) ^ 2
        + (1 + 2 * d) / (6 - 4 * d) * (f (1 / 2 + d) (1 / 2 + d) - 1) ^ 2 : ℝ) : EReal)
      ≤ RegGen.{u} f :=
  RegGen_six_point_family_aux.{u} f d hd0 hd1
