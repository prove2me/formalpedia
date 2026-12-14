-- Prove2me | solution 1 for DigitalPrivacy.DataStrategy.proof_prop2_psiL_psiH
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:56.797901+00:00
-- url     : https://prove2.me/submissions/096bd1a6-778c-4c0c-b6f2-c868658a07d6

import Mathlib
import Definitions.hex_30.hex_c5.Def_DigitalPrivacy_DataStrategy_psiL
import Definitions.hex_e4.hex_ee.Def_DigitalPrivacy_DataStrategy_psiH

open DigitalPrivacy.DataStrategy

private lemma convex_sq_over_affine {s : Set ℝ} (hs : Convex ℝ s) (f g : ℝ → ℝ)
    (hf : ∀ x y a b : ℝ, a + b = 1 → f (a*x + b*y) = a*f x + b*f y)
    (hg : ∀ x y a b : ℝ, a + b = 1 → g (a*x + b*y) = a*g x + b*g y)
    (hp : ∀ x ∈ s, 0 < g x) :
    ConvexOn ℝ s (fun x => (f x)^2 / g x) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  have h₁ := hp x hx
  have h₂ := hp y hy
  have h₃ := hp _ (hs hx hy ha hb hab)
  simp only [smul_eq_mul, hf x y a b hab, hg x y a b hab] at h₃ ⊢
  rw [← sub_nonneg]
  calc
    0 ≤ a*b * (f x*g y - f y*g x)^2 / (g x*g y*(a*g x + b*g y)) := by positivity
    _ = _ := by field_simp; ring

private lemma threshold_comparison {ρ P : ℝ} (hρ : 0 ≤ ρ) (hP : 0 ≤ P) (hP' : P < 1) :
    psiL ρ P ≤ psiH ρ P ∧ (psiL ρ P = psiH ρ P ↔ P = ρ / (1 + ρ)) := by
  have ht : 0 < 1 - P := sub_pos.mpr hP'
  have hr : 0 < 1 + ρ := by positivity
  have hd : 0 < 4 * (1 - P) * (1 + ρ) := by positivity
  have gap : psiH ρ P - psiL ρ P =
      (P + ρ) * (P * (1 + ρ) - ρ)^2 / (4 * (1 - P) * (1 + ρ)) := by
    unfold psiH psiL
    field_simp
    ring
  constructor
  · rw [← sub_nonneg, gap]
    positivity
  · rw [eq_comm, ← sub_eq_zero, gap, div_eq_zero_iff, or_iff_left hd.ne',
      mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, eq_div_iff hr.ne']
    refine ⟨?_, Or.inr⟩
    rintro (hz | he)
    · have hP0 : P = 0 := by linarith
      have hρ0 : ρ = 0 := by linarith
      simp [hP0, hρ0]
    · exact he

theorem solution {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    StrictMonoOn (fun P => psiL ρ P) (Set.Icc 0 1) ∧
    ConvexOn ℝ (Set.Icc 0 1) (fun P => psiL ρ P) ∧
    StrictMonoOn (fun P => psiH ρ P) (Set.Ico 0 1) ∧
    ConvexOn ℝ (Set.Ico 0 1) (fun P => psiH ρ P) ∧
    (∀ P ∈ Set.Ico (0 : ℝ) 1, psiL ρ P ≤ psiH ρ P ∧ (psiL ρ P = psiH ρ P ↔ P = ρ / (1 + ρ))) ∧
    psiL ρ (ρ / (1 + ρ)) = ρ ^ 2 / (1 + ρ) ∧
    psiL ρ 0 = ρ ^ 2 / (4 * (1 + ρ)) ∧ psiH ρ 0 = ρ ^ 2 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, fun P hP => threshold_comparison hρ0 hP.1 hP.2, ?_, ?_, ?_⟩
  · intro x hx y _ hxy
    have hx0 := hx.1
    apply div_lt_div_of_pos_right _ (by positivity)
    exact pow_lt_pow_left₀ (add_lt_add_of_lt_of_le (add_lt_add_left hxy ρ)
      (mul_le_mul_of_nonneg_right hxy.le hρ0)) (by positivity) two_ne_zero
  · refine convex_sq_over_affine (convex_Icc ..) (fun P => P + ρ + P * ρ)
      (fun _ => 4 * (1 + ρ)) ?_ ?_ ?_
    · intro x y a b hab
      linear_combination -ρ * hab
    · intro x y a b hab
      rw [← add_mul, hab, one_mul]
    · intro x _
      positivity
  · intro x hx y hy hxy
    have hx0 := hx.1
    have hx1 := sub_pos.mpr hx.2
    have hy1 := sub_pos.mpr hy.2
    have hnum : x + (1 - x) * ρ < y + (1 - y) * ρ := by
      linarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hρ1)]
    exact div_lt_div₀ (pow_lt_pow_left₀ hnum (by positivity) two_ne_zero)
      (by linarith only [hxy]) (sq_nonneg _) (by positivity)
  · refine convex_sq_over_affine (convex_Ico ..) (fun P => P + (1 - P) * ρ)
      (fun P => 4 * (1 - P)) ?_ ?_ ?_
    · intro x y a b hab
      linear_combination -ρ * hab
    · intro x y a b hab
      linear_combination -4 * hab
    · intro x hx
      exact mul_pos (by norm_num) (sub_pos.mpr hx.2)
  · unfold psiL
    field_simp
    ring
  · simp [psiL]
  · simp [psiH]
