-- Prove2me | solution 1 for UniformKIV.quantile_comparison_inference
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:35:54.127551+00:00
-- url     : https://prove2.me/submissions/4a8046b6-5668-42f3-b666-3c82e6e7382d

import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Mathlib.Tactic

open MeasureTheory UniformKIV
theorem solution {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → H) (target : H) (t : Ω → ℝ) (s δ χ η A R L qlo qhi : ℝ)
    (hs : 0 < s) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hL : L ≤ qlo) (hpos : 0 < L-R) (hm : A+R ≤ δ*(L-R))
    (E : Set Ω) (hbad : P.real Eᶜ ≤ η)
    (ht : ∀ x ∈ E, qlo - R ≤ t x ∧ t x ≤ qhi + R)
    (hlow : 1-χ-2*η ≤ P.real {x | s*‖target-f x‖ ≤ qlo+A})
    (hupp : P.real {x | s*‖target-f x‖ ≤ qhi-A} ≤ 1-χ+2*η) :
    let C := fun x => {g | ∃ h : H, ‖h‖ ≤ 1+δ ∧ g = f x + (t x / s) • h}
    IsValidSet P C target χ (3*η) ∧ IsSharpSet P C f target χ (2*δ) (3*η) := by
  intro C
  have hscale (x) (hx : x ∈ E) : 0 < t x ∧ A+R ≤ δ*t x := by
    have hh : L-R ≤ t x := by linarith [(ht x hx).1]
    exact ⟨lt_of_lt_of_le hpos hh, hm.trans (mul_le_mul_of_nonneg_left hh hd)⟩
  constructor
  · have sub : {x | s*‖target-f x‖ ≤ qlo+A} ⊆ {x | target ∈ C x} ∪ Eᶜ := by
      intro x hx
      by_cases he : x ∈ E
      · left
        obtain ⟨hp,hinc⟩ := hscale x he
        have hbound : s*‖target-f x‖ ≤ (1+δ)*t x := by
          change s*‖target-f x‖ ≤ qlo+A at hx
          nlinarith [(ht x he).1]
        refine ⟨(s / t x) • (target-f x), ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs hp), div_mul_eq_mul_div,
            div_le_iff₀ hp]
          exact hbound
        · rw [smul_smul, div_mul_div_cancel₀ hs.ne', div_self hp.ne', one_smul]
          abel
      · exact Or.inr he
    have hu := (measureReal_mono (μ := P) sub).trans (measureReal_union_le _ _)
    change 1-χ-3*η ≤ P.real {x | target ∈ C x}
    linarith
  · let F := {x | target ∈ contractSet (C x) (2*δ) (f x)}
    have sub : F ⊆ {x | s*‖target-f x‖ ≤ qhi-A} ∪ Eᶜ := by
      intro x hx
      by_cases he : x ∈ E
      · left
        obtain ⟨hp,hinc⟩ := hscale x he
        obtain ⟨g, ⟨h,hh,hg⟩,hy⟩ := hx
        have id : target - f x = ((1-2*δ)*(t x/s)) • h := by
          rw [hy, hg, smul_add, smul_smul]
          module
        have hfrac : 0 ≤ 1-2*δ := by linarith
        have hcoef : 0 ≤ (1-2*δ)*(t x/s) := by positivity
        change s*‖target-f x‖ ≤ qhi-A
        rw [id, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
        calc
          _ = (1-2*δ)*t x*‖h‖ := by field_simp
          _ ≤ (1-2*δ)*t x*(1+δ) := mul_le_mul_of_nonneg_left hh (by positivity)
          _ ≤ (1-δ)*t x := by nlinarith [mul_nonneg (sq_nonneg δ) hp.le]
          _ ≤ qhi-A := by linarith [(ht x he).2]
      · exact Or.inr he
    have hu := (measureReal_mono (μ := P) sub).trans (measureReal_union_le _ _)
    change P.real F ≤ 1-χ+3*η
    linarith
