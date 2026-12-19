-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_band_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:30:36.81353+00:00
-- url     : https://prove2.me/submissions/db73d758-5bda-49a9-9f57-9fd7fc56d060

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_2b.hex_7b.Thm_PriorAgnosticAgg_negquad_q1
import Theorems.hex_7b.hex_da.Thm_PriorAgnosticAgg_lehmer_half_q1

universe u

namespace PriorAgnosticAgg
namespace Band

noncomputable def phim (x : ℝ) : ℝ := -(x - 1 / 2) + (x - 1 / 2) ^ 2 - 2 * (x - 1 / 2) ^ 3

lemma phim_abs {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |phim x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  have hy1 : -(1/2 : ℝ) ≤ x - 1 / 2 := by linarith
  have hy2 : x - 1 / 2 ≤ 1 / 2 := by linarith
  have hsq : (x - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  unfold phim
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1 / 2), mul_nonneg (sub_nonneg.2 hy2) (sq_nonneg (x - 1/2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ x - 1 / 2 + 1 / 2) (sq_nonneg (x - 1/2))]

lemma measurable_phim : Measurable phim := by
  unfold phim; fun_prop

lemma q0 (a b : ℝ) : (a ^ 2 + b ^ 2) / 2 ≤ 1 / 4 - phim a * a - phim b * b := by
  have e : 1 / 4 - phim a * a - phim b * b - (a ^ 2 + b ^ 2) / 2 =
      2 * ((a - 1/2) ^ 2) ^ 2 + 2 * ((b - 1/2) ^ 2) ^ 2 := by
    unfold phim; ring
  nlinarith [sq_nonneg ((a - 1/2) ^ 2), sq_nonneg ((b - 1/2) ^ 2)]

lemma low1_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b * Real.sqrt (2 / (a ^ 2 + b ^ 2)) :=
  mul_nonneg (mul_nonneg ha hb) (Real.sqrt_nonneg _)

lemma low2_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b / (a + b - Real.sqrt (a * b)) := by
  have h1 := Real.sq_sqrt (mul_nonneg ha hb)
  have h2 := Real.sqrt_nonneg (a * b)
  have : Real.sqrt (a * b) ≤ (a + b) / 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (Real.sqrt (a * b) - (a + b) / 2)]
  exact div_nonneg (mul_nonneg ha hb) (by linarith)

lemma m2_le_one {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    Real.sqrt ((a ^ 2 + b ^ 2) / 2) ≤ 1 := by
  rw [Real.sqrt_le_one]
  nlinarith [ha.1, ha.2, hb.1, hb.2]

end Band

/-- **The widest band for the cubic multiplier.** If `f` is measurable and, on `[0,1]²`, `f` lies above
`M_{-2}` or above the Lehmer mean `L_{-1/2}` (pointwise, whichever) and below the quadratic mean `M_2`,
then `f` is general-minimax. -/
theorem RegGen_band_sandwich_aux (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ * x₂ * Real.sqrt (2 / (x₁ ^ 2 + x₂ ^ 2)) ≤ f x₁ x₂ ∨
        x₁ * x₂ / (x₁ + x₂ - Real.sqrt (x₁ * x₂)) ≤ f x₁ x₂) ∧
      f x₁ x₂ ≤ Real.sqrt ((x₁ ^ 2 + x₂ ^ 2) / 2)) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
  have hf0 : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, 0 ≤ f a b := by
    intro a ha b hb
    rcases (hsand a ha b hb).1 with h | h
    · exact (Band.low1_nonneg ha.1 hb.1).trans h
    · exact (Band.low2_nonneg ha.1 hb.1).trans h
  have hf1 : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, f a b ≤ 1 := fun a ha b hb =>
    (hsand a ha b hb).2.trans (Band.m2_le_one ha hb)
  have hf : IsAggFn f := fun a ha b hb => ⟨hf0 a ha b hb, hf1 a ha b hb⟩
  refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f Band.phim 1 hf hfm
    Band.measurable_phim (fun x hx => Band.phim_abs hx) ?_) ?_
  · intro a ha b hb
    obtain ⟨hl, hu⟩ := hsand a ha b hb
    constructor
    · have h2 : f a b ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
        have := pow_le_pow_left₀ (hf0 a ha b hb) hu 2
        rwa [Real.sq_sqrt (by positivity)] at this
      exact h2.trans (Band.q0 a b)
    · rcases hl with h | h
      · exact negquad_q1 a b (f a b) ha hb h (hf1 a ha b hb)
      · exact lehmer_half_q1 a b (f a b) ha hb h (hf1 a ha b hb)
  · have hm : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨hl, hu⟩ := hsand _ hm _ hm
    have hs : Real.sqrt (((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2) / 2) = 1 / 2 := by
      rw [show ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2) / 2 = (1 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hs] at hu
    have hge : 1 / 2 ≤ f (1 / 2) (1 / 2) := by
      rcases hl with h | h
      · have e : Real.sqrt (2 / ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2)) = 2 := by
          rw [show 2 / ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2) = 2 ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
        rw [e] at h; linarith
      · have e : Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = 1 / 2 := by
          rw [show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
        rw [e] at h; norm_num at h; linarith
    have e : f (1 / 2) (1 / 2) = 1 / 2 := le_antisymm hu hge
    have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
    rw [e]; norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ * x₂ * Real.sqrt (2 / (x₁ ^ 2 + x₂ ^ 2)) ≤ f x₁ x₂ ∨
        x₁ * x₂ / (x₁ + x₂ - Real.sqrt (x₁ * x₂)) ≤ f x₁ x₂) ∧
      f x₁ x₂ ≤ Real.sqrt ((x₁ ^ 2 + x₂ ^ 2) / 2)) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) :=
  RegGen_band_sandwich_aux.{u} f hfm hsand
