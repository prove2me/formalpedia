-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_one_sided_quadratic_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:22:54.608019+00:00
-- url     : https://prove2.me/submissions/bd39c4b5-4b6c-40e6-a4e9-d578a5012ec1

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_cc.hex_41.Thm_PriorAgnosticAgg_RegGen_boundary_test
import Theorems.hex_01.hex_97.Thm_PriorAgnosticAgg_one_sided_band_poly_ineq

universe u

namespace PriorAgnosticAgg

namespace OneSide

noncomputable def phiO (x : ℝ) : ℝ :=
  -(x - 1 / 2) - 109 / 200 * (x - 1 / 2) ^ 2 - 779 / 200 * (x - 1 / 2) ^ 3
    - 1409 / 200 * (x - 1 / 2) ^ 4 + 201 / 200 * (x - 1 / 2) ^ 5

lemma key_q0 {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ((a + b) / 2 + 31 / 50 * (a - b) ^ 2) ^ 2 ≤ 1 / 4 - phiO a * a - phiO b * b :=
  (one_sided_band_poly_ineq a b ha hb).1

lemma key_q1 {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (1 - (a + b) / 2) ^ 2 ≤ 1 / 4 + phiO a * (1 - a) + phiO b * (1 - b) :=
  (one_sided_band_poly_ineq a b ha hb).2

lemma phiO_abs {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |phiO x| ≤ 3 := by
  obtain ⟨h0, h1⟩ := hx
  set y := x - 1 / 2 with hy
  have hy1 : y ≤ 1 / 2 := by linarith
  have hy0 : -1 / 2 ≤ y := by linarith
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith
  have hy3 : |y ^ 3| ≤ 1 / 8 := by
    rw [abs_pow]; have : |y| ≤ 1 / 2 := abs_le.2 ⟨by linarith, hy1⟩
    calc |y| ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg y) this 3
      _ = 1 / 8 := by norm_num
  have hy4 : y ^ 4 ≤ 1 / 16 := by nlinarith
  have hy5 : |y ^ 5| ≤ 1 / 32 := by
    rw [abs_pow]; have : |y| ≤ 1 / 2 := abs_le.2 ⟨by linarith, hy1⟩
    calc |y| ^ 5 ≤ (1 / 2) ^ 5 := pow_le_pow_left₀ (abs_nonneg y) this 5
      _ = 1 / 32 := by norm_num
  have e : phiO x = -y - 109 / 200 * y ^ 2 - 779 / 200 * y ^ 3 - 1409 / 200 * y ^ 4 + 201 / 200 * y ^ 5 := by
    unfold phiO; rw [hy]
  rw [e, abs_le]
  have a3 := abs_le.1 hy3; have a5 := abs_le.1 hy5
  have y40 : 0 ≤ y ^ 4 := by positivity
  constructor <;> nlinarith [sq_nonneg y]

lemma measurable_phiO : Measurable phiO := by
  unfold phiO; fun_prop

end OneSide

/-- **One-sided quadratic band above the arithmetic mean.** Every measurable aggregator with
`A ≤ f ≤ A + (31/50)(x₁ - x₂)²` and `f ≤ 1` on `[0,1]²` (`A` the arithmetic mean) is general-minimax. -/
theorem RegGen_one_sided_quadratic_band_aux (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hband : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ + x₂) / 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2 + 31 / 50 * (x₁ - x₂) ^ 2 ∧ f x₁ x₂ ≤ 1) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
  have hf : IsAggFn f := by
    intro a ha b hb
    obtain ⟨l, -, r⟩ := hband a ha b hb
    exact ⟨by linarith [ha.1, hb.1], r⟩
  refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f OneSide.phiO 3 hf hfm
    OneSide.measurable_phiO (fun x hx => OneSide.phiO_abs hx) ?_) ?_
  · intro a ha b hb
    obtain ⟨l, r, r1⟩ := hband a ha b hb
    have hA0 : 0 ≤ (a + b) / 2 := by linarith [ha.1, hb.1]
    constructor
    · exact (pow_le_pow_left₀ (by linarith) r 2).trans (OneSide.key_q0 ha hb)
    · exact (pow_le_pow_left₀ (by linarith) (by linarith : 1 - f a b ≤ 1 - (a + b) / 2) 2).trans
        (OneSide.key_q1 ha hb)
  · have hm : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨l, r, -⟩ := hband _ hm _ hm
    have e : f (1 / 2) (1 / 2) = 1 / 2 := by norm_num at l r; linarith
    have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
    rw [e]; norm_num

/-- **Near-sharp threshold for the clipped quadratic perturbation of the mean.**
`f_κ = min(1, A + κ(x₁ - x₂)²)` is general-minimax for `0 ≤ κ ≤ 31/50` and not for `κ ≥ 63/100`. -/
theorem RegGen_one_sided_quadratic_threshold_aux (κ : ℝ) (hκ0 : 0 ≤ κ) :
    (κ ≤ 31 / 50 →
      RegGen.{u} (fun x₁ x₂ => min 1 ((x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2)) = ((1 / 4 : ℝ) : EReal)) ∧
    (63 / 100 ≤ κ →
      ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => min 1 ((x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2))) := by
  constructor
  · intro hκ
    refine RegGen_one_sided_quadratic_band_aux.{u} _ (by fun_prop) ?_
    intro a ha b hb
    have hA1 : (a + b) / 2 ≤ 1 := by linarith [ha.2, hb.2]
    have hd : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    refine ⟨le_min hA1 (by nlinarith), le_trans (min_le_right _ _) (by nlinarith), min_le_left _ _⟩
  · intro hκ
    have h := (RegGen_boundary_test.{u} (fun x₁ x₂ => min 1 ((x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2)) (3 / 4)
      (by norm_num) (by norm_num)).2.1
    refine lt_of_lt_of_le ?_ h
    rw [EReal.coe_lt_coe_iff]
    have hF1 : 0.729375 ≤ min 1 ((0 + 3 / 4) / 2 + κ * (0 - 3 / 4) ^ 2) :=
      le_min (by norm_num) (by norm_num; linarith)
    have hF2 : 0.729375 ≤ min 1 ((3 / 4 + 0) / 2 + κ * (3 / 4 - 0) ^ 2) :=
      le_min (by norm_num) (by norm_num; linarith)
    have hD : min 1 ((3 / 4 + 3 / 4) / 2 + κ * (3 / 4 - 3 / 4) ^ 2) = (3 / 4 : ℝ) := by norm_num
    rw [hD]
    set F1 := min 1 ((0 + 3 / 4) / 2 + κ * (0 - 3 / 4) ^ 2)
    set F2 := min 1 ((3 / 4 + 0) / 2 + κ * (3 / 4 - 0) ^ 2)
    norm_num at hF1 hF2 ⊢
    nlinarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (κ : ℝ) (hκ0 : 0 ≤ κ) :
    (κ ≤ 31 / 50 →
      RegGen.{u} (fun x₁ x₂ => min 1 ((x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2)) = ((1 / 4 : ℝ) : EReal)) ∧
    (63 / 100 ≤ κ →
      ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => min 1 ((x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2))) :=
  RegGen_one_sided_quadratic_threshold_aux.{u} κ hκ0
