-- Prove2me | solution 1 for Helfgott.polyDatum_zeta12_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T12:11:17.273127+00:00
-- url     : https://prove2.me/submissions/c7bb35ed-e3d9-4672-994a-aa792f81a6c4

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
import Theorems.hex_5c.hex_f3.Thm_Helfgott_norm_zetaF_le_BPzP_book
open Complex MeasureTheory Set Filter Metric
open scoped Real
open Helfgott

theorem zf_of_ne {s : ℂ} (hs : s ≠ 1) : zetaF s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _

theorem dAt_zetaF {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ zetaF s := by
  have : zetaF =ᶠ[nhds s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using zf_of_ne ht
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    this

theorem differentiable_zetaF : Differentiable ℂ zetaF := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact dAt_zetaF hs
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact dAt_zetaF ht
    · simpa only [zetaF, continuousAt_update_same] using riemannZeta_residue_one

section
variable {q : ℕ} [NeZero q]

/-- `|L(s, χ) − 1| ≤ ζ(2) − 1` on `ℜs = 2`, so `|L(s, χ)| ≥ 2 − π²/6`. -/
theorem norm_LFunction_two_ge (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 2) :
    2 - π ^ 2 / 6 ≤ ‖χ.LFunction s‖ := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1, LSeries]
  have hsum := χ.LSeriesSummable_of_one_lt_re hs1
  rw [hsum.tsum_eq_add_tsum_ite 1]
  have h1 : LSeries.term (fun n => χ (n : ZMod q)) s 1 = 1 := by
    simp [LSeries.term]
  rw [h1]
  set c : ℕ → ℝ := fun n => if n = 1 then 0 else 1 / (n : ℝ) ^ 2
  have hc : HasSum c (π ^ 2 / 6 - 1) := by
    have h := hasSum_zeta_two
    have h' := h.summable.tsum_eq_add_tsum_ite 1
    rw [h.tsum_eq] at h'
    have : ∑' n, c n = π ^ 2 / 6 - 1 := by simp only [c]; norm_num at h' ⊢; linarith
    rw [← this]
    exact (h.summable.congr_cofinite (by
      filter_upwards [Filter.eventually_cofinite_ne 1] with n hn
      simp [c, hn])).hasSum
  have hb : ‖∑' n, (if n = 1 then 0 else LSeries.term (fun n => χ (n : ZMod q)) s n)‖ ≤
      π ^ 2 / 6 - 1 := by
    refine tsum_of_norm_bounded hc fun n => ?_
    by_cases hn : n = 1
    · simp [c, hn]
    · simp only [c, hn, ite_false]
      rw [LSeries.norm_term_eq]
      split_ifs with h0
      · simp [h0]
      · rw [hs]
        have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
        have : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
        rw [Real.rpow_two]
        exact div_le_div_of_nonneg_right this (by positivity)
  have := norm_sub_norm_le (1 : ℂ) (-(∑' n, (if n = 1 then 0 else
    LSeries.term (fun n => χ (n : ZMod q)) s n)))
  rw [norm_one, norm_neg, sub_neg_eq_add] at this
  linarith

end

theorem LFunction_one_mod_one : (1 : DirichletCharacter ℂ 1).LFunction = riemannZeta :=
  DirichletCharacter.LFunction_modOne_eq

theorem norm_zeta_two_ge {s : ℂ} (hs : s.re = 2) : 2 - π ^ 2 / 6 ≤ ‖riemannZeta s‖ := by
  have := norm_LFunction_two_ge (1 : DirichletCharacter ℂ 1) hs
  rwa [LFunction_one_mod_one] at this

theorem zetaF_center_ge (T : ℝ) : 0.355 ≤ ‖zetaF (2 + T * I)‖ := by
  have hne : (2 : ℂ) + T * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [zf_of_ne hne, norm_mul]
  have h1 : 1 ≤ ‖(2 : ℂ) + T * I - 1‖ := by
    have := Complex.abs_re_le_norm ((2 : ℂ) + T * I - 1)
    simp at this; norm_num at this; linarith
  have h2 := norm_zeta_two_ge (s := 2 + T * I) (by simp)
  have hpi := Real.pi_lt_d4
  have h3 : (0.355 : ℝ) ≤ 2 - π ^ 2 / 6 := by nlinarith [Real.pi_pos]
  nlinarith [norm_nonneg (riemannZeta (2 + T * I))]

theorem BPz_ge (T : ℝ) : 5.61e5 * (|T| + 22) ^ 3 ≤ BPz T := by
  unfold BPz
  have : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ (9 : ℝ) := Real.one_le_rpow (by nlinarith [abs_nonneg T]) (by norm_num)
  have h0 : 0 ≤ 5.61e5 * (|T| + 22) ^ 3 := by positivity
  nlinarith

theorem polyDatum_zeta : PolyDatum zetaF BPz 12 where
  diff := differentiable_zetaF
  center_ge := zetaF_center_ge
  bound := fun T w hw => norm_zetaF_le_BPzP_book hw
  B_ge := fun T => by
    have := BPz_ge T
    have : (1:ℝ) ≤ 5.61e5 * (|T| + 22) ^ 3 := by
      have : (22:ℝ) ^ 3 ≤ (|T| + 22) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg T]) 3
      nlinarith
    linarith
  B_mono := fun T T' h => by
    unfold BPz
    have h1 : (|T| + 22) ^ 3 ≤ (|T'| + 22) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : (1.25 * (|T| + 11)) ^ (9 : ℝ) ≤ (1.25 * (|T'| + 11)) ^ (9 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
  growth := fun T0 m hT0 hm => by
    have e : ∀ c : ℝ, 0 ≤ c → Real.log (BPz c / 0.355) = Real.log 5.61e5 + 3 * Real.log (c + 22) +
        9 * Real.log (1.25 * (c + 11)) - Real.log 0.355 := by
      intro c hc
      unfold BPz
      rw [abs_of_nonneg hc, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity)
        (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_rpow (by positivity)]
      push_cast; ring
    rw [e _ (by linarith), e _ hT0.le]
    have h1 : Real.log (T0 + m + 22) - Real.log (T0 + 22) ≤ m / T0 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) hT0]; nlinarith
    have h2 : Real.log (1.25 * (T0 + m + 11)) - Real.log (1.25 * (T0 + 11)) ≤ m / T0 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) hT0]; nlinarith
    have : 12 * m / T0 = 3 * (m / T0) + 9 * (m / T0) := by ring
    linarith
  κ_nonneg := by norm_num

theorem solution : PolyDatum zetaF BPz 12 := polyDatum_zeta
