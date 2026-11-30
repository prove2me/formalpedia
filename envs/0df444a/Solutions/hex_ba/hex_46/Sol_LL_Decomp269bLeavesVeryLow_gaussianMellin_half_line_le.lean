-- Prove2me | solution 1 for LL_Decomp269bLeavesVeryLow.gaussianMellin_half_line_le
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:13:50.631651+00:00
-- url     : https://prove2.me/submissions/4fc76c40-9eef-41c9-aedf-4a3de11a8861

import Mathlib
import Definitions.hex_f8.hex_08.Def_LL_Decomp269bLeavesVeryLow_e
import Definitions.hex_9f.hex_d6.Def_LL_Decomp269bLeavesVeryLow_gaussianMellin

open Real

namespace Sol_LL_Decomp269bLeavesVeryLow

open LL_Decomp269bLeavesVeryLow

open MeasureTheory Set

/-- Truncated exponential series for `exp (-y)`. -/
noncomputable def gmE (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-y) ^ k / (k.factorial : ℝ)

lemma gmE_zero (y : ℝ) : gmE 0 y = 1 := by simp [gmE]

lemma gmE_at_zero (n : ℕ) : gmE n 0 = 1 := by
  unfold gmE
  rw [Finset.sum_range_succ']
  simp

lemma gmE_hasDerivAt (n : ℕ) (y : ℝ) : HasDerivAt (gmE (n + 1)) (-gmE n y) y := by
  have hsplit : gmE (n + 1) = fun y : ℝ =>
      (∑ k ∈ Finset.range (n + 1), (-y) ^ (k + 1) / ((k + 1).factorial : ℝ)) + 1 := by
    funext y; unfold gmE; rw [Finset.sum_range_succ']; simp
  rw [hsplit]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun y : ℝ => (-y) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-((-y) ^ k / (k.factorial : ℝ))) y := by
    intro k _
    have h := (((hasDerivAt_id' y).fun_neg).fun_pow (k + 1)).div_const ((k + 1).factorial : ℝ)
    refine h.congr_deriv ?_
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
  have h := (HasDerivAt.fun_sum hterm).add_const (1 : ℝ)
  refine h.congr_deriv ?_
  unfold gmE
  rw [Finset.sum_neg_distrib]

lemma gmE_alt (n : ℕ) : ∀ y : ℝ, 0 ≤ y → 0 ≤ (-1 : ℝ) ^ n * (gmE n y - exp (-y)) := by
  induction n with
  | zero =>
    intro y hy
    simp only [pow_zero, one_mul, gmE_zero]
    have : exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  | succ n ih =>
    intro y hy
    set f : ℝ → ℝ := fun z => (-1 : ℝ) ^ (n + 1) * (gmE (n + 1) z - exp (-z)) with hf
    have hderiv : ∀ z, HasDerivAt f ((-1 : ℝ) ^ n * (gmE n z - exp (-z))) z := by
      intro z
      have h1 := gmE_hasDerivAt n z
      have h2 : HasDerivAt (fun z : ℝ => exp (-z)) (-exp (-z)) z :=
        ((hasDerivAt_id' z).fun_neg.exp).congr_deriv (by ring)
      have h3 := (h1.fun_sub h2).const_mul ((-1 : ℝ) ^ (n + 1))
      refine h3.congr_deriv ?_
      rw [pow_succ]; ring
    have hmono : MonotoneOn f (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun z _ => (hderiv z).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).hasDerivWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      exact ih x (le_of_lt hx)
    have h0 : f 0 = 0 := by simp [hf, gmE_at_zero]
    have := hmono (Set.self_mem_Ici) (Set.mem_Ici.2 hy) hy
    rw [h0] at this
    exact this

lemma gm_exp_le (n : ℕ) (y : ℝ) (hy : 0 ≤ y) : exp (-y) ≤ gmE (2 * n) y := by
  have h := gmE_alt (2 * n) y hy
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at h
  linarith

lemma gm_int02 :
    ∫ x in (0 : ℝ)..2, exp (-x ^ 4) ≤
      ∑ k ∈ Finset.range 61, (-1 : ℝ) ^ k * 2 ^ (4 * k + 1) / ((k.factorial : ℝ) * (4 * k + 1)) := by
  have hle : ∀ x ∈ Icc (0 : ℝ) 2, exp (-x ^ 4) ≤ gmE 60 (x ^ 4) :=
    fun x _ => gm_exp_le 30 (x ^ 4) (by positivity)
  have hc1 : Continuous (fun x : ℝ => exp (-x ^ 4)) := by fun_prop
  have hc2 : Continuous (fun x : ℝ => gmE 60 (x ^ 4)) := by unfold gmE; fun_prop
  calc ∫ x in (0 : ℝ)..2, exp (-x ^ 4) ≤ ∫ x in (0 : ℝ)..2, gmE 60 (x ^ 4) :=
        intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _) hle
    _ = ∑ k ∈ Finset.range 61,
          (-1 : ℝ) ^ k * 2 ^ (4 * k + 1) / ((k.factorial : ℝ) * (4 * k + 1)) := by
        unfold gmE
        have hck : ∀ k : ℕ, Continuous (fun x : ℝ => (-x ^ 4) ^ k / (k.factorial : ℝ)) :=
          fun k => by fun_prop
        rw [intervalIntegral.integral_finsetSum (fun k _ => (hck k).intervalIntegrable 0 2)]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hfun : (fun x : ℝ => (-x ^ 4) ^ k / (k.factorial : ℝ)) =
            fun x => ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ (4 * k) := by
          funext x; rw [neg_pow, ← pow_mul]; ring
        rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
        have hk : (k.factorial : ℝ) ≠ 0 := by positivity
        have h4 : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
        ring

lemma gm_sum_le :
    ∑ k ∈ Finset.range 61, (-1 : ℝ) ^ k * 2 ^ (4 * k + 1) / ((k.factorial : ℝ) * (4 * k + 1)) ≤
      9064025 / 10 ^ 7 := by
  have hq : ∑ k ∈ Finset.range 61,
      (-1 : ℚ) ^ k * 2 ^ (4 * k + 1) / ((k.factorial : ℚ) * (4 * k + 1)) ≤ 9064025 / 10 ^ 7 := by
    decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at this
  exact this

lemma gm_tail :
    IntegrableOn (fun x : ℝ => exp (-x ^ 4)) (Ioi 2) ∧
      ∫ x in Ioi (2 : ℝ), exp (-x ^ 4) ≤ exp (-16) := by
  have hpt : ∀ x ∈ Ioi (2 : ℝ), exp (-x ^ 4) ≤ exp (-14) * exp (-x) := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : 0 ≤ x - 2 := by linarith
    nlinarith [pow_nonneg h1 2, pow_nonneg h1 3, pow_nonneg h1 4]
  have hg : IntegrableOn (fun x : ℝ => exp (-14) * exp (-x)) (Ioi 2) :=
    (integrableOn_exp_neg_Ioi 2).const_mul _
  have hf : IntegrableOn (fun x : ℝ => exp (-x ^ 4)) (Ioi 2) := by
    refine Integrable.mono' hg ((by fun_prop : Continuous (fun x : ℝ => exp (-x ^ 4)))
      |>.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact hpt x hx
  refine ⟨hf, ?_⟩
  calc ∫ x in Ioi (2 : ℝ), exp (-x ^ 4) ≤ ∫ x in Ioi (2 : ℝ), exp (-14) * exp (-x) :=
        setIntegral_mono_on hf hg measurableSet_Ioi hpt
    _ = exp (-16) := by
        rw [integral_const_mul, integral_exp_neg_Ioi, ← Real.exp_add]; norm_num

lemma gm_gamma_quarter : Real.Gamma (1 / 4) ≤ 4 * (9064025 / 10 ^ 7 + exp (-16)) := by
  have hG := integral_rpow_mul_exp_neg_rpow (p := 4) (q := 0) (by norm_num) (by norm_num)
  have hcongr : EqOn (fun x : ℝ => x ^ (0 : ℝ) * exp (-x ^ (4 : ℝ))) (fun x => exp (-x ^ 4))
      (Ioi 0) := by
    intro x _
    simp only [Real.rpow_zero, one_mul]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr] at hG
  norm_num at hG
  obtain ⟨hti, ht⟩ := gm_tail
  have h02i : IntegrableOn (fun x : ℝ => exp (-x ^ 4)) (Ioc 0 2) :=
    (by fun_prop : Continuous (fun x : ℝ => exp (-x ^ 4))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hsplit : ∫ x in Ioi (0 : ℝ), exp (-x ^ 4) =
      (∫ x in Ioc (0 : ℝ) 2, exp (-x ^ 4)) + ∫ x in Ioi (2 : ℝ), exp (-x ^ 4) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2),
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h02i hti]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hsplit
  have h02 := gm_int02.trans gm_sum_le
  have : Real.Gamma (1 / 4) = 4 * ∫ x in Ioi (0 : ℝ), exp (-x ^ 4) := by
    rw [hG]; ring
  rw [this, hsplit]
  linarith

lemma gm_exp16 : exp (-16 : ℝ) ≤ 126 / 10 ^ 9 := by
  have h1 : (2.7182818283 : ℝ) ^ 16 ≤ exp 1 ^ 16 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 16
  have h2 : exp 1 ^ 16 = exp 16 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : ((126 : ℝ) / 10 ^ 9)⁻¹ ≤ exp 16 := by
    rw [← h2]; exact le_trans (by norm_num) h1
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) h4

lemma gm_two_rpow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 11892072 / 10 ^ 7 := by
  have h : (2 : ℝ) ≤ (11892072 / 10 ^ 7 : ℝ) ^ 4 := by norm_num
  calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ ((11892072 / 10 ^ 7 : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h (by norm_num)
    _ = 11892072 / 10 ^ 7 := by
        rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

theorem gaussianMellin_half_line_le (δ : ℝ) (ρ : ℂ) (hre : ρ.re = 1 / 2) :
    ‖gaussianMellin δ ρ‖ ≤ 2.15581 := by
  unfold gaussianMellin mellin
  have hnorm : EqOn (fun t : ℝ => ‖(t : ℂ) ^ (ρ - 1) • ((exp (-t ^ 2 / 2) : ℝ) * e (δ * t) : ℂ)‖)
      (fun t : ℝ => t ^ (-1 / 2 : ℝ) * exp (-(1 / 2) * t ^ (2 : ℝ))) (Ioi 0) := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    simp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have he : ‖e (δ * t)‖ = 1 := by
      unfold e
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((δ * t : ℝ) : ℂ) =
        ((2 * Real.pi * (δ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [he, mul_one, Complex.sub_re, Complex.one_re, hre,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    congr 1
    · norm_num
    · congr 1; ring
  calc ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (ρ - 1) • ((exp (-t ^ 2 / 2) : ℝ) * e (δ * t) : ℂ)‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (ρ - 1) • ((exp (-t ^ 2 / 2) : ℝ) * e (δ * t) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * exp (-(1 / 2) * t ^ (2 : ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioi hnorm
    _ = (1 / 2 : ℝ) ^ (-(-1 / 2 + 1) / 2 : ℝ) * (1 / 2) * Real.Gamma ((-1 / 2 + 1) / 2) :=
        integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)
    _ ≤ 2.15581 := by
        have e1 : (-(-1 / 2 + 1) / 2 : ℝ) = -(1 / 4) := by norm_num
        have e2 : ((-1 / 2 + 1) / 2 : ℝ) = 1 / 4 := by norm_num
        rw [e1, e2, Real.rpow_neg (by norm_num), one_div (2 : ℝ), Real.inv_rpow (by norm_num),
          inv_inv]
        have hg := gm_gamma_quarter
        have h16 := gm_exp16
        have h2 := gm_two_rpow
        have hGpos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
        have h2pos : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
        have hgle : Real.Gamma (1 / 4) ≤ 4 * (9064025 / 10 ^ 7 + 126 / 10 ^ 9) := by linarith
        calc (2 : ℝ) ^ (1 / 4 : ℝ) * 2⁻¹ * Real.Gamma (1 / 4)
            ≤ (11892072 / 10 ^ 7) * 2⁻¹ * (4 * (9064025 / 10 ^ 7 + 126 / 10 ^ 9)) := by
              gcongr
          _ ≤ 2.15581 := by norm_num

end Sol_LL_Decomp269bLeavesVeryLow

open LL_Decomp269bLeavesVeryLow in
theorem solution (δ : ℝ) (ρ : ℂ) (hre : ρ.re = 1 / 2) :
    ‖gaussianMellin δ ρ‖ ≤ 2.15581 := Sol_LL_Decomp269bLeavesVeryLow.gaussianMellin_half_line_le δ ρ hre
