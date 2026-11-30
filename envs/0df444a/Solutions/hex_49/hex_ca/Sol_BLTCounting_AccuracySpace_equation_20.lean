-- Prove2me | solution 1 for BLTCounting.AccuracySpace.equation_20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:19:13.339865+00:00
-- url     : https://prove2.me/submissions/80229b14-d30e-4efa-9937-e6c86f18e5ff

import Mathlib
import Theorems.hex_c0.hex_30.Thm_BLTCounting_AccuracySpace_equation_19

open Complex Filter Topology

namespace Eq20Aux

theorem prod_bound (a : ℕ → ℂ) (n : ℕ) :
    ‖∏ j ∈ Finset.range n, (1 + a j)‖ ≤ ∏ j ∈ Finset.range n, (1 + ‖a j‖) ∧
    ‖∏ j ∈ Finset.range n, (1 + a j) - 1‖ ≤ ∏ j ∈ Finset.range n, (1 + ‖a j‖) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    set P := ∏ j ∈ Finset.range n, (1 + a j)
    set Q := ∏ j ∈ Finset.range n, (1 + ‖a j‖)
    have hQ : 0 ≤ Q := Finset.prod_nonneg (fun j _ => by positivity)
    have ha := norm_nonneg (a n)
    constructor
    · rw [norm_mul]
      exact mul_le_mul h1 ((norm_add_le _ _).trans (by simp)) (norm_nonneg _) hQ
    · have : P * (1 + a n) - 1 = (P - 1) + P * a n := by ring
      rw [this]
      calc ‖(P - 1) + P * a n‖ ≤ ‖P - 1‖ + ‖P‖ * ‖a n‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ (Q - 1) + Q * ‖a n‖ := by gcongr
        _ = Q * (1 + ‖a n‖) - 1 := by ring

theorem telescope (ω : ℝ) (hω : 0 < ω) (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / (2 * ((j : ℝ) + ω) * ((j : ℝ) + ω + 1)) =
      (1 / 2) * (1 / ω - 1 / ((N : ℝ) + ω)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (0 : ℝ) < (N : ℝ) + ω := by positivity
    have h2 : (0 : ℝ) < (N : ℝ) + 1 + ω := by positivity
    field_simp
    ring

/-- the product factor bound -/
theorem factor_norm (ω : ℝ) (hω : 1 ≤ ω) (j : ℕ) :
    ‖-(1 / (4 * ((1 / 4 + I * ω) + j + 1 / 2) ^ 2))‖ ≤
      1 / (2 * ((j : ℝ) + ω) * ((j : ℝ) + ω + 1)) := by
  have hu : ((1 / 4 + I * ω) + j + 1 / 2 : ℂ) = ((j + 3 / 4 : ℝ) : ℂ) + (ω : ℂ) * I := by
    push_cast; ring
  rw [norm_neg, hu, norm_div, norm_one, norm_mul, norm_pow]
  have hn : ‖((j + 3 / 4 : ℝ) : ℂ) + (ω : ℂ) * I‖ ^ 2 = ((j : ℝ) + 3 / 4) ^ 2 + ω ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [hn]
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((j : ℝ) + 3 / 4 - ω)]

theorem ne_zero_of_im {w : ℂ} (h : w.im ≠ 0) : w ≠ 0 := by
  intro hw; exact h (by rw [hw]; simp)

theorem fac_id (u : ℂ) (hu : u ≠ 0) :
    1 + -(1 / (4 * u ^ 2)) = (u - 1 / 2) * (u + 1 / 2) / u ^ 2 := by
  field_simp
  ring

theorem gammaSeq_ratio (ω : ℝ) (hω : 0 < ω) (n : ℕ) (hn : 1 ≤ n) :
    GammaSeq ((1 / 4 + I * ω) + 1 / 2) n ^ 2 =
      GammaSeq (1 / 4 + I * ω) n * GammaSeq ((1 / 4 + I * ω) + 1) n *
        ∏ j ∈ Finset.range (n + 1), (1 + -(1 / (4 * ((1 / 4 + I * ω) + j + 1 / 2) ^ 2))) := by
  set z : ℂ := 1 / 4 + I * ω with hz
  have hzim : z.im = ω := by simp [hz]
  have hA : ∀ j : ℕ, z + j ≠ 0 := fun j => ne_zero_of_im (by simp [hzim]; exact hω.ne')
  have hB : ∀ j : ℕ, z + 1 + j ≠ 0 := fun j => ne_zero_of_im (by simp [hzim]; exact hω.ne')
  have hC : ∀ j : ℕ, z + 1 / 2 + j ≠ 0 := fun j => ne_zero_of_im (by simp [hzim]; exact hω.ne')
  have hfac : ∀ j : ℕ, (1 + -(1 / (4 * (z + j + 1 / 2) ^ 2))) =
      (z + j) * (z + 1 + j) / (z + 1 / 2 + j) ^ 2 := by
    intro j
    have := hC j
    have e : z + j + 1 / 2 = z + 1 / 2 + j := by ring
    have e1 : z + j = (z + 1 / 2 + j) - 1 / 2 := by ring
    have e2 : z + 1 + j = (z + 1 / 2 + j) + 1 / 2 := by ring
    rw [e, e1, e2]
    exact fac_id _ this
  rw [Finset.prod_congr rfl (fun j _ => hfac j), Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow]
  unfold GammaSeq
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hpow : ((n : ℂ) ^ (z + 1 / 2)) ^ 2 = (n : ℂ) ^ z * (n : ℂ) ^ (z + 1) := by
    rw [sq, ← cpow_add _ _ hnc, ← cpow_add _ _ hnc]; ring_nf
  have pA : ∏ j ∈ Finset.range (n + 1), (z + j) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => hA j)
  have pB : ∏ j ∈ Finset.range (n + 1), (z + 1 + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun j _ => hB j)
  have pC : ∏ j ∈ Finset.range (n + 1), (z + 1 / 2 + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun j _ => hC j)
  rw [div_pow, mul_pow, hpow]
  field_simp

/-- `|W - 1| ≤ 1/ω`, in product form. -/
theorem W_bound (ω : ℝ) (hω : 1 ≤ ω) :
    ‖Gamma ((1 / 4 + I * ω) + 1 / 2) ^ 2 - Gamma (1 / 4 + I * ω) * Gamma ((1 / 4 + I * ω) + 1)‖ ≤
      (1 / ω) * ‖Gamma (1 / 4 + I * ω) * Gamma ((1 / 4 + I * ω) + 1)‖ := by
  set z : ℂ := 1 / 4 + I * ω with hz
  have hω0 : 0 < ω := by linarith
  -- uniform bound on the finite products
  have hP : ∀ n : ℕ, ‖∏ j ∈ Finset.range (n + 1), (1 + -(1 / (4 * (z + j + 1 / 2) ^ 2))) - 1‖ ≤
      1 / ω := by
    intro n
    refine (prod_bound _ (n + 1)).2.trans ?_
    set x : ℕ → ℝ := fun j => ‖-(1 / (4 * (z + j + 1 / 2) ^ 2))‖
    have hx : ∀ j, x j ≤ 1 / (2 * ((j : ℝ) + ω) * ((j : ℝ) + ω + 1)) := fun j => factor_norm ω hω j
    have hsum : ∑ j ∈ Finset.range (n + 1), x j ≤ 1 / (2 * ω) := by
      refine (Finset.sum_le_sum (fun j _ => hx j)).trans ?_
      rw [telescope ω hω0]
      have : 0 < 1 / ((((n + 1 : ℕ)) : ℝ) + ω) := by positivity
      have e : (1 : ℝ) / (2 * ω) = 1 / 2 * (1 / ω) := by field_simp
      rw [e]; nlinarith
    have hprod : ∏ j ∈ Finset.range (n + 1), (1 + x j) ≤ Real.exp (∑ j ∈ Finset.range (n + 1), x j) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
      linarith [Real.add_one_le_exp (x j)]
    have hs0 : 0 ≤ ∑ j ∈ Finset.range (n + 1), x j := Finset.sum_nonneg (fun j _ => norm_nonneg _)
    have hexp : Real.exp (∑ j ∈ Finset.range (n + 1), x j) - 1 ≤ 1 / ω := by
      have h1 : |∑ j ∈ Finset.range (n + 1), x j| ≤ 1 := by
        rw [abs_of_nonneg hs0]
        refine hsum.trans ?_
        rw [div_le_one (by positivity)]; linarith
      have := Real.abs_exp_sub_one_le h1
      rw [abs_of_nonneg hs0] at this
      have h2 := (le_abs_self _).trans this
      have e : (1 : ℝ) / ω = 2 * (1 / (2 * ω)) := by field_simp
      rw [e]; linarith
    linarith
  -- pass to the limit
  have hf : Tendsto (fun n => GammaSeq (z + 1 / 2) n ^ 2) atTop (𝓝 (Gamma (z + 1 / 2) ^ 2)) :=
    (GammaSeq_tendsto_Gamma _).pow 2
  have hg : Tendsto (fun n => GammaSeq z n * GammaSeq (z + 1) n) atTop
      (𝓝 (Gamma z * Gamma (z + 1))) :=
    (GammaSeq_tendsto_Gamma _).mul (GammaSeq_tendsto_Gamma _)
  have hlim : Tendsto (fun n => ‖GammaSeq (z + 1 / 2) n ^ 2 - GammaSeq z n * GammaSeq (z + 1) n‖ -
      (1 / ω) * ‖GammaSeq z n * GammaSeq (z + 1) n‖) atTop
      (𝓝 (‖Gamma (z + 1 / 2) ^ 2 - Gamma z * Gamma (z + 1)‖ - (1 / ω) * ‖Gamma z * Gamma (z + 1)‖)) :=
    ((hf.sub hg).norm).sub (hg.norm.const_mul _)
  have hev : ∀ᶠ n in atTop, ‖GammaSeq (z + 1 / 2) n ^ 2 - GammaSeq z n * GammaSeq (z + 1) n‖ -
      (1 / ω) * ‖GammaSeq z n * GammaSeq (z + 1) n‖ ≤ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [gammaSeq_ratio ω hω0 n hn]
    set g := GammaSeq z n * GammaSeq (z + 1) n
    set P := ∏ j ∈ Finset.range (n + 1), (1 + -(1 / (4 * (z + j + 1 / 2) ^ 2)))
    have : g * P - g = g * (P - 1) := by ring
    rw [this, norm_mul]
    have := hP n
    have := norm_nonneg g
    nlinarith
  have := le_of_tendsto hlim hev
  linarith

end Eq20Aux

open Complex Filter Topology

namespace Eq20Aux

theorem sin_norm_sq (ω : ℝ) :
    ‖Complex.sin (Real.pi * (1 / 4 + I * ω))‖ ^ 2 =
      (Real.exp (Real.pi * ω) ^ 2 + (Real.exp (Real.pi * ω))⁻¹ ^ 2) / 4 := by
  have h : (Real.pi : ℂ) * (1 / 4 + I * ω) = ((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * ω : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sq_norm,
    Complex.normSq_add_mul_I, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.cosh_eq, Real.sinh_eq,
    Real.exp_neg]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hE : 0 < Real.exp (Real.pi * ω) := Real.exp_pos _
  field_simp
  nlinarith [h2]

theorem reflection_norm (ω : ℝ) :
    ‖Gamma (1 / 4 + I * ω)‖ * ‖Gamma ((1 / 4 + I * ω) + 1 / 2)‖ *
      ‖Complex.sin (Real.pi * (1 / 4 + I * ω))‖ = Real.pi := by
  have hs : Complex.sin (Real.pi * (1 / 4 + I * ω)) ≠ 0 := by
    intro h0
    have := sin_norm_sq ω
    rw [h0, norm_zero] at this
    have hE : 0 < Real.exp (Real.pi * ω) := Real.exp_pos _
    have : 0 < (Real.exp (Real.pi * ω) ^ 2 + (Real.exp (Real.pi * ω))⁻¹ ^ 2) / 4 := by positivity
    linarith
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 4 + I * ω)
  have hc : (1 : ℂ) - (1 / 4 + I * ω) = (starRingEnd ℂ) ((1 / 4 + I * ω) + 1 / 2) := by
    apply Complex.ext <;> simp <;> norm_num
  rw [hc, Complex.Gamma_conj] at h
  have hn := congrArg (fun w : ℂ => ‖w‖) h
  simp only [norm_mul, Complex.norm_conj, norm_div] at hn
  rw [hn]
  have : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [this]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 hs)

/-- elementary product bound -/
theorem prod3 (x α β γ : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (ha1 : 1 - x ≤ α) (ha2 : α ≤ 1) (hb1 : 1 - x ≤ β) (hb2 : β ≤ 1)
    (hc1 : 1 - x ≤ γ) (hc2 : γ ≤ 1 + 2 * x) : |α * β * γ - 1| ≤ 3 * x := by
  have hα : 0 ≤ α := by linarith
  have hβ : 0 ≤ β := by linarith
  have hγ : 0 ≤ γ := by linarith
  have hab1 : (1 - x) * (1 - x) ≤ α * β := mul_le_mul ha1 hb1 (by linarith) hα
  have hab2 : α * β ≤ 1 := by nlinarith
  have hab0 : 0 ≤ α * β := mul_nonneg hα hβ
  have lo : (1 - x) * (1 - x) * (1 - x) ≤ α * β * γ := mul_le_mul hab1 hc1 (by linarith) hab0
  have hi : α * β * γ ≤ 1 + 2 * x := by
    calc α * β * γ ≤ 1 * γ := mul_le_mul_of_nonneg_right hab2 hγ
      _ ≤ 1 + 2 * x := by linarith
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg hx0 hx0, mul_nonneg (mul_nonneg hx0 hx0) hx0]

theorem beta_key (ω r : ℝ) (hω : 2 ≤ ω) (hr0 : 0 ≤ r) (hr2 : r ^ 2 = 1 / 16 + ω ^ 2) :
    1 - 1 / ω ≤ ω / r ∧ ω / r ≤ 1 := by
  have hω0 : 0 < ω := by linarith
  have hrω : ω ≤ r := by nlinarith
  have hrpos : 0 < r := by linarith
  have key : r * (ω - 1) ≤ ω ^ 2 := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ ω ^ 2 := by positivity
    have h1 := mul_self_lt_mul_self h0 hc
    have h2 : r * (ω - 1) * (r * (ω - 1)) = (1 / 16 + ω ^ 2) * (ω - 1) ^ 2 := by rw [← hr2]; ring
    rw [h2] at h1
    nlinarith
  refine ⟨?_, by rw [div_le_one hrpos]; exact hrω⟩
  rw [le_div_iff₀ hrpos]
  have : (1 - 1 / ω) * r = r * (ω - 1) / ω := by field_simp
  rw [this, div_le_iff₀ hω0]; nlinarith

theorem gamma_key (w x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (h : |w - 1| ≤ x) :
    0 < w ∧ 1 - x ≤ 1 / w ∧ 1 / w ≤ 1 + 2 * x := by
  obtain ⟨hwl, hwu⟩ := abs_le.1 h
  have hwpos : 0 < w := by linarith
  refine ⟨hwpos, ?_, ?_⟩
  · rw [le_div_iff₀ hwpos]; nlinarith
  · rw [div_le_iff₀ hwpos]; nlinarith

theorem alpha_key (E ω : ℝ) (hω : 0 < ω) (hE : 1 ≤ E) (hEω : ω ≤ E) :
    1 - 1 / ω ≤ E ^ 2 / (E ^ 2 + E⁻¹ ^ 2) ∧ E ^ 2 / (E ^ 2 + E⁻¹ ^ 2) ≤ 1 := by
  have hE0 : 0 < E := by linarith
  have e : E ^ 2 / (E ^ 2 + E⁻¹ ^ 2) = E ^ 4 / (E ^ 4 + 1) := by field_simp
  rw [e]
  have h4 : ω ≤ E ^ 4 := by
    have h1 : 1 ≤ E ^ 3 := one_le_pow₀ hE
    nlinarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : (1 - 1 / ω) * (E ^ 4 + 1) = E ^ 4 + 1 - (E ^ 4 + 1) / ω := by ring
    rw [this]
    have : 1 ≤ (E ^ 4 + 1) / ω := by rw [le_div_iff₀ hω]; linarith
    linarith
  · rw [div_le_one (by positivity)]; linarith

end Eq20Aux

open Complex Filter Topology BLTCounting.AccuracySpace

theorem solution :
    ∃ C W : ℝ, 0 < C ∧ 0 < W ∧ ∀ ω : ℝ, W ≤ ω →
      ‖c0Hat ω - ((2 * ω ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi * ω)) : ℝ) : ℂ)‖ ≤
        (C / ω) * (2 * ω ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi * ω))) := by
  refine ⟨3, 2, by norm_num, by norm_num, fun ω hω => ?_⟩
  have hω0 : 0 < ω := by linarith
  have hω1 : 1 ≤ ω := by linarith
  set z : ℂ := 1 / 4 + I * ω with hz
  set g := ‖Gamma z‖ with hg_def
  set g2 := ‖Gamma (z + 1 / 2)‖ with hg2_def
  set s := ‖Complex.sin (Real.pi * z)‖ with hs_def
  set r := ‖z‖ with hr_def
  set E := Real.exp (Real.pi * ω) with hE_def
  set q := ω ^ (-(1 / 2 : ℝ)) with hq_def
  set x := 1 / ω with hx_def
  have hzre : 0 < z.re := by simp [hz]
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzre; simp at hzre
  have hg : 0 < g := norm_pos_iff.2 (Complex.Gamma_ne_zero_of_re_pos hzre)
  have hrefl : g * g2 * s = Real.pi := Eq20Aux.reflection_norm ω
  have hs2 : s ^ 2 = (E ^ 2 + E⁻¹ ^ 2) / 4 := Eq20Aux.sin_norm_sq ω
  have hr2 : r ^ 2 = 1 / 16 + ω ^ 2 := by
    have : z = ((1 / 4 : ℝ) : ℂ) + (ω : ℂ) * I := by rw [hz]; push_cast; ring
    rw [hr_def, this, Complex.sq_norm, Complex.normSq_add_mul_I]; norm_num
  have hr0 : 0 ≤ r := norm_nonneg _
  have hW : |g2 ^ 2 - r * g ^ 2| ≤ x * (r * g ^ 2) := by
    have h := Eq20Aux.W_bound ω hω1
    rw [Complex.Gamma_add_one _ hz0] at h
    have e1 : ‖Gamma z * (z * Gamma z)‖ = r * g ^ 2 := by
      rw [norm_mul, norm_mul]; ring
    have e2 : ‖Gamma (z + 1 / 2) ^ 2‖ = g2 ^ 2 := by rw [norm_pow]
    rw [e1] at h
    refine le_trans ?_ h
    rw [← e1, ← e2]
    exact abs_norm_sub_norm_le _ _
  have hE : 0 < E := Real.exp_pos _
  have hEω : ω ≤ E := by
    have := Real.add_one_le_exp (Real.pi * ω)
    nlinarith [Real.pi_gt_three]
  have hE1 : 1 ≤ E := by linarith
  have hq : 0 < q := Real.rpow_pos_of_pos hω0 _
  have hq2 : q ^ 2 = 1 / ω := by
    rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul hω0.le]; norm_num
    rw [Real.rpow_neg_one]
  have hexp : Real.exp (-(Real.pi * ω)) = E⁻¹ := by rw [Real.exp_neg]
  set T := 2 * q * Real.exp (-(Real.pi * ω)) with hT_def
  have hT : 0 < T := by positivity
  have h19 := equation_19 ω
  rw [h19, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set X := g ^ 2 / Real.pi with hX_def
  have hX : 0 ≤ X := by positivity
  -- the three factors
  have hx0 : 0 ≤ x := by positivity
  have hxh : x ≤ 1 / 2 := by rw [hx_def, div_le_div_iff₀ hω0 (by norm_num)]; linarith
  set w := g2 ^ 2 / (r * g ^ 2) with hw_def
  have hrpos : 0 < r := by nlinarith
  have hrg : 0 < r * g ^ 2 := by positivity
  have hw1 : |w - 1| ≤ x := by
    have : w - 1 = (g2 ^ 2 - r * g ^ 2) / (r * g ^ 2) := by rw [hw_def]; field_simp
    rw [this, abs_div, abs_of_pos hrg, div_le_iff₀ hrg]; exact hW
  obtain ⟨hwpos, hγ1, hγ2⟩ := Eq20Aux.gamma_key w x hx0 hxh hw1
  set α := E ^ 2 / (E ^ 2 + E⁻¹ ^ 2) with hα_def
  set β := ω / r with hβ_def
  set γ := 1 / w with hγ_def
  have hD : 0 < E ^ 2 + E⁻¹ ^ 2 := by positivity
  obtain ⟨hα1, hα2⟩ := Eq20Aux.alpha_key E ω hω0 hE1 hEω
  obtain ⟨hβ1, hβ2⟩ := Eq20Aux.beta_key ω r hω hr0 hr2
  have hρ := Eq20Aux.prod3 x α β γ hx0 hxh hα1 hα2 hβ1 hβ2 hγ1 hγ2
  -- X^2 = T^2 * (α β γ)
  have hs0 : 0 < s := by
    have h : 0 < s ^ 2 := by rw [hs2]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at h; simp at h)
  have hg2g : g2 ^ 2 = w * (r * g ^ 2) := by rw [hw_def]; field_simp
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hX2 : X ^ 2 * (w * r * (E ^ 2 + E⁻¹ ^ 2)) = 4 := by
    have h1 : (g * g2 * s) ^ 2 = Real.pi ^ 2 := by rw [hrefl]
    have h2 : g ^ 2 * (w * (r * g ^ 2)) * ((E ^ 2 + E⁻¹ ^ 2) / 4) = Real.pi ^ 2 := by
      rw [← hg2g, ← hs2, ← h1]; ring
    rw [hX_def, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hpi)]
    linear_combination 4 * h2
  have hT2 : T ^ 2 * (ω * E ^ 2) = 4 := by
    rw [hT_def, hexp, mul_pow, mul_pow, hq2]; field_simp; ring
  have hXv : X ^ 2 = 4 / (w * r * (E ^ 2 + E⁻¹ ^ 2)) := eq_div_of_mul_eq (by positivity) hX2
  have hTv : T ^ 2 = 4 / (ω * E ^ 2) := eq_div_of_mul_eq (by positivity) hT2
  have hXT : X ^ 2 = T ^ 2 * (α * β * γ) := by
    rw [hXv, hTv, hα_def, hβ_def, hγ_def]
    field_simp
  have key : |X - T| * (X + T) = T ^ 2 * |α * β * γ - 1| := by
    have hXT0 : 0 < X + T := by linarith
    have e : (X - T) * (X + T) = T ^ 2 * (α * β * γ - 1) := by rw [mul_sub, ← hXT]; ring
    rw [← abs_of_pos hXT0, ← abs_mul, e, abs_mul, abs_of_pos (pow_pos hT 2)]
  have h3 : |X - T| * T ≤ T * (T * (3 * x)) := by
    calc |X - T| * T ≤ |X - T| * (X + T) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = T ^ 2 * |α * β * γ - 1| := key
      _ ≤ T ^ 2 * (3 * x) := mul_le_mul_of_nonneg_left hρ (le_of_lt (pow_pos hT 2))
      _ = T * (T * (3 * x)) := by ring
  have h4 : |X - T| ≤ T * (3 * x) := le_of_mul_le_mul_right (by linarith) hT
  calc |X - T| ≤ T * (3 * x) := h4
    _ = 3 / ω * T := by rw [hx_def]; ring
