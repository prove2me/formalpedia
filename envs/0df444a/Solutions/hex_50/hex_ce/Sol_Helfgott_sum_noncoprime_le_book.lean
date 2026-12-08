-- Prove2me | solution 1 for Helfgott.sum_noncoprime_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T16:43:39.860263+00:00
-- url     : https://prove2.me/submissions/0f77dbe7-6218-4c2d-a1af-bc45433e3a99

import Mathlib
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart

open MeasureTheory Filter
open scoped BigOperators Classical Topology ArithmeticFunction.vonMangoldt

namespace Helfgott

/-! ## Basic facts on `η₂` -/

theorem eta2_nonneg (r : ℝ) : 0 ≤ etaTwo r := by
  unfold etaTwo; split_ifs <;> positivity

theorem eta2_le (r : ℝ) : etaTwo r ≤ 3 := by
  unfold etaTwo
  have := Real.log_two_lt_d9
  split_ifs
  · have : max (Real.log 2 - |Real.log (2 * r)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * r))]) (Real.log_nonneg (by norm_num))
    linarith
  · norm_num

theorem eta2_eq_zero {r : ℝ} (h : r ∉ Set.Ioo (1/4 : ℝ) 1) : etaTwo r = 0 := by
  unfold etaTwo
  split_ifs with hr
  · simp only [Set.mem_Ioo, not_and_or, not_lt] at h
    rw [max_eq_right, mul_zero]
    rw [sub_nonpos]
    rcases h with h | h
    · rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith))]
      have : Real.log (2 * r) ≤ Real.log (1/2) := Real.log_le_log (by positivity) (by linarith)
      rw [one_div, Real.log_inv] at this
      linarith
    · rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact Real.log_le_log (by norm_num) (by linarith)
  · rfl

/-! ## Gaussian bound for `η` -/

theorem abs_etaU_le {u : ℝ} (hu : 0 ≤ u) :
    |etaU u| ≤ 144 * u ^ 2 * Real.exp (-(u ^ 2) / 2) := by
  have hEq : etaU u = ∫ w in Set.Ioi (0:ℝ), etaTwo (u / w) * phi w / w := rfl
  rw [hEq]
  set g := (Set.Ioo u (4 * u)).indicator
    (fun _ => 12 * u * Real.exp (-(u ^ 2) / 2))
  have hgint : Integrable g := by
    refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hbound : ∀ r, ‖etaTwo (u / r) * phi r / r‖ ≤ g r := by
    intro r
    by_cases hr : r ∈ Set.Ioo u (4 * u)
    · simp only [g, Set.indicator_of_mem hr]
      obtain ⟨h1, h2⟩ := hr
      have hr0 : 0 < r := by linarith
      have hphi0 : 0 ≤ phi r := by unfold phi; positivity
      have heta0 : 0 ≤ etaTwo (u / r) := eta2_nonneg _
      have heta3 : etaTwo (u / r) ≤ 3 := eta2_le _
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg heta0,
        abs_of_nonneg hphi0, abs_of_pos hr0, div_le_iff₀ hr0]
      calc etaTwo (u / r) * phi r
          ≤ 3 * (r ^ 2 * Real.exp (-(r ^ 2) / 2)) := by
            rw [phi]
            exact mul_le_mul heta3 (le_refl _) hphi0 (by norm_num)
        _ ≤ 3 * (r ^ 2 * Real.exp (-(u ^ 2) / 2)) := by
            have hsq : u ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hu h1.le 2
            have hexp : Real.exp (-(r ^ 2) / 2) ≤ Real.exp (-(u ^ 2) / 2) := by
              rw [Real.exp_le_exp]; nlinarith
            have := mul_le_mul_of_nonneg_left hexp (sq_nonneg r)
            nlinarith [this]
        _ ≤ 3 * ((4 * u) * r * Real.exp (-(u ^ 2) / 2)) := by
            have hr2 : r ^ 2 ≤ (4 * u) * r := by nlinarith [h2.le, hr0.le, sq_nonneg r]
            have := mul_le_mul_of_nonneg_right hr2 (Real.exp_pos (-(u ^ 2) / 2)).le
            nlinarith [this]
        _ = (12 * u * Real.exp (-(u ^ 2) / 2)) * r := by ring
    · have hzero : etaTwo (u / r) = 0 := by
        apply eta2_eq_zero
        intro hin
        obtain ⟨hlo, hhi⟩ := hin
        have hrpos : 0 < r := by
          by_contra h
          push Not at h
          have hnonpos : u / r ≤ 0 := by
            rcases lt_or_eq_of_le h with h' | h'
            · exact div_nonpos_of_nonneg_of_nonpos hu h'.le
            · subst h'; simp
          linarith
        have h1 : u < r := by
          have := (div_lt_iff₀ hrpos).1 hhi
          simpa using this
        have h2 : r < 4 * u := by
          have := (lt_div_iff₀ hrpos).1 hlo
          nlinarith
        exact hr (Set.mem_Ioo.2 ⟨h1, h2⟩)
      rw [hzero, zero_mul, zero_div, norm_zero]
      exact Set.indicator_nonneg
        (fun _ _ => mul_nonneg (mul_nonneg (by norm_num) hu) (Real.exp_pos _).le) r
  have := norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ioi 0)) hgint.integrableOn
    (Filter.Eventually.of_forall hbound)
  rw [Real.norm_eq_abs] at this
  refine (this.trans (setIntegral_le_integral hgint
    (Filter.Eventually.of_forall fun r => Set.indicator_nonneg
      (fun _ _ => mul_nonneg (mul_nonneg (by norm_num) hu) (Real.exp_pos _).le) r))).trans ?_
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  nlinarith [show (0:ℝ) ≤ u ^ 2 * Real.exp (-(u ^ 2) / 2) by positivity]

/-! ## Supremum bound `|η| ≤ 6.2` -/

/-- `∫_0^∞ w e^{-w²/2} dw = 1`. -/
theorem integral_w_exp_neg_sq_half :
    ∫ w in Set.Ioi (0:ℝ), w * Real.exp (-(1/2) * w ^ 2) = 1 := by
  have hderiv : ∀ x ∈ Set.Ici (0:ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-(1/2) * x ^ 2))
        (x * Real.exp (-(1/2) * x ^ 2)) x := by
    intro x _
    have hbase : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h1 : HasDerivAt (fun x : ℝ => -(1/2 : ℝ) * x ^ 2) (-x) x := by
      have := hbase.const_mul (-(1/2 : ℝ))
      have hd : -(1/2 : ℝ) * (2 * x) = -x := by ring
      rw [hd] at this
      exact this
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(1/2) * x ^ 2))
        (Real.exp (-(1/2) * x ^ 2) * (-x)) x := h1.exp
    have h3 : HasDerivAt (fun x : ℝ => -Real.exp (-(1/2) * x ^ 2))
        (-(Real.exp (-(1/2) * x ^ 2) * (-x))) x := h2.neg
    have hd3 : -(Real.exp (-(1/2) * x ^ 2) * (-x)) = x * Real.exp (-(1/2) * x ^ 2) := by ring
    rw [hd3] at h3
    exact h3
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-(1/2) * x ^ 2)) (Set.Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)).integrableOn
  have hlim : Tendsto (fun x : ℝ => -Real.exp (-(1/2) * x ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.exp (-(1/2) * x ^ 2)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
      have hc : Tendsto (fun x : ℝ => -(1/2 : ℝ) * x ^ 2) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (f := fun x : ℝ => x ^ 2) (l := atTop)
          (r := -(1/2)) (show -(1/2 : ℝ) < 0 by norm_num) hpow
      exact Real.tendsto_exp_atBot.comp hc
    simpa using h0.neg
  have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa using this

theorem abs_etaU_le_const (u : ℝ) : |etaU u| ≤ 6.2 := by
  have hInt : etaU u = ∫ w in Set.Ioi (0:ℝ), etaTwo (u / w) * phi w / w := rfl
  rw [hInt, ← Real.norm_eq_abs]
  have hbound : ∀ᵐ w ∂(volume.restrict (Set.Ioi (0:ℝ))),
      ‖etaTwo (u / w) * phi w / w‖ ≤ 3 * (w * Real.exp (-(1/2) * w ^ 2)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun w hw => ?_)
    have hw0 : 0 < w := hw
    have harg : -(w ^ 2) / 2 = -(1/2 : ℝ) * w ^ 2 := by ring
    have hphi' : phi w = w ^ 2 * Real.exp (-(1/2) * w ^ 2) := by
      unfold phi; rw [harg]
    have hphi : phi w / w = w * Real.exp (-(1/2) * w ^ 2) := by
      rw [hphi', div_eq_iff hw0.ne']; ring
    have he3 : etaTwo (u / w) ≤ 3 := eta2_le _
    have hnn : 0 ≤ etaTwo (u / w) * phi w / w := by
      have hphi0 : 0 ≤ phi w := by unfold phi; positivity
      exact div_nonneg (mul_nonneg (eta2_nonneg _) hphi0) hw0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc etaTwo (u / w) * phi w / w
        = etaTwo (u / w) * (phi w / w) := by ring
      _ = etaTwo (u / w) * (w * Real.exp (-(1/2) * w ^ 2)) := by rw [hphi]
      _ ≤ 3 * (w * Real.exp (-(1/2) * w ^ 2)) :=
          mul_le_mul_of_nonneg_right he3 (by positivity)
  have hgint : IntegrableOn (fun w : ℝ => 3 * (w * Real.exp (-(1/2) * w ^ 2)))
      (Set.Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)).integrableOn.const_mul 3
  have h := norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ioi 0)) hgint hbound
  rw [Real.norm_eq_abs] at h
  calc |∫ w in Set.Ioi (0:ℝ), etaTwo (u / w) * phi w / w|
      ≤ ∫ w in Set.Ioi (0:ℝ), 3 * (w * Real.exp (-(1/2) * w ^ 2)) := h
    _ = 3 * ∫ w in Set.Ioi (0:ℝ), w * Real.exp (-(1/2) * w ^ 2) := by
        rw [integral_const_mul]
    _ = 3 * 1 := by rw [integral_w_exp_neg_sq_half]
    _ ≤ 6.2 := by norm_num

/-! ## A polynomial-times-exponential bound -/

/-- `t³ e^{-t/2} ≤ 384 e^{-t/4}`. -/
theorem cube_mul_exp_le (t : ℝ) (ht : 0 ≤ t) :
    t ^ 3 * Real.exp (-t / 2) ≤ 384 * Real.exp (-t / 4) := by
  have h := Real.pow_div_factorial_le_exp (x := t / 4) (by positivity) 3
  norm_num [Nat.factorial] at h
  have e1 : Real.exp (-t / 4) = Real.exp (t / 4) * Real.exp (-t / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1]
  have := Real.exp_pos (-t / 2)
  nlinarith

/-! ## The non-coprime contribution -/

theorem sum_noncoprime_aux {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q K : ℕ} (hq : 1 ≤ q)
    (hK : y ^ 2 ≤ 2 ^ K) :
    ∑' n, ‖((Λ n * etaU (n / y) : ℝ) : ℂ) -
      coprimePart q (fun n => ((Λ n * etaU (n / y) : ℝ) : ℂ)) n‖
      ≤ 6.2 * K * Real.log q + 1 := by
  have hy0 : 0 < y := by linarith
  set c : ℕ → ℂ := fun n => ((Λ n * etaU (n / y) : ℝ) : ℂ)
  set g : ℕ → ℝ := fun n => ‖c n - coprimePart q c n‖ with hg
  set g₁ : ℕ → ℝ := fun n => if n ∈ (q ^ K).divisors then 6.2 * Λ n else 0
  set g₂ : ℕ → ℝ := fun n => 55296 / y ^ 2 * Real.exp (-(n : ℝ) / 4)
  have hgeom : Summable fun n : ℕ => Real.exp (-(n : ℝ) / 4) := by
    have h := (Real.summable_pow_mul_exp_neg_nat_mul 0 (show (0:ℝ) < 1 / 4 by norm_num))
    refine h.congr fun n => ?_
    simp only [pow_zero, one_mul]; ring_nf
  have hs₁ : Summable g₁ := by
    refine summable_of_ne_finset_zero (s := (q ^ K).divisors) ?_
    intro n hn
    simp only [g₁]
    rw [if_neg hn]
  have hs₂ : Summable g₂ := hgeom.mul_left _
  have hpt : ∀ n, g n ≤ g₁ n + g₂ n := by
    intro n
    have hg2 : 0 ≤ g₂ n := by simp only [g₂]; positivity
    have hg1 : 0 ≤ g₁ n := by
      simp only [g₁]; split_ifs
      · exact mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    by_cases hc : Nat.Coprime n q
    · have : g n = 0 := by
        simp only [hg, c, coprimePart]
        rw [if_pos hc, sub_self, norm_zero]
      rw [this]; linarith
    have hgn : g n = Λ n * |etaU (n / y)| := by
      simp only [hg, c, coprimePart, if_neg hc, sub_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [hgn]
    by_cases hΛ : Λ n = 0
    · rw [hΛ, zero_mul]; linarith
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hΛ
      · exact h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    by_cases hny : (n : ℝ) ≤ y ^ 2
    · obtain ⟨p, k, hp, hk, rfl⟩ :=
        (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
      have hpq : p ∣ q := by
        by_contra h
        exact hc (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
      have hkK : k ≤ K := by
        have h1 : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num)
          (by exact_mod_cast hp.two_le) k
        have h2 : (2 : ℝ) ^ k ≤ 2 ^ K := by push_cast at hny; linarith
        exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 h2
      have hdvd : p ^ k ∣ q ^ K := (pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q hkK)
      have hmem : p ^ k ∈ (q ^ K).divisors :=
        Nat.mem_divisors.2 ⟨hdvd, pow_ne_zero _ (by omega)⟩
      have hg1eq : g₁ (p ^ k) = 6.2 * Λ (p ^ k) := by
        simp only [g₁]; rw [if_pos hmem]
      rw [hg1eq]
      have hconst := abs_etaU_le_const (((p ^ k : ℕ) : ℝ) / y)
      nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := p ^ k), hg2]
    · push Not at hny
      have hu : 0 < (n : ℝ) / y := by positivity
      have h1 := abs_etaU_le hu.le
      have hsq : (n : ℝ) ≤ ((n : ℝ) / y) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
      have h2 : Real.exp (-((n : ℝ) / y) ^ 2 / 2) ≤ Real.exp (-(n : ℝ) / 2) :=
        Real.exp_le_exp.2 (by linarith)
      have hΛn : Λ n ≤ n := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self hn0.le)
      have h3 := cube_mul_exp_le n hn0.le
      calc Λ n * |etaU (n / y)|
          ≤ n * (144 * ((n : ℝ) / y) ^ 2 * Real.exp (-(n : ℝ) / 2)) := by
            refine mul_le_mul hΛn (h1.trans ?_) (abs_nonneg _) hn0.le
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 144 / y ^ 2 * ((n : ℝ) ^ 3 * Real.exp (-(n : ℝ) / 2)) := by field_simp
        _ ≤ 144 / y ^ 2 * (384 * Real.exp (-(n : ℝ) / 4)) := by gcongr
        _ = g₂ n := by simp only [g₂]; ring
        _ ≤ g₁ n + g₂ n := by linarith
  have hs : Summable g := (hs₁.add hs₂).of_nonneg_of_le (fun n => norm_nonneg _) hpt
  calc ∑' n, g n ≤ ∑' n, (g₁ n + g₂ n) := Summable.tsum_le_tsum hpt hs (hs₁.add hs₂)
    _ = ∑' n, g₁ n + ∑' n, g₂ n := hs₁.tsum_add hs₂
    _ ≤ 6.2 * K * Real.log q + 1 := by
        have e1 : ∑' n, g₁ n = 6.2 * (K * Real.log q) := by
          rw [tsum_eq_sum (s := (q ^ K).divisors) (fun n hn => by
            simp only [g₁]; rw [if_neg hn])]
          rw [Finset.sum_congr rfl (g := fun n => 6.2 * Λ n) (fun n hn => by
            simp only [g₁]; rw [if_pos hn]),
            ← Finset.mul_sum,
            ArithmeticFunction.vonMangoldt_sum]
          push_cast; rw [Real.log_pow]
        have e2 : ∑' n, g₂ n ≤ 1 := by
          simp only [g₂]
          rw [tsum_mul_left]
          have hsum : ∑' n : ℕ, Real.exp (-(n : ℝ) / 4) ≤ 5 := by
            have h := tsum_geometric_of_lt_one (r := Real.exp (-1 / 4)) (Real.exp_pos _).le
              (Real.exp_lt_one_iff.2 (by norm_num))
            have e : ∀ n : ℕ, Real.exp (-(n : ℝ) / 4) = Real.exp (-1 / 4) ^ n := fun n => by
              rw [← Real.exp_nat_mul]; ring_nf
            simp_rw [e, h]
            have : Real.exp (-1 / 4) ≤ 0.8 := by
              have := Real.add_one_le_exp (1 / 4)
              have h2 : Real.exp (-1 / 4) = (Real.exp (1 / 4))⁻¹ := by
                rw [← Real.exp_neg]; ring_nf
              rw [h2]
              rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          have hy2 : (1e50 : ℝ) ≤ y ^ 2 := by nlinarith
          have hle : 55296 / y ^ 2 ≤ 55296 / 1e50 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy2
          have h0 : 0 ≤ ∑' n : ℕ, Real.exp (-(n : ℝ) / 4) :=
            tsum_nonneg fun n => (Real.exp_pos _).le
          nlinarith
        linarith

end Helfgott

open Helfgott in
/-- **Non-coprime contribution to the base gap.** -/
theorem solution {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q K : ℕ} (hq : 1 ≤ q)
    (hK : y ^ 2 ≤ 2 ^ K) :
    ∑' n, ‖((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ) -
      coprimePart q (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ)) n‖
      ≤ 6.2 * K * Real.log q + 1 :=
  sum_noncoprime_aux hy hq hK
