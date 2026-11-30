-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.low_frequency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:27:43.01446+00:00
-- url     : https://prove2.me/submissions/1fea4ad2-551a-4371-b834-6d2a37762bdd

import Mathlib
import Definitions.hex_a3.hex_d2.Def_BrickworkPorterThomas_Convergence_Densities
open MeasureTheory BrickworkPorterThomas.Convergence Finset
namespace BPTLowFreq
noncomputable def S (n : ℕ) (u : ℝ) : ℂ := ∑ j ∈ range n, ((u : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)
noncomputable def R (n : ℕ) (u : ℝ) : ℂ := Complex.exp ((u : ℂ) * Complex.I) - S n u
lemma hasDerivAt_S (n : ℕ) (u : ℝ) : HasDerivAt (S (n + 1)) (Complex.I * S n u) u := by
  have hterm : ∀ j : ℕ, HasDerivAt (fun u : ℝ => ((u : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
      ((j : ℂ) * ((u : ℂ) * Complex.I) ^ (j - 1) * Complex.I / (j.factorial : ℂ)) u := by
    intro j
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I
    exact (h1.pow j).div_const (j.factorial : ℂ)
  have hsum : HasDerivAt (fun v : ℝ => ∑ j ∈ range (n + 1), ((v : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
      (∑ j ∈ range (n + 1), (j : ℂ) * ((u : ℂ) * Complex.I) ^ (j - 1) * Complex.I / (j.factorial : ℂ)) u := by
    exact HasDerivAt.fun_sum (u := range (n + 1)) (fun j _ => hterm j)
  unfold S
  refine hsum.congr_deriv ?_
  · symm
    rw [sum_range_succ', mul_sum]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    have : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    field_simp
lemma hasDerivAt_R (n : ℕ) (u : ℝ) : HasDerivAt (R (n + 1)) (Complex.I * R n u) u := by
  have he : HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I))
      (Complex.exp ((u : ℂ) * Complex.I) * Complex.I) u := by
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I
    exact (Complex.hasDerivAt_exp _).comp u h1 |>.congr_deriv (by ring)
  have h := he.sub (hasDerivAt_S n u)
  exact h.congr_deriv (by unfold R; ring)
lemma R_succ_zero (n : ℕ) : R (n + 1) 0 = 0 := by
  unfold R S
  rw [sum_range_succ']
  simp
lemma R_cont (n : ℕ) : Continuous (R n) := by
  unfold R S; fun_prop
lemma norm_R_nonneg_arg (n : ℕ) : ∀ y : ℝ, 0 ≤ y → ‖R n y‖ ≤ y ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero =>
    intro y _
    simp [R, S, Complex.norm_exp_ofReal_mul_I]
  | succ n ih =>
    intro y hy
    have hFTC : R (n + 1) y - R (n + 1) 0 = ∫ u in (0 : ℝ)..y, Complex.I * R n u := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_R n u) ?_).symm
      exact (continuous_const.mul (R_cont n)).intervalIntegrable _ _
    rw [R_succ_zero, sub_zero] at hFTC
    rw [hFTC]
    calc ‖∫ u in (0 : ℝ)..y, Complex.I * R n u‖
        ≤ ∫ u in (0 : ℝ)..y, u ^ n / (n.factorial : ℝ) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hy
            (Filter.Eventually.of_forall fun u hu => ?_)
            ((by fun_prop : Continuous fun u : ℝ => u ^ n / (n.factorial : ℝ)).intervalIntegrable _ _)
          rw [norm_mul, Complex.norm_I, one_mul]
          exact ih u hu.1.le
      _ = y ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
          push_cast
          have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
          field_simp
          ring
lemma R_neg (n : ℕ) (y : ℝ) : R n (-y) = (starRingEnd ℂ) (R n y) := by
  unfold R S
  rw [map_sub, map_sum, ← Complex.exp_conj]
  congr 1
  · congr 1; simp
  · refine sum_congr rfl fun j _ => ?_
    rw [map_div₀, map_pow, map_natCast]
    congr 2; simp
lemma norm_R (n : ℕ) (y : ℝ) : ‖R n y‖ ≤ |y| ^ n / (n.factorial : ℝ) := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; exact norm_R_nonneg_arg n y hy
  · have := norm_R_nonneg_arg n (-y) (by linarith)
    rw [R_neg, Complex.norm_conj] at this
    rw [abs_of_nonpos hy]; exact this
lemma int_mul (f : ℝ → ℝ) (hf : Integrable f) (hs : SupportedInUnit f) (h : ℝ → ℂ)
    (hm : AEStronglyMeasurable h volume) (C : ℝ) (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖h x‖ ≤ C) :
    Integrable (fun x => (f x : ℂ) * h x) := by
  have heq : (fun x => (f x : ℂ) * h x) =
      fun x => (Set.Icc (0 : ℝ) 1).indicator h x * (f x : ℂ) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [Set.indicator_of_mem hx, mul_comm]
    · simp [Set.indicator_of_notMem hx, hs x hx]
  rw [heq]
  refine Integrable.bdd_mul (c := max C 0) hf.ofReal (hm.indicator measurableSet_Icc) ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx]; exact (hC x hx).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact le_max_right _ _
lemma int_pow (f : ℝ → ℝ) (hf : Integrable f) (hs : SupportedInUnit f) (m : ℕ) :
    Integrable (fun x => x ^ m * f x) := by
  have heq : (fun x => x ^ m * f x) =
      fun x => (Set.Icc (0 : ℝ) 1).indicator (fun x => x ^ m) x * f x := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hs x hx]
  rw [heq]
  refine Integrable.bdd_mul (c := 1) hf
    ((by fun_prop : Measurable fun x : ℝ => x ^ m).indicator measurableSet_Icc).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
    exact pow_le_one₀ hx.1 hx.2
  · rw [Set.indicator_of_notMem hx, norm_zero]; norm_num
end BPTLowFreq
open BPTLowFreq in
theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ (f g : ℝ → ℝ) (k : ℕ) (d ε : ℝ),
      IsDensity f → IsDensity g → SupportedInUnit f → SupportedInUnit g → 1 ≤ k →
      (∀ j ≤ k, |moment f j - moment g j| ≤ ε) →
      (∀ j ≤ k, moment f j ≤ (j.factorial : ℝ) / d ^ j) →
      0 < ε → ε ≤ (d ^ k)⁻¹ → 4 * (k : ℝ) ≤ d →
      ∫⁻ t in Set.Icc (-(d / 2)) (d / 2), ‖charDensity f t - charDensity g t‖ₑ ^ 2 ≤
        ENNReal.ofReal (C * d / (k * 2 ^ (2 * k))) := by
  refine ⟨11, by norm_num, ?_⟩
  intro f g k d ε hf hg hsf hsg hk hmom hmf hε hεd hdk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd4 : (4 : ℝ) ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  have hfg : Integrable (fun x => f x - g x) := hf.2.2.1.sub hg.2.2.1
  have hsfg : SupportedInUnit (fun x => f x - g x) := fun x hx => by simp [hsf x hx, hsg x hx]
  set a : ℝ := ((2 : ℝ) ^ k)⁻¹ / k with ha
  have hpt : ∀ t : ℝ, |t| ≤ d / 2 →
      ‖charDensity f t - charDensity g t‖ ≤ a + 3 * |t| ^ k / d ^ k := by
    intro t ht
    have hint1 : ∀ h : ℝ → ℝ, Integrable h →
        Integrable (fun x => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) * (h x : ℂ)) := by
      intro h hh
      refine Integrable.bdd_mul (c := 1) hh.ofReal (by fun_prop) ?_
      exact Filter.Eventually.of_forall fun x => by rw [Complex.norm_exp_ofReal_mul_I]
    have hdiff : charDensity f t - charDensity g t =
        ∫ x, ((f x - g x : ℝ) : ℂ) * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by
      unfold charDensity
      rw [← integral_sub (hint1 f hf.2.2.1) (hint1 g hg.2.2.1)]
      congr 1; funext x; push_cast; ring
    have hsplit : ∀ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) = S k (t * x) + R k (t * x) := by
      intro x; unfold R; ring
    have hSc : Continuous fun x : ℝ => S k (t * x) := by unfold S; fun_prop
    have hRc : Continuous fun x : ℝ => R k (t * x) := (R_cont k).comp (by fun_prop)
    obtain ⟨CS, hCS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hSc.continuousOn
    obtain ⟨CR, hCR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hRc.continuousOn
    have hiS := int_mul _ hfg hsfg _ hSc.aestronglyMeasurable CS hCS
    have hiR := int_mul _ hfg hsfg _ hRc.aestronglyMeasurable CR hCR
    have hsplit2 : ∫ x, ((f x - g x : ℝ) : ℂ) * Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) =
        (∫ x, ((f x - g x : ℝ) : ℂ) * S k (t * x)) + ∫ x, ((f x - g x : ℝ) : ℂ) * R k (t * x) := by
      rw [← integral_add hiS hiR]; congr 1; funext x; rw [hsplit]; ring
    have hpoly : ∫ x, ((f x - g x : ℝ) : ℂ) * S k (t * x) =
        ∑ j ∈ range k, (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
          ((moment f j - moment g j : ℝ) : ℂ) := by
      have heq : (fun x => ((f x - g x : ℝ) : ℂ) * S k (t * x)) = fun x => ∑ j ∈ range k,
          (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) * (((x ^ j * f x - x ^ j * g x : ℝ)) : ℂ) := by
        funext x; simp only [S, mul_sum]; refine sum_congr rfl fun j _ => ?_
        push_cast; ring
      rw [heq, integral_finset_sum]
      · refine sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_complex_ofReal, integral_sub (int_pow f hf.2.2.1 hsf j)
          (int_pow g hg.2.2.1 hsg j)]
        rfl
      · intro j _
        exact (((int_pow f hf.2.2.1 hsf j).sub (int_pow g hg.2.2.1 hsg j)).ofReal).const_mul _
    have hT1 : ‖∫ x, ((f x - g x : ℝ) : ℂ) * S k (t * x)‖ ≤ a := by
      rw [hpoly]
      have hterm : ∀ j ∈ range k, ‖(((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
          ((moment f j - moment g j : ℝ) : ℂ)‖ ≤
            ((2 : ℝ) ^ k)⁻¹ / (2 * k) * (1 / 2 : ℝ) ^ (k - 1 - j) := by
        intro j hj
        have hjk : j < k := by simpa using hj
        rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 := hmom j hjk.le
        have hfac : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
        obtain ⟨i, hi⟩ : ∃ i, k = j + 1 + i := ⟨k - 1 - j, by omega⟩
        have hki : k - 1 - j = i := by omega
        rw [hki]
        have hεd' : ε ≤ (d ^ (j + 1 + i))⁻¹ := by rw [← hi]; exact hεd
        have hkey : |t| ^ j * ε ≤ ((2 : ℝ) ^ (j + 1 + i))⁻¹ / (2 * k) * (1 / 2 : ℝ) ^ i := by
          calc |t| ^ j * ε ≤ (d / 2) ^ j * (d ^ (j + 1 + i))⁻¹ :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht j) hεd' hε.le (by positivity)
            _ = ((2 : ℝ) ^ j)⁻¹ * (d * d ^ i)⁻¹ := by
                rw [pow_add, pow_add, div_pow]; field_simp
            _ ≤ ((2 : ℝ) ^ j)⁻¹ * (4 * (k : ℝ) * 4 ^ i)⁻¹ := by
                gcongr
            _ = ((2 : ℝ) ^ (j + 1 + i))⁻¹ / (2 * k) * (1 / 2 : ℝ) ^ i := by
                rw [show (4 : ℝ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num]
                rw [pow_add, pow_add, one_div_pow]; field_simp; norm_num
        rw [← hi] at hkey
        calc |t| ^ j / (j.factorial : ℝ) * |moment f j - moment g j|
            ≤ |t| ^ j / 1 * ε := by
              apply mul_le_mul _ h1 (abs_nonneg _) (by positivity)
              exact div_le_div_of_nonneg_left (by positivity) one_pos hfac
          _ = |t| ^ j * ε := by ring
          _ ≤ _ := hkey
      calc _ ≤ _ := norm_sum_le _ _
        _ ≤ _ := sum_le_sum hterm
        _ = ((2 : ℝ) ^ k)⁻¹ / (2 * k) * ∑ j ∈ range k, (1 / 2 : ℝ) ^ (k - 1 - j) := by
            rw [mul_sum]
        _ = ((2 : ℝ) ^ k)⁻¹ / (2 * k) * ∑ j ∈ range k, (1 / 2 : ℝ) ^ j := by
            congr 1
            exact sum_range_reflect (fun j => (1 / 2 : ℝ) ^ j) k
        _ ≤ ((2 : ℝ) ^ k)⁻¹ / (2 * k) * 2 :=
            mul_le_mul_of_nonneg_left (sum_geometric_two_le k) (by positivity)
        _ = a := by rw [ha]; field_simp
    have hT2 : ‖∫ x, ((f x - g x : ℝ) : ℂ) * R k (t * x)‖ ≤ 3 * |t| ^ k / d ^ k := by
      have hbint : Integrable (fun x => |t| ^ k / (k.factorial : ℝ) * (x ^ k * f x + x ^ k * g x)) :=
        ((int_pow f hf.2.2.1 hsf k).add (int_pow g hg.2.2.1 hsg k)).const_mul _
      refine (norm_integral_le_of_norm_le hbint (Filter.Eventually.of_forall fun x => ?_)).trans ?_
      · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · rw [norm_mul]
          have hDx : ‖((f x - g x : ℝ) : ℂ)‖ ≤ f x + g x := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
            constructor <;> linarith [hf.2.1 x, hg.2.1 x]
          have hRx : ‖R k (t * x)‖ ≤ |t| ^ k / (k.factorial : ℝ) * x ^ k := by
            refine (norm_R k (t * x)).trans (le_of_eq ?_)
            rw [abs_mul, abs_of_nonneg hx.1, mul_pow]; ring
          calc _ ≤ (f x + g x) * (|t| ^ k / (k.factorial : ℝ) * x ^ k) :=
                mul_le_mul hDx hRx (norm_nonneg _) (by linarith [hf.2.1 x, hg.2.1 x])
            _ = _ := by ring
        · simp [hsf x hx, hsg x hx]
      · rw [integral_const_mul, integral_add (int_pow f hf.2.2.1 hsf k) (int_pow g hg.2.2.1 hsg k)]
        change |t| ^ k / (k.factorial : ℝ) * (moment f k + moment g k) ≤ _
        have hmf' := hmf k le_rfl
        have hmg : moment g k ≤ moment f k + ε := by
          have := hmom k le_rfl; rw [abs_le] at this; linarith
        have hfac : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hdk : 0 < d ^ k := by positivity
        have hsum : moment f k + moment g k ≤ 3 * (k.factorial : ℝ) / d ^ k := by
          have h3 : ε ≤ (k.factorial : ℝ) / d ^ k := hεd.trans (by rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hdk])
          have : 3 * (k.factorial : ℝ) / d ^ k = 2 * ((k.factorial : ℝ) / d ^ k) + (k.factorial : ℝ) / d ^ k := by ring
          linarith
        calc |t| ^ k / (k.factorial : ℝ) * (moment f k + moment g k)
            ≤ |t| ^ k / (k.factorial : ℝ) * (3 * (k.factorial : ℝ) / d ^ k) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 3 * |t| ^ k / d ^ k := by field_simp
    rw [hdiff, hsplit2]
    exact (norm_add_le _ _).trans (add_le_add hT1 hT2)
  set B : ℝ → ℝ := fun t => 2 * a ^ 2 + 18 * (t ^ (2 * k) / d ^ (2 * k)) with hB
  have hBc : Continuous B := by fun_prop
  have hle : ∀ t ∈ Set.Icc (-(d / 2)) (d / 2),
      ‖charDensity f t - charDensity g t‖ₑ ^ 2 ≤ ENNReal.ofReal (B t) := by
    intro t ht
    have hta : |t| ≤ d / 2 := abs_le.mpr ⟨ht.1, ht.2⟩
    have h1 := hpt t hta
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ 3 * |t| ^ k / d ^ k := by positivity
    have hsq : (3 * |t| ^ k / d ^ k) ^ 2 = 9 * (t ^ (2 * k) / d ^ (2 * k)) := by
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, pow_mul', sq_abs, ← pow_mul]; ring_nf
    calc ‖charDensity f t - charDensity g t‖ ^ 2 ≤ (a + 3 * |t| ^ k / d ^ k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 2 * a ^ 2 + 2 * (3 * |t| ^ k / d ^ k) ^ 2 := by
          nlinarith [sq_nonneg (a - 3 * |t| ^ k / d ^ k)]
      _ = B t := by rw [hsq, hB]; ring
  calc ∫⁻ t in Set.Icc (-(d / 2)) (d / 2), ‖charDensity f t - charDensity g t‖ₑ ^ 2
      ≤ ∫⁻ t in Set.Icc (-(d / 2)) (d / 2), ENNReal.ofReal (B t) :=
        setLIntegral_mono (by fun_prop) hle
    _ = ENNReal.ofReal (∫ t in Set.Icc (-(d / 2)) (d / 2), B t) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hBc.integrableOn_Icc)
          (Filter.Eventually.of_forall fun t => by simp only [hB]; rw [pow_mul]; positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h4 : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
        have hI : ∫ t in Set.Icc (-(d / 2)) (d / 2), B t =
            2 * a ^ 2 * d + 36 / (2 * k + 1) * ((d / 2) ^ (2 * k + 1) / d ^ (2 * k)) := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
          simp only [hB]
          rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x : ℝ => 2 * a ^ 2).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun x : ℝ => 18 * (x ^ (2 * k) / d ^ (2 * k))).intervalIntegrable _ _),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_div, integral_pow]
          have hodd : (-(d / 2)) ^ (2 * k + 1) = -((d / 2) ^ (2 * k + 1)) := by
            rw [neg_pow, pow_succ, pow_mul]; norm_num
          rw [hodd, smul_eq_mul]
          push_cast
          field_simp
          ring
        have hA2 : a ^ 2 = ((4 : ℝ) ^ k)⁻¹ / (k : ℝ) ^ 2 := by
          rw [ha, div_pow, inv_pow, ← pow_mul, mul_comm k 2, h4]
        have hDd : (d / 2) ^ (2 * k + 1) / d ^ (2 * k) = d / 2 * ((4 : ℝ) ^ k)⁻¹ := by
          have : (d / 2) ^ (2 * k + 1) = d ^ (2 * k) * (d / 2 * ((4 : ℝ) ^ k)⁻¹) := by
            rw [pow_succ, div_pow, h4]; field_simp
          rw [this, mul_div_cancel_left₀ _ (pow_ne_zero _ hd0.ne')]
        rw [hI, hDd, hA2, h4]
        have hk0 : (0 : ℝ) < k := by linarith
        have hu : (0 : ℝ) < ((4 : ℝ) ^ k)⁻¹ := by positivity
        have key : 2 / (k : ℝ) ^ 2 + 18 / (2 * k + 1) ≤ 11 / k := by
          rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hk0]
          nlinarith
        calc 2 * (((4 : ℝ) ^ k)⁻¹ / (k : ℝ) ^ 2) * d + 36 / (2 * k + 1) * (d / 2 * ((4 : ℝ) ^ k)⁻¹)
            = d * ((4 : ℝ) ^ k)⁻¹ * (2 / (k : ℝ) ^ 2 + 18 / (2 * k + 1)) := by ring
          _ ≤ d * ((4 : ℝ) ^ k)⁻¹ * (11 / k) := mul_le_mul_of_nonneg_left key (by positivity)
          _ = 11 * d / (k * 4 ^ k) := by field_simp
