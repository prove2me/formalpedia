-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_ge3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:44:36.648855+00:00
-- url     : https://prove2.me/submissions/af0e84d1-70bb-487b-b6a8-d6114fb98943
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_63.hex_5a.Thm_OfflineStochMatch_Attenuation_side_lc_ge3_n34_pf
import Theorems.hex_3c.hex_91.Thm_OfflineStochMatch_Attenuation_side_lc_ge5

namespace OfflineStochMatch.Attenuation.PFAux

/-- Sharp third-order bound: `-log(1-x) ≤ x + x²/2 + x³/(3(1-x))` for `0 ≤ x < 1`. -/
lemma neg_log_le_lam (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    -Real.log (1 - x) ≤ x + x ^ 2 / 2 + x ^ 3 / (3 * (1 - x)) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  have hs2 := (hasSum_nat_add_iff' 2).mpr hs
  have hg : HasSum (fun n : ℕ => x ^ 3 / 3 * x ^ n) (x ^ 3 / 3 * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one h0 h1).mul_left _
  have hle := hasSum_le (fun n => ?_) hs2 hg
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hle
    have h1x : (0 : ℝ) < 1 - x := by linarith
    have : x ^ 3 / 3 * (1 - x)⁻¹ = x ^ 3 / (3 * (1 - x)) := by field_simp
    norm_num at hle
    linarith
  · have hxn : 0 ≤ x ^ (n + 2 + 1) := pow_nonneg h0 _
    have : x ^ 3 / 3 * x ^ n = x ^ (n + 2 + 1) / 3 := by ring
    rw [this]
    apply div_le_div_of_nonneg_left hxn (by norm_num)
    push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- `exp(-λ(x)) ≤ 1 - x` for `0 ≤ x < 1`, `λ(x) = x + x²/2 + x³/(3(1-x))`. -/
lemma exp_neg_lam_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.exp (-(x + x ^ 2 / 2 + x ^ 3 / (3 * (1 - x)))) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  calc Real.exp (-(x + x ^ 2 / 2 + x ^ 3 / (3 * (1 - x))))
      ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.2 (by linarith [neg_log_le_lam x h0 h1])
    _ = 1 - x := Real.exp_log hpos

/-- Truncated elementary symmetric sum `Σ_{F ⊆ E, |F| < k} Π_F w`. -/
noncomputable def T {ι : Type} (k : ℕ) (E : Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ F ∈ E.powerset.filter (fun F => F.card < k), ∏ g ∈ F, w g

lemma T_insert {ι : Type} [DecidableEq ι] (k : ℕ) (E : Finset ι) (w : ι → ℝ) (x : ι)
    (hx : x ∉ E) : T (k + 1) (insert x E) w = T (k + 1) E w + w x * T k E w := by
  unfold T
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_powerset_insert hx,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have hxt : x ∉ t := fun h => hx (Finset.mem_powerset.1 ht h)
  rw [Finset.card_insert_of_notMem hxt, Finset.prod_insert hxt]
  by_cases h : t.card < k
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, mul_zero]

lemma T_zero {ι : Type} (E : Finset ι) (w : ι → ℝ) : T 0 E w = 0 := by
  unfold T; simp

lemma T_one {ι : Type} [DecidableEq ι] (E : Finset ι) (w : ι → ℝ) : T 1 E w = 1 := by
  induction E using Finset.induction_on with
  | empty => unfold T; simp [Finset.filter_singleton]
  | insert x E hx ih => rw [T_insert 0 E w x hx, ih, T_zero]; ring

lemma T_two {ι : Type} [DecidableEq ι] (E : Finset ι) (w : ι → ℝ) :
    T 2 E w = 1 + ∑ g ∈ E, w g := by
  induction E using Finset.induction_on with
  | empty => unfold T; simp [Finset.filter_singleton]
  | insert x E hx ih => rw [T_insert 1 E w x hx, ih, T_one, Finset.sum_insert hx]; ring

lemma T_three {ι : Type} [DecidableEq ι] (E : Finset ι) (w : ι → ℝ) :
    T 3 E w = 1 + ∑ g ∈ E, w g + ((∑ g ∈ E, w g) ^ 2 - ∑ g ∈ E, w g ^ 2) / 2 := by
  induction E using Finset.induction_on with
  | empty => unfold T; simp [Finset.filter_singleton]
  | insert x E hx ih =>
    rw [T_insert 2 E w x hx, ih, T_two, Finset.sum_insert hx, Finset.sum_insert hx]; ring

lemma T_n34 {ι : Type} [DecidableEq ι] (n : ℕ) (hn : 3 ≤ n) (hn4 : n ≤ 4)
    (E : Finset ι) (w : ι → ℝ) :
    T (n - 1) E w = 1 + ∑ g ∈ E, w g +
      (if n = 4 then ((∑ g ∈ E, w g) ^ 2 - ∑ g ∈ E, w g ^ 2) / 2 else 0) := by
  interval_cases n
  · simp [T_two]
  · simp [T_three]

/-- Termwise product-free bound: replacing each "none" factor `1 - x_g` by `exp(-l_g)`. -/
lemma pf_le {ι : Type} [DecidableEq ι] (k : ℕ) (E : Finset ι) (x y l : ι → ℝ)
    (hy : ∀ g ∈ E, 0 ≤ y g) (hz : ∀ g ∈ E, Real.exp (-l g) ≤ 1 - x g) :
    Real.exp (-∑ g ∈ E, l g) * T k E (fun g => y g * Real.exp (l g)) ≤
      ∑ F ∈ E.powerset.filter (fun F => F.card < k), (∏ g ∈ F, y g) * ∏ g ∈ E \ F, (1 - x g) := by
  unfold T
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro F hF
  have hFE : F ⊆ E := Finset.mem_powerset.1 (Finset.mem_filter.1 hF).1
  have hsplit : Real.exp (-∑ g ∈ E, l g) =
      (∏ g ∈ E \ F, Real.exp (-l g)) * ∏ g ∈ F, Real.exp (-l g) := by
    rw [Finset.prod_sdiff hFE, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hcancel : (∏ g ∈ F, Real.exp (-l g)) * ∏ g ∈ F, Real.exp (l g) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro g _; rw [← Real.exp_add]; simp
  rw [hsplit, Finset.prod_mul_distrib]
  have hy' : 0 ≤ ∏ g ∈ F, y g := Finset.prod_nonneg fun g hg => hy g (hFE hg)
  have hmono : ∏ g ∈ E \ F, Real.exp (-l g) ≤ ∏ g ∈ E \ F, (1 - x g) :=
    Finset.prod_le_prod (fun g _ => (Real.exp_pos _).le)
      (fun g hg => hz g (Finset.mem_sdiff.1 hg).1)
  calc (∏ g ∈ E \ F, Real.exp (-l g)) * (∏ g ∈ F, Real.exp (-l g)) *
        ((∏ g ∈ F, y g) * ∏ g ∈ F, Real.exp (l g))
      = (∏ g ∈ F, y g) * (∏ g ∈ E \ F, Real.exp (-l g)) *
        ((∏ g ∈ F, Real.exp (-l g)) * ∏ g ∈ F, Real.exp (l g)) := by ring
    _ = (∏ g ∈ F, y g) * ∏ g ∈ E \ F, Real.exp (-l g) := by rw [hcancel, mul_one]
    _ ≤ (∏ g ∈ F, y g) * ∏ g ∈ E \ F, (1 - x g) := mul_le_mul_of_nonneg_left hmono hy'

end OfflineStochMatch.Attenuation.PFAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.PFAux in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (n : ℕ)
    (hn : 3 ≤ n) (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ (n : ℝ) - 1 then 1 else ((n : ℝ) - 1) / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1) :
    0 ≤ 1 - (1 + ∑ f ∈ D, a f) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      + (∑ f ∈ D, a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      - c * (∑ f ∈ D, (1 - p f) * (a f * (1 - a f) / (1 - p f * a f / 2) ^ 2)) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (n - 1), (v * Θ) ^ i / (i.factorial : ℝ))
      + ∑ f ∈ D, (1 - p f) * a f *
          ∫ v in (0 : ℝ)..1,
            ∑ F ∈ (D.erase f).powerset.filter (fun F => F.card < n - 1),
              (∏ g ∈ F, v * (1 - p g) * a g) * ∏ g ∈ D.erase f \ F, (1 - v * a g) := by
  rcases le_or_gt n 4 with hn4 | hn5
  · have key := side_lc_ge3_n34_pf D a p n hn hn4 hp ha R c K Θ hR hc hK hΘ hbud
    have ha1 : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ 1 := fun g hg =>
      ⟨(ha g hg).1, (ha g hg).2.trans (Real.exp_le_one_iff.2 (by linarith [(hp g hg).1]))⟩
    have hcmp : ∀ f ∈ D,
        (∫ v in (0 : ℝ)..1,
            Real.exp (-∑ g ∈ D.erase f, (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) *
              (1 + ∑ g ∈ D.erase f, v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))
                + (if n = 4 then ((∑ g ∈ D.erase f, v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) ^ 2
                    - ∑ g ∈ D.erase f, (v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) ^ 2) / 2 else 0))) ≤
        ∫ v in (0 : ℝ)..1,
            ∑ F ∈ (D.erase f).powerset.filter (fun F => F.card < n - 1),
              (∏ g ∈ F, v * (1 - p g) * a g) * ∏ g ∈ D.erase f \ F, (1 - v * a g) := by
      intro f hf
      have hpt : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
          Real.exp (-∑ g ∈ D.erase f, (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) *
              (1 + ∑ g ∈ D.erase f, v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))
                + (if n = 4 then ((∑ g ∈ D.erase f, v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) ^ 2
                    - ∑ g ∈ D.erase f, (v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) ^ 2) / 2 else 0)) ≤
            ∑ F ∈ (D.erase f).powerset.filter (fun F => F.card < n - 1),
              (∏ g ∈ F, v * (1 - p g) * a g) * ∏ g ∈ D.erase f \ F, (1 - v * a g) := by
        intro v hv
        have h := pf_le (n - 1) (D.erase f) (fun g => v * a g) (fun g => v * (1 - p g) * a g)
          (fun g => (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g))))
          (fun g hg => by
            have hg' := Finset.mem_of_mem_erase hg
            exact mul_nonneg (mul_nonneg hv.1.le (by linarith [(hp g hg').2])) (ha1 g hg').1)
          (fun g hg => by
            have hg' := ha1 g (Finset.mem_of_mem_erase hg)
            exact exp_neg_lam_le _ (mul_nonneg hv.1.le hg'.1) (by nlinarith [hv.1, hv.2]))
        rw [T_n34 n hn hn4] at h
        exact h
      have hnn : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 ≤
            ∑ F ∈ (D.erase f).powerset.filter (fun F => F.card < n - 1),
              (∏ g ∈ F, v * (1 - p g) * a g) * ∏ g ∈ D.erase f \ F, (1 - v * a g) := by
        intro v hv
        apply Finset.sum_nonneg; intro F hF
        have hFE := Finset.mem_powerset.1 (Finset.mem_filter.1 hF).1
        apply mul_nonneg
        · apply Finset.prod_nonneg; intro g hg
          have hg' := Finset.mem_of_mem_erase (hFE hg)
          exact mul_nonneg (mul_nonneg hv.1 (by linarith [(hp g hg').2])) (ha1 g hg').1
        · apply Finset.prod_nonneg; intro g hg
          have hg' := ha1 g (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 hg).1)
          nlinarith [hv.1, hv.2]
      have hgi : IntervalIntegrable (fun v : ℝ =>
            ∑ F ∈ (D.erase f).powerset.filter (fun F => F.card < n - 1),
              (∏ g ∈ F, v * (1 - p g) * a g) * ∏ g ∈ D.erase f \ F, (1 - v * a g))
          MeasureTheory.volume 0 1 := by
        apply Continuous.intervalIntegrable; fun_prop
      by_cases hfi : IntervalIntegrable (fun v : ℝ =>
            Real.exp (-∑ g ∈ D.erase f, (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) *
              (1 + ∑ g ∈ D.erase f, v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))
                + (if n = 4 then ((∑ g ∈ D.erase f, v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) ^ 2
                    - ∑ g ∈ D.erase f, (v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) ^ 2) / 2 else 0)))
          MeasureTheory.volume 0 1
      · exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hfi hgi hpt
      · rw [intervalIntegral.integral_undef hfi]
        exact intervalIntegral.integral_nonneg zero_le_one hnn
    have hsum := Finset.sum_le_sum (fun f hf =>
      mul_le_mul_of_nonneg_left (hcmp f hf)
        (mul_nonneg (sub_nonneg.2 (hp f hf).2) (ha1 f hf).1))
    linarith
  · exact side_lc_ge5 D a p n (by omega) hp ha R c K Θ hR hc hK hΘ hbud
