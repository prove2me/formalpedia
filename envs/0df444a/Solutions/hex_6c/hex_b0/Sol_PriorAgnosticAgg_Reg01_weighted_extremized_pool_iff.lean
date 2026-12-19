-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_weighted_extremized_pool_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:51:24.61594+00:00
-- url     : https://prove2.me/submissions/12e4a056-1316-43ae-906c-2f7025399310

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_b7.hex_b8.Thm_PriorAgnosticAgg_RegGen_weighted_multiplier_criterion
import Theorems.hex_ea.hex_5b.Thm_PriorAgnosticAgg_RegGen_weighted_extremized_pool_iff

universe u

namespace PriorAgnosticAgg

namespace LinExt

lemma clip_sq_le (S : ℝ) : (min 1 (max 0 S)) ^ 2 ≤ S ^ 2 := by
  rcases le_total S 0 with h | h
  · rw [max_eq_left h, min_eq_right zero_le_one]; nlinarith [sq_nonneg S]
  · rw [max_eq_right h]
    rcases le_total S 1 with h1 | h1
    · rw [min_eq_right h1]
    · rw [min_eq_left h1]; nlinarith

lemma one_sub_clip_sq_le (S : ℝ) : (1 - min 1 (max 0 S)) ^ 2 ≤ (1 - S) ^ 2 := by
  rcases le_total S 0 with h | h
  · rw [max_eq_left h, min_eq_right zero_le_one]; nlinarith
  · rw [max_eq_right h]
    rcases le_total S 1 with h1 | h1
    · rw [min_eq_right h1]
    · rw [min_eq_left h1]; nlinarith [sq_nonneg (1 - S)]

end LinExt

namespace R01Ext

noncomputable def T (k A : ℝ) : ℝ := A ^ k / (A ^ k + (1 - A) ^ k)

lemma T_big (k : ℝ) (hk : 2 < k) :
    1 / 2 + 2 * ((k - 2) / (8 * (k + 1))) < T k (1 / 2 + (k - 2) / (8 * (k + 1))) := by
  set ε := (k - 2) / (8 * (k + 1)) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hε1 : ε < 1 / 8 := by rw [hε, div_lt_iff₀ (by linarith)]; linarith
  have hεk : ε * (4 * k + 4) = (k - 2) / 2 := by rw [hε]; field_simp; ring
  set x := 1 / 2 + ε with hx
  have hx0 : 0 < x := by linarith
  have h1x : 0 < 1 - x := by linarith
  set q := x / (1 - x) with hq
  have hq0 : 0 < q := div_pos hx0 h1x
  set r := (1 + 4 * ε) / (1 - 4 * ε) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hlq : 1 - q⁻¹ ≤ Real.log q := Real.one_sub_inv_le_log_of_pos hq0
  have hlr : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
  have e1 : 1 - q⁻¹ = 4 * ε / (1 + 2 * ε) := by
    rw [hq, inv_div, hx]; field_simp; ring
  have h4 : (1 - 4 * ε) ≠ 0 := (by linarith : (0:ℝ) < 1 - 4 * ε).ne'
  have e2 : r - 1 = 8 * ε / (1 - 4 * ε) := by
    rw [hr, div_sub_one h4]; ring
  have hcmp : 8 * ε / (1 - 4 * ε) < k * (4 * ε / (1 + 2 * ε)) := by
    rw [show k * (4 * ε / (1 + 2 * ε)) = 4 * k * ε / (1 + 2 * ε) by ring,
      div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlog : Real.log r < Real.log q * k := by
    have : 0 ≤ k := by linarith
    nlinarith
  set Q := q ^ k with hQdef
  have hQ : r < Q := by
    rw [hQdef, Real.rpow_def_of_pos hq0]
    calc r = Real.exp (Real.log r) := (Real.exp_log hr0).symm
      _ < Real.exp (Real.log q * k) := Real.exp_lt_exp.2 hlog
  have hv : 0 < (1 - x) ^ k := Real.rpow_pos_of_pos h1x k
  have hxk : x ^ k = Q * (1 - x) ^ k := by
    rw [hQdef, hq, Real.div_rpow hx0.le h1x.le]; field_simp
  have hTQ : T k x = Q / (Q + 1) := by
    unfold T; rw [hxk]; field_simp
  have hQ0 : 0 < Q := lt_trans hr0 hQ
  have hrr : r * (1 - 4 * ε) = 1 + 4 * ε := by rw [hr]; exact div_mul_cancel₀ _ h4
  rw [hTQ, lt_div_iff₀ (by linarith)]
  nlinarith

end R01Ext

namespace WLin

/-- Reflection preserves convexity on `[0,1]`. -/
lemma convex_reflect {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc (0:ℝ) 1) g) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => g (1 - x)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 1 - x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := hg.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    rw [show a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) by ring, hab]
  rw [e] at h
  exact h

lemma interior_eq : interior (Set.Icc (0:ℝ) 1) = Set.Ioo 0 1 := interior_Icc

/-- Linear multiplier: `x ↦ k x (x - 1/2)` is convex for `k ≥ 0`. -/
lemma convex_lin {k : ℝ} (k0 : 0 ≤ k) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => -(x * (-k * (x - 1 / 2)))) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun x => 2 * k * x - k / 2) (f'' := fun _ => 2 * k) ?_ ?_ ?_ ?_
  · exact (by fun_prop : Continuous (fun x : ℝ => -(x * (-k * (x - 1 / 2))))).continuousOn
  · intro x _
    have h : HasDerivAt (fun y : ℝ => -(y * (-k * (y - 1 / 2)))) _ x :=
      ((hasDerivAt_id' x).mul (((hasDerivAt_id' x).sub_const (1 / 2)).const_mul (-k))).neg
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  · intro x _
    have h : HasDerivAt (fun y : ℝ => 2 * k * y - k / 2) _ x :=
      ((hasDerivAt_id' x).const_mul (2 * k)).sub_const (k / 2)
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  · intro x _; linarith

lemma reg01_le_gen (f : ℝ → ℝ → ℝ) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ RegGen.{u} f := by
  unfold RegGen Reg
  exact iSup_mono fun I => iSup_le fun _ => le_iSup (fun _ : True => ((regret f I : ℝ) : EReal)) trivial

lemma reg01_ge (f : ℝ → ℝ → ℝ) :
    ((1 / 4 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  refine le_trans ?_ (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).1
  rw [EReal.coe_le_coe_iff]
  nlinarith [sq_nonneg (f (1 / 2) (1 / 2) - 1 / 2)]


end WLin

/-- **Clipped linear extremization of a weighted average.** For every weight `w ∈ [0,1]` and slope
`s ≥ 0`, the aggregator `min 1 (max 0 (1/2 + s(w x₁ + (1-w) x₂ - 1/2)))` is general-minimax iff
`s ≤ 2`. -/
theorem RegGen_weighted_linear_extremization_iff_aux :
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ s : ℝ, 0 ≤ s →
      (RegGen.{u} (fun x₁ x₂ => min 1 (max 0 (1 / 2 + s * ((w * x₁ + (1 - w) * x₂) - 1 / 2))))
        = ((1 / 4 : ℝ) : EReal) ↔ s ≤ 2) := by
  intro w hw0 hw1 s hs
  set f : ℝ → ℝ → ℝ := fun x₁ x₂ => min 1 (max 0 (1 / 2 + s * ((w * x₁ + (1 - w) * x₂) - 1 / 2)))
    with hf
  constructor
  · intro h
    by_contra hc
    push Not at hc
    set ε := 1 / (4 * s) with hε
    have hε0 : 0 < ε := by rw [hε]; positivity
    have hεs : s * ε = 1 / 4 := by rw [hε]; field_simp
    have hε1 : ε < 1 / 8 := by rw [hε, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hd := (RegGen_ge_diag.{u} f (1 / 2 + ε) ⟨by linarith, by linarith⟩).2
    have e : f (1 / 2 + ε) (1 / 2 + ε) = 3 / 4 := by
      rw [hf]; simp only []
      rw [show 1 / 2 + s * ((w * (1 / 2 + ε) + (1 - w) * (1 / 2 + ε)) - 1 / 2) = 3 / 4 by
        rw [show w * (1 / 2 + ε) + (1 - w) * (1 / 2 + ε) - 1 / 2 = ε by ring]; linarith]
      norm_num
    have hlt : ((1 / 4 : ℝ) : EReal) <
        (((f (1 / 2 + ε) (1 / 2 + ε) - (1 / 2 + ε)) ^ 2
          + (1 / 2 + ε) * (1 - (1 / 2 + ε)) : ℝ) : EReal) := by
      rw [EReal.coe_lt_coe_iff, e]
      have : ε < 1 / 4 - ε := by
        have : 2 * ε < 1 / 4 := by
          have h2 : 2 * s * ε < s * (1 / 4) := by nlinarith
          nlinarith
        linarith
      nlinarith
    have := lt_of_lt_of_le hlt hd
    rw [h] at this
    exact lt_irrefl _ this
  · intro hs2
    refine RegGen_weighted_multiplier_criterion.{u} w hw0 hw1
      (fun A => min 1 (max 0 (1 / 2 + s * (A - 1 / 2)))) (fun x => -s * (x - 1 / 2)) (s / 2)
      (by fun_prop) (by fun_prop) ?_ ?_ (WLin.convex_lin hs) ?_ ?_ ?_
    · intro x hx
      rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
    · intro A _
      exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    · have e : (fun x : ℝ => (1 - x) * (-s * (x - 1 / 2)))
          = fun x => (fun y : ℝ => -(y * (-s * (y - 1 / 2)))) (1 - x) := by
        funext x; ring
      rw [e]
      exact WLin.convex_reflect (WLin.convex_lin hs)
    · intro A _
      have := LinExt.clip_sq_le (1 / 2 + s * (A - 1 / 2))
      have h2 : s ^ 2 * (A - 1 / 2) ^ 2 ≤ 2 * s * (A - 1 / 2) ^ 2 := by
        have : s ^ 2 ≤ 2 * s := by nlinarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      nlinarith
    · intro A _
      have := LinExt.one_sub_clip_sq_le (1 / 2 + s * (A - 1 / 2))
      have h2 : s ^ 2 * (A - 1 / 2) ^ 2 ≤ 2 * s * (A - 1 / 2) ^ 2 := by
        have : s ^ 2 ≤ 2 * s := by nlinarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      nlinarith

/-- **Two-expert model: weighted extremized pools.** For every weight `w ∈ [0,1]` and exponent
`k ≥ 0`, `A^k/(A^k + (1-A)^k)` with `A = w x₁ + (1-w) x₂` attains the two-expert minimax value
`1/4` iff `k ≤ 2`. -/
theorem Reg01_weighted_extremized_pool_iff_aux :
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ k : ℝ, 0 ≤ k →
      (Reg.{u} (fun x₁ x₂ => (w * x₁ + (1 - w) * x₂) ^ k /
          ((w * x₁ + (1 - w) * x₂) ^ k + (1 - (w * x₁ + (1 - w) * x₂)) ^ k))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) := by
  intro w hw0 hw1 k k0
  set f : ℝ → ℝ → ℝ := fun x₁ x₂ => (w * x₁ + (1 - w) * x₂) ^ k /
          ((w * x₁ + (1 - w) * x₂) ^ k + (1 - (w * x₁ + (1 - w) * x₂)) ^ k) with hf
  constructor
  · intro h
    by_contra hk
    push Not at hk
    set ε := (k - 2) / (8 * (k + 1)) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have hε1 : ε < 1 / 8 := by rw [hε, div_lt_iff₀ (by linarith)]; linarith
    have hT := R01Ext.T_big k hk
    rw [← hε] at hT
    have e : f (1 / 2 + ε) (1 / 2 + ε) = R01Ext.T k (1 / 2 + ε) := by
      rw [hf]; simp only []
      rw [show w * (1 / 2 + ε) + (1 - w) * (1 / 2 + ε) = 1 / 2 + ε by ring]
      rfl
    have hd := (RegGen_ge_diag.{u} f (1 / 2 + ε) ⟨by linarith, by linarith⟩).1
    have hlt : ((1 / 4 : ℝ) : EReal) < Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) hd
      rw [e]
      have hd' : ε < R01Ext.T k (1 / 2 + ε) - (1 / 2 + ε) := by linarith
      nlinarith
    rw [h] at hlt
    exact lt_irrefl _ hlt
  · intro hk2
    refine le_antisymm ?_ (WLin.reg01_ge.{u} _)
    rw [← (RegGen_weighted_extremized_pool_iff.{u} w hw0 hw1 k k0).2 hk2]
    exact WLin.reg01_le_gen.{u} _

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ k : ℝ, 0 ≤ k →
      (Reg.{u} (fun x₁ x₂ => (w * x₁ + (1 - w) * x₂) ^ k /
          ((w * x₁ + (1 - w) * x₂) ^ k + (1 - (w * x₁ + (1 - w) * x₂)) ^ k))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) ↔ k ≤ 2) :=
  Reg01_weighted_extremized_pool_iff_aux.{u}
