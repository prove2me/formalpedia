-- Prove2me | solution 1 for HighUncertHT.Game.lindley_one_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:13:24.1619+00:00
-- url     : https://prove2.me/submissions/4baa26bb-9501-4ad8-8bf7-1756318d3188

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_5f.hex_d3.Def_HighUncertHT_Game_HJB
import Theorems.hex_b4.hex_86.Thm_HighUncertHT_Game_Kn_bounded

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace HighUncertHT.Game.V1

variable {u : ℝ → ℝ}

section Taylor

variable (hC : ContDiffOn ℝ 2 u (Ici 0))
include hC

lemma hasDeriv_u {s : ℝ} (hs : 0 ≤ s) : HasDerivWithinAt u (d1 u s) (Ici 0) s :=
  ((hC.differentiableOn (by norm_num)) s hs).hasDerivWithinAt

lemma contDiffOn_d1 : ContDiffOn ℝ 1 (d1 u) (Ici 0) :=
  hC.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)

lemma hasDeriv_d1 {s : ℝ} (hs : 0 ≤ s) : HasDerivWithinAt (d1 u) (d2 u s) (Ici 0) s :=
  (((contDiffOn_d1 hC).differentiableOn (by norm_num)) s hs).hasDerivWithinAt

lemma continuousOn_d1 : ContinuousOn (d1 u) (Ici 0) := (contDiffOn_d1 hC).continuousOn

lemma continuousOn_d2 : ContinuousOn (d2 u) (Ici 0) :=
  ((contDiffOn_d1 hC).derivWithin (uniqueDiffOn_Ici 0) (by norm_num) :
    ContDiffOn ℝ 0 (d2 u) (Ici 0)).continuousOn

/-- second-order Taylor bound with a modulus for `u''` on the segment -/
lemma taylor_core {p q ε : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hε : ∀ s ∈ uIcc p q, |d2 u s - d2 u p| ≤ ε) :
    |u q - u p - d1 u p * (q - p) - d2 u p * (q - p) ^ 2 / 2| ≤ ε * (q - p) ^ 2 := by
  have hseg : uIcc p q ⊆ Ici 0 := fun s hs => by
    rcases le_total p q with h | h
    · rw [uIcc_of_le h] at hs; exact le_trans hp hs.1
    · rw [uIcc_of_ge h] at hs; exact le_trans hq hs.1
  have hconv : Convex ℝ (uIcc p q) := convex_uIcc p q
  have hpm : p ∈ uIcc p q := left_mem_uIcc
  have hqm : q ∈ uIcc p q := right_mem_uIcc
  have hε0 : 0 ≤ ε := by have := hε p hpm; simp at this; exact this
  -- first derivative bound
  have h1 : ∀ s ∈ uIcc p q, |d1 u s - d1 u p - d2 u p * (s - p)| ≤ ε * |s - p| := by
    intro s hs
    have hd : ∀ x ∈ uIcc p q, HasDerivWithinAt (fun s => d1 u s - d1 u p - d2 u p * (s - p))
        (d2 u x - d2 u p) (uIcc p q) x := by
      intro x hx
      have := ((hasDeriv_d1 hC (hseg hx)).mono hseg)
      have h2 := ((hasDerivWithinAt_id x (uIcc p q)).sub_const p).const_mul (d2 u p)
      exact ((this.sub_const (d1 u p)).sub h2).congr_deriv (by simp)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun x hx => by rw [Real.norm_eq_abs]; exact hε x hx) hconv hpm hs
    simpa [Real.norm_eq_abs] using this
  have hd : ∀ x ∈ uIcc p q, HasDerivWithinAt
      (fun s => u s - u p - d1 u p * (s - p) - d2 u p * (s - p) ^ 2 / 2)
      (d1 u x - d1 u p - d2 u p * (x - p)) (uIcc p q) x := by
    intro x hx
    have hu := (hasDeriv_u hC (hseg hx)).mono hseg
    have hl := ((hasDerivWithinAt_id x (uIcc p q)).sub_const p).const_mul (d1 u p)
    have hsq := (((hasDerivWithinAt_id x (uIcc p q)).sub_const p).pow 2).const_mul (d2 u p)
    exact (((hu.sub_const (u p)).sub hl).sub (hsq.div_const 2)).congr_deriv (by simp; ring)
  have hb : ∀ x ∈ uIcc p q, ‖d1 u x - d1 u p - d2 u p * (x - p)‖ ≤ ε * |q - p| := by
    intro x hx
    rw [Real.norm_eq_abs]
    refine (h1 x hx).trans (mul_le_mul_of_nonneg_left ?_ hε0)
    rcases le_total p q with h | h
    · rw [uIcc_of_le h] at hx
      rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2]
    · rw [uIcc_of_ge h] at hx
      rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]; linarith [hx.1]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hconv hpm hqm
  simp only [Real.norm_eq_abs, sub_self, mul_zero, zero_pow two_ne_zero, zero_div, sub_zero] at this
  calc _ ≤ ε * |q - p| * |q - p| := this
    _ = ε * (q - p) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]


omit hC in
lemma poly_le {x δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : δ < |x|) :
    1 + |x| + x ^ 2 ≤ 3 / δ ^ 4 * x ^ 4 := by
  set t := |x| / δ with htd
  have ht : 1 ≤ t := (one_le_div hδ).2 hx.le
  have hxt : |x| = δ * t := by rw [htd]; field_simp
  have hx2 : x ^ 2 = (δ * t) ^ 2 := by rw [← hxt, sq_abs]
  have hx4 : x ^ 4 = (δ * t) ^ 4 := by rw [← hxt, pow_abs, abs_of_nonneg (by positivity)]
  have e : 3 / δ ^ 4 * x ^ 4 = 3 * t ^ 4 := by rw [hx4]; field_simp
  rw [e, hxt, hx2]
  have t2 : t ≤ t ^ 2 := by nlinarith
  have t4 : t ^ 2 ≤ t ^ 4 := by nlinarith
  have a1 : δ * t ≤ t := by nlinarith
  have a2 : (δ * t) ^ 2 ≤ t ^ 2 := by
    rw [mul_pow]; have : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg t]
  nlinarith

omit hC in
lemma reflect_facts (w x : ℝ) (hw0 : 0 ≤ w) :
    max (w + x) 0 = w + x + max (-(w + x)) 0 ∧ |max (w + x) 0 - w| ≤ |x| := by
  constructor
  · rcases le_total 0 (w + x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rcases le_total 0 (w + x) with h | h
    · rw [max_eq_left h]; simp
    · rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg hw0, abs_of_nonpos (by linarith)]
      linarith

omit hC in
lemma large_case {C R M1 M2 δ w x : ℝ} (hC0 : 0 ≤ C) (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w))
    (hw0 : 0 ≤ w) (hwR : w ≤ R) (hM10 : 0 ≤ M1) (hM20 : 0 ≤ M2)
    (hM1w : |d1 u w| ≤ M1) (hM2w : |d2 u w| ≤ M2) (hδpos : 0 < δ) (hδ1 : δ ≤ 1) (hxδ : δ < |x|) :
    |u (max (w + x) 0) - u w - d1 u w * x - d2 u w * x ^ 2 / 2| ≤
      3 * (2 * C * (1 + R) + C + M1 + M2) / δ ^ 4 * x ^ 4 := by
  set A := 2 * C * (1 + R) + C + M1 + M2 with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ R := hw0.trans hwR
    positivity
  set w' := max (w + x) 0
  have hw'0 : 0 ≤ w' := le_max_right _ _
  have hdiff := (reflect_facts w x hw0).2
  have hu' : |u w'| ≤ C * (1 + R + |x|) := by
    refine (hg w' hw'0).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have := (abs_le.1 hdiff).2; have := le_abs_self x; linarith
  have hu0 : |u w| ≤ C * (1 + R) := (hg w hw0).trans (by gcongr)
  have hpoly := poly_le hδpos hδ1 hxδ
  have e1 : |d1 u w * x| ≤ M1 * |x| := by rw [abs_mul]; gcongr
  have e2 : |d2 u w * x ^ 2 / 2| ≤ M2 * x ^ 2 := by
    rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg x)]
    have : |d2 u w| * x ^ 2 ≤ M2 * x ^ 2 := by gcongr
    have : 0 ≤ |d2 u w| * x ^ 2 := by positivity
    linarith
  have hsum : |u w' - u w - d1 u w * x - d2 u w * x ^ 2 / 2| ≤ A * (1 + |x| + x ^ 2) := by
    have a1 := abs_sub (u w' - u w - d1 u w * x) (d2 u w * x ^ 2 / 2)
    have a2 := abs_sub (u w' - u w) (d1 u w * x)
    have a3 := abs_sub (u w') (u w)
    have k1 : (C + M1) * |x| ≤ A * |x| :=
      mul_le_mul_of_nonneg_right (by rw [hA]; nlinarith) (abs_nonneg x)
    have k2 : M2 * x ^ 2 ≤ A * x ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hA]; nlinarith) (sq_nonneg x)
    have k3 : 2 * C * (1 + R) ≤ A := by rw [hA]; nlinarith
    have e : A * (1 + |x| + x ^ 2) = A + A * |x| + A * x ^ 2 := by ring
    rw [e]
    have e2 : C * (1 + R + |x|) = C * (1 + R) + C * |x| := by ring
    linarith
  calc _ ≤ A * (1 + |x| + x ^ 2) := hsum
    _ ≤ A * (3 / δ ^ 4 * x ^ 4) := mul_le_mul_of_nonneg_left hpoly hA0
    _ = 3 * A / δ ^ 4 * x ^ 4 := by ring

lemma small_case {ε δ0 ρ M2 h₀ R w x : ℝ} (hd0 : d1 u 0 = 0) (hε : 0 < ε)
    (hδu : ∀ a ∈ Icc (0 : ℝ) (R + 1), ∀ b ∈ Icc (0 : ℝ) (R + 1), dist a b < δ0 →
      dist (d2 u a) (d2 u b) < ε)
    (hρu : ∀ ⦃a : ℝ⦄, a ∈ Ici (0 : ℝ) → dist a 0 < ρ → dist (d1 u a) (d1 u 0) < ε)
    (hh₀ρ : h₀ < ρ) (hh₀M : 2 * M2 * h₀ ≤ ε) (hw0 : 0 ≤ w) (hwR : w ≤ R)
    (hM2w : |d2 u w| ≤ M2) (hx : -h₀ ≤ x) (hxδ : |x| < δ0) (hx1 : |x| ≤ 1) :
    |u (max (w + x) 0) - u w - d1 u w * x - d2 u w * x ^ 2 / 2| ≤
      ε * x ^ 2 + 2 * ε * max (-(w + x)) 0 := by
  have hwR1 : w ∈ Icc (0 : ℝ) (R + 1) := ⟨hw0, by linarith⟩
  obtain ⟨hww, hdiff⟩ := reflect_facts w x hw0
  set r := max (-(w + x)) 0 with hr
  set w' := max (w + x) 0 with hw'
  have hr0 : 0 ≤ r := le_max_right _ _
  have hw'0 : 0 ≤ w' := le_max_right _ _
  have hw'R : w' ≤ R + 1 := by
    have := (abs_le.1 hdiff).2; have := (abs_le.1 hx1).2; linarith
  have hmod : ∀ s ∈ uIcc w w', |d2 u s - d2 u w| ≤ ε := by
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) (R + 1) := by
      rcases le_total w w' with h | h
      · rw [uIcc_of_le h] at hs; exact ⟨hw0.trans hs.1, hs.2.trans hw'R⟩
      · rw [uIcc_of_ge h] at hs; exact ⟨hw'0.trans hs.1, hs.2.trans hwR1.2⟩
    have hsw : |s - w| ≤ |w' - w| := by
      rcases le_total w w' with h | h
      · rw [uIcc_of_le h] at hs
        rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]; linarith [hs.2]
      · rw [uIcc_of_ge h] at hs
        rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]; linarith [hs.1]
    have := hδu s hsI w hwR1 (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this; exact this.le
  have hcore := taylor_core hC hw0 hw'0 hmod
  have hsq : (w' - w) ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs, ← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hcore' : ε * (w' - w) ^ 2 ≤ ε * x ^ 2 := mul_le_mul_of_nonneg_left hsq hε.le
  have key : u w' - u w - d1 u w * x - d2 u w * x ^ 2 / 2 =
      (u w' - u w - d1 u w * (w' - w) - d2 u w * (w' - w) ^ 2 / 2) + d1 u w * r +
        d2 u w / 2 * (r * (2 * x + r)) := by rw [hww]; ring
  rw [key]
  rcases le_total 0 (w + x) with h | h
  · have hr00 : r = 0 := by rw [hr]; exact max_eq_right (by linarith)
    rw [hr00]
    have e : ∀ a b c : ℝ, a + b * 0 + c / 2 * (0 * (2 * x + 0)) = a := by intros; ring
    rw [e]
    linarith
  · have hrv : r = -(w + x) := max_eq_left (by linarith)
    have hwh : w < ρ := by linarith
    have hd1 : |d1 u w| < ε := by
      have := hρu (a := w) hw0 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hw0]; exact hwh)
      rwa [Real.dist_eq, hd0, sub_zero] at this
    have hrh : r ≤ h₀ := by linarith
    have hM20 : 0 ≤ M2 := (abs_nonneg _).trans hM2w
    have t1 : |d1 u w * r| ≤ ε * r := by
      rw [abs_mul, abs_of_nonneg hr0]; exact mul_le_mul_of_nonneg_right hd1.le hr0
    have t2 : |d2 u w / 2 * (r * (2 * x + r))| ≤ ε * r := by
      rw [abs_mul, abs_div, abs_two, abs_mul, abs_of_nonneg hr0]
      have h2x : |2 * x + r| ≤ 3 * h₀ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two, abs_of_nonneg hr0, abs_of_nonpos (by linarith)]; linarith
      calc |d2 u w| / 2 * (r * |2 * x + r|) ≤ M2 / 2 * (r * (3 * h₀)) := by gcongr
        _ = (3 / 4) * (2 * M2 * h₀) * r := by ring
        _ ≤ (3 / 4) * ε * r := by gcongr
        _ ≤ ε * r := by
          have : 0 ≤ ε * r := mul_nonneg hε.le hr0
          linarith only [this]
    calc _ ≤ |u w' - u w - d1 u w * (w' - w) - d2 u w * (w' - w) ^ 2 / 2| + |d1 u w * r| +
          |d2 u w / 2 * (r * (2 * x + r))| := abs_add_three _ _ _
      _ ≤ ε * x ^ 2 + ε * r + ε * r := by linarith
      _ = _ := by ring

/-- the one-step Taylor expansion of `u` along the reflected increment `w ↦ max (w + x) 0`:
the regulator part `r = (w + x)⁻` only enters with a small coefficient, since `u'(0) = 0`
and `x ≥ -h₀` -/
lemma taylor_step (hd0 : d1 u 0 = 0) {C : ℝ} (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w))
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ D h₀ : ℝ, 0 ≤ D ∧ 0 < h₀ ∧ ∀ w : ℝ, 0 ≤ w → w ≤ R → ∀ x : ℝ, -h₀ ≤ x →
      |u (max (w + x) 0) - u w - d1 u w * x - d2 u w * x ^ 2 / 2| ≤
        ε * x ^ 2 + 2 * ε * max (-(w + x)) 0 + D * x ^ 4 := by
  have hC0 : 0 ≤ C := by
    have := hg 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
  have hsub : Icc (0 : ℝ) (R + 1) ⊆ Ici 0 := fun s hs => hs.1
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R + 1)).exists_bound_of_continuousOn
    ((continuousOn_d2 hC).mono hsub)
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R + 1)).exists_bound_of_continuousOn
    ((continuousOn_d1 hC).mono hsub)
  have hM20 : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0 ⟨le_rfl, by linarith⟩)
  have hM10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 ⟨le_rfl, by linarith⟩)
  obtain ⟨δ0, hδ0, hδu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := R + 1)).uniformContinuousOn_of_continuous
      ((continuousOn_d2 hC).mono hsub)) ε hε
  obtain ⟨ρ, hρ, hρu⟩ := Metric.continuousWithinAt_iff.1
    ((continuousOn_d1 hC) 0 (le_refl (0 : ℝ))) ε hε
  set δ := min (δ0 / 2) 1 with hδ
  have hδpos : 0 < δ := lt_min (half_pos hδ0) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδδ0 : δ < δ0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0)
  set h₀ := min (ρ / 2) (ε / (2 * (M2 + 1))) with hh₀
  have hh₀pos : 0 < h₀ := lt_min (half_pos hρ) (by positivity)
  have hh₀ρ : h₀ < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
  have hh₀M : 2 * M2 * h₀ ≤ ε := by
    have : h₀ ≤ ε / (2 * (M2 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  refine ⟨3 * (2 * C * (1 + R) + C + M1 + M2) / δ ^ 4, h₀, by positivity, hh₀pos,
    fun w hw0 hwR x hx => ?_⟩
  have hwR1 : w ∈ Icc (0 : ℝ) (R + 1) := ⟨hw0, by linarith⟩
  have hM2w : |d2 u w| ≤ M2 := by have := hM2 w hwR1; rwa [Real.norm_eq_abs] at this
  have hM1w : |d1 u w| ≤ M1 := by have := hM1 w hwR1; rwa [Real.norm_eq_abs] at this
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hD0 : 0 ≤ 3 * (2 * C * (1 + R) + C + M1 + M2) / δ ^ 4 := by positivity
  have hDx := mul_nonneg hD0 hx4
  have hr0 : 0 ≤ max (-(w + x)) 0 := le_max_right _ _
  rcases le_or_gt |x| δ with hxδ | hxδ
  · have := small_case hC hd0 hε hδu hρu hh₀ρ hh₀M hw0 hwR hM2w hx (lt_of_le_of_lt hxδ hδδ0)
      (hxδ.trans hδ1)
    linarith
  · have := large_case hC0 hg hw0 hwR hM10 hM20 hM1w hM2w hδpos hδ1 hxδ
    have : 0 ≤ ε * x ^ 2 + 2 * ε * max (-(w + x)) 0 := by positivity
    linarith

end Taylor


/-! ### Hamiltonians -/

section Ham

lemma isLinear_Hbar (v₁ v₂ : ℝ) : IsLinearMap ℝ (fun p : ℝ × ℝ => Hbar v₁ v₂ p.1 p.2) := by
  constructor
  · intro x y; simp only [Hbar, Prod.fst_add, Prod.snd_add]; ring
  · intro c x; simp only [Hbar, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma hull_le {K : Set (ℝ × ℝ)} {v₁ v₂ c : ℝ} (h : ∀ p ∈ K, Hbar v₁ v₂ p.1 p.2 ≤ c) :
    ∀ p ∈ closedConvexHull ℝ K, Hbar v₁ v₂ p.1 p.2 ≤ c := by
  have := closedConvexHull_min (𝕜 := ℝ) (s := K) (t := {p : ℝ × ℝ | Hbar v₁ v₂ p.1 p.2 ≤ c}) h
    (convex_halfSpace_le (isLinear_Hbar v₁ v₂) c)
    (isClosed_le (by unfold Hbar; fun_prop) continuous_const)
  exact fun p hp => this hp

lemma le_maxOverHull {K : Set (ℝ × ℝ)} {v₁ v₂ c : ℝ} (hc : ∀ p ∈ K, Hbar v₁ v₂ p.1 p.2 ≤ c)
    {p : ℝ × ℝ} (hp : p ∈ K) : Hbar v₁ v₂ p.1 p.2 ≤ maxOverHull K v₁ v₂ :=
  le_csSup ⟨c, by rintro _ ⟨q, hq, rfl⟩; exact hull_le hc q hq⟩
    ⟨p, subset_closedConvexHull hp, rfl⟩

lemma maxOverHull_le {K : Set (ℝ × ℝ)} (hne : K.Nonempty) {v₁ v₂ c : ℝ}
    (hc : ∀ p ∈ K, Hbar v₁ v₂ p.1 p.2 ≤ c) : maxOverHull K v₁ v₂ ≤ c :=
  csSup_le ((hne.mono subset_closedConvexHull).image _)
    (by rintro _ ⟨q, hq, rfl⟩; exact hull_le hc q hq)

lemma Hbar_le_of_bound {B : ℝ} {p : ℝ × ℝ} (hp : |p.1| ≤ B ∧ |p.2| ≤ B) (v₁ v₂ : ℝ) :
    Hbar v₁ v₂ p.1 p.2 ≤ B * (|v₁| + |v₂|) := by
  unfold Hbar
  have h1 : p.1 * v₁ ≤ B * |v₁| := by
    calc p.1 * v₁ ≤ |p.1 * v₁| := le_abs_self _
      _ = |p.1| * |v₁| := abs_mul _ _
      _ ≤ B * |v₁| := mul_le_mul_of_nonneg_right hp.1 (abs_nonneg _)
  have h2 : p.2 * v₂ ≤ B * |v₂| := by
    calc p.2 * v₂ ≤ |p.2 * v₂| := le_abs_self _
      _ = |p.2| * |v₂| := abs_mul _ _
      _ ≤ B * |v₂| := mul_le_mul_of_nonneg_right hp.2 (abs_nonneg _)
  linarith

lemma maxOverHull_le_add {K K' : Set (ℝ × ℝ)} (hne : K.Nonempty) {v₁ v₂ c δ : ℝ}
    (hK' : ∀ p ∈ K', Hbar v₁ v₂ p.1 p.2 ≤ c)
    (happ : ∀ p ∈ K, ∃ p' ∈ K', |p.1 - p'.1| ≤ δ ∧ |p.2 - p'.2| ≤ δ) :
    maxOverHull K v₁ v₂ ≤ maxOverHull K' v₁ v₂ + δ * (|v₁| + |v₂|) := by
  apply maxOverHull_le hne
  intro p hp
  obtain ⟨p', hp', h1, h2⟩ := happ p hp
  have := le_maxOverHull hK' hp'
  have e : Hbar v₁ v₂ p.1 p.2 = Hbar v₁ v₂ p'.1 p'.2 + ((p.1 - p'.1) * v₁ + (p.2 - p'.2) * v₂) := by
    unfold Hbar; ring
  have hb := Hbar_le_of_bound (p := (p.1 - p'.1, p.2 - p'.2)) ⟨h1, h2⟩ v₁ v₂
  unfold Hbar at hb
  rw [e]; linarith

lemma approx_of_hausdorff {K K' : Set (ℝ × ℝ)} {δ : ℝ}
    (h : Metric.hausdorffEDist K K' < ENNReal.ofReal δ) :
    ∀ p ∈ K, ∃ p' ∈ K', |p.1 - p'.1| ≤ δ ∧ |p.2 - p'.2| ≤ δ := by
  intro p hp
  obtain ⟨p', hp', hd⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hp h
  refine ⟨p', hp', ?_⟩
  have hδ : 0 < δ := by
    by_contra hneg; push Not at hneg
    rw [ENNReal.ofReal_of_nonpos hneg] at hd; exact (not_lt_zero hd).elim
  have hdist : dist p p' < δ := by
    rw [edist_dist] at hd; exact (ENNReal.ofReal_lt_ofReal_iff hδ).1 hd
  rw [Prod.dist_eq] at hdist
  have a1 := (le_max_left (dist p.1 p'.1) (dist p.2 p'.2)).trans hdist.le
  have a2 := (le_max_right (dist p.1 p'.1) (dist p.2 p'.2)).trans hdist.le
  rw [Real.dist_eq] at a1 a2
  exact ⟨a1, a2⟩

variable {L : ℕ} (S : Setting L)

lemma mem_Kn {n : ℕ} {ℓ : Fin L} {π : ProbabilityMeasure ℝ} (hπ : π ∈ S.cls n ℓ) :
    (drift π (S.μ ℓ) n, halfVar π) ∈ S.Kn n ℓ := ⟨π, hπ, rfl⟩

lemma Kn_nonempty (n : ℕ) (ℓ : Fin L) : (S.Kn n ℓ).Nonempty := by
  obtain ⟨π, hπ⟩ := S.cls_nonempty n ℓ
  exact ⟨_, mem_Kn S hπ⟩

lemma K_bound (ℓ : Fin L) : ∃ B : ℝ, ∀ p ∈ S.K ℓ, |p.1| ≤ B ∧ |p.2| ≤ B := by
  obtain ⟨B, hB⟩ := (S.K_compact ℓ).isBounded.exists_norm_le
  refine ⟨B, fun p hp => ?_⟩
  have := hB p hp
  rw [Prod.norm_def] at this
  exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩

/-- the Hausdorff convergence `K^{ℓn} → K^ℓ` makes the Hamiltonians close, uniformly in `ℓ` -/
lemma ham_close {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ ℓ : Fin L, ∀ v₁ v₂ : ℝ,
      Hpre S n ℓ v₁ v₂ ≤ Hlim S ℓ v₁ v₂ + δ * (|v₁| + |v₂|) ∧
      Hlim S ℓ v₁ v₂ ≤ Hpre S n ℓ v₁ v₂ + δ * (|v₁| + |v₂|) := by
  obtain ⟨B, hB⟩ := Kn_bounded S
  have hev : ∀ ℓ : Fin L, ∀ᶠ n in atTop,
      Metric.hausdorffEDist (S.Kn n ℓ) (S.K ℓ) < ENNReal.ofReal δ := fun ℓ =>
    (ENNReal.tendsto_nhds_zero.1 (S.hausdorff ℓ) (ENNReal.ofReal (δ / 2))
      (ENNReal.ofReal_pos.2 (half_pos hδ))).mono fun n hn =>
        lt_of_le_of_lt hn ((ENNReal.ofReal_lt_ofReal_iff hδ).2 (half_lt_self hδ))
  filter_upwards [Filter.eventually_all.2 hev] with n hn ℓ v₁ v₂
  have a1 := approx_of_hausdorff (hn ℓ)
  have hn2 := hn ℓ
  rw [Metric.hausdorffEDist_comm] at hn2
  have a2 := approx_of_hausdorff hn2
  obtain ⟨BK, hBK⟩ := K_bound S ℓ
  have hKne : (S.K ℓ).Nonempty := by
    obtain ⟨p, hp⟩ := Kn_nonempty S n ℓ
    obtain ⟨p', hp', -⟩ := a1 p hp
    exact ⟨p', hp'⟩
  constructor
  · exact maxOverHull_le_add (Kn_nonempty S n ℓ)
      (fun p hp => Hbar_le_of_bound (hBK p hp) v₁ v₂) a1
  · exact maxOverHull_le_add hKne
      (fun p hp => Hbar_le_of_bound (hB n ℓ p hp) v₁ v₂) a2

lemma Hbar_le_Hpre {n : ℕ} {ℓ : Fin L} {π : ProbabilityMeasure ℝ} (hπ : π ∈ S.cls n ℓ)
    (v₁ v₂ : ℝ) : Hbar v₁ v₂ (drift π (S.μ ℓ) n) (halfVar π) ≤ Hpre S n ℓ v₁ v₂ := by
  obtain ⟨B, hB⟩ := Kn_bounded S
  exact le_maxOverHull (fun p hp => Hbar_le_of_bound (hB n ℓ p hp) v₁ v₂) (mem_Kn S hπ)

end Ham


/-! ### One step of the Lindley chain under a product law -/

section Moments

variable {L : ℕ} (S : Setting L) (π : Fin L → ProbabilityMeasure ℝ)

/-- the conditional law `⊗_ℓ π^ℓ` of the next job-size vector -/
noncomputable abbrev ν : Measure (Fin L → ℝ) := Measure.pi (fun ℓ => (π ℓ : Measure ℝ))

/-- the scaled increment `n^{-1/2}(J^{tot} - 1)` -/
noncomputable def Δ (n : ℕ) (y : Fin L → ℝ) : ℝ := (Real.sqrt n)⁻¹ * (∑ ℓ, y ℓ - 1)

lemma continuous_Δ (n : ℕ) : Continuous (Δ (L := L) n) := by unfold Δ; fun_prop

lemma map_eval (ℓ : Fin L) : (ν π).map (fun y => y ℓ) = (π ℓ : Measure ℝ) := by
  classical
  rw [show (fun y : Fin L → ℝ => y ℓ) = Function.eval ℓ from rfl, Measure.pi_map_eval]
  simp

lemma integral_coord {φ : ℝ → ℝ} (hφ : Continuous φ) (ℓ : Fin L) :
    ∫ y, φ (y ℓ) ∂ν π = ∫ z, φ z ∂(π ℓ : Measure ℝ) := by
  rw [← map_eval π ℓ, integral_map (measurable_pi_apply ℓ).aemeasurable hφ.aestronglyMeasurable]

lemma integrable_coord {φ : ℝ → ℝ} (hφ : Continuous φ) (ℓ : Fin L)
    (h : Integrable φ (π ℓ : Measure ℝ)) : Integrable (fun y => φ (y ℓ)) (ν π) := by
  rw [← map_eval π ℓ] at h
  exact (integrable_map_measure hφ.aestronglyMeasurable (measurable_pi_apply ℓ).aemeasurable).1 h

variable {π} {n : ℕ} (hπ : ∀ ℓ, π ℓ ∈ S.cls n ℓ)
include hπ

lemma ae_nonneg : ∀ᵐ y ∂ν π, ∀ ℓ, 0 ≤ y ℓ := by
  rw [ae_all_iff]
  intro ℓ
  rw [ae_iff]
  have h := S.cls_support n ℓ _ (hπ ℓ)
  rw [← map_eval π ℓ, Measure.map_apply (measurable_pi_apply ℓ) measurableSet_Iio] at h
  convert h using 2
  ext y; simp

/-- the moment bound of Assumption 1.1, as a real number -/
noncomputable def M4 : ℝ := (Classical.choose S.moment4).toReal

lemma lint4 (ℓ : Fin L) :
    ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂(π ℓ : Measure ℝ) ≤ Classical.choose S.moment4 :=
  (Classical.choose_spec S.moment4).2 n ℓ _ (hπ ℓ)

lemma integrable_pow4 (ℓ : Fin L) : Integrable (fun z : ℝ => z ^ 4) (π ℓ : Measure ℝ) := by
  refine ⟨(continuous_pow 4).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ x, ‖x ^ 4‖ₑ ∂(π ℓ : Measure ℝ) = ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(π ℓ : Measure ℝ) := by
        congr 1; funext x
        rw [Real.enorm_eq_ofReal (by positivity)]
    _ ≤ _ := lint4 S hπ ℓ
    _ < ⊤ := (Classical.choose_spec S.moment4).1.lt_top

lemma integral_pow4_le (ℓ : Fin L) : ∫ z, z ^ 4 ∂(π ℓ : Measure ℝ) ≤ M4 S := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => by positivity)
    (continuous_pow 4).aestronglyMeasurable]
  exact ENNReal.toReal_mono (Classical.choose_spec S.moment4).1 (lint4 S hπ ℓ)

omit hπ in
lemma M4_nonneg : 0 ≤ M4 S := ENNReal.toReal_nonneg

/-- `P(y) = Σ_ℓ y_ℓ⁴`, the integrable dominating function -/
lemma integrable_P : Integrable (fun y : Fin L → ℝ => ∑ ℓ, y ℓ ^ 4) (ν π) :=
  integrable_finsetSum _ fun ℓ _ =>
    integrable_coord π (continuous_pow 4) ℓ (integrable_pow4 S hπ ℓ)

lemma integral_P_le : ∫ y, ∑ ℓ, y ℓ ^ 4 ∂ν π ≤ L * M4 S := by
  rw [integral_finsetSum _ fun ℓ _ =>
    integrable_coord π (continuous_pow 4) ℓ (integrable_pow4 S hπ ℓ)]
  calc ∑ ℓ, ∫ y, y ℓ ^ 4 ∂ν π = ∑ ℓ, ∫ z, z ^ 4 ∂(π ℓ : Measure ℝ) := by
        congr 1; funext ℓ; exact integral_coord π (continuous_pow 4) ℓ
    _ ≤ ∑ _ℓ : Fin L, M4 S := Finset.sum_le_sum fun ℓ _ => integral_pow4_le S hπ ℓ
    _ = L * M4 S := by simp

omit hπ in
lemma integrable_of_bound {g : (Fin L → ℝ) → ℝ} (hg : Continuous g) {A B : ℝ}
    (hb : ∀ y, |g y| ≤ A + B * ∑ ℓ, y ℓ ^ 4) (hP : Integrable (fun y : Fin L → ℝ => ∑ ℓ, y ℓ ^ 4) (ν π)) :
    Integrable g (ν π) :=
  ((integrable_const A).add (hP.const_mul B)).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)


omit hπ in
lemma pow4_sum_le (a : Fin L → ℝ) : (∑ ℓ, a ℓ) ^ 4 ≤ (L : ℝ) ^ 3 * ∑ ℓ, a ℓ ^ 4 := by
  have h1 : (∑ ℓ, a ℓ) ^ 2 ≤ L * ∑ ℓ, a ℓ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
    simpa using this
  have h2 : (∑ ℓ, a ℓ ^ 2) ^ 2 ≤ L * ∑ ℓ, a ℓ ^ 4 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun ℓ => a ℓ ^ 2)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    refine this.trans (le_of_eq ?_)
    congr 1; exact Finset.sum_congr rfl fun ℓ _ => by ring
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  calc (∑ ℓ, a ℓ) ^ 4 = ((∑ ℓ, a ℓ) ^ 2) ^ 2 := by ring
    _ ≤ (L * ∑ ℓ, a ℓ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = L ^ 2 * (∑ ℓ, a ℓ ^ 2) ^ 2 := by ring
    _ ≤ L ^ 2 * (L * ∑ ℓ, a ℓ ^ 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (L : ℝ) ^ 3 * ∑ ℓ, a ℓ ^ 4 := by ring

omit hπ in
lemma add_pow4_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), sq_nonneg (a ^ 2 - b ^ 2), mul_self_nonneg (a * b),
    sq_nonneg (a ^ 2 + b ^ 2), mul_self_nonneg (a - b), sq_nonneg ((a - b) ^ 2)]

omit hπ in
lemma Δ_pow4 (hn : 1 ≤ n) (y : Fin L → ℝ) :
    Δ n y ^ 4 ≤ 8 * ((L : ℝ) ^ 3 * ∑ ℓ, y ℓ ^ 4 + 1) / (n : ℝ) ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ((Real.sqrt n)⁻¹) ^ 4 = 1 / (n : ℝ) ^ 2 := by
    rw [inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hnpos.le]; ring
  unfold Δ
  rw [mul_pow, hc]
  have h1 := add_pow4_le (∑ ℓ, y ℓ) (-1)
  have h2 := pow4_sum_le y
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right (by positivity)]
  have : (∑ ℓ, y ℓ + -1) = ∑ ℓ, y ℓ - 1 := by ring
  rw [this] at h1
  nlinarith

omit hπ in
lemma Δ_pow4' (hn : 1 ≤ n) (y : Fin L → ℝ) :
    Δ n y ^ 4 ≤ 8 * ((L : ℝ) ^ 3 * ∑ ℓ, y ℓ ^ 4 + 1) := by
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
  refine (Δ_pow4 hn y).trans ?_
  have : 0 ≤ 8 * ((L : ℝ) ^ 3 * ∑ ℓ, y ℓ ^ 4 + 1) := by
    have : 0 ≤ ∑ ℓ, y ℓ ^ 4 := Finset.sum_nonneg fun ℓ _ => by positivity
    positivity
  exact div_le_self this hn2

omit hπ in
lemma abs_le_one_add_pow4 (x : ℝ) : |x| ≤ 1 + x ^ 4 := by
  rcases le_or_gt |x| 1 with h | h
  · have : 0 ≤ x ^ 4 := by positivity
    linarith
  · have h1 : |x| ≤ |x| ^ 4 := by
      have : 1 ≤ |x| ^ 3 := one_le_pow₀ h.le
      nlinarith [abs_nonneg x]
    rw [show x ^ 4 = |x| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
    linarith

omit hπ in
lemma sq_le_one_add_pow4 (x : ℝ) : x ^ 2 ≤ 1 + x ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

omit hπ in
/-- the dominating bound `1 + Δ⁴ ≤ A + B P` -/
lemma one_add_Δ4 (hn : 1 ≤ n) (y : Fin L → ℝ) :
    1 + Δ n y ^ 4 ≤ 9 + 8 * (L : ℝ) ^ 3 * ∑ ℓ, y ℓ ^ 4 := by
  have := Δ_pow4' hn y; linarith

lemma integrable_Δ4 (hn : 1 ≤ n) : Integrable (fun y => Δ n y ^ 4) (ν π) :=
  integrable_of_bound ((continuous_Δ n).pow 4) (A := 9) (B := 8 * (L : ℝ) ^ 3)
    (fun y => by
      rw [abs_of_nonneg (by positivity)]; have := one_add_Δ4 hn y; linarith)
    (integrable_P S hπ)

lemma integrable_Δ2 (hn : 1 ≤ n) : Integrable (fun y => Δ n y ^ 2) (ν π) :=
  integrable_of_bound ((continuous_Δ n).pow 2) (A := 9) (B := 8 * (L : ℝ) ^ 3)
    (fun y => by
      rw [abs_of_nonneg (by positivity)]
      have := one_add_Δ4 hn y; have := sq_le_one_add_pow4 (Δ n y); linarith)
    (integrable_P S hπ)

lemma integrable_Δ (hn : 1 ≤ n) : Integrable (fun y => Δ n y) (ν π) :=
  integrable_of_bound (continuous_Δ n) (A := 9) (B := 8 * (L : ℝ) ^ 3)
    (fun y => by have := one_add_Δ4 hn y; have := abs_le_one_add_pow4 (Δ n y); linarith)
    (integrable_P S hπ)

/-- `E[Δ⁴] ≤ K₄ / n²` -/
lemma integral_Δ4_le (hn : 1 ≤ n) :
    ∫ y, Δ n y ^ 4 ∂ν π ≤ 8 * ((L : ℝ) ^ 3 * (L * M4 S) + 1) / (n : ℝ) ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hint : Integrable (fun y => 8 * ((L : ℝ) ^ 3 * ∑ ℓ, y ℓ ^ 4 + 1) / (n : ℝ) ^ 2) (ν π) :=
    ((((integrable_P S hπ).const_mul ((L : ℝ) ^ 3)).add (integrable_const 1)).const_mul 8).div_const _
  calc ∫ y, Δ n y ^ 4 ∂ν π ≤ ∫ y, 8 * ((L : ℝ) ^ 3 * ∑ ℓ, y ℓ ^ 4 + 1) / (n : ℝ) ^ 2 ∂ν π :=
        integral_mono (integrable_Δ4 S hπ hn) hint (fun y => Δ_pow4 hn y)
    _ = 8 * ((L : ℝ) ^ 3 * ∫ y, ∑ ℓ, y ℓ ^ 4 ∂ν π + 1) / (n : ℝ) ^ 2 := by
        rw [integral_div, integral_const_mul, integral_add ((integrable_P S hπ).const_mul _)
          (integrable_const 1), integral_const_mul]
        simp
    _ ≤ 8 * ((L : ℝ) ^ 3 * (L * M4 S) + 1) / (n : ℝ) ^ 2 := by
        gcongr
        exact integral_P_le S hπ


lemma integrable_id_π (ℓ : Fin L) : Integrable (fun z : ℝ => z) (π ℓ : Measure ℝ) :=
  ((integrable_const 1).add (integrable_pow4 S hπ ℓ)).mono' continuous_id.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_le_one_add_pow4 x)

lemma integrable_sq_π (ℓ : Fin L) : Integrable (fun z : ℝ => z ^ 2) (π ℓ : Measure ℝ) :=
  ((integrable_const 1).add (integrable_pow4 S hπ ℓ)).mono' (continuous_pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]; exact sq_le_one_add_pow4 x)

lemma integrable_Y : Integrable (fun y : Fin L → ℝ => ∑ ℓ, y ℓ) (ν π) :=
  integrable_finsetSum _ fun ℓ _ => integrable_coord π continuous_id' ℓ (integrable_id_π S hπ ℓ)

lemma integral_Y : ∫ y, ∑ ℓ, y ℓ ∂ν π = ∑ ℓ, mean (π ℓ) := by
  rw [integral_finsetSum _ fun ℓ _ => integrable_coord π continuous_id' ℓ (integrable_id_π S hπ ℓ)]
  congr 1; funext ℓ
  exact integral_coord π continuous_id' ℓ

omit hπ in
lemma sum_drift (n : ℕ) : ∑ ℓ, drift (π ℓ) (S.μ ℓ) n = Real.sqrt n * (∑ ℓ, mean (π ℓ) - 1) := by
  unfold drift
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  simp only [one_div]; exact S.heavy

lemma integral_Δ (hn : 1 ≤ n) :
    ∫ y, Δ n y ∂ν π = (n : ℝ)⁻¹ * ∑ ℓ, drift (π ℓ) (S.μ ℓ) n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Δ
  rw [integral_const_mul, integral_sub (integrable_Y S hπ) (integrable_const 1), integral_Y S hπ,
    sum_drift (π := π) S n]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have : (n : ℝ)⁻¹ * Real.sqrt n = (Real.sqrt n)⁻¹ := by
    field_simp; rw [Real.sq_sqrt hnpos.le]
  rw [← mul_assoc, this]

lemma variance_Y :
    Var[fun y : Fin L → ℝ => ∑ ℓ, y ℓ; ν π] = ∑ ℓ, 2 * halfVar (π ℓ) := by
  have hmem : ∀ ℓ, MemLp (fun z : ℝ => z) 2 (π ℓ : Measure ℝ) := fun ℓ =>
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).2 (integrable_sq_π S hπ ℓ)
  have h := variance_sum_pi (μ := fun ℓ => (π ℓ : Measure ℝ)) (X := fun _ (z : ℝ) => z) hmem
  have hf : (∑ i, fun ω : Fin L → ℝ => ω i) = fun y : Fin L → ℝ => ∑ ℓ, y ℓ := by
    funext y; simp [Finset.sum_apply]
  rw [hf] at h
  rw [h]
  congr 1; funext ℓ
  rw [variance_eq_integral measurable_id'.aemeasurable]
  unfold halfVar mean
  ring

lemma integral_Δ2 (hn : 1 ≤ n) :
    ∫ y, Δ n y ^ 2 ∂ν π =
      (n : ℝ)⁻¹ * (∑ ℓ, 2 * halfVar (π ℓ) + (∑ ℓ, drift (π ℓ) (S.μ ℓ) n) ^ 2 / n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set m := ∑ ℓ, mean (π ℓ) with hm
  have hY := integrable_Y S hπ
  have hYm : Integrable (fun y : Fin L → ℝ => (∑ ℓ, y ℓ - m) ^ 2) (ν π) := by
    have := (memLp_two_iff_integrable_sq (hY.sub (integrable_const m)).aestronglyMeasurable).1
    refine this ?_
    have hYsq : Integrable (fun y : Fin L → ℝ => (∑ ℓ, y ℓ) ^ 2) (ν π) := by
      refine integrable_of_bound (by fun_prop) (A := (L : ℝ) ^ 2) (B := L) (fun y => ?_)
        (integrable_P S hπ)
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := y)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      have h2 : ∑ ℓ, y ℓ ^ 2 ≤ ∑ ℓ, (1 + y ℓ ^ 4) :=
        Finset.sum_le_sum fun ℓ _ => sq_le_one_add_pow4 (y ℓ)
      rw [Finset.sum_add_distrib] at h2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
      have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have := mul_le_mul_of_nonneg_left h2 hL
      nlinarith
    exact (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 hYsq |>.sub (memLp_const m)
  have hvar : ∫ y, (∑ ℓ, y ℓ - m) ^ 2 ∂ν π = ∑ ℓ, 2 * halfVar (π ℓ) := by
    rw [← variance_Y S hπ, variance_eq_integral hY.aemeasurable, integral_Y S hπ]
  have hdrift : m - 1 = (Real.sqrt n)⁻¹ * ∑ ℓ, drift (π ℓ) (S.μ ℓ) n := by
    rw [sum_drift (π := π) S n, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hnpos).ne', one_mul]
  have hc : ((Real.sqrt n)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hnpos.le]
  have hexp : ∀ y : Fin L → ℝ, Δ n y ^ 2 = (n : ℝ)⁻¹ * ((∑ ℓ, y ℓ - m) ^ 2 +
      2 * (m - 1) * (∑ ℓ, y ℓ - m) + (m - 1) ^ 2) := by
    intro y; unfold Δ; rw [mul_pow, hc]; ring
  simp_rw [hexp]
  have i2 : Integrable (fun a : Fin L → ℝ => 2 * (m - 1) * (∑ ℓ, a ℓ - m)) (ν π) :=
    (hY.sub (integrable_const m)).const_mul _
  have e0 : ∫ a, 2 * (m - 1) * (∑ ℓ, a ℓ - m) ∂ν π = 0 := by
    rw [integral_const_mul, integral_sub (f := fun a : Fin L → ℝ => ∑ ℓ, a ℓ) (g := fun _ => m) hY
      (integrable_const m), integral_Y S hπ]
    simp [← hm]
  rw [integral_const_mul, integral_add (f := fun a : Fin L → ℝ => (∑ ℓ, a ℓ - m) ^ 2 +
      2 * (m - 1) * (∑ ℓ, a ℓ - m)) (g := fun _ => (m - 1) ^ 2) (hYm.add i2) (integrable_const _),
    integral_add (f := fun a : Fin L → ℝ => (∑ ℓ, a ℓ - m) ^ 2) hYm i2, e0, hvar]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, add_zero]
  rw [hdrift, mul_pow, hc]
  ring

end Moments


/-! ### The one-step expansion (63) -/

section OneStep

variable {L : ℕ} (S : Setting L)

lemma sum_Hbar {v₁ v₂ : ℝ} (b q : Fin L → ℝ) :
    ∑ ℓ, Hbar v₁ v₂ (b ℓ) (q ℓ) = v₁ * ∑ ℓ, b ℓ + v₂ * ∑ ℓ, q ℓ := by
  unfold Hbar
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun ℓ _ => by ring

/-- One step of the Lindley chain (the per-step content of (63)): with `w ∈ [0, R]` the current
state and `J ~ ⊗_ℓ π^ℓ` the next job sizes, the expected value of `u` at the next state equals
`u(w) + n⁻¹ Σ_ℓ H̄(u'(w), u''(w), b^{πℓ n}, q^{π^ℓ})` up to the Taylor errors. -/
theorem one_step {u : ℝ → ℝ} (hC : ContDiffOn ℝ 2 u (Ici 0)) (hd0 : d1 u 0 = 0) {C : ℝ}
    (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w)) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ D h₀ : ℝ, 0 ≤ D ∧ 0 < h₀ ∧ ∀ n : ℕ, 1 ≤ n → (Real.sqrt n)⁻¹ ≤ h₀ →
      ∀ π : Fin L → ProbabilityMeasure ℝ, (∀ ℓ, π ℓ ∈ S.cls n ℓ) → ∀ w : ℝ, 0 ≤ w → w ≤ R →
      |∫ y, u (max (w + Δ n y) 0) ∂ν π - u w -
          (n : ℝ)⁻¹ * ∑ ℓ, Hbar (d1 u w) (d2 u w) (drift (π ℓ) (S.μ ℓ) n) (halfVar (π ℓ)) -
          d2 u w * (∑ ℓ, drift (π ℓ) (S.μ ℓ) n) ^ 2 / (2 * (n : ℝ) ^ 2)| ≤
        ε * ∫ y, Δ n y ^ 2 ∂ν π + 2 * ε * ∫ y, max (-(w + Δ n y)) 0 ∂ν π +
          D * ∫ y, Δ n y ^ 4 ∂ν π := by
  obtain ⟨D, h₀, hD, hh₀, hT⟩ := taylor_step hC hd0 hg hR hε
  refine ⟨D, h₀, hD, hh₀, fun n hn hc π hπ w hw0 hwR => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hC0 : 0 ≤ C := by
    have := hg 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
  have hP := integrable_P S hπ
  have hΔ := integrable_Δ S hπ hn
  have hΔ2 := integrable_Δ2 S hπ hn
  have hΔ4 := integrable_Δ4 S hπ hn
  -- the integrand
  have hcont : Continuous fun y => u (max (w + Δ n y) 0) :=
    hC.continuousOn.comp_continuous (by have := continuous_Δ (L := L) n; fun_prop)
      (fun y => show (0:ℝ) ≤ max (w + Δ n y) 0 from le_max_right _ _)
  have hū : Integrable (fun y => u (max (w + Δ n y) 0)) (ν π) := by
    refine integrable_of_bound hcont (A := C * (1 + R) + 9 * C) (B := C * (8 * (L : ℝ) ^ 3))
      (fun y => ?_) hP
    have h1 := hg _ (le_max_right (w + Δ n y) 0)
    have h2 : max (w + Δ n y) 0 ≤ R + |Δ n y| := by
      apply max_le
      · linarith [le_abs_self (Δ n y)]
      · positivity
    have h3 := abs_le_one_add_pow4 (Δ n y)
    have h4 := one_add_Δ4 hn y
    calc |u (max (w + Δ n y) 0)| ≤ C * (1 + max (w + Δ n y) 0) := h1
      _ ≤ C * (1 + (R + (9 + 8 * (L : ℝ) ^ 3 * ∑ ℓ, y ℓ ^ 4))) := by gcongr; linarith
      _ = C * (1 + R) + 9 * C + C * (8 * (L : ℝ) ^ 3) * ∑ ℓ, y ℓ ^ 4 := by ring
  have hr : Integrable (fun y => max (-(w + Δ n y)) 0) (ν π) := by
    refine hΔ.abs.mono' (show Continuous (fun y => max (-(w + Δ n y)) 0) by
      have := continuous_Δ (L := L) n; fun_prop).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · linarith [neg_abs_le (Δ n y)]
    · exact abs_nonneg _
  set E : (Fin L → ℝ) → ℝ := fun y => u (max (w + Δ n y) 0) - u w - d1 u w * Δ n y -
    d2 u w * Δ n y ^ 2 / 2 with hEdef
  have hE : Integrable E (ν π) :=
    ((hū.sub (integrable_const _)).sub (hΔ.const_mul _)).sub ((hΔ2.const_mul _).div_const 2)
  have hIE : ∫ y, E y ∂ν π = ∫ y, u (max (w + Δ n y) 0) ∂ν π - u w - d1 u w * ∫ y, Δ n y ∂ν π -
      d2 u w * (∫ y, Δ n y ^ 2 ∂ν π) / 2 := by
    rw [hEdef]
    rw [integral_sub (f := fun y => u (max (w + Δ n y) 0) - u w - d1 u w * Δ n y)
        (g := fun y => d2 u w * Δ n y ^ 2 / 2)
        ((hū.sub (integrable_const _)).sub (hΔ.const_mul _)) ((hΔ2.const_mul _).div_const 2),
      integral_sub (f := fun y => u (max (w + Δ n y) 0) - u w) (g := fun y => d1 u w * Δ n y)
        (hū.sub (integrable_const _)) (hΔ.const_mul _),
      integral_sub (f := fun y => u (max (w + Δ n y) 0)) (g := fun _ => u w) hū (integrable_const _),
      integral_const_mul, integral_div, integral_const_mul]
    simp
  -- the pointwise Taylor bound, a.e.
  have hbound : ∀ᵐ y ∂ν π, ‖E y‖ ≤ ε * Δ n y ^ 2 + 2 * ε * max (-(w + Δ n y)) 0 +
      D * Δ n y ^ 4 := by
    filter_upwards [ae_nonneg S hπ] with y hy
    rw [Real.norm_eq_abs]
    refine hT w hw0 hwR (Δ n y) ?_
    have : -(Real.sqrt n)⁻¹ ≤ Δ n y := by
      unfold Δ
      have hs : 0 ≤ ∑ ℓ, y ℓ := Finset.sum_nonneg fun ℓ _ => hy ℓ
      have hc0 : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
      nlinarith
    linarith
  have hgint : Integrable (fun y => ε * Δ n y ^ 2 + 2 * ε * max (-(w + Δ n y)) 0 +
      D * Δ n y ^ 4) (ν π) := ((hΔ2.const_mul _).add (hr.const_mul _)).add (hΔ4.const_mul _)
  have hint := norm_integral_le_of_norm_le hgint hbound
  rw [Real.norm_eq_abs, integral_add (f := fun y => ε * Δ n y ^ 2 + 2 * ε * max (-(w + Δ n y)) 0)
      (g := fun y => D * Δ n y ^ 4) ((hΔ2.const_mul _).add (hr.const_mul _)) (hΔ4.const_mul _),
    integral_add (f := fun y => ε * Δ n y ^ 2) (g := fun y => 2 * ε * max (-(w + Δ n y)) 0)
      (hΔ2.const_mul _) (hr.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at hint
  -- the drift/variance identity
  rw [hIE, integral_Δ S hπ hn] at hint
  have hsum := sum_Hbar (v₁ := d1 u w) (v₂ := d2 u w) (fun ℓ => drift (π ℓ) (S.μ ℓ) n)
    (fun ℓ => halfVar (π ℓ))
  rw [hsum]
  have hq : ∑ ℓ, 2 * halfVar (π ℓ) = 2 * ∑ ℓ, halfVar (π ℓ) := by rw [Finset.mul_sum]
  convert hint using 2
  rw [integral_Δ2 S hπ hn, hq]
  field_simp
  ring


section Export

variable {π : Fin L → ProbabilityMeasure ℝ} {n : ℕ} (hπ : ∀ ℓ, π ℓ ∈ S.cls n ℓ)
include hπ

lemma integrable_r (hn : 1 ≤ n) (w : ℝ) (hw0 : 0 ≤ w) :
    Integrable (fun y => max (-(w + Δ n y)) 0) (ν π) := by
  refine (integrable_Δ S hπ hn).abs.mono' (show Continuous (fun y => max (-(w + Δ n y)) 0) by
    have := continuous_Δ (L := L) n; fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · linarith [neg_abs_le (Δ n y)]
  · exact abs_nonneg _

lemma integrable_wplus (hn : 1 ≤ n) (w : ℝ) :
    Integrable (fun y => max (w + Δ n y) 0) (ν π) := by
  refine ((integrable_const |w|).add (integrable_Δ S hπ hn).abs).mono'
    (show Continuous (fun y => max (w + Δ n y) 0) by
      have := continuous_Δ (L := L) n; fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  show _ ≤ |w| + |Δ n y|
  apply max_le
  · linarith [le_abs_self w, le_abs_self (Δ n y)]
  · positivity

lemma integral_wplus (hn : 1 ≤ n) (w : ℝ) (hw0 : 0 ≤ w) :
    ∫ y, max (w + Δ n y) 0 ∂ν π =
      w + ∫ y, Δ n y ∂ν π + ∫ y, max (-(w + Δ n y)) 0 ∂ν π := by
  have h : (fun y : Fin L → ℝ => max (w + Δ n y) 0) =
      fun y : Fin L → ℝ => (w + Δ n y) + max (-(w + Δ n y)) 0 := by
    funext y; exact (reflect_facts w (Δ n y) hw0).1
  rw [h, integral_add (f := fun y : Fin L → ℝ => w + Δ n y)
      ((integrable_const w).add (integrable_Δ S hπ hn)) (integrable_r S hπ hn w hw0),
    integral_add (f := fun _ : Fin L → ℝ => w) (integrable_const w) (integrable_Δ S hπ hn)]
  simp

lemma integral_abs_Δ_le (hn : 1 ≤ n) :
    ∫ y, |Δ n y| ∂ν π ≤ 9 + 8 * (L : ℝ) ^ 3 * (L * M4 S) := by
  have hb : Integrable (fun y : Fin L → ℝ => 9 + 8 * (L : ℝ) ^ 3 * ∑ ℓ, y ℓ ^ 4) (ν π) :=
    (integrable_const _).add ((integrable_P S hπ).const_mul _)
  calc ∫ y, |Δ n y| ∂ν π ≤ ∫ y, (9 + 8 * (L : ℝ) ^ 3 * ∑ ℓ, y ℓ ^ 4) ∂ν π :=
        integral_mono (integrable_Δ S hπ hn).abs hb fun y => by
          have := one_add_Δ4 hn y; have := abs_le_one_add_pow4 (Δ n y); linarith
    _ = 9 + 8 * (L : ℝ) ^ 3 * ∫ y, ∑ ℓ, y ℓ ^ 4 ∂ν π := by
        rw [integral_add (integrable_const _) ((integrable_P S hπ).const_mul _), integral_const_mul]
        simp
    _ ≤ 9 + 8 * (L : ℝ) ^ 3 * (L * M4 S) := by
        gcongr
        exact integral_P_le S hπ

lemma integrable_ubar {u : ℝ → ℝ} (hC : ContDiffOn ℝ 2 u (Ici 0)) {C : ℝ}
    (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w)) (hn : 1 ≤ n) (w : ℝ) :
    Integrable (fun y => u (max (w + Δ n y) 0)) (ν π) := by
  have hC0 : 0 ≤ C := by
    have := hg 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
  have hcont : Continuous fun y => u (max (w + Δ n y) 0) :=
    hC.continuousOn.comp_continuous (by have := continuous_Δ (L := L) n; fun_prop)
      (fun y => show (0:ℝ) ≤ max (w + Δ n y) 0 from le_max_right _ _)
  refine ((integrable_const (C * (1 + |w|))).add ((integrable_Δ S hπ hn).abs.const_mul C)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  show _ ≤ C * (1 + |w|) + C * |Δ n y|
  refine (hg _ (le_max_right _ _)).trans ?_
  have : max (w + Δ n y) 0 ≤ |w| + |Δ n y| := by
    apply max_le
    · linarith [le_abs_self w, le_abs_self (Δ n y)]
    · positivity
  nlinarith

end Export

end OneStep

end HighUncertHT.Game.V1

open HighUncertHT.Game in
theorem solution {L : ℕ} (S : Setting L) {u : ℝ → ℝ} (hC : ContDiffOn ℝ 2 u (Set.Ici 0))
    (hd0 : d1 u 0 = 0) {C : ℝ} (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w)) {R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ D h₀ : ℝ, 0 ≤ D ∧ 0 < h₀ ∧ ∀ n : ℕ, 1 ≤ n → (Real.sqrt n)⁻¹ ≤ h₀ →
      ∀ π : Fin L → ProbabilityMeasure ℝ, (∀ ℓ, π ℓ ∈ S.cls n ℓ) → ∀ w : ℝ, 0 ≤ w → w ≤ R →
      |∫ y, u (max (w + (Real.sqrt n)⁻¹ * (∑ ℓ, y ℓ - 1)) 0)
            ∂(Measure.pi fun ℓ => (π ℓ : Measure ℝ)) - u w -
          (n : ℝ)⁻¹ * ∑ ℓ, Hbar (d1 u w) (d2 u w) (drift (π ℓ) (S.μ ℓ) n) (halfVar (π ℓ)) -
          d2 u w * (∑ ℓ, drift (π ℓ) (S.μ ℓ) n) ^ 2 / (2 * (n : ℝ) ^ 2)| ≤
        ε * ∫ y, ((Real.sqrt n)⁻¹ * (∑ ℓ, y ℓ - 1)) ^ 2 ∂(Measure.pi fun ℓ => (π ℓ : Measure ℝ)) +
        2 * ε * ∫ y, max (-(w + (Real.sqrt n)⁻¹ * (∑ ℓ, y ℓ - 1))) 0
            ∂(Measure.pi fun ℓ => (π ℓ : Measure ℝ)) +
        D * ∫ y, ((Real.sqrt n)⁻¹ * (∑ ℓ, y ℓ - 1)) ^ 4 ∂(Measure.pi fun ℓ => (π ℓ : Measure ℝ)) :=
  HighUncertHT.Game.V1.one_step S hC hd0 hg hR hε
