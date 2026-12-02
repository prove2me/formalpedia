-- Prove2me | solution 1 for HighUncertHT.Game.lindley_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:29:27.194352+00:00
-- url     : https://prove2.me/submissions/b677d09a-6e4f-472b-b299-3d597c4a0a4a

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Definitions.hex_5f.hex_d3.Def_HighUncertHT_Game_HJB
import Definitions.hex_73.hex_35.Def_HighUncertHT_Game_Lindley
import Theorems.hex_b4.hex_86.Thm_HighUncertHT_Game_Kn_bounded
import Theorems.hex_51.hex_61.Thm_HighUncertHT_Game_lindley_lemma_3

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


open MeasureTheory ProbabilityTheory Filter Topology Preorder Set
open scoped ENNReal

namespace HighUncertHT.Game.V2
open V1

variable {L : ℕ} {S : Setting L} {n : ℕ} (f : AdversaryControl S n)

abbrev Ω (L : ℕ) := ℕ → Fin L → ℝ
abbrev Hist (L : ℕ) (m : ℕ) := (i : Finset.Iic m) → (Fin L → ℝ)

instance law_isProb : IsProbabilityMeasure f.law := by
  unfold AdversaryControl.law; infer_instance

lemma joint_eq (m : ℕ) :
    f.law.map (fun x => (frestrictLe m x, x (m + 1))) = f.law.map (frestrictLe m) ⊗ₘ f.kernel m := by
  unfold AdversaryControl.law
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm

lemma measurable_joint (m : ℕ) :
    Measurable (fun x : Ω L => (frestrictLe m x, x (m + 1))) := by fun_prop

lemma lintegral_joint (m : ℕ) {F : Hist L m × (Fin L → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (frestrictLe m ω, ω (m + 1)) ∂f.law =
      ∫⁻ x, ∫⁻ y, F (x, y) ∂(f.kernel m x) ∂(f.law.map (frestrictLe m)) := by
  rw [← lintegral_map hF (measurable_joint m), joint_eq, Measure.lintegral_compProd hF]

lemma integral_joint (m : ℕ) {F : Hist L m × (Fin L → ℝ) → ℝ} (hF : StronglyMeasurable F)
    (hint : Integrable (fun ω => F (frestrictLe m ω, ω (m + 1))) f.law) :
    ∫ ω, F (frestrictLe m ω, ω (m + 1)) ∂f.law =
      ∫ x, ∫ y, F (x, y) ∂(f.kernel m x) ∂(f.law.map (frestrictLe m)) := by
  have hint' : Integrable F (f.law.map (fun x => (frestrictLe m x, x (m + 1)))) :=
    (integrable_map_measure hF.aestronglyMeasurable (measurable_joint m).aemeasurable).2 hint
  rw [← integral_map (measurable_joint m).aemeasurable hF.aestronglyMeasurable]
  rw [joint_eq] at hint' ⊢
  exact Measure.integral_compProd hint'

lemma integral_joint_le (m : ℕ) {F : Hist L m × (Fin L → ℝ) → ℝ} (hF : StronglyMeasurable F)
    (hint : Integrable (fun ω => F (frestrictLe m ω, ω (m + 1))) f.law) {H : Hist L m → ℝ}
    (hH : Integrable H (f.law.map (frestrictLe m))) (hle : ∀ x, ∫ y, F (x, y) ∂(f.kernel m x) ≤ H x) :
    ∫ ω, F (frestrictLe m ω, ω (m + 1)) ∂f.law ≤ ∫ ω, H (frestrictLe m ω) ∂f.law := by
  have hint' : Integrable F (f.law.map (fun x => (frestrictLe m x, x (m + 1)))) :=
    (integrable_map_measure hF.aestronglyMeasurable (measurable_joint m).aemeasurable).2 hint
  rw [joint_eq] at hint'
  have hin : Integrable (fun x => ∫ y, F (x, y) ∂(f.kernel m x)) (f.law.map (frestrictLe m)) := by
    have h2 := hint'
    rw [Measure.compProd] at h2
    have := h2.integral_compProd
    simpa [Kernel.prodMkLeft_apply, Kernel.const_apply] using this
  rw [integral_joint f m hF hint, ← integral_map (measurable_frestrictLe m).aemeasurable
    hH.aestronglyMeasurable]
  exact integral_mono hin hH hle

lemma kernel_pi (m : ℕ) (x : Hist L m) :
    f.kernel m x = ν (fun ℓ => f.policy m x ℓ) := f.kernel_eq m x

lemma policy_mem' (m : ℕ) (x : Hist L m) : ∀ ℓ, f.policy m x ℓ ∈ S.cls n ℓ :=
  fun ℓ => f.policy_mem m x ℓ

/-! ### Histories -/

/-- a history extended by `0` beyond `k` -/
def ext (k : ℕ) (x : Hist L k) : Ω L := fun j => if h : j ≤ k then x ⟨j, Finset.mem_Iic.2 h⟩ else 0

lemma measurable_ext (k : ℕ) : Measurable (ext (L := L) k) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j ≤ k
  · simp only [ext, dif_pos h]; exact measurable_pi_apply _
  · simp only [ext, dif_neg h]; exact measurable_const

lemma ext_frestrict (k : ℕ) (ω : Ω L) {j : ℕ} (hj : j ≤ k) : ext k (frestrictLe k ω) j = ω j := by
  simp [ext, hj, frestrictLe]

lemma lindley_congr' (n : ℕ) {J J' : Ω L} {m : ℕ} (h : ∀ i, 1 ≤ i → i ≤ m → J i = J' i) :
    lindley n J m = lindley n J' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [lindley, lindley, ih (fun i h1 h2 => h i h1 (by omega)), h (m + 1) (Nat.succ_pos m) le_rfl]

lemma lindley_ext (k : ℕ) (ω : Ω L) {j : ℕ} (hj : j ≤ k) :
    lindley n (ext k (frestrictLe k ω)) j = lindley n ω j :=
  lindley_congr' n fun i _ hi => ext_frestrict k ω (hi.trans hj)

lemma measurable_lindley (n m : ℕ) : Measurable (fun J : Ω L => lindley n J m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    simp only [lindley]
    have h2 : Measurable (fun J : Ω L => ∑ ℓ, J (m + 1) ℓ) :=
      Finset.measurable_sum _ fun ℓ _ => (measurable_pi_apply ℓ).comp (measurable_pi_apply (m + 1))
    exact (ih.add (measurable_const.mul (h2.sub measurable_const))).max measurable_const

lemma lindley_nonneg (n : ℕ) (J : Ω L) (m : ℕ) : 0 ≤ lindley n J m := by
  cases m with
  | zero => simp [lindley]
  | succ m => exact le_max_right _ _

lemma lindley_succ (n : ℕ) (J : Ω L) (m : ℕ) :
    lindley n J (m + 1) = max (lindley n J m + Δ n (J (m + 1))) 0 := rfl

/-! ### The good event `{max_{j ≤ k} W_j ≤ R}` -/

variable (n) in
/-- `max_{j ≤ k} W_j ≤ R` -/
def Good (R : ℝ) (k : ℕ) (J : Ω L) : Prop := ∀ j ≤ k, lindley n J j ≤ R

lemma measurableSet_good (R : ℝ) (k : ℕ) : MeasurableSet {J : Ω L | Good n R k J} := by
  have : {J : Ω L | Good n R k J} = ⋂ j ∈ Finset.range (k + 1), {J | lindley n J j ≤ R} := by
    ext J; simp [Good, Nat.lt_succ_iff]
  rw [this]
  exact MeasurableSet.biInter (Finset.range (k + 1)).countable_toSet fun j _ =>
    measurableSet_le (measurable_lindley n j) measurable_const

lemma good_ext_iff (R : ℝ) (k : ℕ) (ω : Ω L) :
    Good n R k (ext k (frestrictLe k ω)) ↔ Good n R k ω := by
  constructor
  · intro h j hj; rw [← lindley_ext k ω hj]; exact h j hj
  · intro h j hj; rw [lindley_ext k ω hj]; exact h j hj

lemma good_mono {R : ℝ} {k : ℕ} {J : Ω L} (h : Good n R (k + 1) J) : Good n R k J :=
  fun j hj => h j (hj.trans (Nat.le_succ k))

lemma good_zero {R : ℝ} (hR : 0 ≤ R) (J : Ω L) : Good n R 0 J := by
  intro j hj
  have : j = 0 := by omega
  subst this; simpa [lindley] using hR


/-! ### Pathwise telescoping up to the exit time -/

lemma good_of_le {g : ℕ → Prop} (hmono : ∀ k, g (k + 1) → g k) {i k : ℕ} (hik : i ≤ k) (hk : g k) :
    g i := by
  induction k with
  | zero => have : i = 0 := by omega
            subst this; exact hk
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hik) with h | h
    · exact ih (Nat.lt_succ_iff.1 h) (hmono k hk)
    · rw [h]; exact hk

lemma telescope (a : ℕ → ℝ) (g : ℕ → Prop) [DecidablePred g] (hmono : ∀ k, g (k + 1) → g k)
    (K : ℕ) : ∃ j ≤ K, ∑ k ∈ Finset.range K, (if g k then a (k + 1) - a k else 0) = a j - a 0 ∧
      (j = K ∨ ¬ g j) := by
  induction K with
  | zero => exact ⟨0, le_rfl, by simp, Or.inl rfl⟩
  | succ K ih =>
    obtain ⟨j, hjK, hsum, hj⟩ := ih
    rw [Finset.sum_range_succ, hsum]
    by_cases hg : g K
    · have hjK' : j = K := by
        rcases hj with h | h
        · exact h
        · exact absurd (good_of_le hmono hjK hg) h
      refine ⟨K + 1, le_rfl, ?_, Or.inl rfl⟩
      rw [if_pos hg, hjK']; ring
    · refine ⟨j, hjK.trans (Nat.le_succ K), by rw [if_neg hg]; ring, Or.inr ?_⟩
      rcases hj with h | h
      · rw [h]; exact hg
      · exact h

/-! ### The step functions -/

section Step

variable {u : ℝ → ℝ} (hC : ContDiffOn ℝ 2 u (Ici 0)) (σ ε R : ℝ)

variable (n) in
/-- the discount factor `ρ = e^{-1/n}` -/
noncomputable def ρ : ℝ := Real.exp (-(1 / (n : ℝ)))

lemma ρ_pos : 0 < ρ n := Real.exp_pos _

lemma ρ_le_one : ρ n ≤ 1 := by
  have : (0 : ℝ) ≤ 1 / n := by positivity
  exact Real.exp_le_one_iff.2 (by linarith)

lemma one_sub_ρ_le (hn : 1 ≤ n) : 1 - ρ n ≤ 1 / n := by
  have := Real.add_one_le_exp (-(1 / (n : ℝ)))
  unfold ρ; linarith

lemma γ_nonneg (hn : 1 ≤ n) : 0 ≤ 1 - ρ n - ρ n / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.add_one_le_exp (1 / (n : ℝ))
  have h2 : ρ n * Real.exp (1 / (n : ℝ)) = 1 := by
    unfold ρ; rw [← Real.exp_add]; simp
  have h3 : ρ n * (1 / n + 1) ≤ 1 := by
    calc ρ n * (1 / n + 1) ≤ ρ n * Real.exp (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h (ρ_pos).le
      _ = 1 := h2
  have : ρ n / n = ρ n * (1 / n) := by ring
  linarith

lemma γ_le (hn : 1 ≤ n) : 1 - ρ n - ρ n / n ≤ 1 / (n : ℝ) ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set x := 1 / (n : ℝ) with hx
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_pos (by positivity), hx, div_le_one hnpos]; exact_mod_cast hn
  have h := Real.abs_exp_sub_one_sub_id_le hx1
  have h2 : ρ n * Real.exp x = 1 := by
    unfold ρ; rw [← Real.exp_add]; simp [hx]
  have hρ1 := ρ_le_one (n := n)
  have hρ0 := ρ_pos (n := n)
  -- `1 - ρ - ρ x = ρ (e^x - 1 - x)`
  have e : 1 - ρ n - ρ n / n = ρ n * (Real.exp x - 1 - x) := by
    rw [mul_sub, mul_sub, h2, hx]; ring
  rw [e]
  have : Real.exp x - 1 - x ≤ x ^ 2 := (le_abs_self _).trans h
  have hx2 : x ^ 2 = 1 / (n : ℝ) ^ 2 := by rw [hx]; ring
  rw [← hx2]
  have h0 : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
  nlinarith

variable (n) in
/-- `A_k(v) = ρ^k (σ u(v⁺) - 2 ε v)` -/
noncomputable def A (k : ℕ) (v : ℝ) : ℝ := ρ n ^ k * (σ * u (max v 0) - 2 * ε * v)

include hC in
lemma continuous_ubar : Continuous fun v : ℝ => u (max v 0) :=
  hC.continuousOn.comp_continuous (by fun_prop) (fun v => show (0 : ℝ) ≤ max v 0 from le_max_right _ _)

include hC in
lemma continuous_A (k : ℕ) : Continuous (A (u := u) n σ ε k) := by
  unfold A
  exact continuous_const.mul ((continuous_const.mul (continuous_ubar hC)).sub
    (continuous_const.mul continuous_id))

variable (n) in
/-- the stopped one-step increment, as a function of (history, next job sizes) -/
noncomputable def Fstep (k : ℕ) (p : Hist L k × (Fin L → ℝ)) : ℝ := by
  classical
  exact if Good n R k (ext k p.1) then
    A (u := u) n σ ε (k + 1) (max (lindley n (ext k p.1) k + Δ n p.2) 0) -
      A (u := u) n σ ε k (lindley n (ext k p.1) k)
  else 0

include hC in
lemma measurable_Fstep (k : ℕ) : Measurable (Fstep (u := u) n σ ε R (L := L) k) := by
  classical
  unfold Fstep
  have hl : Measurable (fun p : Hist L k × (Fin L → ℝ) => lindley n (ext k p.1) k) :=
    (measurable_lindley n k).comp ((measurable_ext k).comp measurable_fst)
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurable_ext k).comp measurable_fst (measurableSet_good R k)
  · refine ((continuous_A (n := n) hC σ ε (k + 1)).measurable.comp ?_).sub
      ((continuous_A (n := n) hC σ ε k).measurable.comp hl)
    exact (hl.add ((continuous_Δ n).measurable.comp measurable_snd)).max measurable_const

lemma Fstep_joint (k : ℕ) (ω : Ω L) [Decidable (Good n R k ω)] :
    Fstep (u := u) n σ ε R k (frestrictLe k ω, ω (k + 1)) =
      if Good n R k ω then A (u := u) n σ ε (k + 1) (lindley n ω (k + 1)) -
        A (u := u) n σ ε k (lindley n ω k) else 0 := by
  classical
  unfold Fstep
  simp only [good_ext_iff, lindley_ext k ω le_rfl, lindley_succ]


lemma abs_A_le {C : ℝ} (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w)) (hε : 0 ≤ ε) (j : ℕ) {v : ℝ}
    (hv : 0 ≤ v) : |A (u := u) n σ ε j v| ≤ (|σ| * C + 2 * ε) * (1 + v) := by
  unfold A
  rw [max_eq_left hv, abs_mul, abs_pow, abs_of_pos ρ_pos]
  have h1 : ρ n ^ j ≤ 1 := pow_le_one₀ ρ_pos.le ρ_le_one
  have h2 : |σ * u v - 2 * ε * v| ≤ (|σ| * C + 2 * ε) * (1 + v) := by
    have := abs_sub (σ * u v) (2 * ε * v)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * ε), abs_of_nonneg hv] at this
    have h3 : |σ| * |u v| ≤ |σ| * (C * (1 + v)) := mul_le_mul_of_nonneg_left (hg v hv) (abs_nonneg σ)
    nlinarith
  calc ρ n ^ j * |σ * u v - 2 * ε * v| ≤ 1 * |σ * u v - 2 * ε * v| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h2

lemma abs_Fstep_le {C : ℝ} (hC0 : 0 ≤ C) (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w))
    (hε : 0 ≤ ε) (hR : 0 ≤ R) (k : ℕ) (p : Hist L k × (Fin L → ℝ)) :
    |Fstep (u := u) n σ ε R k p| ≤
      2 * (|σ| * C + 2 * ε) * (1 + R) + (|σ| * C + 2 * ε) * |Δ n p.2| := by
  classical
  have hB : 0 ≤ |σ| * C + 2 * ε := by positivity
  unfold Fstep
  split_ifs with hgood
  · set w := lindley n (ext k p.1) k
    have hw0 : 0 ≤ w := lindley_nonneg n _ k
    have hwR : w ≤ R := hgood k le_rfl
    have h1 := abs_A_le σ ε hg hε (n := n) (k + 1) (le_max_right (w + Δ n p.2) 0)
    have h2 := abs_A_le σ ε hg hε (n := n) k hw0
    have hv : max (w + Δ n p.2) 0 ≤ R + |Δ n p.2| := by
      apply max_le
      · linarith [le_abs_self (Δ n p.2)]
      · positivity
    have := abs_sub (A (u := u) n σ ε (k + 1) (max (w + Δ n p.2) 0)) (A (u := u) n σ ε k w)
    have h3 : (|σ| * C + 2 * ε) * (1 + max (w + Δ n p.2) 0) ≤
        (|σ| * C + 2 * ε) * (1 + (R + |Δ n p.2|)) := by gcongr
    have h4 : (|σ| * C + 2 * ε) * (1 + w) ≤ (|σ| * C + 2 * ε) * (1 + R) := by gcongr
    nlinarith
  · simp only [abs_zero]
    have h5 : 0 ≤ (|σ| * C + 2 * ε) * |Δ n p.2| := mul_nonneg hB (abs_nonneg _)
    have : 0 ≤ 2 * (|σ| * C + 2 * ε) * (1 + R) := by positivity
    linarith


end Step

/-- the per-step inequality, pure arithmetic -/
lemma step_arith {ρ P nr σ ε R C w uw I Hs Sb m2 m4 rr d D η₁ B M2 K2 K4 : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hn : 1 ≤ nr)
    (hγ0 : 0 ≤ 1 - ρ - ρ / nr) (hγ1 : 1 - ρ - ρ / nr ≤ 1 / nr ^ 2) (h1ρ : 1 - ρ ≤ 1 / nr)
    (hσ : |σ| = 1) (hε : 0 ≤ ε) (hw0 : 0 ≤ w) (hwR : w ≤ R) (huw : |uw| ≤ C * (1 + R))
    (hI : |I - uw - nr⁻¹ * Hs - d * Sb ^ 2 / (2 * nr ^ 2)| ≤ ε * m2 + 2 * ε * rr + D * m4)
    (hgap : σ * (Hs - (uw - w)) ≤ η₁) (hη₁ : 0 ≤ η₁) (hSb : |Sb| ≤ B) (hm2 : m2 ≤ K2 / nr)
    (hm4 : m4 ≤ K4 / nr ^ 2) (hd : |d| ≤ M2) (hD : 0 ≤ D) (hK2 : 0 ≤ K2) (hK4 : 0 ≤ K4) :
    P * ρ * (σ * I - 2 * ε * (w + nr⁻¹ * Sb + rr)) - P * (σ * uw - 2 * ε * w) ≤
      -σ * (1 - ρ) * P * w + ((C * (1 + R) + R) / nr ^ 2 + 2 * ε * R / nr + η₁ / nr +
        M2 * B ^ 2 / (2 * nr ^ 2) + 2 * ε * B / nr + ε * K2 / nr + D * K4 / nr ^ 2) := by
  have hnpos : 0 < nr := by linarith
  set X := uw + nr⁻¹ * Hs + d * Sb ^ 2 / (2 * nr ^ 2)
  have hIX : |I - X| ≤ ε * m2 + 2 * ε * rr + D * m4 := by
    convert hI using 2; simp only [X]; ring
  have a1 : σ * (I - X) ≤ |I - X| := by
    calc σ * (I - X) ≤ |σ * (I - X)| := le_abs_self _
      _ = |I - X| := by rw [abs_mul, hσ, one_mul]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hSb
  have hM20 : 0 ≤ M2 := (abs_nonneg _).trans hd
  have hSb2 : Sb ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hSb 2
  have a2 : σ * (d * Sb ^ 2 / (2 * nr ^ 2)) ≤ M2 * B ^ 2 / (2 * nr ^ 2) := by
    calc σ * (d * Sb ^ 2 / (2 * nr ^ 2)) ≤ |σ * (d * Sb ^ 2 / (2 * nr ^ 2))| := le_abs_self _
      _ = |d| * Sb ^ 2 / (2 * nr ^ 2) := by
          rw [abs_mul, hσ, one_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg Sb),
            abs_of_pos (by positivity : (0:ℝ) < 2 * nr ^ 2)]
      _ ≤ M2 * B ^ 2 / (2 * nr ^ 2) := by gcongr
  have a3 : -(2 * ε * (nr⁻¹ * Sb)) ≤ 2 * ε * B / nr := by
    have : -(nr⁻¹ * Sb) ≤ nr⁻¹ * B := by
      have := neg_abs_le Sb
      have hi : 0 ≤ nr⁻¹ := inv_nonneg.2 hnpos.le
      nlinarith
    calc -(2 * ε * (nr⁻¹ * Sb)) = 2 * ε * (-(nr⁻¹ * Sb)) := by ring
      _ ≤ 2 * ε * (nr⁻¹ * B) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * ε * B / nr := by ring
  have a4 : σ * (nr⁻¹ * Hs) ≤ nr⁻¹ * (σ * (uw - w)) + η₁ / nr := by
    have hi : 0 ≤ nr⁻¹ := inv_nonneg.2 hnpos.le
    have := mul_le_mul_of_nonneg_left hgap hi
    have e : σ * (nr⁻¹ * Hs) = nr⁻¹ * (σ * (Hs - (uw - w))) + nr⁻¹ * (σ * (uw - w)) := by ring
    rw [e, div_eq_inv_mul]; linarith
  have a5 : ε * m2 ≤ ε * K2 / nr := by
    calc ε * m2 ≤ ε * (K2 / nr) := mul_le_mul_of_nonneg_left hm2 hε
      _ = ε * K2 / nr := by ring
  have a6 : D * m4 ≤ D * K4 / nr ^ 2 := by
    calc D * m4 ≤ D * (K4 / nr ^ 2) := mul_le_mul_of_nonneg_left hm4 hD
      _ = D * K4 / nr ^ 2 := by ring
  set Y := η₁ / nr + M2 * B ^ 2 / (2 * nr ^ 2) + ε * K2 / nr + D * K4 / nr ^ 2 + 2 * ε * B / nr
  have hY0 : 0 ≤ Y := by positivity
  have hZ : σ * I - 2 * ε * (w + nr⁻¹ * Sb + rr) ≤
      σ * uw + nr⁻¹ * (σ * (uw - w)) - 2 * ε * w + Y := by
    have e : σ * I - 2 * ε * (w + nr⁻¹ * Sb + rr) = σ * uw + σ * (nr⁻¹ * Hs) +
        σ * (d * Sb ^ 2 / (2 * nr ^ 2)) + σ * (I - X) - 2 * ε * w - 2 * ε * (nr⁻¹ * Sb) -
        2 * ε * rr := by simp only [X]; ring
    rw [e]; simp only [Y]; linarith only [a1, hIX, a2, a3, a4, a5, a6]
  have hPρ0 : 0 ≤ P * ρ := mul_nonneg hP0 hρ0.le
  have hPρ1 : P * ρ ≤ 1 := by
    calc P * ρ ≤ 1 * 1 := mul_le_mul hP1 hρ1 hρ0.le zero_le_one
      _ = 1 := one_mul 1
  have b1 : P * ρ * (σ * I - 2 * ε * (w + nr⁻¹ * Sb + rr)) ≤
      P * ρ * (σ * uw + nr⁻¹ * (σ * (uw - w)) - 2 * ε * w) + Y := by
    have h1 := mul_le_mul_of_nonneg_left hZ hPρ0
    have h2 : P * ρ * Y ≤ Y := by
      calc P * ρ * Y ≤ 1 * Y := mul_le_mul_of_nonneg_right hPρ1 hY0
        _ = Y := one_mul Y
    have e : P * ρ * (σ * uw + nr⁻¹ * (σ * (uw - w)) - 2 * ε * w + Y) =
      P * ρ * (σ * uw + nr⁻¹ * (σ * (uw - w)) - 2 * ε * w) + P * ρ * Y := by ring
    linarith only [h1, h2, e]
  set γ := 1 - ρ - ρ / nr with hγ
  have e2 : P * ρ * (σ * uw + nr⁻¹ * (σ * (uw - w)) - 2 * ε * w) - P * (σ * uw - 2 * ε * w) =
      -σ * (1 - ρ) * P * w + P * (σ * γ * (w - uw)) + P * (2 * ε * w * (1 - ρ)) := by
    simp only [hγ]; field_simp; ring
  have b2 : P * (σ * γ * (w - uw)) ≤ (C * (1 + R) + R) / nr ^ 2 := by
    have h1 : σ * γ * (w - uw) ≤ γ * (R + C * (1 + R)) := by
      calc σ * γ * (w - uw) ≤ |σ * γ * (w - uw)| := le_abs_self _
        _ = γ * |w - uw| := by rw [abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg hγ0]
        _ ≤ γ * (R + C * (1 + R)) := by
            gcongr
            calc |w - uw| ≤ |w| + |uw| := abs_sub _ _
              _ ≤ R + C * (1 + R) := by rw [abs_of_nonneg hw0]; linarith
    have hRC : 0 ≤ R + C * (1 + R) := le_trans (by positivity) (le_trans (abs_nonneg (w - uw))
      (by have := abs_sub w uw; rw [abs_of_nonneg hw0] at this; linarith))
    have h2 : γ * (R + C * (1 + R)) ≤ (R + C * (1 + R)) / nr ^ 2 := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_left hγ1 hRC
    have h3 : P * (σ * γ * (w - uw)) ≤ |σ * γ * (w - uw)| := by
      calc P * (σ * γ * (w - uw)) ≤ |P * (σ * γ * (w - uw))| := le_abs_self _
        _ = P * |σ * γ * (w - uw)| := by rw [abs_mul, abs_of_nonneg hP0]
        _ ≤ 1 * |σ * γ * (w - uw)| := mul_le_mul_of_nonneg_right hP1 (abs_nonneg _)
        _ = _ := one_mul _
    have h4 : |σ * γ * (w - uw)| ≤ γ * (R + C * (1 + R)) := by
      rw [abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg hγ0]
      gcongr
      calc |w - uw| ≤ |w| + |uw| := abs_sub _ _
        _ ≤ R + C * (1 + R) := by rw [abs_of_nonneg hw0]; linarith
    have : (R + C * (1 + R)) / nr ^ 2 = (C * (1 + R) + R) / nr ^ 2 := by ring
    linarith only [h3, h4, h2, this]
  have b3 : P * (2 * ε * w * (1 - ρ)) ≤ 2 * ε * R / nr := by
    have h1 : 0 ≤ 1 - ρ := by linarith
    have h2 : 2 * ε * w * (1 - ρ) ≤ 2 * ε * R * (1 / nr) := by
      have : 2 * ε * w ≤ 2 * ε * R := mul_le_mul_of_nonneg_left hwR (by positivity)
      have hR0 : 0 ≤ R := hw0.trans hwR
      calc 2 * ε * w * (1 - ρ) ≤ 2 * ε * R * (1 - ρ) := mul_le_mul_of_nonneg_right this h1
        _ ≤ 2 * ε * R * (1 / nr) := mul_le_mul_of_nonneg_left h1ρ (by positivity)
    have h3 : 0 ≤ 2 * ε * w * (1 - ρ) := by positivity
    have : P * (2 * ε * w * (1 - ρ)) ≤ 2 * ε * w * (1 - ρ) := mul_le_of_le_one_left h3 hP1
    calc _ ≤ 2 * ε * R * (1 / nr) := this.trans h2
      _ = 2 * ε * R / nr := by ring
  have : Y = η₁ / nr + M2 * B ^ 2 / (2 * nr ^ 2) + ε * K2 / nr + D * K4 / nr ^ 2 + 2 * ε * B / nr := rfl
  linarith only [b1, e2, b2, b3, this]


/-! ### One step in expectation -/

section Traj

variable {u : ℝ → ℝ} (hC : ContDiffOn ℝ 2 u (Ici 0)) {C : ℝ}
  (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w)) {σ ε R : ℝ}

lemma abs_sum_drift_le {B : ℝ} (hB : ∀ n ℓ, ∀ p ∈ S.Kn n ℓ, |p.1| ≤ B ∧ |p.2| ≤ B)
    (π : Fin L → ProbabilityMeasure ℝ) (hπ : ∀ ℓ, π ℓ ∈ S.cls n ℓ) :
    |∑ ℓ, drift (π ℓ) (S.μ ℓ) n| ≤ L * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ ℓ, |drift (π ℓ) (S.μ ℓ) n| ≤ ∑ _ℓ : Fin L, B :=
        Finset.sum_le_sum fun ℓ _ => (hB n ℓ _ (mem_Kn S (hπ ℓ))).1
    _ = L * B := by simp

lemma integral_Δ2_le (hn : 1 ≤ n) {B : ℝ} (hB : ∀ n ℓ, ∀ p ∈ S.Kn n ℓ, |p.1| ≤ B ∧ |p.2| ≤ B)
    (π : Fin L → ProbabilityMeasure ℝ) (hπ : ∀ ℓ, π ℓ ∈ S.cls n ℓ) :
    ∫ y, Δ n y ^ 2 ∂ν π ≤ (2 * L * B + (L * B) ^ 2) / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [integral_Δ2 S hπ hn]
  have hq : ∑ ℓ, 2 * halfVar (π ℓ) ≤ 2 * L * B := by
    calc ∑ ℓ, 2 * halfVar (π ℓ) ≤ ∑ _ℓ : Fin L, 2 * B :=
          Finset.sum_le_sum fun ℓ _ => by
            have := (hB n ℓ _ (mem_Kn S (hπ ℓ))).2
            have := le_abs_self (halfVar (π ℓ)); simp only at *; linarith
      _ = 2 * L * B := by simp; ring
  have hb := abs_sum_drift_le hB π hπ
  have hb2 : (∑ ℓ, drift (π ℓ) (S.μ ℓ) n) ^ 2 ≤ (L * B) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (∑ ℓ, drift (π ℓ) (S.μ ℓ) n) ^ 2 / n ≤ (L * B) ^ 2 :=
    (div_le_self (sq_nonneg _) hn1).trans hb2
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) hnpos.le

include hC hg in
/-- the conditional expectation of one stopped step is at most `-σ(1-ρ)ρ^k W_k 1_{good} + e` -/
lemma inner_step (hn : 1 ≤ n) (hσ : |σ| = 1) (hε : 0 < ε) (hR : 0 ≤ R) {D : ℝ} (hD : 0 ≤ D)
    (hOS : ∀ π : Fin L → ProbabilityMeasure ℝ, (∀ ℓ, π ℓ ∈ S.cls n ℓ) → ∀ w : ℝ, 0 ≤ w → w ≤ R →
      |∫ y, u (max (w + Δ n y) 0) ∂ν π - u w -
          (n : ℝ)⁻¹ * ∑ ℓ, Hbar (d1 u w) (d2 u w) (drift (π ℓ) (S.μ ℓ) n) (halfVar (π ℓ)) -
          d2 u w * (∑ ℓ, drift (π ℓ) (S.μ ℓ) n) ^ 2 / (2 * (n : ℝ) ^ 2)| ≤
        ε * ∫ y, Δ n y ^ 2 ∂ν π + 2 * ε * ∫ y, max (-(w + Δ n y)) 0 ∂ν π +
          D * ∫ y, Δ n y ^ 4 ∂ν π)
    {B : ℝ} (hB : ∀ n ℓ, ∀ p ∈ S.Kn n ℓ, |p.1| ≤ B ∧ |p.2| ≤ B)
    {M2 : ℝ} (hM2 : ∀ w : ℝ, 0 ≤ w → w ≤ R → |d2 u w| ≤ M2) {η₁ : ℝ} (hη₁ : 0 ≤ η₁)
    (hgap : ∀ k (x : Hist L k), Good n R k (ext k x) →
      σ * (∑ ℓ, Hbar (d1 u (lindley n (ext k x) k)) (d2 u (lindley n (ext k x) k))
        (drift (f.policy k x ℓ) (S.μ ℓ) n) (halfVar (f.policy k x ℓ)) -
        (u (lindley n (ext k x) k) - lindley n (ext k x) k)) ≤ η₁)
    (k : ℕ) (x : Hist L k) [Decidable (Good n R k (ext k x))] :
    ∫ y, Fstep (u := u) n σ ε R k (x, y) ∂(f.kernel k x) ≤
      (if Good n R k (ext k x) then -σ * (1 - ρ n) * ρ n ^ k * lindley n (ext k x) k else 0) +
      ((C * (1 + R) + R) / (n : ℝ) ^ 2 + 2 * ε * R / n + η₁ / n +
        M2 * (L * B) ^ 2 / (2 * (n : ℝ) ^ 2) + 2 * ε * (L * B) / n +
        ε * (2 * L * B + (L * B) ^ 2) / n + D * (8 * ((L : ℝ) ^ 3 * (L * M4 S) + 1)) / (n : ℝ) ^ 2) := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hB0 : 0 ≤ B := by
    obtain ⟨p, hp⟩ := Kn_nonempty S n ⟨0, S.one_le_L⟩
    exact (abs_nonneg _).trans (hB n _ p hp).1
  have hM4 : 0 ≤ M4 S := M4_nonneg S
  have he0 : 0 ≤ (C * (1 + R) + R) / (n : ℝ) ^ 2 + 2 * ε * R / n + η₁ / n +
      M2 * (L * B) ^ 2 / (2 * (n : ℝ) ^ 2) + 2 * ε * (L * B) / n +
      ε * (2 * L * B + (L * B) ^ 2) / n + D * (8 * ((L : ℝ) ^ 3 * (L * M4 S) + 1)) / (n : ℝ) ^ 2 := by
    have hC0 : 0 ≤ C := by
      have := hg 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
    have hM20 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0 le_rfl hR)
    positivity
  set π := fun ℓ => f.policy k x ℓ with hπdef
  have hπ : ∀ ℓ, π ℓ ∈ S.cls n ℓ := policy_mem' f k x
  rw [kernel_pi f k x]
  by_cases hgood : Good n R k (ext k x)
  · simp only [Fstep, if_pos hgood]
    set w := lindley n (ext k x) k with hw
    have hw0 : 0 ≤ w := lindley_nonneg n _ k
    have hwR : w ≤ R := hgood k le_rfl
    have hu := integrable_ubar S hπ hC hg hn w
    have hwp := integrable_wplus S hπ hn w
    have hfun : (fun y : Fin L → ℝ =>
        A (u := u) n σ ε (k + 1) (max (w + Δ n y) 0) - A (u := u) n σ ε k w) =
        fun y : Fin L → ℝ => ρ n ^ k * ρ n * σ * u (max (w + Δ n y) 0) -
          ρ n ^ k * ρ n * (2 * ε) * max (w + Δ n y) 0 - A (u := u) n σ ε k w := by
      funext y; simp only [A, pow_succ]
      rw [max_eq_left (le_max_right (w + Δ n y) 0)]; ring
    rw [hfun, integral_sub (f := fun y : Fin L → ℝ => ρ n ^ k * ρ n * σ * u (max (w + Δ n y) 0) -
          ρ n ^ k * ρ n * (2 * ε) * max (w + Δ n y) 0) (g := fun _ => A (u := u) n σ ε k w)
        ((hu.const_mul _).sub (hwp.const_mul _)) (integrable_const _),
      integral_sub (f := fun y : Fin L → ℝ => ρ n ^ k * ρ n * σ * u (max (w + Δ n y) 0))
        (g := fun y : Fin L → ℝ => ρ n ^ k * ρ n * (2 * ε) * max (w + Δ n y) 0)
        (hu.const_mul _) (hwp.const_mul _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_wplus S hπ hn w hw0, integral_Δ S hπ hn]
    have hA : A (u := u) n σ ε k w = ρ n ^ k * (σ * u w - 2 * ε * w) := by
      simp only [A, max_eq_left hw0]
    rw [hA]
    have key := step_arith (P := ρ n ^ k) (ρ := ρ n) (nr := n) (σ := σ) (ε := ε) (R := R) (C := C)
      (w := w) (uw := u w) (I := ∫ y, u (max (w + Δ n y) 0) ∂ν π)
      (Hs := ∑ ℓ, Hbar (d1 u w) (d2 u w) (drift (π ℓ) (S.μ ℓ) n) (halfVar (π ℓ)))
      (Sb := ∑ ℓ, drift (π ℓ) (S.μ ℓ) n) (m2 := ∫ y, Δ n y ^ 2 ∂ν π) (m4 := ∫ y, Δ n y ^ 4 ∂ν π)
      (rr := ∫ y, max (-(w + Δ n y)) 0 ∂ν π) (d := d2 u w) (D := D) (η₁ := η₁) (B := L * B)
      (M2 := M2) (K2 := 2 * L * B + (L * B) ^ 2) (K4 := 8 * ((L : ℝ) ^ 3 * (L * M4 S) + 1))
      ρ_pos ρ_le_one (pow_nonneg ρ_pos.le k) (pow_le_one₀ ρ_pos.le ρ_le_one)
      (by exact_mod_cast hn) (γ_nonneg hn) (γ_le hn) (one_sub_ρ_le hn) hσ hε.le hw0 hwR
      ((hg w hw0).trans (by
        have hC0 : 0 ≤ C := by
          have := hg 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
        gcongr))
      (hOS π hπ w hw0 hwR) (hgap k x hgood) hη₁ (abs_sum_drift_le hB π hπ)
      (integral_Δ2_le hn hB π hπ) (integral_Δ4_le S hπ hn) (hM2 w hw0 hwR) hD (by positivity)
      (by positivity)
    convert key using 1
    · ring
  · simp only [Fstep, if_neg hgood, integral_zero, zero_add]
    exact he0


lemma integrable_Δ_joint (hn : 1 ≤ n) (k : ℕ) :
    Integrable (fun ω : Ω L => Δ n (ω (k + 1))) f.law := by
  refine ⟨((continuous_Δ n).measurable.comp (measurable_pi_apply (k + 1))).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hF : Measurable (fun p : Hist L k × (Fin L → ℝ) => ‖Δ n p.2‖ₑ) :=
    ((continuous_Δ n).measurable.comp measurable_snd).enorm
  calc ∫⁻ ω, ‖Δ n (ω (k + 1))‖ₑ ∂f.law
      = ∫⁻ x, ∫⁻ y, ‖Δ n y‖ₑ ∂(f.kernel k x) ∂(f.law.map (frestrictLe k)) :=
        lintegral_joint f k (F := fun p => ‖Δ n p.2‖ₑ) hF
    _ ≤ ∫⁻ _x, ENNReal.ofReal (9 + 8 * (L : ℝ) ^ 3 * (L * M4 S)) ∂(f.law.map (frestrictLe k)) := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [kernel_pi f k x, ← ofReal_integral_norm_eq_lintegral_enorm
          (integrable_Δ S (policy_mem' f k x) hn)]
        apply ENNReal.ofReal_le_ofReal
        simp only [Real.norm_eq_abs]
        exact integral_abs_Δ_le S (policy_mem' f k x) hn
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

include hC hg in
lemma integrable_Fstep (hn : 1 ≤ n) (hε : 0 ≤ ε) (hR : 0 ≤ R) (k : ℕ) :
    Integrable (fun ω : Ω L => Fstep (u := u) n σ ε R k (frestrictLe k ω, ω (k + 1))) f.law := by
  have hC0 : 0 ≤ C := by
    have := hg 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
  refine ((integrable_const (2 * (|σ| * C + 2 * ε) * (1 + R))).add
    ((integrable_Δ_joint f hn k).abs.const_mul (|σ| * C + 2 * ε))).mono'
    ((measurable_Fstep hC σ ε R k).comp (measurable_joint k)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_Fstep_le σ ε R hC0 hg hε hR k _

end Traj

/-! ### Expectation of a step, and the Foster–Lyapunov sum -/

section FK

variable {u : ℝ → ℝ} (hC : ContDiffOn ℝ 2 u (Ici 0)) {C : ℝ}
  (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w)) {σ ε R : ℝ}

variable (n) in
/-- the workload truncated to the good event -/
noncomputable def gw (R : ℝ) (k : ℕ) (ω : Ω L) : ℝ := by
  classical
  exact if Good n R k ω then lindley n ω k else 0

lemma measurable_gw (R : ℝ) (k : ℕ) : Measurable (gw (L := L) n R k) := by
  classical
  unfold gw
  exact Measurable.ite (measurableSet_good R k) (measurable_lindley n k) measurable_const

lemma gw_nonneg (R : ℝ) (k : ℕ) (ω : Ω L) : 0 ≤ gw n R k ω := by
  classical
  unfold gw; split_ifs
  · exact lindley_nonneg n ω k
  · exact le_rfl

lemma gw_le (hR : 0 ≤ R) (k : ℕ) (ω : Ω L) : gw n R k ω ≤ R := by
  classical
  unfold gw; split_ifs with h
  · exact h k le_rfl
  · exact hR

lemma integrable_gw (hR : 0 ≤ R) (k : ℕ) : Integrable (gw (L := L) n R k) f.law := by
  refine (integrable_const R).mono' (measurable_gw R k).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gw_nonneg R k ω)]
  exact gw_le hR k ω

variable (S) in
/-- the per-step error term -/
noncomputable def errE (n : ℕ) (C R ε η₁ M2 B D : ℝ) : ℝ :=
  (C * (1 + R) + R) / (n : ℝ) ^ 2 + 2 * ε * R / n + η₁ / n +
    M2 * (L * B) ^ 2 / (2 * (n : ℝ) ^ 2) + 2 * ε * (L * B) / n +
    ε * (2 * L * B + (L * B) ^ 2) / n + D * (8 * ((L : ℝ) ^ 3 * (L * M4 S) + 1)) / (n : ℝ) ^ 2

include hC hg in
lemma expect_step (hn : 1 ≤ n) (hσ : |σ| = 1) (hε : 0 < ε) (hR : 0 ≤ R) {D : ℝ} (hD : 0 ≤ D)
    (hOS : ∀ π : Fin L → ProbabilityMeasure ℝ, (∀ ℓ, π ℓ ∈ S.cls n ℓ) → ∀ w : ℝ, 0 ≤ w → w ≤ R →
      |∫ y, u (max (w + Δ n y) 0) ∂ν π - u w -
          (n : ℝ)⁻¹ * ∑ ℓ, Hbar (d1 u w) (d2 u w) (drift (π ℓ) (S.μ ℓ) n) (halfVar (π ℓ)) -
          d2 u w * (∑ ℓ, drift (π ℓ) (S.μ ℓ) n) ^ 2 / (2 * (n : ℝ) ^ 2)| ≤
        ε * ∫ y, Δ n y ^ 2 ∂ν π + 2 * ε * ∫ y, max (-(w + Δ n y)) 0 ∂ν π +
          D * ∫ y, Δ n y ^ 4 ∂ν π)
    {B : ℝ} (hB : ∀ n ℓ, ∀ p ∈ S.Kn n ℓ, |p.1| ≤ B ∧ |p.2| ≤ B)
    {M2 : ℝ} (hM2 : ∀ w : ℝ, 0 ≤ w → w ≤ R → |d2 u w| ≤ M2) {η₁ : ℝ} (hη₁ : 0 ≤ η₁)
    (hgap : ∀ k (x : Hist L k), Good n R k (ext k x) →
      σ * (∑ ℓ, Hbar (d1 u (lindley n (ext k x) k)) (d2 u (lindley n (ext k x) k))
        (drift (f.policy k x ℓ) (S.μ ℓ) n) (halfVar (f.policy k x ℓ)) -
        (u (lindley n (ext k x) k) - lindley n (ext k x) k)) ≤ η₁)
    (k : ℕ) :
    ∫ ω, Fstep (u := u) n σ ε R k (frestrictLe k ω, ω (k + 1)) ∂f.law ≤
      -σ * (1 - ρ n) * ρ n ^ k * ∫ ω, gw n R k ω ∂f.law + errE S n C R ε η₁ M2 B D := by
  classical
  set E := errE S n C R ε η₁ M2 B D
  set a := -σ * (1 - ρ n) * ρ n ^ k
  let H : Hist L k → ℝ := fun x => (if Good n R k (ext k x) then a * lindley n (ext k x) k else 0) + E
  have hHm : Measurable H := by
    refine Measurable.add ?_ measurable_const
    exact Measurable.ite ((measurable_ext k) (measurableSet_good R k))
      (measurable_const.mul ((measurable_lindley n k).comp (measurable_ext k))) measurable_const
  have hH : Integrable H (f.law.map (frestrictLe k)) := by
    refine Integrable.add ?_ (integrable_const _)
    refine (integrable_const (|a| * R)).mono'
      (Measurable.ite ((measurable_ext k) (measurableSet_good R k))
        (measurable_const.mul ((measurable_lindley n k).comp (measurable_ext k)))
        measurable_const).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_mul, abs_of_nonneg (lindley_nonneg n _ k)]
      exact mul_le_mul_of_nonneg_left (h k le_rfl) (abs_nonneg a)
    · simp only [abs_zero]; positivity
  have key := integral_joint_le f k (measurable_Fstep hC σ ε R k).stronglyMeasurable
    (integrable_Fstep f hC hg hn hε.le hR k) hH (fun x => by
      have := inner_step f hC hg hn hσ hε hR hD hOS hB hM2 hη₁ hgap k x
      exact this)
  refine key.trans (le_of_eq ?_)
  have hfun : (fun ω : Ω L => H (frestrictLe k ω)) = fun ω => a * gw n R k ω + E := by
    funext ω
    simp only [H, gw, good_ext_iff, lindley_ext k ω le_rfl]
    split_ifs <;> simp
  rw [hfun, integral_add ((integrable_gw f hR k).const_mul a) (integrable_const E),
    integral_const_mul, integral_const]
  simp

lemma abs_A_le' (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w)) (hε : 0 ≤ ε) (j : ℕ) {v : ℝ}
    (hv : 0 ≤ v) : |A (u := u) n σ ε j v| ≤ ρ n ^ j * ((|σ| * C + 2 * ε) * (1 + v)) := by
  unfold A
  rw [max_eq_left hv, abs_mul, abs_pow, abs_of_pos ρ_pos]
  have h2 : |σ * u v - 2 * ε * v| ≤ (|σ| * C + 2 * ε) * (1 + v) := by
    have := abs_sub (σ * u v) (2 * ε * v)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * ε), abs_of_nonneg hv] at this
    have h3 : |σ| * |u v| ≤ |σ| * (C * (1 + v)) := mul_le_mul_of_nonneg_left (hg v hv) (abs_nonneg σ)
    nlinarith
  exact mul_le_mul_of_nonneg_left h2 (pow_nonneg ρ_pos.le j)

variable (n) in
/-- the running maximum `max_{k ≤ K} W_k` -/
noncomputable def mx (K : ℕ) (ω : Ω L) : ℝ :=
  (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun k => lindley n ω k)

lemma measurable_mx (K : ℕ) : Measurable (mx (L := L) n K) := by
  unfold mx
  exact Finset.measurable_range_sup'' (fun k _ => measurable_lindley n k)

lemma le_mx {K j : ℕ} (hj : j ≤ K) (ω : Ω L) : lindley n ω j ≤ mx n K ω := by
  unfold mx
  exact Finset.le_sup' (fun k => lindley n ω k) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

lemma mx_nonneg (K : ℕ) (ω : Ω L) : 0 ≤ mx n K ω :=
  (lindley_nonneg n ω 0).trans (le_mx (Nat.zero_le K) ω)

lemma one_add_le_of_gt {m R : ℝ} (hR : 0 ≤ R) (hm : R < m) :
    1 + m ≤ 2 / (1 + R) + 2 / (1 + R) * m ^ 2 := by
  have h1 : 0 < 1 + R := by linarith
  rw [show 2 / (1 + R) + 2 / (1 + R) * m ^ 2 = 2 * (1 + m ^ 2) / (1 + R) by ring, le_div_iff₀ h1]
  have : (1 + m) * (1 + R) ≤ (1 + m) * (1 + m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [sq_nonneg (m - 1)]

include hg in
/-- pathwise lower bound on the telescoped sum of stopped steps -/
lemma path_sum (hε : 0 ≤ ε) (hR : 0 ≤ R) (K : ℕ) (ω : Ω L) :
    -σ * u 0 - ρ n ^ K * ((|σ| * C + 2 * ε) * (1 + R)) - (|σ| * C + 2 * ε) * (2 / (1 + R)) -
      (|σ| * C + 2 * ε) * (2 / (1 + R)) * mx n K ω ^ 2 ≤
    ∑ k ∈ Finset.range K, Fstep (u := u) n σ ε R k (frestrictLe k ω, ω (k + 1)) := by
  classical
  have hC0 : 0 ≤ C := by
    have := hg 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
  set B₀ := |σ| * C + 2 * ε with hB₀
  have hB0 : 0 ≤ B₀ := by positivity
  have hR1 : 0 < 1 + R := by linarith
  simp_rw [Fstep_joint]
  obtain ⟨j, hjK, hsum, hj⟩ := telescope (fun k => A (u := u) n σ ε k (lindley n ω k))
    (fun k => Good n R k ω) (fun k h => good_mono h) K
  rw [hsum]
  have hA0 : A (u := u) n σ ε 0 (lindley n ω 0) = σ * u 0 := by
    simp [A, lindley]
  rw [hA0]
  have hm0 := mx_nonneg (n := n) K ω
  have hq : 0 ≤ B₀ * (2 / (1 + R)) + B₀ * (2 / (1 + R)) * mx n K ω ^ 2 := by positivity
  have hP : 0 ≤ ρ n ^ K * (B₀ * (1 + R)) := mul_nonneg (pow_nonneg ρ_pos.le K) (by positivity)
  suffices habs : |A (u := u) n σ ε j (lindley n ω j)| ≤
      ρ n ^ K * (B₀ * (1 + R)) + (B₀ * (2 / (1 + R)) + B₀ * (2 / (1 + R)) * mx n K ω ^ 2) by
    have := neg_abs_le (A (u := u) n σ ε j (lindley n ω j))
    linarith
  have hAj := abs_A_le' (n := n) (σ := σ) (ε := ε) hg hε j (lindley_nonneg n ω j)
  by_cases hG : Good n R K ω
  · have hjK' : j = K := by
      rcases hj with h | h
      · exact h
      · exact absurd (good_of_le (g := fun k => Good n R k ω) (fun k h => good_mono h) hjK hG) h
    subst hjK'
    have : ρ n ^ j * (B₀ * (1 + lindley n ω j)) ≤ ρ n ^ j * (B₀ * (1 + R)) := by
      have := hG j le_rfl
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB0)
        (pow_nonneg ρ_pos.le j)
    linarith
  · have hmR : R < mx n K ω := by
      simp only [Good, not_forall, not_le] at hG
      obtain ⟨i, hi, hiR⟩ := hG
      exact hiR.trans_le (le_mx hi ω)
    have h1 : ρ n ^ j * (B₀ * (1 + lindley n ω j)) ≤ B₀ * (1 + mx n K ω) := by
      calc ρ n ^ j * (B₀ * (1 + lindley n ω j)) ≤ 1 * (B₀ * (1 + mx n K ω)) := by
            have hw := le_mx (n := n) hjK ω
            have hw0 := lindley_nonneg n ω j
            exact mul_le_mul (pow_le_one₀ ρ_pos.le ρ_le_one)
              (mul_le_mul_of_nonneg_left (by linarith) hB0) (by positivity) zero_le_one
        _ = _ := one_mul _
    have h2 : B₀ * (1 + mx n K ω) ≤ B₀ * (2 / (1 + R) + 2 / (1 + R) * mx n K ω ^ 2) :=
      mul_le_mul_of_nonneg_left (one_add_le_of_gt hR hmR) hB0
    linarith

lemma mx_sq {c : ℝ} (hc0 : 0 ≤ c) (K : ℕ)
    (hc : ∫⁻ ω, ENNReal.ofReal (mx n K ω) ^ 2 ∂f.law ≤ ENNReal.ofReal (c * ((K : ℝ) / n + 1) ^ 2)) :
    Integrable (fun ω => mx n K ω ^ 2) f.law ∧
      ∫ ω, mx n K ω ^ 2 ∂f.law ≤ c * ((K : ℝ) / n + 1) ^ 2 := by
  have hm : Measurable (fun ω : Ω L => mx n K ω ^ 2) := (measurable_mx (L := L) K).pow_const 2
  have heq : ∀ ω : Ω L, ENNReal.ofReal (mx n K ω) ^ 2 = ENNReal.ofReal (mx n K ω ^ 2) := fun ω =>
    (ENNReal.ofReal_pow (mx_nonneg K ω) 2).symm
  simp_rw [heq] at hc
  have hfin : ∫⁻ ω, ENNReal.ofReal (mx n K ω ^ 2) ∂f.law < ⊤ := hc.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun ω => mx n K ω ^ 2) f.law := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : ∀ ω : Ω L, ‖mx n K ω ^ 2‖ₑ = ENNReal.ofReal (mx n K ω ^ 2) := fun ω =>
      Real.enorm_eq_ofReal (sq_nonneg _)
    simp_rw [this]
    exact hfin
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
    hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hc

include hC hg in
/-- the Foster–Lyapunov inequality, summed over the first `K` steps -/
lemma fk_sum (hn : 1 ≤ n) (hσ : |σ| = 1) (hε : 0 < ε) (hR : 0 ≤ R) {D : ℝ} (hD : 0 ≤ D)
    (hOS : ∀ π : Fin L → ProbabilityMeasure ℝ, (∀ ℓ, π ℓ ∈ S.cls n ℓ) → ∀ w : ℝ, 0 ≤ w → w ≤ R →
      |∫ y, u (max (w + Δ n y) 0) ∂ν π - u w -
          (n : ℝ)⁻¹ * ∑ ℓ, Hbar (d1 u w) (d2 u w) (drift (π ℓ) (S.μ ℓ) n) (halfVar (π ℓ)) -
          d2 u w * (∑ ℓ, drift (π ℓ) (S.μ ℓ) n) ^ 2 / (2 * (n : ℝ) ^ 2)| ≤
        ε * ∫ y, Δ n y ^ 2 ∂ν π + 2 * ε * ∫ y, max (-(w + Δ n y)) 0 ∂ν π +
          D * ∫ y, Δ n y ^ 4 ∂ν π)
    {B : ℝ} (hB : ∀ n ℓ, ∀ p ∈ S.Kn n ℓ, |p.1| ≤ B ∧ |p.2| ≤ B)
    {M2 : ℝ} (hM2 : ∀ w : ℝ, 0 ≤ w → w ≤ R → |d2 u w| ≤ M2) {η₁ : ℝ} (hη₁ : 0 ≤ η₁)
    (hgap : ∀ k (x : Hist L k), Good n R k (ext k x) →
      σ * (∑ ℓ, Hbar (d1 u (lindley n (ext k x) k)) (d2 u (lindley n (ext k x) k))
        (drift (f.policy k x ℓ) (S.μ ℓ) n) (halfVar (f.policy k x ℓ)) -
        (u (lindley n (ext k x) k) - lindley n (ext k x) k)) ≤ η₁)
    (K : ℕ) {Mm : ℝ} (hmi : Integrable (fun ω => mx n K ω ^ 2) f.law)
    (hm : ∫ ω, mx n K ω ^ 2 ∂f.law ≤ Mm) :
    σ * (1 - ρ n) * ∑ k ∈ Finset.range K, ρ n ^ k * ∫ ω, gw n R k ω ∂f.law ≤
      σ * u 0 + K * errE S n C R ε η₁ M2 B D + ρ n ^ K * ((|σ| * C + 2 * ε) * (1 + R)) +
      (|σ| * C + 2 * ε) * (2 / (1 + R)) * (1 + Mm) := by
  set E := errE S n C R ε η₁ M2 B D
  set B₀ := |σ| * C + 2 * ε
  have hB0 : 0 ≤ B₀ := by
    have hC0 : 0 ≤ C := by
      have := hg 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
    positivity
  have hR1 : 0 < 1 + R := by linarith
  have hc1 : 0 ≤ B₀ * (2 / (1 + R)) := by positivity
  have hint := fun k => integrable_Fstep (σ := σ) f hC hg hn hε.le hR k
  have h1 := integral_finset_sum (μ := f.law) (Finset.range K)
    (f := fun k ω => Fstep (u := u) n σ ε R k (frestrictLe k ω, ω (k + 1))) (fun k _ => hint k)
  have h2 : ∑ k ∈ Finset.range K, ∫ ω, Fstep (u := u) n σ ε R k (frestrictLe k ω, ω (k + 1)) ∂f.law
      ≤ ∑ k ∈ Finset.range K, (-σ * (1 - ρ n) * ρ n ^ k * ∫ ω, gw n R k ω ∂f.law + E) :=
    Finset.sum_le_sum fun k _ =>
      expect_step f hC hg hn hσ hε hR hD hOS hB hM2 hη₁ hgap k
  have h3 := integral_mono ((integrable_const (-σ * u 0 - ρ n ^ K * (B₀ * (1 + R)) -
      B₀ * (2 / (1 + R)))).sub (hmi.const_mul (B₀ * (2 / (1 + R)))))
    (integrable_finset_sum (Finset.range K) fun k _ => hint k)
    (fun ω => path_sum (n := n) (σ := σ) (R := R) hg hε.le hR K ω)
  simp only [Pi.sub_apply] at h3
  rw [integral_sub (integrable_const _) (hmi.const_mul _), integral_const_mul, integral_const,
    h1] at h3
  simp only [probReal_univ, one_smul] at h3
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h4 : ∑ k ∈ Finset.range K, -σ * (1 - ρ n) * ρ n ^ k * ∫ ω, gw n R k ω ∂f.law =
      -(σ * (1 - ρ n) * ∑ k ∈ Finset.range K, ρ n ^ k * ∫ ω, gw n R k ω ∂f.law) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h4] at h2
  have h5 : B₀ * (2 / (1 + R)) * ∫ ω, mx n K ω ^ 2 ∂f.law ≤ B₀ * (2 / (1 + R)) * Mm :=
    mul_le_mul_of_nonneg_left hm hc1
  have h6 : (|σ| * C + 2 * ε) * (2 / (1 + R)) * (1 + Mm) =
      B₀ * (2 / (1 + R)) + B₀ * (2 / (1 + R)) * Mm := by ring
  linarith

end FK

end HighUncertHT.Game.V2


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace HighUncertHT.Game.V3
open V1 V2

variable {L : ℕ} {S : Setting L}

lemma floor_eq_of_mem {n : ℕ} (hn : 1 ≤ n) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) / n) ((k + 1 : ℝ) / n)) : ⌊(n : ℝ) * t⌋₊ = k := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := ht
  rw [div_le_iff₀ hnpos] at h1
  rw [lt_div_iff₀ hnpos] at h2
  rw [Nat.floor_eq_iff (by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])]
  constructor <;> linarith

lemma iUnion_Ico {n : ℕ} (hn : 1 ≤ n) :
    (⋃ k : ℕ, Ico ((k : ℝ) / n) ((k + 1 : ℝ) / n)) = Ici 0 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  ext t
  simp only [mem_iUnion, mem_Ici]
  constructor
  · rintro ⟨k, hk, -⟩
    exact le_trans (by positivity) hk
  · intro ht
    refine ⟨⌊(n : ℝ) * t⌋₊, ?_, ?_⟩
    · rw [div_le_iff₀ hnpos, mul_comm]; exact Nat.floor_le (by positivity)
    · rw [lt_div_iff₀ hnpos, mul_comm]; exact Nat.lt_floor_add_one _

lemma disjoint_Ico {n : ℕ} (hn : 1 ≤ n) :
    Pairwise (Function.onFun Disjoint fun k : ℕ => Ico ((k : ℝ) / n) ((k + 1 : ℝ) / n)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun t hi hj => hij ?_
  rw [← floor_eq_of_mem hn hi, floor_eq_of_mem hn hj]

lemma integral_exp_neg_Ico {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Ico a b, Real.exp (-t) = Real.exp (-a) - Real.exp (-b) := by
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_comp_neg
      (fun t => Real.exp t), integral_exp]

lemma lintegral_exp_neg_Ico {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ t in Ico a b, ENNReal.ofReal (Real.exp (-t)) =
      ENNReal.ofReal (Real.exp (-a) - Real.exp (-b)) := by
  rw [← integral_exp_neg_Ico hab, ofReal_integral_eq_lintegral_ofReal]
  · exact (Real.continuous_exp.comp continuous_neg).integrableOn_Icc.mono_set Ico_subset_Icc_self
  · exact Filter.Eventually.of_forall fun t => (Real.exp_pos _).le

lemma exp_diff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Real.exp (-((k : ℝ) / n)) - Real.exp (-((k + 1 : ℝ) / n)) =
      (1 - Real.exp (-(1 / (n : ℝ)))) * Real.exp (-(1 / (n : ℝ))) ^ k := by
  rw [← Real.exp_nat_mul]
  have : -((k + 1 : ℝ) / n) = -((k : ℝ) / n) + -(1 / n) := by ring
  rw [this, Real.exp_add, show (k : ℝ) * -(1 / (n : ℝ)) = -((k : ℝ) / n) by ring]
  ring

/-- the discounted integral of a step function sampled at `⌊n t⌋` is a geometric series -/
lemma lintegral_step {n : ℕ} (hn : 1 ≤ n) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * w ⌊(n : ℝ) * t⌋₊) =
      ∑' k, ENNReal.ofReal ((1 - Real.exp (-(1 / (n : ℝ)))) * Real.exp (-(1 / (n : ℝ))) ^ k * w k) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici, ← iUnion_Ico hn,
    lintegral_iUnion (fun k => measurableSet_Ico) (disjoint_Ico hn)]
  congr 1; funext k
  have hk : ((k : ℝ) / n) ≤ ((k + 1 : ℝ) / n) := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    gcongr; linarith
  rw [setLIntegral_congr_fun measurableSet_Ico (g := fun t => ENNReal.ofReal (Real.exp (-t)) *
      ENNReal.ofReal (w k)) (fun t ht => by
    simp only
    rw [floor_eq_of_mem hn ht, ENNReal.ofReal_mul (Real.exp_pos _).le]),
    lintegral_mul_const _ (by fun_prop), lintegral_exp_neg_Ico hk, exp_diff hn k,
    ← ENNReal.ofReal_mul]
  have : 0 ≤ 1 - Real.exp (-(1 / (n : ℝ))) := by
    rw [sub_nonneg]; exact Real.exp_le_one_iff.2 (by
      have : (0:ℝ) ≤ 1 / n := by positivity
      linarith)
  positivity


lemma exp_poly {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    Real.exp (-x) * (1 + c * (x + 1) ^ 2) ≤ (1 + 8 * c) * Real.exp (-(x / 2)) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ x / 2)
  have h2 : (x + 1) ^ 2 ≤ 8 * Real.exp (x / 2) := by nlinarith
  have h3 : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
  have h4 : 1 + c * (x + 1) ^ 2 ≤ (1 + 8 * c) * Real.exp (x / 2) := by nlinarith
  have h5 : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; ring_nf
  calc _ ≤ Real.exp (-x) * ((1 + 8 * c) * Real.exp (x / 2)) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = _ := by rw [← h5]; ring

lemma ρ_pow {n : ℕ} (hn : 1 ≤ n) (T : ℕ) : ρ n ^ (T * n) = Real.exp (-(T : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold ρ
  rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp

lemma ρ_pow' (n k : ℕ) : ρ n ^ k = Real.exp (-((k : ℝ) / n)) := by
  unfold ρ
  rw [← Real.exp_nat_mul]; congr 1; ring

lemma q_pow (n k : ℕ) : Real.exp (-(1 / (2 * (n : ℝ)))) ^ k = Real.exp (-(((k : ℝ) / n) / 2)) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

lemma one_sub_q {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) / (1 - Real.exp (-(1 / (2 * (n : ℝ))))) ≤ 3 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set a := 1 / (2 * (n : ℝ))
  have ha : 0 < a := by positivity
  have h1 : a + 1 ≤ Real.exp a := Real.add_one_le_exp a
  have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp (-a) ≤ 1 / (a + 1) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (-a)]
  have h4 : a / (a + 1) ≤ 1 - Real.exp (-a) := by
    have : 1 - 1 / (a + 1) = a / (a + 1) := by field_simp; ring
    linarith
  have h5 : 0 < a / (a + 1) := by positivity
  calc 1 / (n : ℝ) / (1 - Real.exp (-a)) ≤ 1 / (n : ℝ) / (a / (a + 1)) :=
        div_le_div_of_nonneg_left (by positivity) h5 h4
    _ = 2 + 1 / n := by simp only [a]; field_simp; ring
    _ ≤ 3 := by
        have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hnpos]; exact hn1
        linarith

/-- the geometric tail `Σ_{k ≥ K} (1/n)(1+8c) q^k` with `q = e^{-1/(2n)}`, `K = T n` -/
lemma tail_geom {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) (T : ℕ) :
    ∑' k : ℕ, ENNReal.ofReal (1 / (n : ℝ) * (1 + 8 * c) *
        Real.exp (-(1 / (2 * (n : ℝ)))) ^ (k + T * n)) ≤
      ENNReal.ofReal (3 * (1 + 8 * c) * Real.exp (-((T : ℝ) / 2))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set q := Real.exp (-(1 / (2 * (n : ℝ))))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < 1 / (2 * (n : ℝ)) := by positivity
    linarith)
  have hs : Summable (fun k : ℕ => 1 / (n : ℝ) * (1 + 8 * c) * q ^ (k + T * n)) := by
    simp_rw [pow_add]
    exact ((summable_geometric_of_lt_one hq0 hq1).mul_right _).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [pow_add]
  rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
  have hK : q ^ (T * n) = Real.exp (-((T : ℝ) / 2)) := by
    rw [q_pow]; congr 1; push_cast; field_simp
  rw [hK]
  have h3 := one_sub_q hn
  have h1q : 0 < 1 - q := by linarith
  calc _ = (1 / (n : ℝ) / (1 - q)) * ((1 + 8 * c) * Real.exp (-((T : ℝ) / 2))) := by
        ring
    _ ≤ 3 * ((1 + 8 * c) * Real.exp (-((T : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

/-! ### The discounted Lindley functional -/

variable (n : ℕ)

/-- `𝔼 ∫₀^∞ e^{-t} W_{⌊nt⌋} dt` under the control `g` -/
noncomputable def Lsum (g : AdversaryControl S n) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * lindley n ω ⌊(n : ℝ) * t⌋₊)) ∂g.law

variable {n}

lemma Lsum_eq (g : AdversaryControl S n) (hn : 1 ≤ n)
    (hwi : ∀ k, Integrable (fun ω : Ω L => lindley n ω k) g.law) :
    Lsum n g = ∑' k, ENNReal.ofReal ((1 - ρ n) * ρ n ^ k * ∫ ω, lindley n ω k ∂g.law) := by
  unfold Lsum
  rw [lintegral_congr fun ω => lintegral_step hn (fun k => lindley n ω k)
    (fun k => lindley_nonneg n ω k)]
  rw [lintegral_tsum (f := fun k (ω : Ω L) => ENNReal.ofReal ((1 - Real.exp (-(1 / (n : ℝ)))) *
      Real.exp (-(1 / (n : ℝ))) ^ k * lindley n ω k))
    fun k => ((measurable_const.mul (measurable_lindley n k)).ennreal_ofReal).aemeasurable]
  congr 1; funext k
  have hρ : 0 ≤ (1 - ρ n) * ρ n ^ k := mul_nonneg (by linarith [ρ_le_one (n := n)])
    (pow_nonneg ρ_pos.le k)
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hwi k).const_mul _)
    (Eventually.of_forall fun ω => mul_nonneg hρ (lindley_nonneg n ω k))]
  rfl

lemma lindley_le_mx_sq {k K : ℕ} (hk : k ≤ K) (ω : Ω L) :
    lindley n ω k ≤ 1 + mx n K ω ^ 2 := by
  have h1 := le_mx (n := n) hk ω
  have h0 := lindley_nonneg n ω k
  nlinarith

lemma gw_le_lindley (R : ℝ) (k : ℕ) (ω : Ω L) : gw n R k ω ≤ lindley n ω k := by
  classical
  unfold gw; split_ifs
  · exact le_rfl
  · exact lindley_nonneg n ω k

lemma lindley_le_gw {R : ℝ} (hR : 0 ≤ R) {k K : ℕ} (hk : k ≤ K) (ω : Ω L) :
    lindley n ω k ≤ gw n R k ω + (2 / (1 + R) + 2 / (1 + R) * mx n K ω ^ 2) := by
  classical
  have hR1 : 0 < 1 + R := by linarith
  have hq : 0 ≤ 2 / (1 + R) + 2 / (1 + R) * mx n K ω ^ 2 := by positivity
  unfold gw; split_ifs with hG
  · linarith
  · have hmR : R < mx n K ω := by
      simp only [Good, not_forall, not_le] at hG
      obtain ⟨i, hi, hiR⟩ := hG
      exact hiR.trans_le (le_mx (hi.trans hk) ω)
    have := one_add_le_of_gt hR hmR
    have := le_mx (n := n) hk ω
    linarith

/-! ### Fixed-`n` upper and lower bounds -/

variable (S) in
/-- the one-step Taylor estimate (63) at level `n` on `[0, R]` -/
def OSProp (u : ℝ → ℝ) (n : ℕ) (R ε D : ℝ) : Prop :=
  ∀ π : Fin L → ProbabilityMeasure ℝ, (∀ ℓ, π ℓ ∈ S.cls n ℓ) → ∀ w : ℝ, 0 ≤ w → w ≤ R →
      |∫ y, u (max (w + Δ n y) 0) ∂ν π - u w -
          (n : ℝ)⁻¹ * ∑ ℓ, Hbar (d1 u w) (d2 u w) (drift (π ℓ) (S.μ ℓ) n) (halfVar (π ℓ)) -
          d2 u w * (∑ ℓ, drift (π ℓ) (S.μ ℓ) n) ^ 2 / (2 * (n : ℝ) ^ 2)| ≤
        ε * ∫ y, Δ n y ^ 2 ∂ν π + 2 * ε * ∫ y, max (-(w + Δ n y)) 0 ∂ν π +
          D * ∫ y, Δ n y ^ 4 ∂ν π

/-- the Hamiltonian gap along the policy of `g` on the good event -/
def GapProp (g : AdversaryControl S n) (u : ℝ → ℝ) (σ R η₁ : ℝ) : Prop :=
  ∀ k (x : Hist L k), Good n R k (ext k x) →
      σ * (∑ ℓ, Hbar (d1 u (lindley n (ext k x) k)) (d2 u (lindley n (ext k x) k))
        (drift (g.policy k x ℓ) (S.μ ℓ) n) (halfVar (g.policy k x ℓ)) -
        (u (lindley n (ext k x) k) - lindley n (ext k x) k)) ≤ η₁

lemma integrable_lindley (g : AdversaryControl S n) {c : ℝ} (hc0 : 0 ≤ c)
    (hc3 : ∀ K : ℕ, ∫⁻ ω, ENNReal.ofReal (mx n K ω) ^ 2 ∂g.law ≤
      ENNReal.ofReal (c * ((K : ℝ) / n + 1) ^ 2)) (k : ℕ) :
    Integrable (fun ω : Ω L => lindley n ω k) g.law :=
  ((integrable_const 1).add (mx_sq g hc0 k (hc3 k)).1).mono'
    (measurable_lindley n k).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (lindley_nonneg n ω k)]
      exact lindley_le_mx_sq le_rfl ω)

lemma integral_lindley_le (g : AdversaryControl S n) {c : ℝ} (hc0 : 0 ≤ c)
    (hc3 : ∀ K : ℕ, ∫⁻ ω, ENNReal.ofReal (mx n K ω) ^ 2 ∂g.law ≤
      ENNReal.ofReal (c * ((K : ℝ) / n + 1) ^ 2)) (k : ℕ) :
    ∫ ω, lindley n ω k ∂g.law ≤ 1 + c * ((k : ℝ) / n + 1) ^ 2 := by
  have hm := mx_sq g hc0 k (hc3 k)
  have hi : Integrable (fun ω : Ω L => (1 : ℝ) + mx n k ω ^ 2) g.law :=
    (integrable_const (1 : ℝ)).add hm.1
  calc ∫ ω, lindley n ω k ∂g.law ≤ ∫ ω, (1 + mx n k ω ^ 2) ∂g.law :=
        integral_mono (integrable_lindley g hc0 hc3 k) hi
          fun ω => lindley_le_mx_sq le_rfl ω
    _ = 1 + ∫ ω, mx n k ω ^ 2 ∂g.law := by
        rw [integral_add (f := fun _ : Ω L => (1 : ℝ)) (g := fun ω => mx n k ω ^ 2)
          (integrable_const _) hm.1]; simp
    _ ≤ _ := by linarith [hm.2]

/-- the per-term tail estimate -/
lemma term_tail (g : AdversaryControl S n) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 ≤ c)
    (hc3 : ∀ K : ℕ, ∫⁻ ω, ENNReal.ofReal (mx n K ω) ^ 2 ∂g.law ≤
      ENNReal.ofReal (c * ((K : ℝ) / n + 1) ^ 2)) (j : ℕ) :
    (1 - ρ n) * ρ n ^ j * ∫ ω, lindley n ω j ∂g.law ≤
      1 / (n : ℝ) * (1 + 8 * c) * Real.exp (-(1 / (2 * (n : ℝ)))) ^ j := by
  have h1 := one_sub_ρ_le hn
  have h0 : 0 ≤ 1 - ρ n := by linarith [ρ_le_one (n := n)]
  have hE := integral_lindley_le g hc0 hc3 j
  have hE0 : 0 ≤ ∫ ω, lindley n ω j ∂g.law := integral_nonneg fun ω => lindley_nonneg n ω j
  have hx : 0 ≤ (j : ℝ) / n := by positivity
  have hp := exp_poly hx hc0
  rw [ρ_pow', q_pow]
  have hρj : 0 ≤ Real.exp (-((j : ℝ) / n)) := (Real.exp_pos _).le
  calc (1 - ρ n) * Real.exp (-((j : ℝ) / n)) * ∫ ω, lindley n ω j ∂g.law
      ≤ 1 / (n : ℝ) * Real.exp (-((j : ℝ) / n)) * (1 + c * ((j : ℝ) / n + 1) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 hρj) hE hE0 (by positivity)
    _ = 1 / (n : ℝ) * (Real.exp (-((j : ℝ) / n)) * (1 + c * ((j : ℝ) / n + 1) ^ 2)) := by ring
    _ ≤ 1 / (n : ℝ) * ((1 + 8 * c) * Real.exp (-(((j : ℝ) / n) / 2))) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

lemma Kn_cast {n : ℕ} (hn : 1 ≤ n) (T : ℕ) : (((T * n : ℕ) : ℝ)) / n = T := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast; field_simp

lemma lsum_upper (g : AdversaryControl S n) (hn : 1 ≤ n) {u : ℝ → ℝ}
    (hC : ContDiffOn ℝ 2 u (Ici 0)) {C : ℝ} (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w))
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) {D : ℝ} (hD : 0 ≤ D) (hOS : OSProp S u n R ε D)
    {B : ℝ} (hB : ∀ n ℓ, ∀ p ∈ S.Kn n ℓ, |p.1| ≤ B ∧ |p.2| ≤ B)
    {M2 : ℝ} (hM2 : ∀ w : ℝ, 0 ≤ w → w ≤ R → |d2 u w| ≤ M2) {η₁ : ℝ} (hη₁ : 0 ≤ η₁)
    (hgap : GapProp g u 1 R η₁) {c : ℝ} (hc0 : 0 ≤ c)
    (hc3 : ∀ K : ℕ, ∫⁻ ω, ENNReal.ofReal (mx n K ω) ^ 2 ∂g.law ≤
      ENNReal.ofReal (c * ((K : ℝ) / n + 1) ^ 2)) (T : ℕ) :
    Lsum n g ≤ ENNReal.ofReal (u 0 + ((T * n : ℕ) : ℝ) * errE S n C R ε η₁ M2 B D +
      Real.exp (-(T : ℝ)) * ((C + 2 * ε) * (1 + R)) +
      (C + 2 * ε + 1) * (2 / (1 + R)) * (1 + c * ((T : ℝ) + 1) ^ 2) +
      3 * (1 + 8 * c) * Real.exp (-((T : ℝ) / 2))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hC0 : 0 ≤ C := by
    have := hg 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
  have hR1 : 0 < 1 + R := by linarith
  obtain ⟨K, hKdef⟩ : ∃ K, K = T * n := ⟨_, rfl⟩
  rw [← hKdef]
  have hKn : ((K : ℕ) : ℝ) / n = T := by rw [hKdef]; exact Kn_cast hn T
  have hmK := mx_sq g hc0 K (hc3 K)
  have hwi := integrable_lindley g hc0 hc3
  have hFK := fk_sum g hC hg hn (σ := 1) (by simp) hε hR hD hOS hB hM2 hη₁ hgap K hmK.1 hmK.2
  rw [hKn, abs_one, one_mul, one_mul, one_mul, hKdef, ρ_pow hn T, ← hKdef] at hFK
  set Q := 2 / (1 + R) * (1 + c * ((T : ℝ) + 1) ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have h0 : 0 ≤ 1 - ρ n := by linarith [ρ_le_one (n := n)]
  -- the head
  have hEw : ∀ k < K, ∫ ω, lindley n ω k ∂g.law ≤ ∫ ω, gw n R k ω ∂g.law + Q := by
    intro k hk
    have i1 : Integrable (fun ω : Ω L => 2 / (1 + R) * mx n K ω ^ 2) g.law :=
      hmK.1.const_mul _
    have i2 : Integrable (fun ω : Ω L => 2 / (1 + R) + 2 / (1 + R) * mx n K ω ^ 2) g.law :=
      (integrable_const (2 / (1 + R))).add i1
    have i3 : Integrable (fun ω => gw n R k ω + (2 / (1 + R) + 2 / (1 + R) * mx n K ω ^ 2)) g.law :=
      (integrable_gw g hR k).add i2
    have h1 := integral_mono (hwi k) i3 fun ω => lindley_le_gw hR hk.le ω
    rw [integral_add (integrable_gw g hR k) i2, integral_add (integrable_const _) i1,
      integral_const_mul] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    have h2 : 2 / (1 + R) * ∫ ω, mx n K ω ^ 2 ∂g.law ≤ 2 / (1 + R) * (c * ((T : ℝ) + 1) ^ 2) := by
      rw [← hKn]; exact mul_le_mul_of_nonneg_left hmK.2 (by positivity)
    have h3 : Q = 2 / (1 + R) + 2 / (1 + R) * (c * ((T : ℝ) + 1) ^ 2) := by rw [hQ]; ring
    linarith
  have hhead : ∑ k ∈ Finset.range K, (1 - ρ n) * ρ n ^ k * ∫ ω, lindley n ω k ∂g.law ≤
      (1 - ρ n) * ∑ k ∈ Finset.range K, ρ n ^ k * ∫ ω, gw n R k ω ∂g.law + Q := by
    calc ∑ k ∈ Finset.range K, (1 - ρ n) * ρ n ^ k * ∫ ω, lindley n ω k ∂g.law
        ≤ ∑ k ∈ Finset.range K, (1 - ρ n) * ρ n ^ k * (∫ ω, gw n R k ω ∂g.law + Q) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
            (hEw k (Finset.mem_range.1 hk)) (mul_nonneg h0 (pow_nonneg ρ_pos.le k))
      _ = (1 - ρ n) * ∑ k ∈ Finset.range K, ρ n ^ k * ∫ ω, gw n R k ω ∂g.law +
          Q * ((1 - ρ n) * ∑ k ∈ Finset.range K, ρ n ^ k) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ _ := by
          rw [mul_neg_geom_sum]
          have : 0 ≤ ρ n ^ K := pow_nonneg ρ_pos.le K
          nlinarith
  have hr0 : ∀ k, 0 ≤ (1 - ρ n) * ρ n ^ k * ∫ ω, lindley n ω k ∂g.law := fun k =>
    mul_nonneg (mul_nonneg h0 (pow_nonneg ρ_pos.le k))
      (integral_nonneg fun ω => lindley_nonneg n ω k)
  rw [Lsum_eq g hn hwi, ← ENNReal.summable.sum_add_tsum_nat_add' (k := K),
    ← ENNReal.ofReal_sum_of_nonneg fun k _ => hr0 k]
  have htail : ∑' i, ENNReal.ofReal ((1 - ρ n) * ρ n ^ (i + K) * ∫ ω, lindley n ω (i + K) ∂g.law) ≤
      ENNReal.ofReal (3 * (1 + 8 * c) * Real.exp (-((T : ℝ) / 2))) :=
    (ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal
      (term_tail g hn hc0 hc3 (i + K))).trans (by rw [hKdef]; exact tail_geom hn hc0 T)
  refine (add_le_add (ENNReal.ofReal_le_ofReal hhead) htail).trans ?_
  rw [← ENNReal.ofReal_add (by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range K) => hr0 k
    linarith) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hQ' : (C + 2 * ε + 1) * (2 / (1 + R)) * (1 + c * ((T : ℝ) + 1) ^ 2) =
      (C + 2 * ε) * (2 / (1 + R)) * (1 + c * ((T : ℝ) + 1) ^ 2) + Q := by rw [hQ]; ring
  linarith

lemma lsum_lower (g : AdversaryControl S n) (hn : 1 ≤ n) {u : ℝ → ℝ}
    (hC : ContDiffOn ℝ 2 u (Ici 0)) {C : ℝ} (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w))
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) {D : ℝ} (hD : 0 ≤ D) (hOS : OSProp S u n R ε D)
    {B : ℝ} (hB : ∀ n ℓ, ∀ p ∈ S.Kn n ℓ, |p.1| ≤ B ∧ |p.2| ≤ B)
    {M2 : ℝ} (hM2 : ∀ w : ℝ, 0 ≤ w → w ≤ R → |d2 u w| ≤ M2) {η₁ : ℝ} (hη₁ : 0 ≤ η₁)
    (hgap : GapProp g u (-1) R η₁) {c : ℝ} (hc0 : 0 ≤ c)
    (hc3 : ∀ K : ℕ, ∫⁻ ω, ENNReal.ofReal (mx n K ω) ^ 2 ∂g.law ≤
      ENNReal.ofReal (c * ((K : ℝ) / n + 1) ^ 2)) (T : ℕ) :
    ENNReal.ofReal (u 0) ≤ Lsum n g + ENNReal.ofReal (((T * n : ℕ) : ℝ) * errE S n C R ε η₁ M2 B D +
      Real.exp (-(T : ℝ)) * ((C + 2 * ε) * (1 + R)) +
      (C + 2 * ε) * (2 / (1 + R)) * (1 + c * ((T : ℝ) + 1) ^ 2)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨K, hKdef⟩ : ∃ K, K = T * n := ⟨_, rfl⟩
  rw [← hKdef]
  have hKn : ((K : ℕ) : ℝ) / n = T := by rw [hKdef]; exact Kn_cast hn T
  have hmK := mx_sq g hc0 K (hc3 K)
  have hwi := integrable_lindley g hc0 hc3
  have hFK := fk_sum g hC hg hn (σ := -1) (by simp) hε hR hD hOS hB hM2 hη₁ hgap K hmK.1 hmK.2
  rw [hKn, abs_neg, abs_one, one_mul, hKdef, ρ_pow hn T, ← hKdef] at hFK
  have h0 : 0 ≤ 1 - ρ n := by linarith [ρ_le_one (n := n)]
  have hr0 : ∀ k, 0 ≤ (1 - ρ n) * ρ n ^ k * ∫ ω, lindley n ω k ∂g.law := fun k =>
    mul_nonneg (mul_nonneg h0 (pow_nonneg ρ_pos.le k))
      (integral_nonneg fun ω => lindley_nonneg n ω k)
  have hhead : (1 - ρ n) * ∑ k ∈ Finset.range K, ρ n ^ k * ∫ ω, gw n R k ω ∂g.law ≤
      ∑ k ∈ Finset.range K, (1 - ρ n) * ρ n ^ k * ∫ ω, lindley n ω k ∂g.law := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_mono (integrable_gw g (by linarith) k) (hwi k)
      fun ω => gw_le_lindley R k ω) (mul_nonneg h0 (pow_nonneg ρ_pos.le k))
  have hL : ENNReal.ofReal (∑ k ∈ Finset.range K, (1 - ρ n) * ρ n ^ k * ∫ ω, lindley n ω k ∂g.law)
      ≤ Lsum n g := by
    rw [Lsum_eq g hn hwi, ENNReal.ofReal_sum_of_nonneg fun k _ => hr0 k]
    exact ENNReal.sum_le_tsum _
  set E := ((K : ℕ) : ℝ) * errE S n C R ε η₁ M2 B D +
      Real.exp (-(T : ℝ)) * ((C + 2 * ε) * (1 + R)) +
      (C + 2 * ε) * (2 / (1 + R)) * (1 + c * ((T : ℝ) + 1) ^ 2) with hE
  have hsum : u 0 - E ≤ ∑ k ∈ Finset.range K, (1 - ρ n) * ρ n ^ k * ∫ ω, lindley n ω k ∂g.law := by
    have : -1 * (1 - ρ n) * ∑ k ∈ Finset.range K, ρ n ^ k * ∫ ω, gw n R k ω ∂g.law =
        -((1 - ρ n) * ∑ k ∈ Finset.range K, ρ n ^ k * ∫ ω, gw n R k ω ∂g.law) := by ring
    rw [this] at hFK
    rw [hE]
    linarith
  calc ENNReal.ofReal (u 0) ≤ ENNReal.ofReal (u 0 - E + E) := by rw [sub_add_cancel]
    _ ≤ ENNReal.ofReal (u 0 - E) + ENNReal.ofReal E := ENNReal.ofReal_add_le
    _ ≤ Lsum n g + ENNReal.ofReal E := by
        gcongr
        exact (ENNReal.ofReal_le_ofReal hsum).trans hL

end HighUncertHT.Game.V3


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace HighUncertHT.Game.V4
open V1 V2 V3

variable {L : ℕ}

lemma exists_T {Z η : ℝ} (hZ : 0 ≤ Z) (hη : 0 < η) :
    ∃ T : ℕ, Z * Real.exp (-((T : ℝ) / 4)) ≤ η / 2 := by
  refine ⟨⌈8 * Z / η⌉₊, ?_⟩
  set T : ℝ := ((⌈8 * Z / η⌉₊ : ℕ) : ℝ)
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hT : 8 * Z / η ≤ T := Nat.le_ceil _
  have h1 : T / 4 + 1 ≤ Real.exp (T / 4) := Real.add_one_le_exp _
  have h2 : Real.exp (-(T / 4)) * Real.exp (T / 4) = 1 := by rw [← Real.exp_add]; simp
  have he : 0 < Real.exp (-(T / 4)) := Real.exp_pos _
  have h3 : Z * Real.exp (-(T / 4)) * (T / 4 + 1) ≤ Z := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hZ he.le)
    calc _ ≤ Z * Real.exp (-(T / 4)) * Real.exp (T / 4) := this
      _ = Z := by rw [mul_assoc, h2, mul_one]
  have hT' : 2 * Z / η ≤ T / 4 := by
    have : 8 * Z / η / 4 = 2 * Z / η := by ring
    linarith [div_le_div_of_nonneg_right hT (by norm_num : (0:ℝ) ≤ 4)]
  by_contra hcon
  push Not at hcon
  have h4 : η / 2 * (T / 4 + 1) < Z * Real.exp (-(T / 4)) * (T / 4 + 1) :=
    mul_lt_mul_of_pos_right hcon (by linarith)
  have h5 : η / 2 * (2 * Z / η) = Z := by field_simp
  have h6 : η / 2 * (2 * Z / η) ≤ η / 2 * (T / 4) := mul_le_mul_of_nonneg_left hT' (by positivity)
  nlinarith

lemma err_tail {T : ℕ} {c C ε R : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hR : 1 + R = Real.exp (3 * (T : ℝ) / 4)) :
    Real.exp (-(T : ℝ)) * ((C + 2 * ε) * (1 + R)) +
      (C + 2 * ε + 1) * (2 / (1 + R)) * (1 + c * ((T : ℝ) + 1) ^ 2) +
      3 * (1 + 8 * c) * Real.exp (-((T : ℝ) / 2)) ≤
    ((C + 2) + 2 * (C + 3) * (1 + 8 * c) + 3 * (1 + 8 * c)) * Real.exp (-((T : ℝ) / 4)) := by
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  set e := Real.exp (-((T : ℝ) / 4)) with he
  have he0 : 0 < e := Real.exp_pos _
  have ha : Real.exp (-(T : ℝ)) * (1 + R) = e := by
    rw [hR, ← Real.exp_add, he]; congr 1; ring
  have hp := exp_poly hT0 hc
  have hb : 2 / (1 + R) * (1 + c * ((T : ℝ) + 1) ^ 2) ≤ 2 * ((1 + 8 * c) * e) := by
    have h1 : 2 / (1 + R) = 2 * (Real.exp ((T : ℝ) / 4) * Real.exp (-(T : ℝ))) := by
      rw [hR, ← Real.exp_add, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
    have h2 : Real.exp ((T : ℝ) / 4) * Real.exp (-((T : ℝ) / 2)) = e := by
      rw [← Real.exp_add, he]; congr 1; ring
    rw [h1]
    calc 2 * (Real.exp ((T : ℝ) / 4) * Real.exp (-(T : ℝ))) * (1 + c * ((T : ℝ) + 1) ^ 2)
        = 2 * (Real.exp ((T : ℝ) / 4) * (Real.exp (-(T : ℝ)) * (1 + c * ((T : ℝ) + 1) ^ 2))) := by
          ring
      _ ≤ 2 * (Real.exp ((T : ℝ) / 4) * ((1 + 8 * c) * Real.exp (-((T : ℝ) / 2)))) := by
          gcongr
      _ = 2 * ((1 + 8 * c) * e) := by rw [← h2]; ring
  have hc' : Real.exp (-((T : ℝ) / 2)) ≤ e :=
    Real.exp_le_exp.2 (by linarith)
  have hb0 : 0 ≤ 2 / (1 + R) * (1 + c * ((T : ℝ) + 1) ^ 2) := by
    rw [hR]; positivity
  have i1 : Real.exp (-(T : ℝ)) * ((C + 2 * ε) * (1 + R)) ≤ (C + 2) * e := by
    rw [show Real.exp (-(T : ℝ)) * ((C + 2 * ε) * (1 + R)) =
      (C + 2 * ε) * (Real.exp (-(T : ℝ)) * (1 + R)) by ring, ha]
    exact mul_le_mul_of_nonneg_right (by linarith) he0.le
  have i2 : (C + 2 * ε + 1) * (2 / (1 + R)) * (1 + c * ((T : ℝ) + 1) ^ 2) ≤
      (C + 3) * (2 * ((1 + 8 * c) * e)) := by
    rw [mul_assoc]
    exact mul_le_mul (by linarith) hb hb0 (by linarith)
  have i3 : 3 * (1 + 8 * c) * Real.exp (-((T : ℝ) / 2)) ≤ 3 * (1 + 8 * c) * e :=
    mul_le_mul_of_nonneg_left hc' (by positivity)
  nlinarith

lemma eventually_sqrt {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∀ᶠ n : ℕ in atTop, (Real.sqrt n)⁻¹ ≤ h₀ := by
  filter_upwards [eventually_ge_atTop ⌈(1 / h₀) ^ 2⌉₊] with n hn
  have h1 : (1 / h₀) ^ 2 ≤ (n : ℝ) := (Nat.ceil_le).1 hn
  have h3 : 0 < 1 / h₀ := by positivity
  have h2 : 1 / h₀ ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq h3.le]; exact Real.sqrt_le_sqrt h1
  have h4 : 0 < Real.sqrt n := lt_of_lt_of_le h3 h2
  rw [inv_le_comm₀ h4 hh₀]
  simpa using h2

lemma eventually_div {a η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, a / n ≤ η := by
  filter_upwards [eventually_ge_atTop (⌈a / η⌉₊ + 1)] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hn
  have hnpos : (0 : ℝ) < n := by linarith
  have h1 : a / η ≤ n := by
    have := Nat.le_ceil (a / η)
    have : ((⌈a / η⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast le_trans (Nat.le_succ _) hn
    linarith
  rw [div_le_iff₀ hnpos]
  rw [div_le_iff₀ hη] at h1
  linarith

lemma errE_eq (S : Setting L) {n : ℕ} (hn : 1 ≤ n) (T : ℕ) (C R ε η₁ M2 B D : ℝ) :
    ((T * n : ℕ) : ℝ) * errE S n C R ε η₁ M2 B D =
      T * ((C * (1 + R) + R) + M2 * ((L : ℝ) * B) ^ 2 / 2 +
        D * (8 * ((L : ℝ) ^ 3 * (L * M4 S) + 1))) / n +
      T * (ε * (2 * R + 4 * ((L : ℝ) * B) + ((L : ℝ) * B) ^ 2)) + T * η₁ := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold errE
  push_cast
  field_simp
  ring

/-- the parameter choice shared by the upper and lower bounds -/
lemma params (S : Setting L) {u : ℝ → ℝ} (hC : ContDiffOn ℝ 2 u (Ici 0)) (hd0 : d1 u 0 = 0)
    {C : ℝ} (hg : ∀ w : ℝ, 0 ≤ w → |u w| ≤ C * (1 + w)) {c : ℝ} (hc0 : 0 ≤ c) {η : ℝ} (hη : 0 < η)
    {B : ℝ} (hB : ∀ n ℓ, ∀ p ∈ S.Kn n ℓ, |p.1| ≤ B ∧ |p.2| ≤ B) :
    ∃ T : ℕ, ∃ R ε D η₁ M1 M2 δ : ℝ, 0 ≤ R ∧ 0 < ε ∧ 0 ≤ D ∧ 0 ≤ η₁ ∧ 0 < δ ∧
      (∀ w : ℝ, 0 ≤ w → w ≤ R → |d1 u w| ≤ M1) ∧ (∀ w : ℝ, 0 ≤ w → w ≤ R → |d2 u w| ≤ M2) ∧
      (L : ℝ) * (δ * (M1 + M2)) ≤ η₁ ∧
      ∀ᶠ n in atTop, 1 ≤ n ∧ OSProp S u n R ε D ∧
        (((T * n : ℕ) : ℝ) * errE S n C R ε η₁ M2 B D +
            Real.exp (-(T : ℝ)) * ((C + 2 * ε) * (1 + R)) +
            (C + 2 * ε + 1) * (2 / (1 + R)) * (1 + c * ((T : ℝ) + 1) ^ 2) +
            3 * (1 + 8 * c) * Real.exp (-((T : ℝ) / 2)) ≤ η) ∧
        (∀ ℓ : Fin L, ∀ v₁ v₂ : ℝ,
          Hpre S n ℓ v₁ v₂ ≤ Hlim S ℓ v₁ v₂ + δ * (|v₁| + |v₂|) ∧
          Hlim S ℓ v₁ v₂ ≤ Hpre S n ℓ v₁ v₂ + δ * (|v₁| + |v₂|)) := by
  have hC0 : 0 ≤ C := by
    have := hg 0 le_rfl; simp at this; exact (abs_nonneg _).trans this
  have hB0 : 0 ≤ B := by
    obtain ⟨p, hp⟩ := Kn_nonempty S 1 ⟨0, S.one_le_L⟩
    exact (abs_nonneg _).trans (hB 1 _ p hp).1
  set Z := (C + 2) + 2 * (C + 3) * (1 + 8 * c) + 3 * (1 + 8 * c) with hZ
  obtain ⟨T, hT⟩ := exists_T (Z := Z) (by positivity) hη
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  set R := Real.exp (3 * (T : ℝ) / 4) - 1 with hRdef
  have hR1 : 1 + R = Real.exp (3 * (T : ℝ) / 4) := by rw [hRdef]; ring
  have hR : 0 ≤ R := by
    have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 3 * (T : ℝ) / 4); linarith
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    ((continuousOn_d1 hC).mono Icc_subset_Ici_self)
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    ((continuousOn_d2 hC).mono Icc_subset_Ici_self)
  have hM1' : ∀ w : ℝ, 0 ≤ w → w ≤ R → |d1 u w| ≤ M1 := fun w h0 h1 => by
    simpa [Real.norm_eq_abs] using hM1 w ⟨h0, h1⟩
  have hM2' : ∀ w : ℝ, 0 ≤ w → w ≤ R → |d2 u w| ≤ M2 := fun w h0 h1 => by
    simpa [Real.norm_eq_abs] using hM2 w ⟨h0, h1⟩
  have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1' 0 le_rfl hR)
  have hM20 : 0 ≤ M2 := (abs_nonneg _).trans (hM2' 0 le_rfl hR)
  set LB := (L : ℝ) * B with hLB
  have hLB0 : 0 ≤ LB := by positivity
  set Bε := 2 * R + 4 * LB + LB ^ 2 with hBε
  have hBε0 : 0 ≤ Bε := by positivity
  set ε := min 1 (η / (8 * ((T : ℝ) * Bε + 1))) with hεdef
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεT : (T : ℝ) * (ε * Bε) ≤ η / 8 := by
    have h1 : ε ≤ η / (8 * ((T : ℝ) * Bε + 1)) := min_le_right _ _
    have h2 : ε * (8 * ((T : ℝ) * Bε + 1)) ≤ η := by
      rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hT0 hBε0, hε.le]
  set δ := η / (8 * ((T : ℝ) * ((L : ℝ) * (M1 + M2)) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  set η₁ := (L : ℝ) * (δ * (M1 + M2)) with hη₁def
  have hη₁ : 0 ≤ η₁ := by positivity
  have hη₁T : (T : ℝ) * η₁ ≤ η / 8 := by
    have h2 : δ * (8 * ((T : ℝ) * ((L : ℝ) * (M1 + M2)) + 1)) = η := by
      rw [hδdef]; field_simp
    have : (T : ℝ) * η₁ = δ * ((T : ℝ) * ((L : ℝ) * (M1 + M2))) := by rw [hη₁def]; ring
    nlinarith [mul_nonneg hT0 (mul_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) (add_nonneg hM10 hM20))]
  obtain ⟨D, h₀, hD, hh₀, hOS⟩ := one_step S hC hd0 hg hR hε
  refine ⟨T, R, ε, D, η₁, M1, M2, δ, hR, hε, hD, hη₁, hδ, hM1', hM2', le_rfl, ?_⟩
  set A := (C * (1 + R) + R) + M2 * LB ^ 2 / 2 + D * (8 * ((L : ℝ) ^ 3 * (L * M4 S) + 1)) with hA
  filter_upwards [eventually_sqrt hh₀, ham_close S hδ, eventually_div (a := (T : ℝ) * A)
    (by positivity : (0 : ℝ) < η / 4), eventually_ge_atTop 1] with n h1 h2 h3 hn
  refine ⟨hn, hOS n hn h1, ?_, h2⟩
  have he := errE_eq S hn T C R ε η₁ M2 B D
  rw [← hLB, ← hBε, ← hA] at he
  have ht := err_tail (T := T) hc0 hC0 hε.le hε1 hR1
  rw [← hZ] at ht
  linarith

lemma hc3_of (S : Setting L) {c0 : ℝ} (hc : ∀ n : ℕ, 1 ≤ n → ∀ f : AdversaryControl S n, ∀ K : ℕ,
      ∫⁻ ω, ENNReal.ofReal ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
          (fun k => lindley n ω k)) ^ 2 ∂f.law ≤ ENNReal.ofReal (c0 * ((K : ℝ) / n + 1) ^ 2))
    {n : ℕ} (hn : 1 ≤ n) (g : AdversaryControl S n) (K : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (mx n K ω) ^ 2 ∂g.law ≤
      ENNReal.ofReal (max c0 0 * ((K : ℝ) / n + 1) ^ 2) :=
  (hc n hn g K).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))

theorem lindley_upper (S : Setting L) (u : ℝ → ℝ) (hu : IsClassicalSolution S u)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ g : AdversaryControl S n, Lsum n g ≤ ENNReal.ofReal (u 0 + η) := by
  obtain ⟨hC, hHJB, hd0, C, hg⟩ := hu
  obtain ⟨c0, hc⟩ := lindley_lemma_3 S
  have hc0 : 0 ≤ max c0 0 := le_max_right _ _
  obtain ⟨B, hB⟩ := Kn_bounded S
  obtain ⟨T, R, ε, D, η₁, M1, M2, δ, hR, hε, hD, hη₁, hδ, hM1, hM2, hη₁δ, hev⟩ :=
    params S hC hd0 hg hc0 hη hB
  filter_upwards [hev] with n hnn g
  obtain ⟨hn, hOS, herr, hham⟩ := hnn
  have hgap : GapProp g u 1 R η₁ := by
    unfold GapProp
    intro k x hG
    have hw0 := lindley_nonneg n (ext k x) k
    have hwR : lindley n (ext k x) k ≤ R := hG k le_rfl
    set w := lindley n (ext k x) k
    have h1 : ∀ ℓ, Hbar (d1 u w) (d2 u w) (drift (g.policy k x ℓ) (S.μ ℓ) n)
        (halfVar (g.policy k x ℓ)) ≤ Hlim S ℓ (d1 u w) (d2 u w) + δ * (|d1 u w| + |d2 u w|) :=
      fun ℓ => (Hbar_le_Hpre S (g.policy_mem k x ℓ) _ _).trans (hham ℓ _ _).1
    have hsum := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => h1 ℓ
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hH := hHJB w hw0
    have hd : δ * (|d1 u w| + |d2 u w|) ≤ δ * (M1 + M2) :=
      mul_le_mul_of_nonneg_left (add_le_add (hM1 w hw0 hwR) (hM2 w hw0 hwR)) hδ.le
    have : (L : ℝ) * (δ * (|d1 u w| + |d2 u w|)) ≤ L * (δ * (M1 + M2)) :=
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg L)
    linarith
  have hU := lsum_upper g hn hC hg hε hR hD hOS hB hM2 hη₁ hgap hc0 (hc3_of S hc hn g) T
  refine hU.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

theorem lindley_lower (S : Setting L) (u : ℝ → ℝ) (hu : IsClassicalSolution S u)
    (ψ : ℕ → Fin L → ℝ → ProbabilityMeasure ℝ)
    (hψ : ∀ n : ℕ, 1 ≤ n → ∀ ℓ : Fin L, Measurable (ψ n ℓ) ∧
      (∀ z : ℝ, 0 ≤ z → ψ n ℓ z ∈ S.cls n ℓ) ∧
      ∀ z : ℝ, 0 ≤ z →
        Hbar (d1 u z) (d2 u z) (drift (ψ n ℓ z) (S.μ ℓ) n) (halfVar (ψ n ℓ z)) =
          Hpre S n ℓ (d1 u z) (d2 u z))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ g : AdversaryControl S n,
      (∀ m x ℓ, g.policy m x ℓ = ψ n ℓ (lindleyHist n m x)) →
        ENNReal.ofReal (u 0) ≤ Lsum n g + ENNReal.ofReal η := by
  obtain ⟨hC, hHJB, hd0, C, hg⟩ := hu
  obtain ⟨c0, hc⟩ := lindley_lemma_3 S
  have hc0 : 0 ≤ max c0 0 := le_max_right _ _
  obtain ⟨B, hB⟩ := Kn_bounded S
  obtain ⟨T, R, ε, D, η₁, M1, M2, δ, hR, hε, hD, hη₁, hδ, hM1, hM2, hη₁δ, hev⟩ :=
    params S hC hd0 hg hc0 hη hB
  filter_upwards [hev] with n hnn g hpol
  obtain ⟨hn, hOS, herr, hham⟩ := hnn
  have hgap : GapProp g u (-1) R η₁ := by
    unfold GapProp
    intro k x hG
    have hw0 := lindley_nonneg n (ext k x) k
    have hwR : lindley n (ext k x) k ≤ R := hG k le_rfl
    have hlh : lindleyHist n k x = lindley n (ext k x) k := rfl
    set w := lindley n (ext k x) k
    have h1 : ∀ ℓ, Hbar (d1 u w) (d2 u w) (drift (g.policy k x ℓ) (S.μ ℓ) n)
        (halfVar (g.policy k x ℓ)) = Hpre S n ℓ (d1 u w) (d2 u w) := fun ℓ => by
      rw [hpol k x ℓ, hlh]; exact (hψ n hn ℓ).2.2 w hw0
    have h2 : ∀ ℓ, Hlim S ℓ (d1 u w) (d2 u w) ≤
        Hpre S n ℓ (d1 u w) (d2 u w) + δ * (|d1 u w| + |d2 u w|) := fun ℓ => (hham ℓ _ _).2
    rw [Finset.sum_congr rfl fun ℓ _ => h1 ℓ]
    have hsum := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => h2 ℓ
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hH := hHJB w hw0
    have hd : δ * (|d1 u w| + |d2 u w|) ≤ δ * (M1 + M2) :=
      mul_le_mul_of_nonneg_left (add_le_add (hM1 w hw0 hwR) (hM2 w hw0 hwR)) hδ.le
    have : (L : ℝ) * (δ * (|d1 u w| + |d2 u w|)) ≤ L * (δ * (M1 + M2)) :=
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg L)
    linarith
  have hLo := lsum_lower g hn hC hg hε hR hD hOS hB hM2 hη₁ hgap hc0 (hc3_of S hc hn g) T
  refine hLo.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have hR1 : 0 < 1 + R := by linarith
  have h1 : 0 ≤ 2 / (1 + R) * (1 + max c0 0 * ((T : ℝ) + 1) ^ 2) := by positivity
  have h2 : 0 ≤ 3 * (1 + 8 * max c0 0) * Real.exp (-((T : ℝ) / 2)) := by positivity
  nlinarith

end HighUncertHT.Game.V4

theorem solution {L : ℕ} (S : HighUncertHT.Game.Setting L) (u : ℝ → ℝ)
    (hu : HighUncertHT.Game.IsClassicalSolution S u)
    (ψ : ℕ → Fin L → ℝ → ProbabilityMeasure ℝ)
    (hψ : ∀ n : ℕ, 1 ≤ n → ∀ ℓ : Fin L, Measurable (ψ n ℓ) ∧
      (∀ z : ℝ, 0 ≤ z → ψ n ℓ z ∈ S.cls n ℓ) ∧
      ∀ z : ℝ, 0 ≤ z →
        HighUncertHT.Game.Hbar (HighUncertHT.Game.d1 u z) (HighUncertHT.Game.d2 u z)
          (HighUncertHT.Game.drift (ψ n ℓ z) (S.μ ℓ) n) (HighUncertHT.Game.halfVar (ψ n ℓ z)) =
          HighUncertHT.Game.Hpre S n ℓ (HighUncertHT.Game.d1 u z) (HighUncertHT.Game.d2 u z))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop, ∀ g : HighUncertHT.Game.AdversaryControl S n,
      (∀ m x ℓ, g.policy m x ℓ = ψ n ℓ (HighUncertHT.Game.lindleyHist n m x)) →
        ENNReal.ofReal (u 0) ≤
          ∫⁻ ω, (∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-t) * HighUncertHT.Game.lindley n ω ⌊(n : ℝ) * t⌋₊)) ∂g.law +
          ENNReal.ofReal η :=
  HighUncertHT.Game.V4.lindley_lower S u hu ψ hψ η hη
