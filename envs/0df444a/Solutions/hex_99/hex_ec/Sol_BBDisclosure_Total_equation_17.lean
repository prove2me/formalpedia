-- Prove2me | solution 1 for BBDisclosure.Total.equation_17
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:03:57.363162+00:00
-- url     : https://prove2.me/submissions/605ce191-fd61-4d60-9f7a-d8dd3a04e51e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game
import Theorems.hex_7d.hex_54.Thm_BBDisclosure_Total_equation_14
import Theorems.hex_e7.hex_cf.Thm_BBDisclosure_Total_equation_16
import Theorems.hex_c9.hex_1c.Thm_BBDisclosure_Total_equation_17_existence

-- ===== Bel =====

open BBDisclosure.Stage2 MeasureTheory

namespace BBDLib

lemma bel_mem {h q : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    bel h q ∈ Set.Icc (0:ℝ) 1 := by
  unfold bel; split_ifs with hh
  · exact hq
  · constructor <;> linarith

lemma bel_mem' {h q : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hq : q ∈ Set.uIcc (0:ℝ) 1) :
    bel h q ∈ Set.Icc (0:ℝ) 1 := by
  rw [Set.uIcc_of_le zero_le_one] at hq; exact bel_mem h0 h1 hq

/-- integral of `g ∘ bel h` for continuous `g`. -/
lemma int_bel_comp {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ q in (0:ℝ)..1, g (bel h q) = h * g (h / 2) + ∫ q in h..1, g q := by
  have hiA : IntervalIntegrable (fun q => g (bel h q)) volume 0 h := by
    have : IntervalIntegrable (fun _ : ℝ => g (h/2)) volume 0 h := intervalIntegrable_const
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h0] at hq
    simp [bel, not_lt.2 hq.2]
  have hiB : IntervalIntegrable (fun q => g (bel h q)) volume h 1 := by
    have : IntervalIntegrable g volume h 1 := hg.intervalIntegrable _ _
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h1] at hq
    simp [bel, hq.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hiA hiB]
  have e1 : ∫ q in (0 : ℝ)..h, g (bel h q) = ∫ q in (0 : ℝ)..h, g (h / 2) :=
    intervalIntegral.integral_congr (fun q hq => by
      rw [Set.uIcc_of_le h0] at hq; simp [bel, not_lt.2 hq.2])
  have e2 : ∫ q in h..1, g (bel h q) = ∫ q in h..1, g q :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun q hq => by
      rw [Set.uIoc_of_le h1] at hq; simp [bel, hq.1]))
  rw [e1, e2, intervalIntegral.integral_const]
  simp

lemma intervalIntegrable_bel_comp {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (g : ℝ → ℝ)
    (hg : Continuous g) : IntervalIntegrable (fun q => g (bel h q)) volume 0 1 := by
  have hiA : IntervalIntegrable (fun q => g (bel h q)) volume 0 h := by
    have : IntervalIntegrable (fun _ : ℝ => g (h/2)) volume 0 h := intervalIntegrable_const
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h0] at hq
    simp [bel, not_lt.2 hq.2]
  have hiB : IntervalIntegrable (fun q => g (bel h q)) volume h 1 := by
    have : IntervalIntegrable g volume h 1 := hg.intervalIntegrable _ _
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h1] at hq
    simp [bel, hq.1]
  exact hiA.trans hiB

/-- monotonicity of the belief expectation. -/
lemma int_bel_mono {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (g g' : ℝ → ℝ) (hg : Continuous g)
    (hg' : Continuous g') (hle : ∀ t ∈ Set.Icc (0:ℝ) 1, g t ≤ g' t) :
    ∫ q in (0:ℝ)..1, g (bel h q) ≤ ∫ q in (0:ℝ)..1, g' (bel h q) := by
  apply intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_bel_comp h0 h1 g hg) (intervalIntegrable_bel_comp h0 h1 g' hg')
  intro q hq
  exact hle _ (bel_mem h0 h1 hq)

lemma int_bel_id {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : ∫ q in (0:ℝ)..1, bel h q = 1 / 2 := by
  have := int_bel_comp h0 h1 (fun t => t) continuous_id
  rw [this, integral_id]; ring

lemma int_bel_affine {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (a b : ℝ) :
    ∫ q in (0:ℝ)..1, (a + b * bel h q) = a + b / 2 := by
  have := int_bel_comp h0 h1 (fun t => a + b * t) (by fun_prop)
  rw [this]
  have : ∫ (q : ℝ) in h..1, a + b * q = a * (1 - h) + b * ((1 - h^2)/2) := by
    rw [intervalIntegral.integral_add (f := fun _ => a) (g := fun q => b * q)
      intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    simp; ring
  rw [this]; ring

/-- the inner expectation as a function of the outer belief. -/
noncomputable def innerE (hb : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  hb * f u (hb / 2) + ∫ t in hb..1, f u t

lemma innerE_cont (hb : ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    Continuous (innerE hb f) := by
  unfold innerE
  have h1 : Continuous fun u => f u (hb / 2) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun u => ∫ t in hb..1, f u t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf hb 1
  fun_prop

lemma int2_bel_eq {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, f (bel ha qa) (bel hb qb) =
      ∫ qa in (0:ℝ)..1, innerE hb f (bel ha qa) := by
  apply intervalIntegral.integral_congr
  intro qa _
  exact int_bel_comp hb0 hb1 (f (bel ha qa)) (hf.comp (continuous_const.prodMk continuous_id))

lemma int2_bel_mono {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (f g : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g))
    (hle : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1, f u w ≤ g u w) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, f (bel ha qa) (bel hb qb) ≤
      ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, g (bel ha qa) (bel hb qb) := by
  rw [int2_bel_eq ha0 ha1 hb0 hb1 f hf, int2_bel_eq ha0 ha1 hb0 hb1 g hg]
  apply int_bel_mono ha0 ha1 _ _ (innerE_cont hb f hf) (innerE_cont hb g hg)
  intro u hu
  have e1 := int_bel_comp hb0 hb1 (f u) (hf.comp (continuous_const.prodMk continuous_id))
  have e2 := int_bel_comp hb0 hb1 (g u) (hg.comp (continuous_const.prodMk continuous_id))
  unfold innerE
  rw [← e1, ← e2]
  exact int_bel_mono hb0 hb1 _ _ (hf.comp (continuous_const.prodMk continuous_id))
    (hg.comp (continuous_const.prodMk continuous_id)) (fun t ht => hle u hu t ht)

/-- expectation of an affine function of both beliefs. -/
lemma int2_bel_affine {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (a b d : ℝ) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, (a + b * bel ha qa + d * bel hb qb) =
      a + b / 2 + d / 2 := by
  have : ∀ qa, ∫ qb in (0:ℝ)..1, (a + b * bel ha qa + d * bel hb qb) =
      (a + d / 2) + b * bel ha qa := by
    intro qa; rw [int_bel_affine hb0 hb1]; ring
  simp_rw [this]; rw [int_bel_affine ha0 ha1]; ring

end BBDLib

-- ===== Turf =====

open BBDisclosure.Stage2

namespace BBDLib

noncomputable def po (L K : ℝ) : ℝ := max ((K + 2 * L) / 3) (K - 2 * L)
noncomputable def pn (L K : ℝ) : ℝ := max 0 ((4 * L - K) / 3)
noncomputable def ro (L K : ℝ) : ℝ := po L K * min L ((K + 2 * L) / 6)
noncomputable def rn (L K : ℝ) : ℝ := pn L K * max 0 ((4 * L - K) / 6)

lemma clamp_eq {L t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ L) : min L (max 0 t) = t := by
  rw [max_eq_right h0, min_eq_right h1]

/-- Uniqueness of the Nash equilibrium of a turf price game. The incumbent charges `a`, the
poacher `b`; the incumbent's demand is `min L (max 0 ((K + b - a) / 2))` on a segment of length
`L`. If `0 ≤ K < 4L`, the only equilibrium in nonnegative prices is the interior one. -/
lemma turf_unique (K L a b : ℝ) (hL : 0 < L) (hK0 : 0 ≤ K) (hK : K < 4 * L) (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hA : ∀ a', 0 ≤ a' → a' * min L (max 0 ((K + b - a') / 2)) ≤
      a * min L (max 0 ((K + b - a) / 2)))
    (hB : ∀ b', 0 ≤ b' → b' * (L - min L (max 0 ((K + b' - a) / 2))) ≤
      b * (L - min L (max 0 ((K + b - a) / 2)))) :
    a = (K + 2 * L) / 3 ∧ b = (4 * L - K) / 3 := by
  set z := (K + b - a) / 2 with hz
  -- Case 1: z ≤ 0
  rcases le_or_gt z 0 with hz0 | hz0
  · exfalso
    have hD : min L (max 0 z) = 0 := by rw [max_eq_left hz0, min_eq_right hL.le]
    rcases lt_or_ge 0 (K + b) with hKb | hKb
    · have h := hA ((K + b) / 2) (by linarith)
      rw [hD, mul_zero] at h
      rcases le_total ((K + b - (K + b) / 2) / 2) L with h1 | h1
      · rw [clamp_eq (by linarith) h1] at h
        nlinarith
      · rw [max_eq_right (by linarith), min_eq_left h1] at h
        nlinarith
    · have hK0' : K = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have h := hB L hL.le
      rw [hD, hb0, zero_mul] at h
      have : min L (max 0 ((K + L - a) / 2)) ≤ L / 2 := by
        apply min_le_of_right_le
        apply max_le (by linarith)
        rw [hK0']; linarith
      nlinarith
  -- Case 2: z ≥ L
  rcases le_or_gt L z with hzL | hzL
  · exfalso
    have hD : min L (max 0 z) = L := by rw [max_eq_right (by linarith), min_eq_left hzL]
    rcases lt_or_ge 0 (a + 2 * L - K) with h2 | h2
    · have h := hB ((a + 2 * L - K) / 2) (by linarith)
      rw [hD, sub_self, mul_zero] at h
      have : min L (max 0 ((K + (a + 2 * L - K) / 2 - a) / 2)) < L := by
        apply min_lt_of_right_lt
        apply max_lt hL
        linarith
      have : 0 < (a + 2 * L - K) / 2 * (L - min L (max 0 ((K + (a + 2 * L - K) / 2 - a) / 2))) := by
        apply mul_pos (by linarith) (by linarith)
      linarith
    · -- a ≤ K - 2L; the incumbent gains by charging K/2
      have h := hA (K / 2) (by linarith)
      rw [hD] at h
      have hge : min L (K / 4) ≤ min L (max 0 ((K + b - K / 2) / 2)) := by
        apply min_le_min (le_refl _)
        apply le_max_of_le_right
        linarith
      have h3 : K / 2 * min L (K / 4) ≤ a * L := by
        have := mul_le_mul_of_nonneg_left hge (show 0 ≤ K / 2 by linarith)
        linarith
      rcases le_total L (K / 4) with h4 | h4
      · rw [min_eq_left h4] at h3
        nlinarith
      · rw [min_eq_right h4] at h3
        nlinarith [sq_nonneg (K - 4 * L)]
  -- Case 3: interior
  have hD : min L (max 0 z) = z := clamp_eq hz0.le hzL.le
  rw [hD] at hA hB
  set m := min z (L - z) with hm
  have hm0 : 0 < m := lt_min hz0 (by linarith)
  have hmz : m ≤ z := min_le_left _ _
  have hmL : m ≤ L - z := min_le_right _ _
  -- incumbent first-order condition
  have hFA : K + b - 2 * a = 0 := by
    by_contra hg
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · set d := -(min m (-(K + b - 2 * a))) / 4 with hd
      have e1 : min m (-(K + b - 2 * a)) ≤ m := min_le_left _ _
      have e2 : min m (-(K + b - 2 * a)) ≤ -(K + b - 2 * a) := min_le_right _ _
      have e3 : 0 < min m (-(K + b - 2 * a)) := lt_min hm0 (by linarith)
      have h := hA (a + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < (-d) * (-(K + b - 2 * a) + d) := mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
    · set d := (min m (K + b - 2 * a)) / 4 with hd
      have e1 : min m (K + b - 2 * a) ≤ m := min_le_left _ _
      have e2 : min m (K + b - 2 * a) ≤ K + b - 2 * a := min_le_right _ _
      have e3 : 0 < min m (K + b - 2 * a) := lt_min hm0 hpos
      have h := hA (a + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < d * ((K + b - 2 * a) - d) := mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
  -- poacher first-order condition
  have hFB : 2 * L - K + a - 2 * b = 0 := by
    by_contra hg
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · set d := -(min m (-(2 * L - K + a - 2 * b))) / 4 with hd
      have e1 : min m (-(2 * L - K + a - 2 * b)) ≤ m := min_le_left _ _
      have e2 : min m (-(2 * L - K + a - 2 * b)) ≤ -(2 * L - K + a - 2 * b) := min_le_right _ _
      have e3 : 0 < min m (-(2 * L - K + a - 2 * b)) := lt_min hm0 (by linarith)
      have h := hB (b + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < (-d) * (-(2 * L - K + a - 2 * b) + d) :=
        mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
    · set d := (min m (2 * L - K + a - 2 * b)) / 4 with hd
      have e1 : min m (2 * L - K + a - 2 * b) ≤ m := min_le_left _ _
      have e2 : min m (2 * L - K + a - 2 * b) ≤ 2 * L - K + a - 2 * b := min_le_right _ _
      have e3 : 0 < min m (2 * L - K + a - 2 * b) := lt_min hm0 hpos
      have h := hB (b + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < d * ((2 * L - K + a - 2 * b) - d) :=
        mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
  constructor <;> linarith

open BBDisclosure.Stage2


lemma turf_unique_corner (K L a b : ℝ) (hL : 0 < L) (hK : 4 * L ≤ K) (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hA : ∀ a', 0 ≤ a' → a' * min L (max 0 ((K + b - a') / 2)) ≤
      a * min L (max 0 ((K + b - a) / 2)))
    (hB : ∀ b', 0 ≤ b' → b' * (L - min L (max 0 ((K + b' - a) / 2))) ≤
      b * (L - min L (max 0 ((K + b - a) / 2)))) :
    a = K - 2 * L ∧ b = 0 := by
  set z := (K + b - a) / 2 with hz
  rcases le_or_gt z 0 with hz0 | hz0
  · exfalso
    have hD : min L (max 0 z) = 0 := by rw [max_eq_left hz0, min_eq_right hL.le]
    have h := hA ((K + b) / 2) (by linarith)
    rw [hD, mul_zero] at h
    rcases le_total ((K + b - (K + b) / 2) / 2) L with h1 | h1
    · rw [clamp_eq (by linarith) h1] at h
      nlinarith
    · rw [max_eq_right (by linarith), min_eq_left h1] at h
      nlinarith
  rcases le_or_gt L z with hzL | hzL
  · have hD : min L (max 0 z) = L := by rw [max_eq_right (by linarith), min_eq_left hzL]
    -- poacher: a ≤ K - 2L
    have haK : a ≤ K - 2 * L := by
      by_contra hcon
      push Not at hcon
      have h := hB ((a + 2 * L - K) / 2) (by linarith)
      rw [hD, sub_self, mul_zero] at h
      have : min L (max 0 ((K + (a + 2 * L - K) / 2 - a) / 2)) < L := by
        apply min_lt_of_right_lt
        apply max_lt hL
        linarith
      have : 0 < (a + 2 * L - K) / 2 * (L - min L (max 0 ((K + (a + 2 * L - K) / 2 - a) / 2))) := by
        apply mul_pos (by linarith) (by linarith)
      linarith
    -- incumbent: a ≥ K + b - 2L
    have h := hA (K + b - 2 * L) (by linarith)
    rw [hD] at h
    rw [show (K + b - (K + b - 2 * L)) / 2 = L by ring, max_eq_right hL.le, min_self] at h
    have : K + b - 2 * L ≤ a := le_of_mul_le_mul_right h hL
    constructor <;> linarith
  -- interior
  have hD : min L (max 0 z) = z := clamp_eq hz0.le hzL.le
  rw [hD] at hA hB
  set m := min z (L - z) with hm
  have hm0 : 0 < m := lt_min hz0 (by linarith)
  have hmz : m ≤ z := min_le_left _ _
  have hmL : m ≤ L - z := min_le_right _ _
  have hFA : K + b - 2 * a = 0 := by
    by_contra hg
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · set d := -(min m (-(K + b - 2 * a))) / 4 with hd
      have e1 : min m (-(K + b - 2 * a)) ≤ m := min_le_left _ _
      have e2 : min m (-(K + b - 2 * a)) ≤ -(K + b - 2 * a) := min_le_right _ _
      have e3 : 0 < min m (-(K + b - 2 * a)) := lt_min hm0 (by linarith)
      have h := hA (a + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < (-d) * (-(K + b - 2 * a) + d) := mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
    · set d := (min m (K + b - 2 * a)) / 4 with hd
      have e1 : min m (K + b - 2 * a) ≤ m := min_le_left _ _
      have e2 : min m (K + b - 2 * a) ≤ K + b - 2 * a := min_le_right _ _
      have e3 : 0 < min m (K + b - 2 * a) := lt_min hm0 hpos
      have h := hA (a + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < d * ((K + b - 2 * a) - d) := mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
  have hFB : 2 * L - K + a - 2 * b = 0 := by
    by_contra hg
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · set d := -(min m (-(2 * L - K + a - 2 * b))) / 4 with hd
      have e1 : min m (-(2 * L - K + a - 2 * b)) ≤ m := min_le_left _ _
      have e2 : min m (-(2 * L - K + a - 2 * b)) ≤ -(2 * L - K + a - 2 * b) := min_le_right _ _
      have e3 : 0 < min m (-(2 * L - K + a - 2 * b)) := lt_min hm0 (by linarith)
      have h := hB (b + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < (-d) * (-(2 * L - K + a - 2 * b) + d) :=
        mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
    · set d := (min m (2 * L - K + a - 2 * b)) / 4 with hd
      have e1 : min m (2 * L - K + a - 2 * b) ≤ m := min_le_left _ _
      have e2 : min m (2 * L - K + a - 2 * b) ≤ 2 * L - K + a - 2 * b := min_le_right _ _
      have e3 : 0 < min m (2 * L - K + a - 2 * b) := lt_min hm0 hpos
      have h := hB (b + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < d * ((2 * L - K + a - 2 * b) - d) :=
        mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
  constructor <;> linarith

/-- Full characterization of the turf game's Nash equilibrium. -/
lemma turf_char (K L a b : ℝ) (hL : 0 < L) (hK0 : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ a', 0 ≤ a' → a' * min L (max 0 ((K + b - a') / 2)) ≤
      a * min L (max 0 ((K + b - a) / 2)))
    (hB : ∀ b', 0 ≤ b' → b' * (L - min L (max 0 ((K + b' - a) / 2))) ≤
      b * (L - min L (max 0 ((K + b - a) / 2)))) :
    a = po L K ∧ b = pn L K := by
  unfold po pn
  rcases lt_or_ge K (4 * L) with hK | hK
  · obtain ⟨h1, h2⟩ := turf_unique K L a b hL hK0 hK ha hb hA hB
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := turf_unique_corner K L a b hL hK ha hb hA hB
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    exact ⟨h1, h2⟩

lemma po_nonneg {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) : 0 ≤ po L K :=
  le_max_of_le_left (by linarith)
lemma pn_nonneg (L K : ℝ) : 0 ≤ pn L K := le_max_left _ _

lemma demand_at (L K : ℝ) (hL : 0 < L) (hK : 0 ≤ K) :
    min L (max 0 ((K + pn L K - po L K) / 2)) = min L ((K + 2 * L) / 6) := by
  unfold po pn
  rcases le_total K (4 * L) with h | h
  · have e1 : max ((K + 2 * L) / 3) (K - 2 * L) = (K + 2 * L) / 3 := max_eq_left (by linarith)
    have e2 : max 0 ((4 * L - K) / 3) = (4 * L - K) / 3 := max_eq_right (by linarith)
    rw [e1, e2]
    rw [show (K + (4 * L - K) / 3 - (K + 2 * L) / 3) / 2 = (K + 2 * L) / 6 by ring,
      max_eq_right (by linarith)]
  · have e1 : max ((K + 2 * L) / 3) (K - 2 * L) = K - 2 * L := max_eq_right (by linarith)
    have e2 : max 0 ((4 * L - K) / 3) = 0 := max_eq_left (by linarith)
    rw [e1, e2]
    rw [show (K + 0 - (K - 2 * L)) / 2 = L by ring, max_eq_right hL.le,
      min_eq_left (show L ≤ (K + 2 * L) / 6 by linarith), min_self]

/-- `(po, pn)` is a Nash equilibrium of the turf game. -/
lemma turf_ne (K L : ℝ) (hL : 0 < L) (hK0 : 0 ≤ K) :
    (∀ a', 0 ≤ a' → a' * min L (max 0 ((K + pn L K - a') / 2)) ≤
      po L K * min L (max 0 ((K + pn L K - po L K) / 2))) ∧
    (∀ b', 0 ≤ b' → b' * (L - min L (max 0 ((K + b' - po L K) / 2))) ≤
      pn L K * (L - min L (max 0 ((K + pn L K - po L K) / 2)))) := by
  rw [demand_at L K hL hK0]
  unfold po pn
  rcases le_total K (4 * L) with h | h
  · have e1 : max ((K + 2 * L) / 3) (K - 2 * L) = (K + 2 * L) / 3 := max_eq_left (by linarith)
    have e2 : max 0 ((4 * L - K) / 3) = (4 * L - K) / 3 := max_eq_right (by linarith)
    rw [e1, e2, min_eq_right (show (K + 2 * L) / 6 ≤ L by linarith)]
    constructor
    · intro a' ha'
      have h1 := mul_le_mul_of_nonneg_left
        (min_le_right L (max 0 ((K + (4 * L - K) / 3 - a') / 2))) ha'
      have h3 : a' * max 0 ((K + (4 * L - K) / 3 - a') / 2) ≤
          (K + 2 * L) / 3 * ((K + 2 * L) / 6) := by
        rcases le_total ((K + (4 * L - K) / 3 - a') / 2) 0 with h3 | h3
        · rw [max_eq_left h3]; nlinarith
        · rw [max_eq_right h3]; nlinarith [sq_nonneg (a' - (K + 2 * L) / 3)]
      linarith
    · intro b' hb'
      have h1 : L - min L (max 0 ((K + b' - (K + 2 * L) / 3) / 2)) ≤
          max 0 (L - (K + b' - (K + 2 * L) / 3) / 2) := by
        rcases le_total L (max 0 ((K + b' - (K + 2 * L) / 3) / 2)) with h4 | h4
        · rw [min_eq_left h4]; simp
        · rw [min_eq_right h4]
          apply le_max_of_le_right
          have := le_max_right 0 ((K + b' - (K + 2 * L) / 3) / 2)
          linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hb'
      have h3 : b' * max 0 (L - (K + b' - (K + 2 * L) / 3) / 2) ≤
          (4 * L - K) / 3 * (L - (K + 2 * L) / 6) := by
        rcases le_total (L - (K + b' - (K + 2 * L) / 3) / 2) 0 with h3 | h3
        · rw [max_eq_left h3]; nlinarith
        · rw [max_eq_right h3]; nlinarith [sq_nonneg (b' - (4 * L - K) / 3)]
      linarith
  · have e1 : max ((K + 2 * L) / 3) (K - 2 * L) = K - 2 * L := max_eq_right (by linarith)
    have e2 : max 0 ((4 * L - K) / 3) = 0 := max_eq_left (by linarith)
    rw [e1, e2, min_eq_left (show L ≤ (K + 2 * L) / 6 by linarith)]
    constructor
    · intro a' ha'
      rcases le_total a' (K - 2 * L) with h3 | h3
      · have : a' * min L (max 0 ((K + 0 - a') / 2)) ≤ a' * L :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) ha'
        nlinarith
      · have h2 := mul_le_mul_of_nonneg_left
          (min_le_right L (max 0 ((K + 0 - a') / 2))) ha'
        have h5 : a' * max 0 ((K + 0 - a') / 2) ≤ (K - 2 * L) * L := by
          rcases le_total ((K + 0 - a') / 2) 0 with h4 | h4
          · rw [max_eq_left h4]; nlinarith
          · rw [max_eq_right h4]; nlinarith
        linarith
    · intro b' hb'
      rw [show (K + b' - (K - 2 * L)) / 2 = L + b' / 2 by ring, max_eq_right (by linarith),
        min_eq_left (by linarith)]
      simp

end BBDLib

-- ===== Model =====

open BBDisclosure.Stage2

namespace BBDLib

lemma xaTurf_eq (x1 a b u w : ℝ) :
    xaTurf x1 a b u w = min x1 (max 0 (((1 + u - w) + b - a) / 2)) := by
  unfold xaTurf; rw [show (1 + b - a + u - w) / 2 = ((1 + u - w) + b - a) / 2 by ring]

lemma one_sub_xbTurf (x1 a b u w : ℝ) (hx : x1 ≤ 1) :
    1 - xbTurf x1 a b u w = min (1 - x1) (max 0 (((1 + w - u) + a - b) / 2)) := by
  unfold xbTurf
  rw [show ((1 + w - u) + a - b) / 2 = 1 - (1 + b - a + u - w) / 2 by ring]
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma nashA_char (x1 u w : ℝ) (p : ℝ × ℝ) (hx : 0 < x1) (hK0 : 0 ≤ 1 + u - w)
    (h : IsTurfNashA x1 u w p) : p = (po x1 (1 + u - w), pn x1 (1 + u - w)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := turf_char (1 + u - w) x1 p.1 p.2 hx hK0 h1 h2
    (fun a' ha' => by have := h3 a' ha'; simpa [revAturfA, xaTurf_eq] using this)
    (fun b' hb' => by have := h4 b' hb'; simpa [revBturfA, xaTurf_eq] using this)
  exact Prod.ext this.1 this.2

lemma nashB_char (x1 u w : ℝ) (p : ℝ × ℝ) (hx : x1 < 1) (hK0 : 0 ≤ 1 + w - u)
    (h : IsTurfNashB x1 u w p) : p = (pn (1 - x1) (1 + w - u), po (1 - x1) (1 + w - u)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hy : ∀ a b : ℝ, xbTurf x1 a b u w - x1 = (1 - x1) - (1 - xbTurf x1 a b u w) := by
    intro a b; ring
  have := turf_char (1 + w - u) (1 - x1) p.2 p.1 (by linarith) hK0 h2 h1
    (fun a' ha' => by have := h4 a' ha'; simpa [revBturfB, one_sub_xbTurf _ _ _ _ _ hx.le] using this)
    (fun b' hb' => by
      have := h3 b' hb'; simpa [revAturfB, hy, one_sub_xbTurf _ _ _ _ _ hx.le] using this)
  exact Prod.ext this.2 this.1

lemma nashA_exists (x1 u w : ℝ) (hx : 0 < x1) (hK0 : 0 ≤ 1 + u - w) :
    IsTurfNashA x1 u w (po x1 (1 + u - w), pn x1 (1 + u - w)) := by
  obtain ⟨hA, hB⟩ := turf_ne (1 + u - w) x1 hx hK0
  refine ⟨po_nonneg hx.le hK0, pn_nonneg _ _, ?_, ?_⟩
  · intro a' ha'; have := hA a' ha'; simpa [revAturfA, xaTurf_eq] using this
  · intro b' hb'; have := hB b' hb'; simpa [revBturfA, xaTurf_eq] using this

lemma nashB_exists (x1 u w : ℝ) (hx : x1 < 1) (hK0 : 0 ≤ 1 + w - u) :
    IsTurfNashB x1 u w (pn (1 - x1) (1 + w - u), po (1 - x1) (1 + w - u)) := by
  obtain ⟨hA, hB⟩ := turf_ne (1 + w - u) (1 - x1) (by linarith) hK0
  have hy : ∀ a b : ℝ, xbTurf x1 a b u w - x1 = (1 - x1) - (1 - xbTurf x1 a b u w) := by
    intro a b; ring
  refine ⟨pn_nonneg _ _, po_nonneg (by linarith) hK0, ?_, ?_⟩
  · intro b' hb'; have := hB b' hb'
    simpa [revAturfB, hy, one_sub_xbTurf _ _ _ _ _ hx.le] using this
  · intro a' ha'; have := hA a' ha'
    simpa [revBturfB, one_sub_xbTurf _ _ _ _ _ hx.le] using this

lemma poacher_share (L K : ℝ) (hL : 0 < L) (hK : 0 ≤ K) :
    L - min L ((K + 2 * L) / 6) = max 0 ((4 * L - K) / 6) := by
  rcases le_total ((K + 2 * L) / 6) L with h | h
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring

lemma revAA_val (x1 u w : ℝ) (hx : 0 < x1) (hK0 : 0 ≤ 1 + u - w) :
    revAturfA x1 u w (po x1 (1 + u - w), pn x1 (1 + u - w)) = ro x1 (1 + u - w) := by
  unfold revAturfA ro; rw [xaTurf_eq]; simp only
  rw [demand_at _ _ hx hK0]

lemma revBA_val (x1 u w : ℝ) (hx : 0 < x1) (hK0 : 0 ≤ 1 + u - w) :
    revBturfA x1 u w (po x1 (1 + u - w), pn x1 (1 + u - w)) = rn x1 (1 + u - w) := by
  unfold revBturfA rn; rw [xaTurf_eq]; simp only
  rw [demand_at _ _ hx hK0, poacher_share _ _ hx hK0]

lemma revBB_val (x1 u w : ℝ) (hx : x1 < 1) (hK0 : 0 ≤ 1 + w - u) :
    revBturfB x1 u w (pn (1 - x1) (1 + w - u), po (1 - x1) (1 + w - u)) =
      ro (1 - x1) (1 + w - u) := by
  unfold revBturfB ro; rw [one_sub_xbTurf _ _ _ _ _ hx.le]; simp only
  rw [demand_at _ _ (by linarith) hK0]

lemma revAB_val (x1 u w : ℝ) (hx : x1 < 1) (hK0 : 0 ≤ 1 + w - u) :
    revAturfB x1 u w (pn (1 - x1) (1 + w - u), po (1 - x1) (1 + w - u)) =
      rn (1 - x1) (1 + w - u) := by
  have hy : ∀ a b : ℝ, xbTurf x1 a b u w - x1 = (1 - x1) - (1 - xbTurf x1 a b u w) := by
    intro a b; ring
  unfold revAturfB rn; rw [hy, one_sub_xbTurf _ _ _ _ _ hx.le]; simp only
  rw [demand_at _ _ (by linarith) hK0, poacher_share _ _ (by linarith) hK0]

end BBDLib

-- ===== Phi =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

lemma po_cont : Continuous (fun p : ℝ × ℝ => po p.1 p.2) := by unfold po; fun_prop
lemma pn_cont : Continuous (fun p : ℝ × ℝ => pn p.1 p.2) := by unfold pn; fun_prop

lemma pn_ge (L K : ℝ) : (4 * L - K) / 3 ≤ pn L K := le_max_right _ _
lemma po_ge (L K : ℝ) : (K + 2 * L) / 3 ≤ po L K := le_max_left _ _
lemma pn_le {L K : ℝ} (hL : L ≤ 1 / 2) (hK : K ≤ 2) : pn L K ≤ (2 - K) / 3 :=
  max_le (by linarith) (by linarith)

/-- generic lower bound of a double belief-integral by an affine function. -/
lemma int2_ge {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hF : ∀ qa ∈ Set.uIcc (0:ℝ) 1, ∀ qb ∈ Set.uIcc (0:ℝ) 1, F qa qb = f (bel ha qa) (bel hb qb))
    (a b d : ℝ) (hle : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1, a + b * u + d * w ≤ f u w) :
    a + b / 2 + d / 2 ≤ ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F qa qb := by
  have e : ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F qa qb =
      ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, f (bel ha qa) (bel hb qb) := by
    apply intervalIntegral.integral_congr; intro qa hqa
    apply intervalIntegral.integral_congr; intro qb hqb
    exact hF qa hqa qb hqb
  rw [e, ← int2_bel_affine ha0 ha1 hb0 hb1 a b d]
  exact int2_bel_mono ha0 ha1 hb0 hb1 (fun u w => a + b * u + d * w) f (by fun_prop) hf hle

lemma int2_le {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hF : ∀ qa ∈ Set.uIcc (0:ℝ) 1, ∀ qb ∈ Set.uIcc (0:ℝ) 1, F qa qb = f (bel ha qa) (bel hb qb))
    (a b d : ℝ) (hle : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1, f u w ≤ a + b * u + d * w) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F qa qb ≤ a + b / 2 + d / 2 := by
  have e : ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F qa qb =
      ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, f (bel ha qa) (bel hb qb) := by
    apply intervalIntegral.integral_congr; intro qa hqa
    apply intervalIntegral.integral_congr; intro qb hqb
    exact hF qa hqa qb hqb
  rw [e, ← int2_bel_affine ha0 ha1 hb0 hb1 a b d]
  exact int2_bel_mono ha0 ha1 hb0 hb1 f (fun u w => a + b * u + d * w) hf (by fun_prop) hle

/-! Pointwise price identification under beliefs in [0,1]. -/

lemma σA_eq {x : ℝ} (hx : 0 < x) (σA : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashA x u w (σA u w))
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    σA u w = (po x (1 + u - w), pn x (1 + u - w)) :=
  nashA_char x u w _ hx (by linarith [hu.1, hw.2]) (hN u hu w hw)

lemma σB_eq {x : ℝ} (hx : x < 1) (σB : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashB x u w (σB u w))
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    σB u w = (pn (1 - x) (1 + w - u), po (1 - x) (1 + w - u)) :=
  nashB_char x u w _ hx (by linarith [hu.2, hw.1]) (hN u hu w hw)

/-! The four expected-surplus terms (generic in the thresholds `h1` (about A) and `h2` (about B)). -/

section surplus
variable {x h1 h2 : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (h10 : 0 ≤ h1) (h11 : h1 ≤ 1)
  (h20 : 0 ≤ h2) (h21 : h2 ≤ 1)

include hx0 h10 h11 h20 h21 in
/-- `E(q̃_bn − p_bn) ≥ 1/6` when `x ≤ 1/2`. -/
lemma surBn_ge (hx : x ≤ 1 / 2) (σA : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashA x u w (σA u w)) :
    1 / 6 ≤ ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h2 qb - (σA (bel h1 qa) (bel h2 qb)).2) := by
  have := int2_ge h10 h11 h20 h21 (fun qa qb => bel h2 qb - (σA (bel h1 qa) (bel h2 qb)).2)
    (fun u w => w - pn x (1 + u - w)) (by
      have := pn_cont.comp (show Continuous (fun p : ℝ × ℝ => (x, 1 + p.1 - p.2)) by fun_prop)
      exact continuous_snd.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σA_eq hx0 σA hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-1 / 3) (1 / 3) (2 / 3) (fun u hu w hw => by
      have := pn_le (L := x) (K := 1 + u - w) hx (by linarith [hu.2, hw.1])
      linarith)
  linarith

include hx1 h10 h11 h20 h21 in
lemma surAn_le (σB : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashB x u w (σB u w)) :
    ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h1 qa - (σB (bel h1 qa) (bel h2 qb)).1) ≤ -1 / 2 + 4 * x / 3 := by
  have := int2_le h10 h11 h20 h21 (fun qa qb => bel h1 qa - (σB (bel h1 qa) (bel h2 qb)).1)
    (fun u w => u - pn (1 - x) (1 + w - u)) (by
      have := pn_cont.comp (show Continuous (fun p : ℝ × ℝ => (1 - x, 1 + p.2 - p.1)) by fun_prop)
      exact continuous_fst.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σB_eq hx1 σB hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-(3 - 4 * x) / 3) (2 / 3) (1 / 3) (fun u hu w hw => by
      have := pn_ge (1 - x) (1 + w - u)
      linarith)
  linarith

include hx1 h10 h11 h20 h21 in
lemma surBo_le (σB : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashB x u w (σB u w)) :
    ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h2 qb - (σB (bel h1 qa) (bel h2 qb)).2) ≤ -1 / 2 + 2 * x / 3 := by
  have := int2_le h10 h11 h20 h21 (fun qa qb => bel h2 qb - (σB (bel h1 qa) (bel h2 qb)).2)
    (fun u w => w - po (1 - x) (1 + w - u)) (by
      have := po_cont.comp (show Continuous (fun p : ℝ × ℝ => (1 - x, 1 + p.2 - p.1)) by fun_prop)
      exact continuous_snd.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σB_eq hx1 σB hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-(3 - 2 * x) / 3) (1 / 3) (2 / 3) (fun u hu w hw => by
      have := po_ge (1 - x) (1 + w - u)
      linarith)
  linarith

include hx1 h10 h11 h20 h21 in
/-- `E(q̃_an − p_an) ≥ 1/6` when `x ≥ 1/2`. -/
lemma surAn_ge (hx : 1 / 2 ≤ x) (σB : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashB x u w (σB u w)) :
    1 / 6 ≤ ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h1 qa - (σB (bel h1 qa) (bel h2 qb)).1) := by
  have := int2_ge h10 h11 h20 h21 (fun qa qb => bel h1 qa - (σB (bel h1 qa) (bel h2 qb)).1)
    (fun u w => u - pn (1 - x) (1 + w - u)) (by
      have := pn_cont.comp (show Continuous (fun p : ℝ × ℝ => (1 - x, 1 + p.2 - p.1)) by fun_prop)
      exact continuous_fst.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σB_eq hx1 σB hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-1 / 3) (2 / 3) (1 / 3) (fun u hu w hw => by
      have := pn_le (L := 1 - x) (K := 1 + w - u) (by linarith) (by linarith [hu.1, hw.2])
      linarith)
  linarith

include hx0 h10 h11 h20 h21 in
lemma surBn_le (σA : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashA x u w (σA u w)) :
    ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h2 qb - (σA (bel h1 qa) (bel h2 qb)).2) ≤ -1 / 2 + 4 * (1 - x) / 3 := by
  have := int2_le h10 h11 h20 h21 (fun qa qb => bel h2 qb - (σA (bel h1 qa) (bel h2 qb)).2)
    (fun u w => w - pn x (1 + u - w)) (by
      have := pn_cont.comp (show Continuous (fun p : ℝ × ℝ => (x, 1 + p.1 - p.2)) by fun_prop)
      exact continuous_snd.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σA_eq hx0 σA hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-(4 * x - 1) / 3) (1 / 3) (2 / 3) (fun u hu w hw => by
      have := pn_ge x (1 + u - w)
      linarith)
  linarith

include hx0 h10 h11 h20 h21 in
lemma surAo_le (σA : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashA x u w (σA u w)) :
    ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h1 qa - (σA (bel h1 qa) (bel h2 qb)).1) ≤ 1 / 6 - 2 * x / 3 := by
  have := int2_le h10 h11 h20 h21 (fun qa qb => bel h1 qa - (σA (bel h1 qa) (bel h2 qb)).1)
    (fun u w => u - po x (1 + u - w)) (by
      have := po_cont.comp (show Continuous (fun p : ℝ × ℝ => (x, 1 + p.1 - p.2)) by fun_prop)
      exact continuous_fst.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σA_eq hx0 σA hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-(1 + 2 * x) / 3) (2 / 3) (1 / 3) (fun u hu w hw => by
      have := po_ge x (1 + u - w)
      linarith)
  linarith

end surplus

/-! Φ bounds for uniform disclosure. -/

lemma phiU_lower {c x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) (e : ProfileU)
    (he : IsStage2EqU c x e) (pa1 pb1 : ℝ) :
    2 / 3 - 4 * x / 3 + pb1 - pa1 ≤ lhs6 e pa1 x - rhs6 e pb1 x := by
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hNA, hNB, -⟩ := he
  have hx1 : x < 1 := by linarith
  have e1 := surBn_ge hx0 ha0 ha1 hb0 hb1 hx e.σA hNA
  have e2 := surAn_le hx1 ha0 ha1 hb0 hb1 e.σB hNB
  have e3 := surBo_le hx1 ha0 ha1 hb0 hb1 e.σB hNB
  unfold lhs6 rhs6 EsurBnU EsurAnU EsurBoU
  have m1 := le_max_left (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qb qb - (e.σA (bel e.qa qa) (bel e.qb qb)).2)) (-x + EsurAoU e)
  have m2 : max (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qa qa - (e.σB (bel e.qa qa) (bel e.qb qb)).1))
      (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qb qb - (e.σB (bel e.qa qa) (bel e.qb qb)).2)) ≤ -1 / 2 + x / 3 :=
    max_le (by linarith) (by linarith)
  linarith

lemma phiU_upper {c x : ℝ} (hx1 : x < 1) (hx : 1 / 2 ≤ x) (e : ProfileU)
    (he : IsStage2EqU c x e) (pa1 pb1 : ℝ) :
    lhs6 e pa1 x - rhs6 e pb1 x ≤ 2 / 3 - 4 * x / 3 + pb1 - pa1 := by
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hNA, hNB, -⟩ := he
  have hx0 : 0 < x := by linarith
  have e1 := surAn_ge hx1 ha0 ha1 hb0 hb1 hx e.σB hNB
  have e2 := surBn_le hx0 ha0 ha1 hb0 hb1 e.σA hNA
  have e3 := surAo_le hx0 ha0 ha1 hb0 hb1 e.σA hNA
  unfold lhs6 rhs6 EsurBnU EsurAoU EsurAnU
  have m1 := le_max_left (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qa qa - (e.σB (bel e.qa qa) (bel e.qb qb)).1)) (-(1 - x) + EsurBoU e)
  have m2 : max (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qb qb - (e.σA (bel e.qa qa) (bel e.qb qb)).2))
      (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qa qa - (e.σA (bel e.qa qa) (bel e.qb qb)).1)) ≤ -1 / 6 - x / 3 :=
    max_le (by linarith) (by linarith)
  linarith

/-! Φ bounds for BBD. -/

lemma phiB_lower {c x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) (e : ProfileBBD)
    (he : IsStage2EqBBD c x e) (pa1 pb1 : ℝ) :
    2 / 3 - 4 * x / 3 + pb1 - pa1 ≤ lhs15 e pa1 x - rhs15 e pb1 x := by
  obtain ⟨⟨hao0, hao1⟩, ⟨han0, han1⟩, ⟨hbo0, hbo1⟩, ⟨hbn0, hbn1⟩, hNA, hNB, -⟩ := he
  have hx1 : x < 1 := by linarith
  have e1 := surBn_ge hx0 hao0 hao1 hbn0 hbn1 hx e.σA hNA
  have e2 := surAn_le hx1 han0 han1 hbo0 hbo1 e.σB hNB
  have e3 := surBo_le hx1 han0 han1 hbo0 hbo1 e.σB hNB
  unfold lhs15 rhs15 EsurBn EsurAn EsurBo
  have m1 := le_max_left (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qbn qb - (e.σA (bel e.qao qa) (bel e.qbn qb)).2)) (-x + EsurAo e)
  have m2 : max (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qan qa - (e.σB (bel e.qan qa) (bel e.qbo qb)).1))
      (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qbo qb - (e.σB (bel e.qan qa) (bel e.qbo qb)).2)) ≤ -1 / 2 + x / 3 :=
    max_le (by linarith) (by linarith)
  linarith

lemma phiB_upper {c x : ℝ} (hx1 : x < 1) (hx : 1 / 2 ≤ x) (e : ProfileBBD)
    (he : IsStage2EqBBD c x e) (pa1 pb1 : ℝ) :
    lhs15 e pa1 x - rhs15 e pb1 x ≤ 2 / 3 - 4 * x / 3 + pb1 - pa1 := by
  obtain ⟨⟨hao0, hao1⟩, ⟨han0, han1⟩, ⟨hbo0, hbo1⟩, ⟨hbn0, hbn1⟩, hNA, hNB, -⟩ := he
  have hx0 : 0 < x := by linarith
  have e1 := surAn_ge hx1 han0 han1 hbo0 hbo1 hx e.σB hNB
  have e2 := surBn_le hx0 hao0 hao1 hbn0 hbn1 e.σA hNA
  have e3 := surAo_le hx0 hao0 hao1 hbn0 hbn1 e.σA hNA
  unfold lhs15 rhs15 EsurBn EsurAo EsurAn
  have m1 := le_max_left (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qan qa - (e.σB (bel e.qan qa) (bel e.qbo qb)).1)) (-(1 - x) + EsurBo e)
  have m2 : max (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qbn qb - (e.σA (bel e.qao qa) (bel e.qbn qb)).2))
      (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qao qa - (e.σA (bel e.qao qa) (bel e.qbn qb)).1)) ≤ -1 / 6 - x / 3 :=
    max_le (by linarith) (by linarith)
  linarith

end BBDLib

-- ===== Thr =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

lemma ro_int {L K : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 4 * L) : ro L K = (K + 2 * L) ^ 2 / 18 := by
  unfold ro po
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring

lemma rn_int {L K : ℝ} (hK : K ≤ 4 * L) : rn L K = (4 * L - K) ^ 2 / 18 := by
  unfold rn pn
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma ro_corner {L K : ℝ} (hK : 4 * L ≤ K) : ro L K = L * (K - 2 * L) := by
  unfold ro po
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring

lemma rn_corner {L K : ℝ} (hK : 4 * L ≤ K) : rn L K = 0 := by
  unfold rn pn
  rw [max_eq_left (by linarith)]; ring

lemma ro_cont : Continuous (fun p : ℝ × ℝ => ro p.1 p.2) := by unfold ro po; fun_prop
lemma rn_cont : Continuous (fun p : ℝ × ℝ => rn p.1 p.2) := by unfold rn pn; fun_prop

/-- the owner's revenue is increasing in `K` with slope at most `L`. -/
lemma ro_lip {L K0 K : ℝ} (hL : 0 < L) (h0 : 0 ≤ K0) (h : K0 ≤ K) :
    0 ≤ ro L K - ro L K0 ∧ ro L K - ro L K0 ≤ L * (K - K0) := by
  rcases le_total K (4 * L) with h1 | h1
  · rw [ro_int (by linarith) h1, ro_int h0 (by linarith)]
    constructor <;> nlinarith
  · rw [ro_corner h1]
    rcases le_total K0 (4 * L) with h2 | h2
    · rw [ro_int h0 h2]; constructor <;> nlinarith
    · rw [ro_corner h2]; constructor <;> nlinarith

/-- the poacher's revenue is decreasing in `K` with slope at most `4L/9`. -/
lemma rn_lip {L K0 K : ℝ} (hL : 0 < L) (h0 : 0 ≤ K0) (h : K0 ≤ K) :
    0 ≤ rn L K0 - rn L K ∧ rn L K0 - rn L K ≤ 4 * L / 9 * (K - K0) := by
  rcases le_total K (4 * L) with h1 | h1
  · rw [rn_int h1, rn_int (by linarith)]
    constructor <;> nlinarith
  · rw [rn_corner h1]
    rcases le_total K0 (4 * L) with h2 | h2
    · rw [rn_int h2]; constructor <;> nlinarith
    · rw [rn_corner h2]; constructor <;> nlinarith

/-- A threshold best response is bounded below: if the gain `V q - V (h/2)` grows at most at
rate `M`, then `h < 1` forces `2 cost ≤ M h`. -/
lemma thr_lower {h cost M : ℝ} (V : ℝ → ℝ) (hM : 0 < M) (hcost : 0 < cost)
    (h0 : 0 ≤ h) (hbr : ∀ q ∈ Set.Icc (0 : ℝ) 1, h < q → V (h / 2) ≤ V q - cost)
    (hlip : ∀ q ∈ Set.Icc (0 : ℝ) 1, h < q → V q - V (h / 2) ≤ M * (q - h / 2)) :
    h < 1 → 2 * cost ≤ M * h := by
  intro h1
  by_contra hcon
  push Not at hcon
  set t := min ((1 - h) / 2) ((2 * cost - M * h) / (4 * M)) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by apply div_pos <;> linarith)
  have ht1 : t ≤ (1 - h) / 2 := min_le_left _ _
  have ht2 : t ≤ (2 * cost - M * h) / (4 * M) := min_le_right _ _
  have hq : h + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have e1 := hbr (h + t) hq (by linarith)
  have e2 := hlip (h + t) hq (by linarith)
  have : t * (4 * M) ≤ 2 * cost - M * h := by rwa [le_div_iff₀ (by positivity)] at ht2
  nlinarith

/-- Root identification: if the gain is the quadratic `A q² + B q + C` on `[h/2, 1]`, `0 < h`,
and full disclosure would be profitable at `h = 1`, then `(3A/4) h² + (B/2) h = cost`. -/
lemma thr_quad {h cost A B C : ℝ} (V : ℝ → ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpos : 0 < h) (h1 : h ≤ 1)
    (hV : ∀ q ∈ Set.Icc (h / 2) 1, V q = A * q ^ 2 + B * q + C)
    (hbr : ∀ q ∈ Set.Icc (0 : ℝ) 1, (h < q → V (h / 2) ≤ V q - cost) ∧
      (q < h → V q - cost ≤ V (h / 2)))
    (hone : cost < 3 * A / 4 + B / 2) :
    3 * A / 4 * h ^ 2 + B / 2 * h = cost := by
  have hVh2 := hV (h / 2) ⟨le_refl _, by linarith⟩
  have hM : 0 < 2 * A + B + 1 := by linarith
  have key1 : h < 1 → cost ≤ 3 * A / 4 * h ^ 2 + B / 2 * h := by
    intro hh
    by_contra hcon
    push Not at hcon
    set δ := cost - (3 * A / 4 * h ^ 2 + B / 2 * h) with hδ
    have hδ0 : 0 < δ := by linarith
    set t := min (1 - h) (δ / (2 * (2 * A + B + 1))) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by positivity)
    have ht1 : t ≤ 1 - h := min_le_left _ _
    have ht2 : t ≤ δ / (2 * (2 * A + B + 1)) := min_le_right _ _
    have h3 := (hbr (h + t) ⟨by linarith, by linarith⟩).1 (by linarith)
    rw [hV (h + t) ⟨by linarith, by linarith⟩, hVh2] at h3
    have h4 : t * (2 * (2 * A + B + 1)) ≤ δ := by
      rwa [le_div_iff₀ (by positivity)] at ht2
    have : A * (2 * h + t) ≤ 2 * A := by nlinarith
    nlinarith
  have key2 : 3 * A / 4 * h ^ 2 + B / 2 * h ≤ cost := by
    by_contra hcon
    push Not at hcon
    set δ := (3 * A / 4 * h ^ 2 + B / 2 * h) - cost with hδ
    have hδ0 : 0 < δ := by linarith
    set t := min (h / 2) (δ / (2 * (2 * A + B + 1))) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by positivity)
    have ht1 : t ≤ h / 2 := min_le_left _ _
    have ht2 : t ≤ δ / (2 * (2 * A + B + 1)) := min_le_right _ _
    have h3 := (hbr (h - t) ⟨by linarith, by linarith⟩).2 (by linarith)
    rw [hV (h - t) ⟨by linarith, by linarith⟩, hVh2] at h3
    have h4 : t * (2 * (2 * A + B + 1)) ≤ δ := by
      rwa [le_div_iff₀ (by positivity)] at ht2
    have : A * (2 * h - t) ≤ 2 * A := by nlinarith
    nlinarith
  rcases eq_or_lt_of_le h1 with ho | hlt
  · exfalso; rw [ho] at key2; linarith
  · exact le_antisymm key2 (key1 hlt)

lemma int_bel_quad {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (a b d : ℝ) :
    ∫ q in (0:ℝ)..1, (a + b * bel h q + d * bel h q ^ 2) = a + b / 2 + d * (1 / 3 - h ^ 3 / 12) := by
  have := int_bel_comp h0 h1 (fun t => a + b * t + d * t ^ 2) (by fun_prop)
  rw [this]
  have : ∫ (q : ℝ) in h..1, a + b * q + d * q ^ 2 =
      a * (1 - h) + b * ((1 - h ^ 2) / 2) + d * ((1 - h ^ 3) / 3) := by
    rw [intervalIntegral.integral_add (f := fun q => a + b * q) (g := fun q => d * q ^ 2)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [intervalIntegral.integral_add (f := fun _ => a) (g := fun q => b * q)
      intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow, intervalIntegral.integral_const]
    simp; ring
  rw [this]; ring

end BBDLib

-- ===== ThrU =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

lemma bel_ge_half {h q : ℝ} (h0 : 0 ≤ h) (hq : q ∈ Set.uIcc (0:ℝ) 1) : h / 2 ≤ bel h q := by
  rw [Set.uIcc_of_le zero_le_one] at hq
  unfold bel; split_ifs with hh <;> linarith

/-- difference of two belief-integrals of continuous functions is bounded by a pointwise bound. -/
lemma int_bel_sub_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (g1 g0 : ℝ → ℝ) (hg1 : Continuous g1)
    (hg0 : Continuous g0) (M : ℝ) (hle : ∀ t ∈ Set.Icc (0:ℝ) 1, g1 t - g0 t ≤ M) :
    (∫ q in (0:ℝ)..1, g1 (bel h q)) - ∫ q in (0:ℝ)..1, g0 (bel h q) ≤ M := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_bel_comp h0 h1 g1 hg1)
    (intervalIntegrable_bel_comp h0 h1 g0 hg0)]
  have := int_bel_mono h0 h1 (fun t => g1 t - g0 t) (fun _ => M) (hg1.sub hg0) continuous_const hle
  simpa using this

/-- generic: an integral over the rival's belief whose integrand is a function of that belief. -/
lemma int_congr_bel {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (F : ℝ → ℝ) (g : ℝ → ℝ)
    (hF : ∀ qb ∈ Set.uIcc (0:ℝ) 1, F qb = g (bel h qb)) :
    ∫ qb in (0:ℝ)..1, F qb = ∫ qb in (0:ℝ)..1, g (bel h qb) :=
  intervalIntegral.integral_congr (fun qb hqb => hF qb hqb)

section U
variable {c x : ℝ} (e : ProfileU)

/-- A's gross second-period revenue under uniform disclosure, own belief `q`, rival belief `w`. -/
noncomputable def gA (x q w : ℝ) : ℝ := ro x (1 + q - w) + rn (1 - x) (1 + w - q)
/-- B's gross second-period revenue under uniform disclosure, A-belief `u`, own belief `q`. -/
noncomputable def gB (x u q : ℝ) : ℝ := rn x (1 + u - q) + ro (1 - x) (1 + q - u)

lemma gA_cont (x q : ℝ) : Continuous (fun w => gA x q w) := by
  unfold gA
  exact (ro_cont.comp (show Continuous fun w : ℝ => (x, 1 + q - w) by fun_prop)).add
    (rn_cont.comp (show Continuous fun w : ℝ => (1 - x, 1 + w - q) by fun_prop))
lemma gB_cont (x q : ℝ) : Continuous (fun u => gB x u q) := by
  unfold gB
  exact (rn_cont.comp (show Continuous fun u : ℝ => (x, 1 + u - q) by fun_prop)).add
    (ro_cont.comp (show Continuous fun u : ℝ => (1 - x, 1 + q - u) by fun_prop))

lemma VA_eq (hx0 : 0 < x) (hx1 : x < 1) (he : IsStage2EqU c x e) {q : ℝ}
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (∫ qb in (0 : ℝ)..1, (revAturfA x q (bel e.qb qb) (e.σA q (bel e.qb qb)) +
        revAturfB x q (bel e.qb qb) (e.σB q (bel e.qb qb)))) =
      ∫ qb in (0 : ℝ)..1, gA x q (bel e.qb qb) := by
  obtain ⟨-, ⟨hb0, hb1⟩, hNA, hNB, -⟩ := he
  apply int_congr_bel hb0 hb1
  intro qb hqb
  have hw := bel_mem' hb0 hb1 hqb
  rw [σA_eq hx0 e.σA hNA hq hw, σB_eq hx1 e.σB hNB hq hw,
    revAA_val _ _ _ hx0 (by linarith [hq.1, hw.2]), revAB_val _ _ _ hx1 (by linarith [hq.2, hw.1])]
  rfl

lemma VB_eq (hx0 : 0 < x) (hx1 : x < 1) (he : IsStage2EqU c x e) {q : ℝ}
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (∫ qa in (0 : ℝ)..1, (revBturfA x (bel e.qa qa) q (e.σA (bel e.qa qa) q) +
        revBturfB x (bel e.qa qa) q (e.σB (bel e.qa qa) q))) =
      ∫ qa in (0 : ℝ)..1, gB x (bel e.qa qa) q := by
  obtain ⟨⟨ha0, ha1⟩, -, hNA, hNB, -⟩ := he
  apply int_congr_bel ha0 ha1 (g := fun u => gB x u q)
  intro qa hqa
  have hu := bel_mem' ha0 ha1 hqa
  rw [σA_eq hx0 e.σA hNA hu hq, σB_eq hx1 e.σB hNB hu hq,
    revBA_val _ _ _ hx0 (by linarith [hu.1, hq.2]), revBB_val _ _ _ hx1 (by linarith [hq.1, hu.2])]
  rfl

lemma gA_lip (hx0 : 0 < x) (hx1 : x < 1) {q0 q w : ℝ} (hq0 : 0 ≤ q0) (hq : q0 ≤ q) (hq1 : q ≤ 1)
    (hw : w ∈ Set.Icc (0:ℝ) 1) : gA x q w - gA x q0 w ≤ 2 * (q - q0) := by
  unfold gA
  have h1 := ro_lip (L := x) (K0 := 1 + q0 - w) (K := 1 + q - w) hx0 (by linarith [hw.2]) (by linarith)
  have h2 := rn_lip (L := 1 - x) (K0 := 1 + w - q) (K := 1 + w - q0) (by linarith)
    (by linarith [hw.1]) (by linarith)
  nlinarith

lemma gB_lip (hx0 : 0 < x) (hx1 : x < 1) {q0 q u : ℝ} (hq0 : 0 ≤ q0) (hq : q0 ≤ q) (hq1 : q ≤ 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) : gB x u q - gB x u q0 ≤ 2 * (q - q0) := by
  unfold gB
  have h1 := ro_lip (L := 1 - x) (K0 := 1 + q0 - u) (K := 1 + q - u) (by linarith)
    (by linarith [hu.2]) (by linarith)
  have h2 := rn_lip (L := x) (K0 := 1 + u - q) (K := 1 + u - q0) hx0 (by linarith [hu.1]) (by linarith)
  nlinarith

/-- Any equilibrium threshold under uniform disclosure is at least `c`. -/
lemma thrU_lower (hc0 : 0 < c) (hc : c < 1) (hx0 : 0 < x) (hx1 : x < 1)
    (he : IsStage2EqU c x e) : c ≤ e.qa ∧ c ≤ e.qb := by
  have he' := he
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hNA, hNB, hBRa, hBRb⟩ := he'
  constructor
  · rcases lt_or_ge e.qa 1 with hlt | hge
    · have := thr_lower (h := e.qa) (cost := c) (M := 2)
        (fun q => ∫ qb in (0 : ℝ)..1, gA x q (bel e.qb qb)) (by norm_num) hc0 ha0
        (fun q hq hlt => by
          have := (hBRa q hq).1 hlt
          beta_reduce at this
          rwa [VA_eq e hx0 hx1 he hq, VA_eq e hx0 hx1 he ⟨by linarith, by linarith⟩] at this)
        (fun q hq hlt => by
          exact int_bel_sub_le hb0 hb1 _ _ (gA_cont x q) (gA_cont x (e.qa / 2)) _
            (fun t ht => gA_lip hx0 hx1 (by linarith) (by linarith) hq.2 ht)) hlt
      linarith
    · linarith
  · rcases lt_or_ge e.qb 1 with hlt | hge
    · have := thr_lower (h := e.qb) (cost := c) (M := 2)
        (fun q => ∫ qa in (0 : ℝ)..1, gB x (bel e.qa qa) q) (by norm_num) hc0 hb0
        (fun q hq hlt => by
          have := (hBRb q hq).1 hlt
          beta_reduce at this
          rwa [VB_eq e hx0 hx1 he hq, VB_eq e hx0 hx1 he ⟨by linarith, by linarith⟩] at this)
        (fun q hq hlt => by
          exact int_bel_sub_le ha0 ha1 (fun u => gB x u q) (fun u => gB x u (e.qb / 2))
            (gB_cont x q) (gB_cont x (e.qb / 2)) _
            (fun t ht => gB_lip hx0 hx1 (by linarith) (by linarith) hq.2 ht)) hlt
      linarith
    · linarith

/-- In region 1 the uniform thresholds are the roots of the quadratic indifference equations. -/
lemma thrU_region1 (hc0 : 0 < c) (hc : c < 5 / 36) (hx0 : 0 < x) (hx1 : x < 1)
    (he : IsStage2EqU c x e) (hreg : SupportRegion1U x e) :
    3 * e.qa ^ 2 + (6 - 4 * x) * e.qa = 36 * c ∧ 3 * e.qb ^ 2 + (2 + 4 * x) * e.qb = 36 * c := by
  have he' := he
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hNA, hNB, hBRa, hBRb⟩ := he'
  obtain ⟨hr1, hr2⟩ := hreg
  obtain ⟨hla, hlb⟩ := thrU_lower e hc0 (by linarith) hx0 hx1 he
  constructor
  · have hV : ∀ q ∈ Set.Icc (e.qa / 2) 1, (∫ qb in (0 : ℝ)..1, gA x q (bel e.qb qb)) =
        1 / 9 * q ^ 2 + (3 - 2 * x) / 9 * q +
        (((1 + 2 * x) ^ 2 + (3 - 4 * x) ^ 2 - (4 - 2 * x) + 2 * (1 / 3 - e.qb ^ 3 / 12)) / 18) := by
      intro q hq
      rw [int_congr_bel hb0 hb1 _ (fun w => ((1 + 2 * x + q) ^ 2 + (3 - 4 * x + q) ^ 2) / 18
        + (-(2 * (4 - 2 * x + 2 * q)) / 18) * w + (2 / 18) * w ^ 2)]
      · rw [int_bel_quad hb0 hb1]; ring
      · intro qb hqb
        have hw := bel_mem' hb0 hb1 hqb
        have hw2 := bel_ge_half hb0 hqb
        unfold gA
        rw [ro_int (by linarith [hw.2, hq.1]) (by linarith [hq.2]),
          rn_int (by linarith [hw.2, hq.1])]
        ring
    have := thr_quad (h := e.qa) (cost := c) (A := 1 / 9) (B := (3 - 2 * x) / 9)
      (fun q => ∫ qb in (0 : ℝ)..1, gA x q (bel e.qb qb)) (by norm_num) (by linarith)
      (by linarith) ha1 hV
      (fun q hq => by
        have h := hBRa q hq
        beta_reduce at h
        rwa [VA_eq e hx0 hx1 he hq, VA_eq e hx0 hx1 he ⟨by linarith, by linarith⟩] at h)
      (by linarith)
    linarith
  · have hV : ∀ q ∈ Set.Icc (e.qb / 2) 1, (∫ qa in (0 : ℝ)..1, gB x (bel e.qa qa) q) =
        1 / 9 * q ^ 2 + (1 + 2 * x) / 9 * q +
        (((4 * x - 1) ^ 2 + (3 - 2 * x) ^ 2 - (2 + 2 * x) + 2 * (1 / 3 - e.qa ^ 3 / 12)) / 18) := by
      intro q hq
      rw [int_congr_bel ha0 ha1 _ (fun u => ((4 * x - 1 + q) ^ 2 + (3 - 2 * x + q) ^ 2) / 18
        + (-(2 * (2 + 2 * x + 2 * q)) / 18) * u + (2 / 18) * u ^ 2)]
      · rw [int_bel_quad ha0 ha1]; ring
      · intro qa hqa
        have hu := bel_mem' ha0 ha1 hqa
        have hu2 := bel_ge_half ha0 hqa
        unfold gB
        rw [rn_int (by linarith [hu.2, hq.1]),
          ro_int (by linarith [hu.2, hq.1]) (by linarith [hq.2])]
        ring
    have := thr_quad (h := e.qb) (cost := c) (A := 1 / 9) (B := (1 + 2 * x) / 9)
      (fun q => ∫ qa in (0 : ℝ)..1, gB x (bel e.qa qa) q) (by norm_num) (by linarith)
      (by linarith) hb1 hV
      (fun q hq => by
        have h := hBRb q hq
        beta_reduce at h
        rwa [VB_eq e hx0 hx1 he hq, VB_eq e hx0 hx1 he ⟨by linarith, by linarith⟩] at h)
      (by linarith)
    linarith

end U

end BBDLib

-- ===== Deriv =====

open Filter Topology

namespace BBDLib

lemma exists_gt_of_deriv_pos {f : ℝ → ℝ} {d p ε : ℝ} (hf : HasDerivAt f d p) (hd : 0 < d)
    (hε : 0 < ε) : ∃ z, p < z ∧ z < p + ε ∧ f p < f z := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hf
  have ev : ∀ᶠ z in 𝓝[≠] p, 0 < slope f p z := h1 (Ioi_mem_nhds hd)
  have ev2 : ∀ᶠ z in 𝓝[>] p, 0 < slope f p z :=
    ev.filter_mono (nhdsWithin_mono _ (fun z hz => ne_of_gt hz))
  have ev3 : ∀ᶠ z in 𝓝[>] p, z < p + ε :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by linarith))
  have ev4 : ∀ᶠ z in 𝓝[>] p, p < z := self_mem_nhdsWithin
  obtain ⟨z, hz1, hz2, hz3⟩ := (ev2.and (ev3.and ev4)).exists
  refine ⟨z, hz3, hz2, ?_⟩
  rw [slope_def_field] at hz1
  have : 0 < z - p := by linarith
  have := (div_pos_iff_of_pos_right this).1 hz1
  linarith

lemma exists_lt_of_deriv_neg {f : ℝ → ℝ} {d p ε : ℝ} (hf : HasDerivAt f d p) (hd : d < 0)
    (hε : 0 < ε) : ∃ z, p - ε < z ∧ z < p ∧ f p < f z := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hf
  have ev : ∀ᶠ z in 𝓝[≠] p, slope f p z < 0 := h1 (Iio_mem_nhds hd)
  have ev2 : ∀ᶠ z in 𝓝[<] p, slope f p z < 0 :=
    ev.filter_mono (nhdsWithin_mono _ (fun z hz => ne_of_lt hz))
  have ev3 : ∀ᶠ z in 𝓝[<] p, p - ε < z :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by linarith))
  have ev4 : ∀ᶠ z in 𝓝[<] p, z < p := self_mem_nhdsWithin
  obtain ⟨z, hz1, hz2, hz3⟩ := (ev2.and (ev3.and ev4)).exists
  refine ⟨z, hz2, hz3, ?_⟩
  rw [slope_def_field] at hz1
  have h0 : z - p < 0 := by linarith
  have := (div_neg_iff.1 hz1)
  rcases this with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · linarith

/-- root formula for `3h² + b h = 36c`. -/
lemma root_formula {b c h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hq : 3 * h ^ 2 + b * h = 36 * c) :
    h = (-b + Real.sqrt (b ^ 2 + 432 * c)) / 6 := by
  have : Real.sqrt (b ^ 2 + 432 * c) = 6 * h + b := by
    rw [Real.sqrt_eq_iff_eq_sq (by nlinarith) (by linarith)]
    nlinarith
  rw [this]; ring

end BBDLib

-- ===== ThrB =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

section B
variable {c x : ℝ} (e : ProfileBBD)

lemma Vao_eq (hx0 : 0 < x) (he : IsStage2EqBBD c x e) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (∫ qb in (0 : ℝ)..1, revAturfA x q (bel e.qbn qb) (e.σA q (bel e.qbn qb))) =
      ∫ qb in (0 : ℝ)..1, (fun w => ro x (1 + q - w)) (bel e.qbn qb) := by
  obtain ⟨-, -, -, ⟨hb0, hb1⟩, hNA, -⟩ := he
  refine intervalIntegral.integral_congr (fun qb hqb => ?_)
  have hw := bel_mem' hb0 hb1 hqb
  rw [σA_eq hx0 e.σA hNA hq hw, revAA_val _ _ _ hx0 (by linarith [hq.1, hw.2])]

lemma Van_eq (hx1 : x < 1) (he : IsStage2EqBBD c x e) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (∫ qb in (0 : ℝ)..1, revAturfB x q (bel e.qbo qb) (e.σB q (bel e.qbo qb))) =
      ∫ qb in (0 : ℝ)..1, (fun w => rn (1 - x) (1 + w - q)) (bel e.qbo qb) := by
  obtain ⟨-, -, ⟨hb0, hb1⟩, -, -, hNB, -⟩ := he
  refine intervalIntegral.integral_congr (fun qb hqb => ?_)
  have hw := bel_mem' hb0 hb1 hqb
  rw [σB_eq hx1 e.σB hNB hq hw, revAB_val _ _ _ hx1 (by linarith [hq.2, hw.1])]

lemma Vbo_eq (hx1 : x < 1) (he : IsStage2EqBBD c x e) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (∫ qa in (0 : ℝ)..1, revBturfB x (bel e.qan qa) q (e.σB (bel e.qan qa) q)) =
      ∫ qa in (0 : ℝ)..1, (fun u => ro (1 - x) (1 + q - u)) (bel e.qan qa) := by
  obtain ⟨-, ⟨ha0, ha1⟩, -, -, -, hNB, -⟩ := he
  refine intervalIntegral.integral_congr (fun qa hqa => ?_)
  have hu := bel_mem' ha0 ha1 hqa
  rw [σB_eq hx1 e.σB hNB hu hq, revBB_val _ _ _ hx1 (by linarith [hq.1, hu.2])]

lemma Vbn_eq (hx0 : 0 < x) (he : IsStage2EqBBD c x e) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (∫ qa in (0 : ℝ)..1, revBturfA x (bel e.qao qa) q (e.σA (bel e.qao qa) q)) =
      ∫ qa in (0 : ℝ)..1, (fun u => rn x (1 + u - q)) (bel e.qao qa) := by
  obtain ⟨⟨ha0, ha1⟩, -, -, -, hNA, -⟩ := he
  refine intervalIntegral.integral_congr (fun qa hqa => ?_)
  have hu := bel_mem' ha0 ha1 hqa
  rw [σA_eq hx0 e.σA hNA hu hq, revBA_val _ _ _ hx0 (by linarith [hu.1, hq.2])]

lemma cont_ro_aff (L a b : ℝ) : Continuous (fun w => ro L (a + b * w)) :=
  ro_cont.comp (show Continuous fun w : ℝ => (L, a + b * w) by fun_prop)
lemma cont_rn_aff (L a b : ℝ) : Continuous (fun w => rn L (a + b * w)) :=
  rn_cont.comp (show Continuous fun w : ℝ => (L, a + b * w) by fun_prop)

/-- Any equilibrium threshold under BBD is at least `c`. -/
lemma thrB_lower (hc0 : 0 < c) (hc : c < 1 / 5) (hx0 : 0 < x) (hx1 : x < 1)
    (he : IsStage2EqBBD c x e) : c ≤ e.qao ∧ c ≤ e.qan ∧ c ≤ e.qbo ∧ c ≤ e.qbn := by
  have he' := he
  obtain ⟨⟨hao0, hao1⟩, ⟨han0, han1⟩, ⟨hbo0, hbo1⟩, ⟨hbn0, hbn1⟩, hNA, hNB,
    hBRao, hBRan, hBRbo, hBRbn⟩ := he'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge e.qao 1 with hlt | hge
    · have := thr_lower (h := e.qao) (cost := x * c) (M := x)
        (fun q => ∫ qb in (0 : ℝ)..1, (fun w => ro x (1 + q - w)) (bel e.qbn qb))
        hx0 (by positivity) hao0
        (fun q hq hlt => by
          have := (hBRao q hq).1 hlt
          beta_reduce at this
          rwa [Vao_eq e hx0 he hq, Vao_eq e hx0 he ⟨by linarith, by linarith⟩] at this)
        (fun q hq hlt => by
          refine int_bel_sub_le hbn0 hbn1 (fun w => ro x (1 + q - w))
            (fun w => ro x (1 + e.qao / 2 - w)) ?_ ?_ _ (fun t ht => ?_)
          · exact ro_cont.comp (by fun_prop : Continuous fun w : ℝ => (x, 1 + q - w))
          · exact ro_cont.comp (by fun_prop : Continuous fun w : ℝ => (x, 1 + e.qao / 2 - w))
          · have := (ro_lip (L := x) (K0 := 1 + e.qao / 2 - t) (K := 1 + q - t) hx0
              (by linarith [ht.2]) (by linarith)).2
            linarith) hlt
      nlinarith
    · linarith
  · rcases lt_or_ge e.qan 1 with hlt | hge
    · have := thr_lower (h := e.qan) (cost := (1 - x) * c) (M := 4 * (1 - x) / 9)
        (fun q => ∫ qb in (0 : ℝ)..1, (fun w => rn (1 - x) (1 + w - q)) (bel e.qbo qb))
        (by nlinarith) (by nlinarith) han0
        (fun q hq hlt => by
          have := (hBRan q hq).1 hlt
          beta_reduce at this
          rwa [Van_eq e hx1 he hq, Van_eq e hx1 he ⟨by linarith, by linarith⟩] at this)
        (fun q hq hlt => by
          refine int_bel_sub_le hbo0 hbo1 (fun w => rn (1 - x) (1 + w - q))
            (fun w => rn (1 - x) (1 + w - e.qan / 2)) ?_ ?_ _ (fun t ht => ?_)
          · exact rn_cont.comp (by fun_prop : Continuous fun w : ℝ => (1 - x, 1 + w - q))
          · exact rn_cont.comp (by fun_prop : Continuous fun w : ℝ => (1 - x, 1 + w - e.qan / 2))
          · have := (rn_lip (L := 1 - x) (K0 := 1 + t - q) (K := 1 + t - e.qan / 2) (by linarith)
              (by linarith [ht.1, hq.2]) (by linarith)).2
            linarith) hlt
      nlinarith
    · linarith
  · rcases lt_or_ge e.qbo 1 with hlt | hge
    · have := thr_lower (h := e.qbo) (cost := (1 - x) * c) (M := 1 - x)
        (fun q => ∫ qa in (0 : ℝ)..1, (fun u => ro (1 - x) (1 + q - u)) (bel e.qan qa))
        (by linarith) (by nlinarith) hbo0
        (fun q hq hlt => by
          have := (hBRbo q hq).1 hlt
          beta_reduce at this
          rwa [Vbo_eq e hx1 he hq, Vbo_eq e hx1 he ⟨by linarith, by linarith⟩] at this)
        (fun q hq hlt => by
          refine int_bel_sub_le han0 han1 (fun u => ro (1 - x) (1 + q - u))
            (fun u => ro (1 - x) (1 + e.qbo / 2 - u)) ?_ ?_ _ (fun t ht => ?_)
          · exact ro_cont.comp (by fun_prop : Continuous fun u : ℝ => (1 - x, 1 + q - u))
          · exact ro_cont.comp (by fun_prop : Continuous fun u : ℝ => (1 - x, 1 + e.qbo / 2 - u))
          · have := (ro_lip (L := 1 - x) (K0 := 1 + e.qbo / 2 - t) (K := 1 + q - t) (by linarith)
              (by linarith [ht.2]) (by linarith)).2
            linarith) hlt
      nlinarith
    · linarith
  · rcases lt_or_ge e.qbn 1 with hlt | hge
    · have := thr_lower (h := e.qbn) (cost := x * c) (M := 4 * x / 9)
        (fun q => ∫ qa in (0 : ℝ)..1, (fun u => rn x (1 + u - q)) (bel e.qao qa))
        (by nlinarith) (by nlinarith) hbn0
        (fun q hq hlt => by
          have := (hBRbn q hq).1 hlt
          beta_reduce at this
          rwa [Vbn_eq e hx0 he hq, Vbn_eq e hx0 he ⟨by linarith, by linarith⟩] at this)
        (fun q hq hlt => by
          refine int_bel_sub_le hao0 hao1 (fun u => rn x (1 + u - q))
            (fun u => rn x (1 + u - e.qbn / 2)) ?_ ?_ _ (fun t ht => ?_)
          · exact rn_cont.comp (by fun_prop : Continuous fun u : ℝ => (x, 1 + u - q))
          · exact rn_cont.comp (by fun_prop : Continuous fun u : ℝ => (x, 1 + u - e.qbn / 2))
          · have := (rn_lip (L := x) (K0 := 1 + t - q) (K := 1 + t - e.qbn / 2) hx0
              (by linarith [ht.1, hq.2]) (by linarith)).2
            linarith) hlt
      nlinarith
    · linarith

/-- In region 1 (and away from the poachers' disclosure cutoffs) the BBD thresholds solve the
quadratic indifference equations. -/
lemma thrB_region1 (hc0 : 0 < c) (hc : c < 5 / 36) (hx0 : 3 / 8 ≤ x) (hx1 : x ≤ 5 / 8)
    (he : IsStage2EqBBD c x e) (hreg : SupportRegion1BBD x e)
    (hn1 : x * c < (16 * x - 3) / 72) (hn2 : (1 - x) * c < (13 - 16 * x) / 72) :
    3 * e.qao ^ 2 + 2 * (1 + 4 * x) * e.qao = 72 * (x * c) ∧
    3 * e.qan ^ 2 + 2 * (5 - 8 * x) * e.qan = 72 * ((1 - x) * c) ∧
    3 * e.qbo ^ 2 + 2 * (5 - 4 * x) * e.qbo = 72 * ((1 - x) * c) ∧
    3 * e.qbn ^ 2 + 2 * (8 * x - 3) * e.qbn = 72 * (x * c) := by
  have he' := he
  obtain ⟨⟨hao0, hao1⟩, ⟨han0, han1⟩, ⟨hbo0, hbo1⟩, ⟨hbn0, hbn1⟩, hNA, hNB,
    hBRao, hBRan, hBRbo, hBRbn⟩ := he'
  obtain ⟨hr1, hr2⟩ := hreg
  have hxp : 0 < x := by linarith
  have hxl : x < 1 := by linarith
  obtain ⟨lao, lan, lbo, lbn⟩ := thrB_lower e hc0 (by linarith) hxp hxl he
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hV : ∀ q ∈ Set.Icc (e.qao / 2) 1,
        (∫ qb in (0 : ℝ)..1, (fun w => ro x (1 + q - w)) (bel e.qbn qb)) =
        1 / 18 * q ^ 2 + (1 + 4 * x) / 18 * q + ((1 + 2 * x) ^ 2 - (1 + 2 * x)
          + (1 / 3 - e.qbn ^ 3 / 12)) / 18 := by
      intro q hq
      rw [int_congr_bel hbn0 hbn1 _ (fun w => (1 + 2 * x + q) ^ 2 / 18
        + (-(2 * (1 + 2 * x + q)) / 18) * w + (1 / 18) * w ^ 2)]
      · rw [int_bel_quad hbn0 hbn1]; ring
      · intro qb hqb
        have hw := bel_mem' hbn0 hbn1 hqb
        have hw2 := bel_ge_half hbn0 hqb
        show ro x (1 + q - bel e.qbn qb) = _
        rw [ro_int (by linarith [hw.2, hq.1]) (by linarith [hq.2])]
        ring
    have := thr_quad (h := e.qao) (cost := x * c) (A := 1 / 18) (B := (1 + 4 * x) / 18)
      (fun q => ∫ qb in (0 : ℝ)..1, (fun w => ro x (1 + q - w)) (bel e.qbn qb)) (by norm_num)
      (by linarith) (by linarith) hao1 hV
      (fun q hq => by
        have h := hBRao q hq
        beta_reduce at h
        rwa [Vao_eq e hxp he hq, Vao_eq e hxp he ⟨by linarith, by linarith⟩] at h)
      (by nlinarith)
    linarith
  · have hV : ∀ q ∈ Set.Icc (e.qan / 2) 1,
        (∫ qb in (0 : ℝ)..1, (fun w => rn (1 - x) (1 + w - q)) (bel e.qbo qb)) =
        1 / 18 * q ^ 2 + (5 - 8 * x) / 18 * q + ((3 - 4 * x) ^ 2 - (3 - 4 * x)
          + (1 / 3 - e.qbo ^ 3 / 12)) / 18 := by
      intro q hq
      rw [int_congr_bel hbo0 hbo1 _ (fun w => (3 - 4 * x + q) ^ 2 / 18
        + (-(2 * (3 - 4 * x + q)) / 18) * w + (1 / 18) * w ^ 2)]
      · rw [int_bel_quad hbo0 hbo1]; ring
      · intro qb hqb
        have hw := bel_mem' hbo0 hbo1 hqb
        show rn (1 - x) (1 + bel e.qbo qb - q) = _
        rw [rn_int (by linarith [hw.2, hq.1])]
        ring
    have := thr_quad (h := e.qan) (cost := (1 - x) * c) (A := 1 / 18) (B := (5 - 8 * x) / 18)
      (fun q => ∫ qb in (0 : ℝ)..1, (fun w => rn (1 - x) (1 + w - q)) (bel e.qbo qb))
      (by norm_num) (by linarith) (by linarith) han1 hV
      (fun q hq => by
        have h := hBRan q hq
        beta_reduce at h
        rwa [Van_eq e hxl he hq, Van_eq e hxl he ⟨by linarith, by linarith⟩] at h)
      (by linarith)
    linarith
  · have hV : ∀ q ∈ Set.Icc (e.qbo / 2) 1,
        (∫ qa in (0 : ℝ)..1, (fun u => ro (1 - x) (1 + q - u)) (bel e.qan qa)) =
        1 / 18 * q ^ 2 + (5 - 4 * x) / 18 * q + ((3 - 2 * x) ^ 2 - (3 - 2 * x)
          + (1 / 3 - e.qan ^ 3 / 12)) / 18 := by
      intro q hq
      rw [int_congr_bel han0 han1 _ (fun u => (3 - 2 * x + q) ^ 2 / 18
        + (-(2 * (3 - 2 * x + q)) / 18) * u + (1 / 18) * u ^ 2)]
      · rw [int_bel_quad han0 han1]; ring
      · intro qa hqa
        have hu := bel_mem' han0 han1 hqa
        have hu2 := bel_ge_half han0 hqa
        show ro (1 - x) (1 + q - bel e.qan qa) = _
        rw [ro_int (by linarith [hu.2, hq.1]) (by linarith [hq.2])]
        ring
    have := thr_quad (h := e.qbo) (cost := (1 - x) * c) (A := 1 / 18) (B := (5 - 4 * x) / 18)
      (fun q => ∫ qa in (0 : ℝ)..1, (fun u => ro (1 - x) (1 + q - u)) (bel e.qan qa))
      (by norm_num) (by linarith) (by linarith) hbo1 hV
      (fun q hq => by
        have h := hBRbo q hq
        beta_reduce at h
        rwa [Vbo_eq e hxl he hq, Vbo_eq e hxl he ⟨by linarith, by linarith⟩] at h)
      (by nlinarith)
    linarith
  · have hV : ∀ q ∈ Set.Icc (e.qbn / 2) 1,
        (∫ qa in (0 : ℝ)..1, (fun u => rn x (1 + u - q)) (bel e.qao qa)) =
        1 / 18 * q ^ 2 + (8 * x - 3) / 18 * q + ((4 * x - 1) ^ 2 - (4 * x - 1)
          + (1 / 3 - e.qao ^ 3 / 12)) / 18 := by
      intro q hq
      rw [int_congr_bel hao0 hao1 _ (fun u => (4 * x - 1 + q) ^ 2 / 18
        + (-(2 * (4 * x - 1 + q)) / 18) * u + (1 / 18) * u ^ 2)]
      · rw [int_bel_quad hao0 hao1]; ring
      · intro qa hqa
        have hu := bel_mem' hao0 hao1 hqa
        show rn x (1 + bel e.qao qa - q) = _
        rw [rn_int (by linarith [hu.2, hq.1])]
        ring
    have := thr_quad (h := e.qbn) (cost := x * c) (A := 1 / 18) (B := (8 * x - 3) / 18)
      (fun q => ∫ qa in (0 : ℝ)..1, (fun u => rn x (1 + u - q)) (bel e.qao qa))
      (by norm_num) (by linarith) (by linarith) hbn1 hV
      (fun q hq => by
        have h := hBRbn q hq
        beta_reduce at h
        rwa [Vbn_eq e hxp he hq, Vbn_eq e hxp he ⟨by linarith, by linarith⟩] at h)
      (by linarith)
    linarith

end B

end BBDLib

-- ===== UniqB =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

/-- root of `3h² + 2Bh = 72K`. -/
noncomputable def root3 (a k m n x : ℝ) : ℝ :=
  (-(a + k * x) + Real.sqrt ((a + k * x) ^ 2 + (m + n * x))) / 3

lemma root3_formula {B K h : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h) (hq : 3 * h ^ 2 + 2 * B * h = 72 * K) :
    h = (-B + Real.sqrt (B ^ 2 + 216 * K)) / 3 := by
  have : Real.sqrt (B ^ 2 + 216 * K) = 3 * h + B := by
    rw [Real.sqrt_eq_iff_eq_sq (by nlinarith) (by linarith)]
    nlinarith
  rw [this]; ring

lemma hasDerivAt_root3 (a k m n x : ℝ) (hpos : 0 < (a + k * x) ^ 2 + (m + n * x)) :
    HasDerivAt (root3 a k m n)
      ((-k + ((a + k * x) * k + n / 2) / Real.sqrt ((a + k * x) ^ 2 + (m + n * x))) / 3) x := by
  have h0 : HasDerivAt (fun x => a + k * x) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).const_add a
  have h0' : HasDerivAt (fun x => m + n * x) n x := by
    simpa using ((hasDerivAt_id x).const_mul n).const_add m
  have h1 : HasDerivAt (fun x => (a + k * x) ^ 2 + (m + n * x)) (2 * (a + k * x) * k + n) x := by
    have := (h0.pow 2).add h0'
    exact this.congr_deriv (by norm_num)
  have h2 := h1.sqrt (ne_of_gt hpos)
  have h3 := (h0.neg.add h2).div_const 3
  have hs : 0 < Real.sqrt ((a + k * x) ^ 2 + (m + n * x)) := Real.sqrt_pos.2 hpos
  unfold root3
  exact h3.congr_deriv (by field_simp)

noncomputable def raoB (c : ℝ) : ℝ → ℝ := root3 1 4 0 (216 * c)
noncomputable def rbnB (c : ℝ) : ℝ → ℝ := root3 (-3) 8 0 (216 * c)
noncomputable def rboB (c : ℝ) : ℝ → ℝ := root3 5 (-4) (216 * c) (-(216 * c))
noncomputable def ranB (c : ℝ) : ℝ → ℝ := root3 5 (-8) (216 * c) (-(216 * c))

noncomputable def GB (c x : ℝ) : ℝ :=
  ((1 + 2 * x) ^ 2 + (3 - 4 * x) ^ 2) / 18
    + (4 - raoB c x ^ 3 - ranB c x ^ 3 - rboB c x ^ 3 - rbnB c x ^ 3) / 216
    - c * (1 - x * raoB c x - (1 - x) * ranB c x)

noncomputable def fB (c p pa1 : ℝ) : ℝ :=
  pa1 * (1 / 2 + 3 * (p - pa1) / 8) + GB c (1 / 2 + 3 * (p - pa1) / 8)

lemma sqrt9 (c : ℝ) : Real.sqrt (9 + 108 * c) = 3 * Real.sqrt (1 + 12 * c) := by
  rw [show (9 + 108 * c) = 3 ^ 2 * (1 + 12 * c) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

lemma GB_deriv (c : ℝ) (hc : 0 < c) :
    HasDerivAt (GB c) (c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c))
      - c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) (1 / 2) := by
  have hA := hasDerivAt_root3 1 4 0 (216 * c) (1/2) (by nlinarith)
  have hN := hasDerivAt_root3 (-3) 8 0 (216 * c) (1/2) (by nlinarith)
  have hO := hasDerivAt_root3 5 (-4) (216 * c) (-(216 * c)) (1/2) (by nlinarith)
  have hP := hasDerivAt_root3 5 (-8) (216 * c) (-(216 * c)) (1/2) (by nlinarith)
  have eA : Real.sqrt ((1 + 4 * (1/2:ℝ)) ^ 2 + (0 + 216 * c * (1/2))) = 3 * Real.sqrt (1 + 12 * c) := by
    rw [show (1 + 4 * (1/2:ℝ)) ^ 2 + (0 + 216 * c * (1/2)) = 9 + 108 * c by ring, sqrt9]
  have eN : Real.sqrt ((-3 + 8 * (1/2:ℝ)) ^ 2 + (0 + 216 * c * (1/2))) = Real.sqrt (1 + 108 * c) := by
    rw [show (-3 + 8 * (1/2:ℝ)) ^ 2 + (0 + 216 * c * (1/2)) = 1 + 108 * c by ring]
  have eO : Real.sqrt ((5 + -4 * (1/2:ℝ)) ^ 2 + (216 * c + -(216 * c) * (1/2))) =
      3 * Real.sqrt (1 + 12 * c) := by
    rw [show (5 + -4 * (1/2:ℝ)) ^ 2 + (216 * c + -(216 * c) * (1/2)) = 9 + 108 * c by ring, sqrt9]
  have eP : Real.sqrt ((5 + -8 * (1/2:ℝ)) ^ 2 + (216 * c + -(216 * c) * (1/2))) =
      Real.sqrt (1 + 108 * c) := by
    rw [show (5 + -8 * (1/2:ℝ)) ^ 2 + (216 * c + -(216 * c) * (1/2)) = 1 + 108 * c by ring]
  rw [eA] at hA; rw [eN] at hN; rw [eO] at hO; rw [eP] at hP
  have vA : root3 1 4 0 (216 * c) (1/2) = Real.sqrt (1 + 12 * c) - 1 := by
    unfold root3; rw [eA]; ring
  have vN : root3 (-3) 8 0 (216 * c) (1/2) = (Real.sqrt (1 + 108 * c) - 1) / 3 := by
    unfold root3; rw [eN]; ring
  have vO : root3 5 (-4) (216 * c) (-(216 * c)) (1/2) = Real.sqrt (1 + 12 * c) - 1 := by
    unfold root3; rw [eO]; ring
  have vP : root3 5 (-8) (216 * c) (-(216 * c)) (1/2) = (Real.sqrt (1 + 108 * c) - 1) / 3 := by
    unfold root3; rw [eP]; ring
  have t1 : HasDerivAt (fun x : ℝ => ((1 + 2 * x) ^ 2 + (3 - 4 * x) ^ 2) / 18) 0 (1/2) := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 (1/2) := by
      simpa using ((hasDerivAt_id (1/2:ℝ)).const_mul 2).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => 3 - 4 * x) (-4) (1/2) := by
      simpa using ((hasDerivAt_id (1/2:ℝ)).const_mul 4).const_sub 3
    have := ((h1.pow 2).add (h2.pow 2)).div_const 18
    exact this.congr_deriv (by norm_num)
  have hid : HasDerivAt (fun x : ℝ => x) 1 (1/2) := hasDerivAt_id' _
  have hid' : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1/2) := by
    simpa using (hasDerivAt_id (1/2:ℝ)).const_sub 1
  have t2 := (((((hA.pow 3).const_sub 4).sub (hP.pow 3)).sub (hO.pow 3)).sub (hN.pow 3)).div_const 216
  have t3 := (((hid.mul hA).const_sub 1).sub (hid'.mul hP)).const_mul c
  have := (t1.add t2).sub t3
  unfold GB
  refine this.congr_deriv ?_
  change _ = _
  have hA0 : 0 < Real.sqrt (1 + 12 * c) := Real.sqrt_pos.2 (by linarith)
  have hD0 : 0 < Real.sqrt (1 + 108 * c) := Real.sqrt_pos.2 (by linarith)
  have hA2 := Real.sq_sqrt (show (0:ℝ) ≤ 1 + 12 * c by linarith)
  have hD2 := Real.sq_sqrt (show (0:ℝ) ≤ 1 + 108 * c by linarith)
  rw [vA, vN, vO, vP]
  generalize Real.sqrt (1 + 12 * c) = A at *
  generalize Real.sqrt (1 + 108 * c) = D at *
  field_simp
  push_cast
  linear_combination (7776 * D * c) * hA2 + (-2592 * A * c) * hD2

lemma fB_deriv (c p : ℝ) (hc : 0 < c) :
    HasDerivAt (fB c p) (3 / 8 * ((4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c))
      + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) - p)) p := by
  have hX : HasDerivAt (fun pa1 : ℝ => 1 / 2 + 3 * (p - pa1) / 8) (-(3/8)) p := by
    have := (((hasDerivAt_id p).const_sub p).const_mul 3).div_const 8 |>.const_add (1/2)
    exact this.congr_deriv (by ring)
  have hG := GB_deriv c hc
  have hX0 : (1 / 2 + 3 * (p - p) / 8 : ℝ) = 1 / 2 := by ring
  rw [← hX0] at hG
  have hc' := hG.comp p hX
  have := ((hasDerivAt_id p).mul hX).add hc'
  unfold fB
  refine this.congr_deriv ?_
  simp only [id]
  ring

lemma shareB_near {c : ℝ} {s : SPE_BBD} (hs : IsSymSPE_BBD c s) {pa1 pb1 : ℝ} (hpa : 0 ≤ pa1)
    (hpb : 0 ≤ pb1) (hd : |pa1 - pb1| < 1 / 3) :
    0 < s.share pa1 pb1 ∧ s.share pa1 pb1 < 1 ∧
      |s.share pa1 pb1 - 1 / 2| ≤ 3 / 4 * |pa1 - pb1| := by
  obtain ⟨-, hst, hsh, -, -⟩ := hs
  obtain ⟨⟨hm0, hm1⟩, hint, hc0, hc1⟩ := hsh pa1 pb1 hpa hpb
  have hd' := abs_lt.1 hd
  set x1 := s.share pa1 pb1 with hx1
  have hne0 : x1 ≠ 0 := by
    intro h0
    obtain ⟨δ, hδ, hδx⟩ := hc0 h0
    set x := min (δ / 2) (1 / 4) with hx
    have hxpos : 0 < x := lt_min (by linarith) (by norm_num)
    have hxδ : x < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hx4 : x ≤ 1 / 4 := min_le_right _ _
    have h1 := hδx x ⟨hxpos, hxδ⟩
    have h2 := phiB_lower hxpos (by linarith) (s.stage2 x) (hst x ⟨hxpos.le, by linarith⟩) pa1 pb1
    linarith
  have hne1 : x1 ≠ 1 := by
    intro h1
    obtain ⟨δ, hδ, hδx⟩ := hc1 h1
    set x := max (1 - δ / 2) (3 / 4) with hx
    have hx1' : x < 1 := max_lt (by linarith) (by norm_num)
    have hxδ : 1 - δ < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hx4 : 3 / 4 ≤ x := le_max_right _ _
    have h1 := hδx x ⟨hxδ, hx1'⟩
    have h2 := phiB_upper hx1' (by linarith) (s.stage2 x) (hst x ⟨by linarith, hx1'.le⟩) pa1 pb1
    linarith
  have hpos : 0 < x1 := lt_of_le_of_ne hm0 (Ne.symm hne0)
  have hlt1 : x1 < 1 := lt_of_le_of_ne hm1 hne1
  refine ⟨hpos, hlt1, ?_⟩
  have heq := hint hpos hlt1
  rw [abs_le]
  rcases le_total x1 (1 / 2) with h | h
  · have := phiB_lower hpos h (s.stage2 x1) (hst x1 ⟨hm0, hm1⟩) pa1 pb1
    have ha := le_abs_self (pa1 - pb1)
    have hb := neg_abs_le (pa1 - pb1)
    constructor <;> linarith
  · have := phiB_upper hlt1 h (s.stage2 x1) (hst x1 ⟨hm0, hm1⟩) pa1 pb1
    have ha := le_abs_self (pa1 - pb1)
    have hb := neg_abs_le (pa1 - pb1)
    constructor <;> linarith

/-- radius of the neighbourhood of `1/2` where the BBD analysis is explicit. -/
noncomputable def radB (c : ℝ) : ℝ := min (c / 8) ((5 - 36 * c) / 32)

lemma PiA_BBD_local {c : ℝ} (hc0 : 0 < c) (hc : c < 5 / 36) {s : SPE_BBD}
    (hs : IsSymSPE_BBD c s) {pa1 : ℝ} (hpa : 0 ≤ pa1) (hd : |pa1 - s.pStar| < 4 / 3 * radB c) :
    PiA_BBD c s pa1 s.pStar = fB c s.pStar pa1 := by
  have hs' := hs
  obtain ⟨hp0, hst, hsh, -, -⟩ := hs'
  have hr1 : radB c ≤ c / 8 := min_le_left _ _
  have hr2 : radB c ≤ (5 - 36 * c) / 32 := min_le_right _ _
  obtain ⟨hx0, hx1, hxb⟩ := shareB_near hs hpa hp0 (by linarith)
  set x1 := s.share pa1 s.pStar with hx
  have hxc : |x1 - 1 / 2| < radB c := by
    calc |x1 - 1 / 2| ≤ 3 / 4 * |pa1 - s.pStar| := hxb
      _ < 3 / 4 * (4 / 3 * radB c) := by gcongr
      _ = radB c := by ring
  have hxc' := abs_lt.1 hxc
  have he := hst x1 ⟨hx0.le, hx1.le⟩
  obtain ⟨lao, lan, lbo, lbn⟩ := thrB_lower (s.stage2 x1) hc0 (by linarith) hx0 hx1 he
  have hreg : SupportRegion1BBD x1 (s.stage2 x1) := ⟨by linarith, by linarith⟩
  have h16 := equation_16 c hc0 hc s.stage2 pa1 s.pStar x1 hpa hp0 hx0 hx1 he hreg
    (hsh pa1 s.pStar hpa hp0)
  have h14 := equation_14 c x1 hc0 hc hx0 hx1 (s.stage2 x1) he hreg
  obtain ⟨eao, ean, ebo, ebn⟩ := thrB_region1 (s.stage2 x1) hc0 hc (by linarith) (by linarith)
    he hreg (by nlinarith) (by nlinarith)
  have ra := root3_formula (by linarith) (by linarith) eao
  have rn' := root3_formula (by linarith) (by linarith) ean
  have rb := root3_formula (by linarith) (by linarith) ebo
  have rc := root3_formula (by linarith) (by linarith) ebn
  unfold PiA_BBD
  rw [← hx, h14, ra, rn', rb, rc]
  unfold fB GB raoB rbnB rboB ranB root3
  rw [← h16]
  congr 1
  ring_nf

theorem uniqB {c : ℝ} (hc0 : 0 < c) (hc : c < 5 / 36) (s : SPE_BBD) (hs : IsSymSPE_BBD c s) :
    s.pStar = 4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c))
        + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c)) ∧
      s.share s.pStar s.pStar = 1 / 2 := by
  have hs' := hs
  obtain ⟨hp0, -, -, hdevA, -⟩ := hs'
  set p := s.pStar with hp
  set p0 := 4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c))
        + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c)) with hp0def
  have hA : 1 ≤ Real.sqrt (1 + 12 * c) := by
    have := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1 + 12 * c by linarith)
    rwa [Real.sqrt_one] at this
  have hD : 0 < Real.sqrt (1 + 108 * c) := Real.sqrt_pos.2 (by linarith)
  have hr : 0 < radB c := lt_min (by linarith) (by linarith)
  have hp0pos : 0 < p0 := by
    have h1 : c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) ≤ c * (5 + 54 * c) / 3 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have h2 : 0 ≤ c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c)) := by positivity
    rw [hp0def]; nlinarith
  have hderiv := fB_deriv c p hc0
  have hloc0 : PiA_BBD c s p p = fB c p p :=
    PiA_BBD_local hc0 hc hs hp0 (by rw [sub_self, abs_zero]; linarith)
  refine ⟨?_, ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨z, hz1, hz2, hz3⟩ := exists_gt_of_deriv_pos hderiv (by nlinarith)
        (show 0 < 4 / 3 * radB c by linarith)
      have hz0 : 0 ≤ z := by linarith
      have hloc := PiA_BBD_local hc0 hc hs hz0 (by rw [abs_lt]; constructor <;> linarith)
      have := hdevA z hz0
      linarith
    · obtain ⟨z, hz1, hz2, hz3⟩ := exists_lt_of_deriv_neg hderiv (by nlinarith)
        (show 0 < min (4 / 3 * radB c) p by exact lt_min (by linarith) (by linarith))
      have hm1 : min (4 / 3 * radB c) p ≤ 4 / 3 * radB c := min_le_left _ _
      have hm2 : min (4 / 3 * radB c) p ≤ p := min_le_right _ _
      have hz0 : 0 ≤ z := by linarith
      have hloc := PiA_BBD_local hc0 hc hs hz0 (by rw [abs_lt]; constructor <;> linarith)
      have := hdevA z hz0
      linarith
  · obtain ⟨-, -, hb⟩ := shareB_near hs hp0 hp0 (by simp)
    simp at hb
    linarith

end BBDLib


open BBDisclosure.Total in
theorem solution (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36) :
    (∃ s : SPE_BBD, IsSymSPE_BBD c s) ∧
      ∀ s : SPE_BBD, IsSymSPE_BBD c s →
        s.pStar = 4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c))
            + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c)) ∧
          s.share s.pStar s.pStar = 1 / 2 :=
  ⟨BBDisclosure.Total.equation_17_existence c hc0 hc, fun s hs => BBDLib.uniqB hc0 hc s hs⟩
