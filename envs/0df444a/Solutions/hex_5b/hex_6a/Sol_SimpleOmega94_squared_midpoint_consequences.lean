-- Prove2me | solution 1 for SimpleOmega94.squared_midpoint_consequences
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:02:08.244183+00:00
-- url     : https://prove2.me/submissions/e45c5f34-2afa-459d-a045-4113c9850f0f

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open Filter Topology BigOperators
open scoped Classical

noncomputable section

namespace SimpleOmega94.SquaredMidpointConsequences

/-! ## Part 1: Geodesic properties and strong convexity for all `s ∈ [0, 1]` -/

section Part1

variable {X : Type} [MetricSpace X] [SquaredMidpointSpace X]

private lemma seg_unique (x y z : X) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hxz : dist x z = s * dist x y) (hzy : dist z y = (1 - s) * dist x y) :
    z = SquaredMidpointSpace.seg x y s := by
  by_contra hne
  have hpos : 0 < dist z (SquaredMidpointSpace.seg x y s) := dist_pos.mpr hne
  let w := SquaredMidpointSpace.seg x y s
  let m := SquaredMidpointSpace.seg z w (1 / 2)
  have hxw : dist x w = s * dist x y := SquaredMidpointSpace.seg_dist_left x y s hs0 hs1
  have hwy : dist w y = (1 - s) * dist x y := SquaredMidpointSpace.seg_dist_right x y s hs0 hs1
  have hmx : dist x m ^ 2 ≤
      (1 / 2) * dist x z ^ 2 + (1 / 2) * dist x w ^ 2 - (1 / 4) * dist z w ^ 2 :=
    SquaredMidpointSpace.squared_midpoint z w x
  have hmy : dist y m ^ 2 ≤
      (1 / 2) * dist y z ^ 2 + (1 / 2) * dist y w ^ 2 - (1 / 4) * dist z w ^ 2 :=
    SquaredMidpointSpace.squared_midpoint z w y
  have hmx_lt : dist x m < s * dist x y := by
    have h1 : 0 ≤ dist x m := dist_nonneg
    have h2 : 0 ≤ s * dist x y := mul_nonneg hs0 dist_nonneg
    have h3 : dist x m ^ 2 < (s * dist x y) ^ 2 := by
      rw [hxz, hxw] at hmx
      have : dist z w ^ 2 > 0 := sq_pos_of_pos hpos
      nlinarith only [hmx, this]
    nlinarith only [h1, h2, h3]
  have hmy_lt : dist y m < (1 - s) * dist x y := by
    have h1 : 0 ≤ dist y m := dist_nonneg
    have h2 : 0 ≤ (1 - s) * dist x y := mul_nonneg (sub_nonneg.mpr hs1) dist_nonneg
    have hyz : dist y z = (1 - s) * dist x y := by rw [dist_comm]; exact hzy
    have hyw : dist y w = (1 - s) * dist x y := by rw [dist_comm]; exact hwy
    have h3 : dist y m ^ 2 < ((1 - s) * dist x y) ^ 2 := by
      rw [hyz, hyw] at hmy
      have : dist z w ^ 2 > 0 := sq_pos_of_pos hpos
      nlinarith only [hmy, this]
    nlinarith only [h1, h2, h3]
  have htri : dist x y ≤ dist x m + dist m y := dist_triangle x m y
  rw [dist_comm m y] at htri
  linarith only [htri, hmx_lt, hmy_lt]

private lemma seg_zero (x y : X) : SquaredMidpointSpace.seg x y 0 = x :=
  (seg_unique x y x 0 le_rfl zero_le_one (by simp) (by simp)).symm

private lemma seg_one (x y : X) : SquaredMidpointSpace.seg x y 1 = y :=
  (seg_unique x y y 1 zero_le_one le_rfl (by simp) (by simp)).symm

private lemma seg_symm (x y : X) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    SquaredMidpointSpace.seg x y s = SquaredMidpointSpace.seg y x (1 - s) := by
  refine (seg_unique x y (SquaredMidpointSpace.seg y x (1 - s)) s hs0 hs1 ?_ ?_).symm
  · rw [dist_comm, SquaredMidpointSpace.seg_dist_right y x (1 - s) (by linarith) (by linarith),
      dist_comm]
    ring
  · rw [dist_comm, SquaredMidpointSpace.seg_dist_left y x (1 - s) (by linarith) (by linarith),
      dist_comm]

private lemma dist_seg_seg_of_le (x y : X) (a b : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    dist (SquaredMidpointSpace.seg x y a) (SquaredMidpointSpace.seg x y b) = (b - a) * dist x y := by
  have hb0 : 0 ≤ b := le_trans ha0 hab
  by_cases hb : b = 0
  · have ha : a = 0 := le_antisymm (hb ▸ hab) ha0
    subst ha; subst hb
    simp [seg_zero]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
    let v := SquaredMidpointSpace.seg x y b
    let w := SquaredMidpointSpace.seg x v (a / b)
    have ht0 : 0 ≤ a / b := div_nonneg ha0 hb0
    have ht1 : a / b ≤ 1 := (div_le_one hb_pos).mpr hab
    have hxv : dist x v = b * dist x y := SquaredMidpointSpace.seg_dist_left x y b hb0 hb1
    have hvy : dist v y = (1 - b) * dist x y := SquaredMidpointSpace.seg_dist_right x y b hb0 hb1
    have hxw : dist x w = a * dist x y := by
      rw [SquaredMidpointSpace.seg_dist_left x v (a / b) ht0 ht1, hxv]
      field_simp [ne_of_gt hb_pos]
    have hwv : dist w v = (b - a) * dist x y := by
      rw [SquaredMidpointSpace.seg_dist_right x v (a / b) ht0 ht1, hxv]
      field_simp [ne_of_gt hb_pos]
    have hwy_le : dist w y ≤ (1 - a) * dist x y := by
      have := dist_triangle w v y
      linarith only [this, hwv, hvy]
    have hwy_ge : (1 - a) * dist x y ≤ dist w y := by
      have := dist_triangle x w y
      linarith only [this, hxw]
    have hwy : dist w y = (1 - a) * dist x y := le_antisymm hwy_le hwy_ge
    have hwa : w = SquaredMidpointSpace.seg x y a :=
      seg_unique x y w a ha0 (le_trans hab hb1) hxw hwy
    rw [← hwa]
    exact hwv

private lemma dist_seg_seg (x y : X) (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    dist (SquaredMidpointSpace.seg x y a) (SquaredMidpointSpace.seg x y b) = |b - a| * dist x y := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact dist_seg_seg_of_le x y a b ha0 hab hb1
  · rw [dist_comm, abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact dist_seg_seg_of_le x y b a hb0 hba ha1

private lemma seg_reparam_of_le (x y : X) (a b t : ℝ)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    SquaredMidpointSpace.seg (SquaredMidpointSpace.seg x y a)
      (SquaredMidpointSpace.seg x y b) t =
      SquaredMidpointSpace.seg x y ((1 - t) * a + t * b) := by
  let u := SquaredMidpointSpace.seg x y a
  let v := SquaredMidpointSpace.seg x y b
  let w := SquaredMidpointSpace.seg u v t
  let m := (1 - t) * a + t * b
  have ha1 : a ≤ 1 := le_trans hab hb1
  have hb0 : 0 ≤ b := le_trans ha0 hab
  have hm0 : 0 ≤ m := by nlinarith only [ha0, hb0, ht0, ht1]
  have hm1 : m ≤ 1 := by nlinarith only [ha1, hb1, ht0, ht1]
  have huv : dist u v = (b - a) * dist x y := dist_seg_seg_of_le x y a b ha0 hab hb1
  have hxu : dist x u = a * dist x y := SquaredMidpointSpace.seg_dist_left x y a ha0 ha1
  have hvy : dist v y = (1 - b) * dist x y := SquaredMidpointSpace.seg_dist_right x y b hb0 hb1
  have huw : dist u w = t * ((b - a) * dist x y) := by
    rw [SquaredMidpointSpace.seg_dist_left u v t ht0 ht1, huv]
  have hwv : dist w v = (1 - t) * ((b - a) * dist x y) := by
    rw [SquaredMidpointSpace.seg_dist_right u v t ht0 ht1, huv]
  have hxw_le : dist x w ≤ m * dist x y := by
    have htri := dist_triangle x u w
    have halg : a * dist x y + t * ((b - a) * dist x y) = m * dist x y := by
      dsimp only [m]; ring
    linarith only [htri, hxu, huw, halg]
  have hwy_le : dist w y ≤ (1 - m) * dist x y := by
    have htri := dist_triangle w v y
    have halg : (1 - t) * ((b - a) * dist x y) + (1 - b) * dist x y = (1 - m) * dist x y := by
      dsimp only [m]; ring
    linarith only [htri, hwv, hvy, halg]
  have htri_xy := dist_triangle x w y
  have hxw : dist x w = m * dist x y := by linarith only [hxw_le, hwy_le, htri_xy]
  have hwy : dist w y = (1 - m) * dist x y := by linarith only [hxw_le, hwy_le, htri_xy]
  exact seg_unique x y w m hm0 hm1 hxw hwy

private lemma seg_reparam (x y : X) (a b t : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    SquaredMidpointSpace.seg (SquaredMidpointSpace.seg x y a)
      (SquaredMidpointSpace.seg x y b) t =
      SquaredMidpointSpace.seg x y ((1 - t) * a + t * b) := by
  rcases le_total a b with hab | hba
  · exact seg_reparam_of_le x y a b t ha0 hab hb1 ht0 ht1
  · rw [seg_symm _ _ t ht0 ht1,
      seg_reparam_of_le x y b a (1 - t) hb0 hba ha1 (by linarith) (by linarith)]
    congr 1
    ring

private lemma continuousOn_seg (x y : X) :
    ContinuousOn (SquaredMidpointSpace.seg x y) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  refine ⟨ε / (dist x y + 1), div_pos hε (by linarith [dist_nonneg (x := x) (y := y)]), ?_⟩
  intro b hb hba
  rw [dist_seg_seg x y b a hb.1 hb.2 ha.1 ha.2]
  have hba' : |a - b| < ε / (dist x y + 1) := by
    rw [Real.dist_eq, abs_sub_comm] at hba
    exact hba
  have hpos : 0 < dist x y + 1 := by linarith [dist_nonneg (x := x) (y := y)]
  have hmul : |a - b| * (dist x y + 1) < ε := (lt_div_iff₀ hpos).mp hba'
  have habs_nonneg : 0 ≤ |a - b| := abs_nonneg _
  nlinarith only [hmul, habs_nonneg]

private lemma strong_convex_dyadic (x y z : X) :
    ∀ (n k : ℕ), k ≤ 2 ^ n →
      let s : ℝ := (k : ℝ) / (2 : ℝ) ^ n
      dist z (SquaredMidpointSpace.seg x y s) ^ 2 ≤
        (1 - s) * dist z x ^ 2 + s * dist z y ^ 2 - s * (1 - s) * dist x y ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · simp [seg_zero]
    · simp [seg_one]
  | succ n ih =>
    intro k hk
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj : j ≤ 2 ^ n := by omega
      have hs : ((j + j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (j : ℝ) / (2 : ℝ) ^ n := by
        push_cast; rw [pow_succ]; ring
      simpa only [hs] using ih j hj
    · have hj0 : j ≤ 2 ^ n := by omega
      have hj1 : j + 1 ≤ 2 ^ n := by omega
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      let a : ℝ := (j : ℝ) / (2 : ℝ) ^ n
      let b : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let s : ℝ := ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
      have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (le_of_lt h2n_pos)
      have ha1 : a ≤ 1 := (div_le_one h2n_pos).mpr (by exact_mod_cast hj0)
      have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) (le_of_lt h2n_pos)
      have hb1 : b ≤ 1 := (div_le_one h2n_pos).mpr (by exact_mod_cast hj1)
      have hs_eq : s = (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) * b := by
        dsimp only [s, a, b]
        push_cast
        rw [pow_succ]
        field_simp [ne_of_gt h2n_pos]
        ring
      have hseg_m : SquaredMidpointSpace.seg x y s =
          SquaredMidpointSpace.seg (SquaredMidpointSpace.seg x y a)
            (SquaredMidpointSpace.seg x y b) (1 / 2) := by
        rw [hs_eq]
        exact (seg_reparam x y a b (1 / 2) ha0 ha1 hb0 hb1 (by norm_num) (by norm_num)).symm
      have hab_dist : dist (SquaredMidpointSpace.seg x y a) (SquaredMidpointSpace.seg x y b) ^ 2 =
          (b - a) ^ 2 * dist x y ^ 2 := by
        rw [dist_seg_seg x y a b ha0 ha1 hb0 hb1, mul_pow, sq_abs]
      have hmid := SquaredMidpointSpace.squared_midpoint
        (SquaredMidpointSpace.seg x y a) (SquaredMidpointSpace.seg x y b) z
      have hiha := ih j hj0
      have hihb := ih (j + 1) hj1
      dsimp only at hiha hihb ⊢
      rw [hseg_m]
      have halg :
          (1 / 2) * ((1 - a) * dist z x ^ 2 + a * dist z y ^ 2 - a * (1 - a) * dist x y ^ 2) +
          (1 / 2) * ((1 - b) * dist z x ^ 2 + b * dist z y ^ 2 - b * (1 - b) * dist x y ^ 2) -
          (1 / 4) * ((b - a) ^ 2 * dist x y ^ 2) =
          (1 - s) * dist z x ^ 2 + s * dist z y ^ 2 - s * (1 - s) * dist x y ^ 2 := by
        rw [hs_eq]; ring
      linarith only [hmid, hiha, hihb, hab_dist, halg]

private lemma dyadic_approx (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let seq : ℕ → ℝ := fun n => (Nat.floor (s * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
    (∀ n, Nat.floor (s * (2 : ℝ) ^ n) ≤ 2 ^ n) ∧
    (∀ n, seq n ∈ Set.Icc 0 1) ∧
    Tendsto seq atTop (𝓝 s) := by
  intro seq
  have hle : ∀ n : ℕ, Nat.floor (s * (2 : ℝ) ^ n) ≤ 2 ^ n := by
    intro n
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl : (Nat.floor (s * (2 : ℝ) ^ n) : ℝ) ≤ s * (2 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg hs0 (le_of_lt h2))
    have hbound : (Nat.floor (s * (2 : ℝ) ^ n) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      nlinarith only [hfl, hs1, h2]
    exact_mod_cast hbound
  have hmem : ∀ n : ℕ, seq n ∈ Set.Icc 0 1 := by
    intro n
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt h2), ?_⟩
    exact (div_le_one h2).mpr (by exact_mod_cast hle n)
  have htend : Tendsto seq atTop (𝓝 s) := by
    have hlo : ∀ n : ℕ, s - (1 / 2 : ℝ) ^ n ≤ seq n := by
      intro n
      have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlt : s * (2 : ℝ) ^ n - 1 < (Nat.floor (s * (2 : ℝ) ^ n) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hdiv : (s * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n < seq n :=
        div_lt_div_of_pos_right hlt h2
      have hrew : (s * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n = s - (1 / 2 : ℝ) ^ n := by
        rw [one_div_pow, sub_div, mul_div_cancel_right₀ _ (ne_of_gt h2)]
      linarith
    have hhi : ∀ n : ℕ, seq n ≤ s := by
      intro n
      have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl : (Nat.floor (s * (2 : ℝ) ^ n) : ℝ) ≤ s * (2 : ℝ) ^ n :=
        Nat.floor_le (mul_nonneg hs0 (le_of_lt h2))
      exact (div_le_iff₀ h2).mpr hfl
    have hsub : Tendsto (fun n : ℕ => s - (1 / 2 : ℝ) ^ n) atTop (𝓝 s) := by
      have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds hlo hhi
  exact ⟨hle, hmem, htend⟩

private lemma strong_convex (x y z : X) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dist z (SquaredMidpointSpace.seg x y s) ^ 2 ≤
      (1 - s) * dist z x ^ 2 + s * dist z y ^ 2 - s * (1 - s) * dist x y ^ 2 := by
  obtain ⟨hle, hmem, htend⟩ := dyadic_approx s hs0 hs1
  let seq : ℕ → ℝ := fun n => (Nat.floor (s * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
  have hwithin : Tendsto seq atTop (nhdsWithin s (Set.Icc 0 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq htend (Eventually.of_forall hmem)
  have hseg_tend : Tendsto (fun n => SquaredMidpointSpace.seg x y (seq n)) atTop
      (𝓝 (SquaredMidpointSpace.seg x y s)) :=
    ((continuousOn_seg x y).continuousWithinAt ⟨hs0, hs1⟩).tendsto.comp hwithin
  have hlhs : Tendsto (fun n => dist z (SquaredMidpointSpace.seg x y (seq n)) ^ 2) atTop
      (𝓝 (dist z (SquaredMidpointSpace.seg x y s) ^ 2)) :=
    ((continuous_const.dist continuous_id).pow 2).continuousAt.tendsto.comp hseg_tend
  have hrhs : Tendsto (fun n =>
      (1 - seq n) * dist z x ^ 2 + seq n * dist z y ^ 2 - seq n * (1 - seq n) * dist x y ^ 2)
      atTop (𝓝 ((1 - s) * dist z x ^ 2 + s * dist z y ^ 2 - s * (1 - s) * dist x y ^ 2)) := by
    have hcont : Continuous (fun t : ℝ =>
        (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) := by
      fun_prop
    exact hcont.continuousAt.tendsto.comp htend
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n =>
    strong_convex_dyadic x y z n (Nat.floor (s * (2 : ℝ) ^ n)) (hle n))

private lemma busemann_right (x y y' : X) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dist (SquaredMidpointSpace.seg x y s) (SquaredMidpointSpace.seg x y' s) ≤ s * dist y y' := by
  let u := SquaredMidpointSpace.seg x y s
  let w := SquaredMidpointSpace.seg x y' s
  have h1 := strong_convex x y w s hs0 hs1
  have h2 := strong_convex x y' y s hs0 hs1
  have hwx : dist w x = s * dist x y' := by
    rw [dist_comm]
    exact SquaredMidpointSpace.seg_dist_left x y' s hs0 hs1
  have hwy_comm : dist w y = dist y w := dist_comm w y
  have hsq : dist w u ^ 2 ≤ (s * dist y y') ^ 2 := by
    have hxy_comm : dist y x = dist x y := dist_comm y x
    have h1' : dist w u ^ 2 ≤
        (1 - s) * (s * dist x y') ^ 2 + s * dist y w ^ 2 - s * (1 - s) * dist x y ^ 2 := by
      simpa only [hwx, hwy_comm] using h1
    have h2' : dist y w ^ 2 ≤
        (1 - s) * dist x y ^ 2 + s * dist y y' ^ 2 - s * (1 - s) * dist x y' ^ 2 := by
      simpa only [hxy_comm] using h2
    have hmul : s * dist y w ^ 2 ≤
        s * ((1 - s) * dist x y ^ 2 + s * dist y y' ^ 2 - s * (1 - s) * dist x y' ^ 2) :=
      mul_le_mul_of_nonneg_left h2' hs0
    have halg :
        (1 - s) * (s * dist x y') ^ 2 +
        s * ((1 - s) * dist x y ^ 2 + s * dist y y' ^ 2 - s * (1 - s) * dist x y' ^ 2) -
        s * (1 - s) * dist x y ^ 2 = (s * dist y y') ^ 2 := by ring
    linarith only [h1', hmul, halg]
  rw [dist_comm]
  have hnn1 : 0 ≤ dist w u := dist_nonneg
  have hnn2 : 0 ≤ s * dist y y' := mul_nonneg hs0 dist_nonneg
  nlinarith only [hsq, hnn1, hnn2]

private lemma busemann (x y x' y' : X) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dist (SquaredMidpointSpace.seg x y s) (SquaredMidpointSpace.seg x' y' s) ≤
      (1 - s) * dist x x' + s * dist y y' := by
  have htri := dist_triangle (SquaredMidpointSpace.seg x y s)
    (SquaredMidpointSpace.seg x y' s) (SquaredMidpointSpace.seg x' y' s)
  have hr := busemann_right x y y' s hs0 hs1
  have hl : dist (SquaredMidpointSpace.seg x y' s) (SquaredMidpointSpace.seg x' y' s) ≤
      (1 - s) * dist x x' := by
    rw [seg_symm x y' s hs0 hs1, seg_symm x' y' s hs0 hs1]
    exact busemann_right y' x x' (1 - s) (by linarith) (by linarith)
  linarith only [htri, hr, hl]

private lemma seg_closed_of_midpoint_closed (C : Set X) (hCcl : IsClosed C)
    (hmid : ∀ u ∈ C, ∀ v ∈ C, SquaredMidpointSpace.seg u v (1 / 2) ∈ C)
    (u : X) (hu : u ∈ C) (v : X) (hv : v ∈ C) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    SquaredMidpointSpace.seg u v s ∈ C := by
  have hdyad : ∀ (n k : ℕ), k ≤ 2 ^ n →
      SquaredMidpointSpace.seg u v ((k : ℝ) / (2 : ℝ) ^ n) ∈ C := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simpa [seg_zero] using hu
      · simpa [seg_one] using hv
    | succ n ih =>
      intro k hk
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hj : j ≤ 2 ^ n := by omega
        have hs : ((j + j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (j : ℝ) / (2 : ℝ) ^ n := by
          push_cast; rw [pow_succ]; ring
        simpa only [hs] using ih j hj
      · have hj0 : j ≤ 2 ^ n := by omega
        have hj1 : j + 1 ≤ 2 ^ n := by omega
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        let a : ℝ := (j : ℝ) / (2 : ℝ) ^ n
        let b : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (le_of_lt h2n_pos)
        have ha1 : a ≤ 1 := (div_le_one h2n_pos).mpr (by exact_mod_cast hj0)
        have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) (le_of_lt h2n_pos)
        have hb1 : b ≤ 1 := (div_le_one h2n_pos).mpr (by exact_mod_cast hj1)
        have hs_eq : ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) =
            (1 - (1 / 2 : ℝ)) * a + (1 / 2 : ℝ) * b := by
          dsimp only [a, b]; push_cast; rw [pow_succ]; field_simp [ne_of_gt h2n_pos]; ring
        rw [hs_eq, ← seg_reparam u v a b (1 / 2) ha0 ha1 hb0 hb1 (by norm_num) (by norm_num)]
        exact hmid _ (ih j hj0) _ (ih (j + 1) hj1)
  obtain ⟨hle, hmem, htend⟩ := dyadic_approx s hs0 hs1
  let seq : ℕ → ℝ := fun n => (Nat.floor (s * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
  have hwithin : Tendsto seq atTop (nhdsWithin s (Set.Icc 0 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq htend (Eventually.of_forall hmem)
  have hseg_tend : Tendsto (fun n => SquaredMidpointSpace.seg u v (seq n)) atTop
      (𝓝 (SquaredMidpointSpace.seg u v s)) :=
    ((continuousOn_seg u v).continuousWithinAt ⟨hs0, hs1⟩).tendsto.comp hwithin
  exact hCcl.mem_of_tendsto hseg_tend (Eventually.of_forall fun n =>
    hdyad n (Nat.floor (s * (2 : ℝ) ^ n)) (hle n))

end Part1

/-! ## Part 2: Unique minimizers, variance inequality, barycenters, circumcenters, projections -/

section Part2

variable {X : Type} [MetricSpace X] [SquaredMidpointSpace X]

private lemma existsUnique_minimizer_of_strong_convex
    (C : Set X) (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : ∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C)
    (V : X → ℝ) (α : ℝ) (hVcont : ContinuousOn V C) (hVnn : ∀ z ∈ C, 0 ≤ V z) (hα : 0 < α)
    (hVsc : ∀ z₁ ∈ C, ∀ z₂ ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      V (SquaredMidpointSpace.seg z₁ z₂ s) ≤
        (1 - s) * V z₁ + s * V z₂ - α * s * (1 - s) * dist z₁ z₂ ^ 2) :
    ∃! b : X, b ∈ C ∧ ∀ z ∈ C, V b + α * dist z b ^ 2 ≤ V z := by
  let m : ℝ := sInf (V '' C)
  have hVCne : (V '' C).Nonempty := hCne.image V
  have hVCbdd : BddBelow (V '' C) := ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact hVnn z hz⟩
  have hm_le : ∀ z ∈ C, m ≤ V z := fun z hz => csInf_le hVCbdd ⟨z, hz, rfl⟩
  have hex : ∀ n : ℕ, ∃ z ∈ C, V z < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : m < m + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨z, hz, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hVCne hlt
    exact ⟨z, hz, hr⟩
  choose z hzC hzV using hex
  have hCauchy : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htarget : 0 < (α / 4) * ε ^ 2 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt htarget
    refine ⟨N, fun p hp q hq => ?_⟩
    have hmid_mem : SquaredMidpointSpace.seg (z p) (z q) (1 / 2) ∈ C :=
      hCconv (z p) (hzC p) (z q) (hzC q) (1 / 2) (by norm_num) (by norm_num)
    have hmid_ge : m ≤ V (SquaredMidpointSpace.seg (z p) (z q) (1 / 2)) := hm_le _ hmid_mem
    have hmid_le := hVsc (z p) (hzC p) (z q) (hzC q) (1 / 2) (by norm_num) (by norm_num)
    have hp_inv : 1 / ((p : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hp 1)
    have hq_inv : 1 / ((q : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hq 1)
    have hVp : V (z p) < m + 1 / ((N : ℝ) + 1) := lt_of_lt_of_le (hzV p) (by linarith)
    have hVq : V (z q) < m + 1 / ((N : ℝ) + 1) := lt_of_lt_of_le (hzV q) (by linarith)
    have hsq : (α / 4) * dist (z p) (z q) ^ 2 < (α / 4) * ε ^ 2 := by
      linarith only [hmid_ge, hmid_le, hVp, hVq, hN]
    have hsq' : dist (z p) (z q) ^ 2 < ε ^ 2 := by
      have hα4 : 0 < α / 4 := by linarith
      nlinarith only [hsq, hα4]
    have hnn : 0 ≤ dist (z p) (z q) := dist_nonneg
    nlinarith only [hsq', hnn, hε]
  obtain ⟨b, hb_tend⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hbC : b ∈ C := hCcl.mem_of_tendsto hb_tend (Eventually.of_forall hzC)
  have hVb_eq : V b = m := by
    have hwithin : Tendsto z atTop (nhdsWithin b C) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hb_tend (Eventually.of_forall hzC)
    have h1 : Tendsto (fun n => V (z n)) atTop (𝓝 (V b)) :=
      (hVcont.continuousWithinAt hbC).tendsto.comp hwithin
    have h2 : Tendsto (fun n => V (z n)) atTop (𝓝 m) := by
      have hhi : Tendsto (fun n : ℕ => m + 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
        (fun n => hm_le (z n) (hzC n)) (fun n => le_of_lt (hzV n))
    exact tendsto_nhds_unique h1 h2
  have hvar : ∀ y ∈ C, V b + α * dist y b ^ 2 ≤ V y := by
    intro y hy
    have hstep : ∀ s : ℝ, 0 < s → s ≤ 1 → V b + α * (1 - s) * dist y b ^ 2 ≤ V y := by
      intro s hs0 hs1
      have hmem := hCconv b hbC y hy s (le_of_lt hs0) hs1
      have hge : V b ≤ V (SquaredMidpointSpace.seg b y s) := hVb_eq.symm ▸ hm_le _ hmem
      have hle := hVsc b hbC y hy s (le_of_lt hs0) hs1
      rw [dist_comm b y] at hle
      have hdiff : s * (V b + α * (1 - s) * dist y b ^ 2) ≤ s * V y := by
        nlinarith only [hge, hle]
      exact le_of_mul_le_mul_left hdiff hs0
    by_contra hlt
    have hlt' : V y < V b + α * dist y b ^ 2 := lt_of_not_ge hlt
    by_cases hdyb : dist y b = 0
    · have hyb : y = b := dist_eq_zero.mp hdyb
      subst hyb
      simp at hlt'
    · have hdpos : 0 < dist y b ^ 2 := sq_pos_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hdyb))
      let δ : ℝ := V b + α * dist y b ^ 2 - V y
      have hδ : 0 < δ := by dsimp only [δ]; linarith only [hlt']
      let s : ℝ := min 1 (δ / (2 * α * dist y b ^ 2))
      have hs0 : 0 < s := lt_min zero_lt_one (div_pos hδ (by positivity))
      have hs1 : s ≤ 1 := min_le_left _ _
      have hs2 : s ≤ δ / (2 * α * dist y b ^ 2) := min_le_right _ _
      have hbound : α * s * dist y b ^ 2 ≤ δ / 2 := by
        have hden : 0 < 2 * α * dist y b ^ 2 := by positivity
        have hmul := (le_div_iff₀ hden).mp hs2
        linarith only [hmul]
      have hst := hstep s hs0 hs1
      have hrew : V b + α * (1 - s) * dist y b ^ 2 = V b + α * dist y b ^ 2 - α * s * dist y b ^ 2 := by
        ring
      dsimp only [δ] at hbound hδ
      linarith only [hst, hrew, hbound, hδ]
  refine ⟨b, ⟨hbC, hvar⟩, ?_⟩
  rintro b' ⟨hb'C, hvar'⟩
  have h1 := hvar b' hb'C
  have h2 := hvar' b hbC
  rw [dist_comm b b'] at h2
  have hsq0 : dist b' b ^ 2 ≤ 0 := by nlinarith only [h1, h2, hα]
  have hd0 : dist b' b = 0 := by nlinarith [sq_nonneg (dist b' b), dist_nonneg (x := b') (y := b)]
  exact dist_eq_zero.mp hd0

private lemma existsUnique_barycenter
    (C : Set X) (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : ∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C)
    {ι : Type} [Fintype ι] (p : ι → ℝ) (y : ι → X)
    (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) :
    ∃! b : X, b ∈ C ∧ ∀ z ∈ C,
      (∑ i, p i * dist b (y i) ^ 2) + dist z b ^ 2 ≤ ∑ i, p i * dist z (y i) ^ 2 := by
  let V : X → ℝ := fun z => ∑ i, p i * dist z (y i) ^ 2
  have hVcont : ContinuousOn V C := by
    refine Continuous.continuousOn ?_
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul ((continuous_id.dist continuous_const).pow 2)
  have hVnn : ∀ z ∈ C, 0 ≤ V z := fun z _ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hVsc : ∀ z₁ ∈ C, ∀ z₂ ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      V (SquaredMidpointSpace.seg z₁ z₂ s) ≤
        (1 - s) * V z₁ + s * V z₂ - 1 * s * (1 - s) * dist z₁ z₂ ^ 2 := by
    intro z₁ _ z₂ _ s hs0 hs1
    dsimp only [V]
    have hterm : ∀ i : ι,
        p i * dist (SquaredMidpointSpace.seg z₁ z₂ s) (y i) ^ 2 ≤
          p i * ((1 - s) * dist z₁ (y i) ^ 2 + s * dist z₂ (y i) ^ 2 -
            s * (1 - s) * dist z₁ z₂ ^ 2) := by
      intro i
      refine mul_le_mul_of_nonneg_left ?_ (hp i)
      have hsc := strong_convex z₁ z₂ (y i) s hs0 hs1
      simpa only [dist_comm (y i)] using hsc
    calc ∑ i, p i * dist (SquaredMidpointSpace.seg z₁ z₂ s) (y i) ^ 2
        ≤ ∑ i, p i * ((1 - s) * dist z₁ (y i) ^ 2 + s * dist z₂ (y i) ^ 2 -
            s * (1 - s) * dist z₁ z₂ ^ 2) := Finset.sum_le_sum fun i _ => hterm i
      _ = (1 - s) * (∑ i, p i * dist z₁ (y i) ^ 2) + s * (∑ i, p i * dist z₂ (y i) ^ 2) -
            (∑ i, p i) * (s * (1 - s) * dist z₁ z₂ ^ 2) := by
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.mul_sum, Finset.sum_mul]
          congr 1; congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
      _ = (1 - s) * (∑ i, p i * dist z₁ (y i) ^ 2) + s * (∑ i, p i * dist z₂ (y i) ^ 2) -
            1 * s * (1 - s) * dist z₁ z₂ ^ 2 := by rw [hpsum]; ring
  simpa only [V, one_mul] using
    existsUnique_minimizer_of_strong_convex C hCne hCcl hCconv V 1 hVcont hVnn zero_lt_one hVsc

omit [SquaredMidpointSpace X] in
private lemma circum_bddAbove (S : Set X) (hSbd : Bornology.IsBounded S) (z : X) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ S, dist z y ≤ R := by
  obtain ⟨R, hR⟩ := hSbd.subset_closedBall z
  refine ⟨max R 0, le_max_right _ _, fun y hy => ?_⟩
  have hy' : y ∈ Metric.closedBall z R := hR hy
  rw [Metric.mem_closedBall, dist_comm] at hy'
  exact le_trans hy' (le_max_left _ _)

private lemma existsUnique_circumcenter
    (C : Set X) (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : ∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C)
    (S : Set X) (hSne : S.Nonempty) (hSbd : Bornology.IsBounded S) :
    ∃! b : X, b ∈ C ∧ ∀ z ∈ C,
      sSup ((fun y => dist b y ^ 2) '' S) + dist z b ^ 2 ≤
        sSup ((fun y => dist z y ^ 2) '' S) := by
  let V : X → ℝ := fun z => sSup ((fun y => dist z y ^ 2) '' S)
  have hBdd : ∀ z : X, BddAbove ((fun y => dist z y ^ 2) '' S) := by
    intro z
    obtain ⟨R, hR0, hR⟩ := circum_bddAbove S hSbd z
    refine ⟨R ^ 2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact pow_le_pow_left₀ dist_nonneg (hR y hy) 2
  have hVcont : ContinuousOn V C := by
    refine Continuous.continuousOn ?_
    rw [Metric.continuous_iff]
    intro z₀ ε hε
    obtain ⟨R, hR0, hR⟩ := circum_bddAbove S hSbd z₀
    let δ : ℝ := min 1 (ε / (2 * R + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
    refine ⟨δ, hδ, fun z hzz₀ => ?_⟩
    have hzz₀_lt1 : dist z z₀ < 1 := lt_of_lt_of_le hzz₀ (min_le_left _ _)
    have hstep : ∀ y ∈ S, |dist z y ^ 2 - dist z₀ y ^ 2| ≤ (2 * R + 1) * dist z z₀ := by
      intro y hy
      have hy0 : dist z₀ y ≤ R := hR y hy
      have hy1 : dist z y ≤ R + 1 := by
        have := dist_triangle z z₀ y
        linarith only [this, hy0, hzz₀_lt1]
      have hdiff : |dist z y - dist z₀ y| ≤ dist z z₀ := abs_dist_sub_le z z₀ y
      have hsum_nn : 0 ≤ dist z y + dist z₀ y := add_nonneg dist_nonneg dist_nonneg
      have hsum_le : dist z y + dist z₀ y ≤ 2 * R + 1 := by linarith only [hy0, hy1]
      calc |dist z y ^ 2 - dist z₀ y ^ 2|
          = |(dist z y - dist z₀ y) * (dist z y + dist z₀ y)| := by congr 1; ring
        _ = |dist z y - dist z₀ y| * (dist z y + dist z₀ y) := by
            rw [abs_mul, abs_of_nonneg hsum_nn]
        _ ≤ dist z z₀ * (2 * R + 1) :=
            mul_le_mul hdiff hsum_le hsum_nn dist_nonneg
        _ = (2 * R + 1) * dist z z₀ := mul_comm _ _
    have hle1 : V z ≤ V z₀ + (2 * R + 1) * dist z z₀ := by
      refine csSup_le (hSne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 := (abs_le.mp (hstep y hy)).2
      have h2 : dist z₀ y ^ 2 ≤ V z₀ := le_csSup (hBdd z₀) ⟨y, hy, rfl⟩
      linarith only [h1, h2]
    have hle2 : V z₀ ≤ V z + (2 * R + 1) * dist z z₀ := by
      refine csSup_le (hSne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 := (abs_le.mp (hstep y hy)).1
      have h2 : dist z y ^ 2 ≤ V z := le_csSup (hBdd z) ⟨y, hy, rfl⟩
      linarith only [h1, h2]
    rw [Real.dist_eq]
    have habs : |V z - V z₀| ≤ (2 * R + 1) * dist z z₀ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzz₀_lt2 : dist z z₀ < ε / (2 * R + 2) := lt_of_lt_of_le hzz₀ (min_le_right _ _)
    have hmul : (2 * R + 2) * dist z z₀ < ε := by
      have hpos : 0 < 2 * R + 2 := by linarith
      have := (lt_div_iff₀ hpos).mp hzz₀_lt2
      linarith
    have hd_nn : 0 ≤ dist z z₀ := dist_nonneg
    linarith only [habs, hmul, hd_nn]
  have hVnn : ∀ z ∈ C, 0 ≤ V z := by
    intro z _
    obtain ⟨y₀, hy₀⟩ := hSne
    exact le_trans (sq_nonneg _) (le_csSup (hBdd z) ⟨y₀, hy₀, rfl⟩)
  have hVsc : ∀ z₁ ∈ C, ∀ z₂ ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      V (SquaredMidpointSpace.seg z₁ z₂ s) ≤
        (1 - s) * V z₁ + s * V z₂ - 1 * s * (1 - s) * dist z₁ z₂ ^ 2 := by
    intro z₁ _ z₂ _ s hs0 hs1
    refine csSup_le (hSne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hsc := strong_convex z₁ z₂ y s hs0 hs1
    rw [dist_comm y, dist_comm y z₁, dist_comm y z₂] at hsc
    have h1 : dist z₁ y ^ 2 ≤ V z₁ := le_csSup (hBdd z₁) ⟨y, hy, rfl⟩
    have h2 : dist z₂ y ^ 2 ≤ V z₂ := le_csSup (hBdd z₂) ⟨y, hy, rfl⟩
    nlinarith only [hsc, h1, h2, hs0, hs1]
  simpa only [V, one_mul] using
    existsUnique_minimizer_of_strong_convex C hCne hCcl hCconv V 1 hVcont hVnn zero_lt_one hVsc

private lemma existsUnique_proj
    (C : Set X) (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : ∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → SquaredMidpointSpace.seg u v s ∈ C)
    (x : X) :
    ∃! b : X, b ∈ C ∧ ∀ c ∈ C, dist x b ^ 2 + dist b c ^ 2 ≤ dist x c ^ 2 := by
  let V : X → ℝ := fun z => dist x z ^ 2
  have hVcont : ContinuousOn V C :=
    ((continuous_const.dist continuous_id).pow 2).continuousOn
  have hVnn : ∀ z ∈ C, 0 ≤ V z := fun _ _ => sq_nonneg _
  have hVsc : ∀ z₁ ∈ C, ∀ z₂ ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      V (SquaredMidpointSpace.seg z₁ z₂ s) ≤
        (1 - s) * V z₁ + s * V z₂ - 1 * s * (1 - s) * dist z₁ z₂ ^ 2 := by
    intro z₁ _ z₂ _ s hs0 hs1
    simpa only [V, one_mul] using strong_convex z₁ z₂ x s hs0 hs1
  obtain ⟨b, ⟨hbC, hvar⟩, huniq⟩ :=
    existsUnique_minimizer_of_strong_convex C hCne hCcl hCconv V 1 hVcont hVnn zero_lt_one hVsc
  refine ⟨b, ⟨hbC, fun c hc => ?_⟩, fun b' ⟨hb'C, hvar'⟩ => huniq b' ⟨hb'C, fun z hz => ?_⟩⟩
  · simpa only [V, one_mul, dist_comm c b] using hvar c hc
  · simpa only [V, one_mul, dist_comm z b'] using hvar' z hz

end Part2

/-! ## Part 3: Directional pairing `dirPairing` -/

section Part3

variable {X : Type} [MetricSpace X] [SquaredMidpointSpace X]

private def dirQuot (o x y : X) (s : ℝ) : ℝ :=
  (dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
    dist x (SquaredMidpointSpace.seg o y s) ^ 2) / (2 * s)

private lemma dirPairing_convex (o x y : X) (a b t : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let f : ℝ → ℝ :=
      fun s => dist x (SquaredMidpointSpace.seg o y s) ^ 2 - s ^ 2 * dist o y ^ 2
    f ((1 - t) * a + t * b) ≤ (1 - t) * f a + t * f b := by
  intro f
  dsimp only [f]
  have hreparam : SquaredMidpointSpace.seg o y ((1 - t) * a + t * b) =
      SquaredMidpointSpace.seg (SquaredMidpointSpace.seg o y a)
        (SquaredMidpointSpace.seg o y b) t :=
    (seg_reparam o y a b t ha0 ha1 hb0 hb1 ht0 ht1).symm
  have hdist : dist (SquaredMidpointSpace.seg o y a) (SquaredMidpointSpace.seg o y b) ^ 2 =
      (b - a) ^ 2 * dist o y ^ 2 := by
    rw [dist_seg_seg o y a b ha0 ha1 hb0 hb1, mul_pow, sq_abs]
  have hsc := strong_convex (SquaredMidpointSpace.seg o y a)
    (SquaredMidpointSpace.seg o y b) x t ht0 ht1
  rw [← hreparam, hdist] at hsc
  have halg : ((1 - t) * a + t * b) ^ 2 * dist o y ^ 2 =
      (1 - t) * (a ^ 2 * dist o y ^ 2) + t * (b ^ 2 * dist o y ^ 2) -
        t * (1 - t) * ((b - a) ^ 2 * dist o y ^ 2) := by ring
  linarith only [hsc, halg]

private lemma dirPairing_quot_antitone (o x y : X) (s₁ s₂ : ℝ)
    (hs₁ : 0 < s₁) (hs12 : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    dirQuot o x y s₂ ≤ dirQuot o x y s₁ := by
  have hs₂_pos : 0 < s₂ := lt_of_lt_of_le hs₁ hs12
  let t : ℝ := s₁ / s₂
  have ht0 : 0 ≤ t := div_nonneg (le_of_lt hs₁) (le_of_lt hs₂_pos)
  have ht1 : t ≤ 1 := (div_le_one hs₂_pos).mpr hs12
  have hconv := dirPairing_convex o x y 0 s₂ t le_rfl zero_le_one (le_of_lt hs₂_pos) hs₂ ht0 ht1
  have htm : (1 - t) * 0 + t * s₂ = s₁ := by
    dsimp only [t]
    field_simp [ne_of_gt hs₂_pos]
    ring
  have hf0 : dist x (SquaredMidpointSpace.seg o y 0) ^ 2 - 0 ^ 2 * dist o y ^ 2 = dist o x ^ 2 := by
    rw [seg_zero, dist_comm]; ring
  dsimp only at hconv
  rw [htm, hf0] at hconv
  dsimp only [dirQuot]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hmul : s₂ * (dist x (SquaredMidpointSpace.seg o y s₁) ^ 2 - s₁ ^ 2 * dist o y ^ 2) ≤
      (s₂ - s₁) * dist o x ^ 2 +
        s₁ * (dist x (SquaredMidpointSpace.seg o y s₂) ^ 2 - s₂ ^ 2 * dist o y ^ 2) := by
    have hmul' := mul_le_mul_of_nonneg_left hconv (le_of_lt hs₂_pos)
    have hrew : s₂ * ((1 - t) * dist o x ^ 2 +
        t * (dist x (SquaredMidpointSpace.seg o y s₂) ^ 2 - s₂ ^ 2 * dist o y ^ 2)) =
        (s₂ - s₁) * dist o x ^ 2 +
          s₁ * (dist x (SquaredMidpointSpace.seg o y s₂) ^ 2 - s₂ ^ 2 * dist o y ^ 2) := by
      dsimp only [t]
      field_simp [ne_of_gt hs₂_pos]
    linarith only [hmul', hrew]
  nlinarith only [hmul]

private lemma dirPairing_quot_le (o x y : X) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    dirQuot o x y s ≤ dist o x * dist o y := by
  have hseg : dist o (SquaredMidpointSpace.seg o y s) = s * dist o y :=
    SquaredMidpointSpace.seg_dist_left o y s (le_of_lt hs0) hs1
  have htri1 : dist o x - s * dist o y ≤ dist x (SquaredMidpointSpace.seg o y s) := by
    have := dist_triangle o (SquaredMidpointSpace.seg o y s) x
    rw [dist_comm (SquaredMidpointSpace.seg o y s) x] at this
    linarith only [this, hseg]
  have htri2 : -(dist o x - s * dist o y) ≤ dist x (SquaredMidpointSpace.seg o y s) := by
    have := dist_triangle o x (SquaredMidpointSpace.seg o y s)
    linarith only [this, hseg]
  have habs : |dist o x - s * dist o y| ≤ dist x (SquaredMidpointSpace.seg o y s) :=
    abs_le.mpr ⟨by linarith only [htri2], htri1⟩
  have hsq : (dist o x - s * dist o y) ^ 2 ≤ dist x (SquaredMidpointSpace.seg o y s) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs] at h1
  dsimp only [dirQuot]
  rw [div_le_iff₀ (by linarith)]
  nlinarith only [hsq]

private lemma dirPairing_set_nonempty (o x y : X) :
    ({ r : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ r = dirQuot o x y s }).Nonempty :=
  ⟨dirQuot o x y 1, 1, zero_lt_one, le_rfl, rfl⟩

private lemma dirPairing_set_bddAbove (o x y : X) :
    BddAbove { r : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ r = dirQuot o x y s } := by
  refine ⟨dist o x * dist o y, ?_⟩
  rintro _ ⟨s, hs0, hs1, rfl⟩
  exact dirPairing_quot_le o x y s hs0 hs1

private lemma dirPairing_tendsto (o x y : X) :
    Tendsto (dirQuot o x y) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (dirPairing o x y)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hne := dirPairing_set_nonempty o x y
  have hbdd := dirPairing_set_bddAbove o x y
  have hdef : dirPairing o x y =
      sSup { r : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ r = dirQuot o x y s } := rfl
  have hlt : dirPairing o x y - ε <
      sSup { r : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ r = dirQuot o x y s } := by
    rw [← hdef]; linarith
  obtain ⟨_, ⟨s₀, hs₀0, hs₀1, rfl⟩, hqs₀⟩ := exists_lt_of_lt_csSup hne hlt
  refine ⟨s₀, hs₀0, fun s hs_pos hs_dist => ?_⟩
  have hs0 : 0 < s := hs_pos
  have hs_lt : s < s₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hs_dist
    exact hs_dist
  have hs1 : s ≤ 1 := le_trans (le_of_lt hs_lt) hs₀1
  have hge : dirQuot o x y s₀ ≤ dirQuot o x y s :=
    dirPairing_quot_antitone o x y s s₀ hs0 (le_of_lt hs_lt) hs₀1
  have hle : dirQuot o x y s ≤ dirPairing o x y :=
    le_csSup hbdd ⟨s, hs0, hs1, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hqs₀, hge, hle, hε]

private lemma dirPairing_ge_one (o x y : X) :
    (1 / 2) * (dist o x ^ 2 + dist o y ^ 2 - dist x y ^ 2) ≤ dirPairing o x y := by
  have hq1 : dirQuot o x y 1 = (1 / 2) * (dist o x ^ 2 + dist o y ^ 2 - dist x y ^ 2) := by
    dsimp only [dirQuot]
    rw [seg_one]
    ring
  rw [← hq1]
  exact le_csSup (dirPairing_set_bddAbove o x y) ⟨1, zero_lt_one, le_rfl, rfl⟩

private lemma dirPairing_le_mul (o x y : X) :
    dirPairing o x y ≤ dist o x * dist o y :=
  csSup_le (dirPairing_set_nonempty o x y) (by
    rintro _ ⟨s, hs0, hs1, rfl⟩
    exact dirPairing_quot_le o x y s hs0 hs1)

private lemma dirPairing_self (o x : X) : dirPairing o x x = dist o x ^ 2 := by
  have hconst : ∀ s : ℝ, 0 < s → s ≤ 1 → dirQuot o x x s = dist o x ^ 2 := by
    intro s hs0 hs1
    dsimp only [dirQuot]
    have hd : dist x (SquaredMidpointSpace.seg o x s) = (1 - s) * dist o x := by
      rw [dist_comm]
      exact SquaredMidpointSpace.seg_dist_right o x s (le_of_lt hs0) hs1
    rw [hd]
    field_simp [ne_of_gt hs0]
    ring
  apply le_antisymm
  · refine csSup_le (dirPairing_set_nonempty o x x) ?_
    rintro _ ⟨s, hs0, hs1, rfl⟩
    exact le_of_eq (hconst s hs0 hs1)
  · rw [← hconst 1 zero_lt_one le_rfl]
    exact le_csSup (dirPairing_set_bddAbove o x x) ⟨1, zero_lt_one, le_rfl, rfl⟩

private lemma dirPairing_dist_sq_ge (o x y : X) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    dist o x ^ 2 - 2 * ρ * dirPairing o x y + ρ ^ 2 * dist o y ^ 2 ≤
      dist x (SquaredMidpointSpace.seg o y ρ) ^ 2 := by
  by_cases hρ : ρ = 0
  · subst hρ
    rw [seg_zero, dist_comm]
    ring_nf
    exact le_rfl
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ)
    have hle : dirQuot o x y ρ ≤ dirPairing o x y :=
      le_csSup (dirPairing_set_bddAbove o x y) ⟨ρ, hρ_pos, hρ1, rfl⟩
    dsimp only [dirQuot] at hle
    have hmul := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ρ)).mp hle
    linarith only [hmul]

end Part3

/-! ## Part 4a: Finite weighted `ℓ₂`-products -/

section Part4a

private def l2Dist {ι : Type} [Fintype ι] (w : ι → ℝ)
    {X : ι → Type} [∀ i, MetricSpace (X i)] (f g : ∀ i, X i) : ℝ :=
  Real.sqrt (∑ i, w i * dist (f i) (g i) ^ 2)

private lemma l2Dist_sum_nonneg {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    {X : ι → Type} [∀ i, MetricSpace (X i)] (f g : ∀ i, X i) :
    0 ≤ ∑ i, w i * dist (f i) (g i) ^ 2 :=
  Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hw i)) (sq_nonneg _)

private lemma l2Dist_sq {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    {X : ι → Type} [∀ i, MetricSpace (X i)] (f g : ∀ i, X i) :
    l2Dist w f g ^ 2 = ∑ i, w i * dist (f i) (g i) ^ 2 :=
  Real.sq_sqrt (l2Dist_sum_nonneg w hw f g)

private lemma l2Dist_triangle {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    {X : ι → Type} [∀ i, MetricSpace (X i)] (f g h : ∀ i, X i) :
    l2Dist w f h ≤ l2Dist w f g + l2Dist w g h := by
  have hnn1 : 0 ≤ l2Dist w f h := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ l2Dist w f g + l2Dist w g h :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcs_sq :
      (∑ i, (Real.sqrt (w i) * dist (f i) (g i)) * (Real.sqrt (w i) * dist (g i) (h i))) ^ 2 ≤
      (∑ i, (Real.sqrt (w i) * dist (f i) (g i)) ^ 2) *
        (∑ i, (Real.sqrt (w i) * dist (g i) (h i)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (w i) * dist (f i) (g i))
      (fun i => Real.sqrt (w i) * dist (g i) (h i))
  have hlhs_rew :
      ∑ i, (Real.sqrt (w i) * dist (f i) (g i)) * (Real.sqrt (w i) * dist (g i) (h i)) =
      ∑ i, w i * (dist (f i) (g i) * dist (g i) (h i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (le_of_lt (hw i))
    calc (Real.sqrt (w i) * dist (f i) (g i)) * (Real.sqrt (w i) * dist (g i) (h i))
        = (Real.sqrt (w i) * Real.sqrt (w i)) * (dist (f i) (g i) * dist (g i) (h i)) := by ring
      _ = w i * (dist (f i) (g i) * dist (g i) (h i)) := by rw [hsq]
  have hrhs1 : ∑ i, (Real.sqrt (w i) * dist (f i) (g i)) ^ 2 = l2Dist w f g ^ 2 := by
    rw [l2Dist_sq w hw f g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hw i))]
  have hrhs2 : ∑ i, (Real.sqrt (w i) * dist (g i) (h i)) ^ 2 = l2Dist w g h ^ 2 := by
    rw [l2Dist_sq w hw g h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hw i))]
  have hcs : ∑ i, w i * (dist (f i) (g i) * dist (g i) (h i)) ≤ l2Dist w f g * l2Dist w g h := by
    rw [hlhs_rew, hrhs1, hrhs2] at hcs_sq
    have hnn_a : 0 ≤ ∑ i, w i * (dist (f i) (g i) * dist (g i) (h i)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hw i)) (mul_nonneg dist_nonneg dist_nonneg)
    have hnn_b : 0 ≤ l2Dist w f g * l2Dist w g h :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith only [hcs_sq, hnn_a, hnn_b]
  have hsum_le : l2Dist w f h ^ 2 ≤ (l2Dist w f g + l2Dist w g h) ^ 2 := by
    rw [l2Dist_sq w hw f h]
    have hpt : ∀ i : ι, w i * dist (f i) (h i) ^ 2 ≤
        w i * dist (f i) (g i) ^ 2 + w i * dist (g i) (h i) ^ 2 +
          2 * (w i * (dist (f i) (g i) * dist (g i) (h i))) := by
      intro i
      have ht := dist_triangle (f i) (g i) (h i)
      have hsq : dist (f i) (h i) ^ 2 ≤ (dist (f i) (g i) + dist (g i) (h i)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg ht 2
      have hwi : 0 ≤ w i := le_of_lt (hw i)
      nlinarith only [hsq, hwi]
    calc ∑ i, w i * dist (f i) (h i) ^ 2
        ≤ ∑ i, (w i * dist (f i) (g i) ^ 2 + w i * dist (g i) (h i) ^ 2 +
            2 * (w i * (dist (f i) (g i) * dist (g i) (h i)))) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (∑ i, w i * dist (f i) (g i) ^ 2) + (∑ i, w i * dist (g i) (h i) ^ 2) +
            2 * (∑ i, w i * (dist (f i) (g i) * dist (g i) (h i))) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = l2Dist w f g ^ 2 + l2Dist w g h ^ 2 +
            2 * (∑ i, w i * (dist (f i) (g i) * dist (g i) (h i))) := by
          rw [← l2Dist_sq w hw f g, ← l2Dist_sq w hw g h]
      _ ≤ l2Dist w f g ^ 2 + l2Dist w g h ^ 2 + 2 * (l2Dist w f g * l2Dist w g h) := by
          linarith only [hcs]
      _ = (l2Dist w f g + l2Dist w g h) ^ 2 := by ring
  nlinarith only [hsum_le, hnn1, hnn2]

@[instance_reducible]
private def l2MetricSpace {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (X : ι → Type) [∀ i, MetricSpace (X i)] : MetricSpace (∀ i, X i) where
  dist := l2Dist w
  dist_self f := by
    simp [l2Dist]
  dist_comm f g := by
    dsimp only [l2Dist]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [dist_comm]
  dist_triangle := l2Dist_triangle w hw
  eq_of_dist_eq_zero := by
    intro f g h0
    have hsum0 : ∑ i, w i * dist (f i) (g i) ^ 2 = 0 := by
      have := l2Dist_sq w hw f g
      rw [h0, zero_pow two_ne_zero] at this
      exact this.symm
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (le_of_lt (hw i)) (sq_nonneg _))).mp hsum0
    funext i
    have hi := hall i (Finset.mem_univ i)
    have hd0 : dist (f i) (g i) ^ 2 = 0 :=
      (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hw i))
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hd0)

private lemma l2CompleteSpace {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (X : ι → Type) [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)] :
    @CompleteSpace (∀ i, X i) (l2MetricSpace w hw X).toUniformSpace := by
  let instM : MetricSpace (∀ i, X i) := l2MetricSpace w hw X
  refine @Metric.complete_of_cauchySeq_tendsto (∀ i, X i) instM.toPseudoMetricSpace ?_
  intro u hu
  have hu_eps : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, l2Dist w (u m) (u n) < ε :=
    (@Metric.cauchySeq_iff (∀ i, X i) ℕ instM.toPseudoMetricSpace _ _ u).mp hu
  have hcoord_cauchy : ∀ i : ι, CauchySeq (fun n => u n i) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsw : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (hw i)
    obtain ⟨N, hN⟩ := hu_eps (Real.sqrt (w i) * ε) (mul_pos hsw hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hlt := hN m hm n hn
    have hle : w i * dist (u m i) (u n i) ^ 2 ≤ l2Dist w (u m) (u n) ^ 2 := by
      rw [l2Dist_sq w hw]
      exact Finset.single_le_sum (f := fun j => w j * dist (u m j) (u n j) ^ 2)
        (fun j _ => mul_nonneg (le_of_lt (hw j)) (sq_nonneg _)) (Finset.mem_univ i)
    have hlt_sq : l2Dist w (u m) (u n) ^ 2 < (Real.sqrt (w i) * ε) ^ 2 :=
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
    have hwi_eq : (Real.sqrt (w i) * ε) ^ 2 = w i * ε ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hw i))]
    have hsq : dist (u m i) (u n i) ^ 2 < ε ^ 2 := by
      have hwi := hw i
      nlinarith only [hle, hlt_sq, hwi_eq, hwi]
    have hnn : 0 ≤ dist (u m i) (u n i) := dist_nonneg
    nlinarith only [hsq, hnn, hε]
  have hex : ∀ i : ι, ∃ L : X i, Tendsto (fun n => u n i) atTop (𝓝 L) := fun i =>
    cauchySeq_tendsto_of_complete (hcoord_cauchy i)
  choose L hL using hex
  refine ⟨L, ?_⟩
  rw [@tendsto_iff_dist_tendsto_zero _ _ instM.toPseudoMetricSpace]
  have hsum_tend : Tendsto (fun n => ∑ i, w i * dist (u n i) (L i) ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : ι, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    have hd : Tendsto (fun n => dist (u n i) (L i)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (hL i)
    have hsq : Tendsto (fun n => dist (u n i) (L i) ^ 2) atTop (𝓝 (0 ^ 2)) := hd.pow 2
    simpa using (tendsto_const_nhds (x := w i)).mul hsq
  have hsqrt : Tendsto (fun n => l2Dist w (u n) L) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsum_tend
  change Tendsto (fun n => l2Dist w (u n) L) atTop (𝓝 0)
  simpa only [Real.sqrt_zero] using hsqrt

private lemma weighted_l2_product (ι : Type) [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (X : ι → Type) [∀ i, MetricSpace (X i)] [∀ i, SquaredMidpointSpace (X i)] :
    ∃ (instM : MetricSpace (∀ i, X i)) (instS : @SquaredMidpointSpace (∀ i, X i) instM),
      (∀ f g : ∀ i, X i,
        @dist _ instM.toDist f g ^ 2 = ∑ i, w i * dist (f i) (g i) ^ 2) ∧
      (∀ (f g : ∀ i, X i) (s : ℝ) (i : ι),
        @SquaredMidpointSpace.seg _ instM instS f g s i =
          SquaredMidpointSpace.seg (f i) (g i) s) ∧
      (∀ {κ : Type} [Fintype κ] (p : κ → ℝ) (y : κ → ∀ i, X i) (b : ∀ i, X i),
        (∀ k, 0 ≤ p k) → (∑ k, p k = 1) →
        (∀ i, ∀ z : X i,
          (∑ k, p k * dist (b i) (y k i) ^ 2) + dist z (b i) ^ 2 ≤
            ∑ k, p k * dist z (y k i) ^ 2) →
        ∀ g : ∀ i, X i,
          (∑ k, p k * @dist _ instM.toDist b (y k) ^ 2) + @dist _ instM.toDist g b ^ 2 ≤
            ∑ k, p k * @dist _ instM.toDist g (y k) ^ 2) := by
  let instM : MetricSpace (∀ i, X i) := l2MetricSpace w hw X
  let instS : @SquaredMidpointSpace (∀ i, X i) instM :=
    { complete := l2CompleteSpace w hw X
      seg := fun f g s i => SquaredMidpointSpace.seg (f i) (g i) s
      seg_dist_left := fun f g t ht0 ht1 => by
        change l2Dist w f (fun i => SquaredMidpointSpace.seg (f i) (g i) t) = t * l2Dist w f g
        have hsq : l2Dist w f (fun i => SquaredMidpointSpace.seg (f i) (g i) t) ^ 2 =
            (t * l2Dist w f g) ^ 2 := by
          rw [l2Dist_sq w hw, mul_pow, l2Dist_sq w hw, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [SquaredMidpointSpace.seg_dist_left (f i) (g i) t ht0 ht1]
          ring
        have hnn1 : 0 ≤ l2Dist w f (fun i => SquaredMidpointSpace.seg (f i) (g i) t) :=
          Real.sqrt_nonneg _
        have hnn2 : 0 ≤ t * l2Dist w f g := mul_nonneg ht0 (Real.sqrt_nonneg _)
        nlinarith only [hsq, hnn1, hnn2]
      seg_dist_right := fun f g t ht0 ht1 => by
        change l2Dist w (fun i => SquaredMidpointSpace.seg (f i) (g i) t) g =
          (1 - t) * l2Dist w f g
        have hsq : l2Dist w (fun i => SquaredMidpointSpace.seg (f i) (g i) t) g ^ 2 =
            ((1 - t) * l2Dist w f g) ^ 2 := by
          rw [l2Dist_sq w hw, mul_pow, l2Dist_sq w hw, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [SquaredMidpointSpace.seg_dist_right (f i) (g i) t ht0 ht1]
          ring
        have hnn1 : 0 ≤ l2Dist w (fun i => SquaredMidpointSpace.seg (f i) (g i) t) g :=
          Real.sqrt_nonneg _
        have hnn2 : 0 ≤ (1 - t) * l2Dist w f g :=
          mul_nonneg (sub_nonneg.mpr ht1) (Real.sqrt_nonneg _)
        nlinarith only [hsq, hnn1, hnn2]
      squared_midpoint := fun f g h => by
        change l2Dist w h (fun i => SquaredMidpointSpace.seg (f i) (g i) (1 / 2)) ^ 2 ≤
          (1 / 2) * l2Dist w h f ^ 2 + (1 / 2) * l2Dist w h g ^ 2 - (1 / 4) * l2Dist w f g ^ 2
        rw [l2Dist_sq w hw, l2Dist_sq w hw, l2Dist_sq w hw, l2Dist_sq w hw]
        calc ∑ i, w i * dist (h i) (SquaredMidpointSpace.seg (f i) (g i) (1 / 2)) ^ 2
            ≤ ∑ i, w i * ((1 / 2) * dist (h i) (f i) ^ 2 + (1 / 2) * dist (h i) (g i) ^ 2 -
                (1 / 4) * dist (f i) (g i) ^ 2) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
                (SquaredMidpointSpace.squared_midpoint (f i) (g i) (h i)) (le_of_lt (hw i))
          _ = (1 / 2) * (∑ i, w i * dist (h i) (f i) ^ 2) +
                (1 / 2) * (∑ i, w i * dist (h i) (g i) ^ 2) -
                (1 / 4) * (∑ i, w i * dist (f i) (g i) ^ 2) := by
              simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                Finset.mul_sum]
              congr 1
              · congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
              · refine Finset.sum_congr rfl fun i _ => by ring }
  refine ⟨instM, instS, fun f g => l2Dist_sq w hw f g, fun _ _ _ _ => rfl, ?_⟩
  intro κ _ p y b _ _ hb g
  have hrew : ∀ (f₁ : ∀ i, X i),
      (∑ k, p k * @dist _ instM.toDist f₁ (y k) ^ 2) =
      ∑ i, w i * (∑ k, p k * dist (f₁ i) (y k i) ^ 2) := by
    intro f₁
    calc ∑ k, p k * @dist _ instM.toDist f₁ (y k) ^ 2
        = ∑ k, p k * (∑ i, w i * dist (f₁ i) (y k i) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => by rw [show @dist _ instM.toDist f₁ (y k) ^ 2 =
            ∑ i, w i * dist (f₁ i) (y k i) ^ 2 from l2Dist_sq w hw f₁ (y k)]
      _ = ∑ k, ∑ i, p k * (w i * dist (f₁ i) (y k i) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => Finset.mul_sum ..
      _ = ∑ i, ∑ k, p k * (w i * dist (f₁ i) (y k i) ^ 2) := Finset.sum_comm
      _ = ∑ i, w i * (∑ k, p k * dist (f₁ i) (y k i) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrew b, hrew g, show @dist _ instM.toDist g b ^ 2 = ∑ i, w i * dist (g i) (b i) ^ 2 from
    l2Dist_sq w hw g b, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hb i (g i)) (le_of_lt (hw i))

end Part4a

/-! ## Part 4b: Pointed ultralimits -/

section Part4b

private structure UltraSeq (X : ℕ → Type) [∀ n, MetricSpace (X n)] (p : ∀ n, X n) where
  seq : ∀ n, X n
  bdd : ∃ M : ℝ, ∀ n, dist (seq n) (p n) ≤ M

private lemma ultra_exists_dist {X : ℕ → Type} [∀ n, MetricSpace (X n)]
    {p : ∀ n, X n} (u : Ultrafilter ℕ) (x y : UltraSeq X p) :
    ∃ L : ℝ, Tendsto (fun n => dist (x.seq n) (y.seq n)) u (𝓝 L) := by
  obtain ⟨Mx, hMx⟩ := x.bdd
  obtain ⟨My, hMy⟩ := y.bdd
  let f : ℕ → ℝ := fun n => dist (x.seq n) (y.seq n)
  have hmem : ∀ n : ℕ, f n ∈ Set.Icc (0 : ℝ) (Mx + My) := by
    intro n
    refine ⟨dist_nonneg, ?_⟩
    have htri := dist_triangle (x.seq n) (p n) (y.seq n)
    rw [dist_comm (p n) (y.seq n)] at htri
    linarith only [htri, hMx n, hMy n]
  have hle : ((u.map f : Ultrafilter ℝ) : Filter ℝ) ≤ Filter.principal (Set.Icc 0 (Mx + My)) := by
    rw [Filter.le_principal_iff]
    exact Filter.mem_map.mpr (Eventually.of_forall hmem)
  obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map f) hle
  exact ⟨L, hL⟩

private def ultraDist {X : ℕ → Type} [∀ n, MetricSpace (X n)]
    {p : ∀ n, X n} (u : Ultrafilter ℕ) (x y : UltraSeq X p) : ℝ :=
  Classical.choose (ultra_exists_dist u x y)

private lemma ultraDist_tendsto {X : ℕ → Type} [∀ n, MetricSpace (X n)]
    {p : ∀ n, X n} (u : Ultrafilter ℕ) (x y : UltraSeq X p) :
    Tendsto (fun n => dist (x.seq n) (y.seq n)) u (𝓝 (ultraDist u x y)) :=
  Classical.choose_spec (ultra_exists_dist u x y)

@[instance_reducible]
private def ultraPseudoMetricSpace (X : ℕ → Type) [∀ n, MetricSpace (X n)]
    (p : ∀ n, X n) (u : Ultrafilter ℕ) : PseudoMetricSpace (UltraSeq X p) where
  dist := ultraDist u
  dist_self x := by
    have h1 := ultraDist_tendsto u x x
    have h2 : Tendsto (fun n => dist (x.seq n) (x.seq n)) u (𝓝 0) := by
      simpa only [dist_self] using tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  dist_comm x y := by
    have h1 := ultraDist_tendsto u x y
    have h2 := ultraDist_tendsto u y x
    have h2' : Tendsto (fun n => dist (x.seq n) (y.seq n)) u (𝓝 (ultraDist u y x)) := by
      simpa only [dist_comm] using h2
    exact tendsto_nhds_unique h1 h2'
  dist_triangle x y z := by
    have h1 := ultraDist_tendsto u x z
    have h2 := (ultraDist_tendsto u x y).add (ultraDist_tendsto u y z)
    exact le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun n => dist_triangle (x.seq n) (y.seq n) (z.seq n))

private lemma ultra_complete_principal {X : ℕ → Type} [∀ n, MetricSpace (X n)]
    [∀ n, CompleteSpace (X n)] {p : ∀ n, X n} (u : Ultrafilter ℕ)
    (n₀ : ℕ) (hn₀ : ({n₀} : Set ℕ) ∈ u) :
    let : PseudoMetricSpace (UltraSeq X p) := ultraPseudoMetricSpace X p u
    ∀ (y : ℕ → SeparationQuotient (UltraSeq X p)), CauchySeq y →
      ∃ a, Tendsto y atTop (𝓝 a) := by
  intro _
  have hpure : ∀ (f : ℕ → ℝ), Tendsto f u (𝓝 (f n₀)) := by
    intro f s hs
    have hmem : f n₀ ∈ s := mem_of_mem_nhds hs
    exact Filter.mem_map.mpr (Filter.mem_of_superset hn₀ (fun n (hn : n = n₀) => show f n ∈ s from hn ▸ hmem))
  have hdist_eq : ∀ x₁ x₂ : UltraSeq X p,
      dist (SeparationQuotient.mk x₁) (SeparationQuotient.mk x₂) = dist (x₁.seq n₀) (x₂.seq n₀) := by
    intro x₁ x₂
    rw [SeparationQuotient.dist_mk]
    exact tendsto_nhds_unique (ultraDist_tendsto u x₁ x₂) (hpure _)
  intro y hy
  have hsurj : ∀ k, ∃ x : UltraSeq X p, SeparationQuotient.mk x = y k := fun k =>
    SeparationQuotient.surjective_mk (y k)
  choose x hx using hsurj
  have hcauchy0 : CauchySeq (fun k => (x k).seq n₀) := by
    rw [Metric.cauchySeq_iff] at hy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hy ε hε
    refine ⟨N, fun j hj k hk => ?_⟩
    have h := hN j hj k hk
    rwa [← hx j, ← hx k, hdist_eq] at h
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hcauchy0
  let zseq : ∀ n, X n := fun n => if h : n = n₀ then h ▸ z₀ else p n
  have zbdd : ∃ M : ℝ, ∀ n, dist (zseq n) (p n) ≤ M := by
    refine ⟨dist z₀ (p n₀), fun n => ?_⟩
    dsimp only [zseq]
    split_ifs with h
    · subst h; exact le_rfl
    · rw [dist_self]; exact dist_nonneg
  let z : UltraSeq X p := ⟨zseq, zbdd⟩
  refine ⟨SeparationQuotient.mk z, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hz₀ ⊢
  have heq : (fun k => dist (y k) (SeparationQuotient.mk z)) =
      (fun k => dist ((x k).seq n₀) z₀) := by
    funext k
    rw [← hx k, hdist_eq]
    simp [z, zseq]
  rw [heq]
  exact hz₀

private lemma ultra_Ici_mem (u : Ultrafilter ℕ) (hnon : ∀ n : ℕ, ({n} : Set ℕ) ∉ u)
    (N : ℕ) : Set.Ici N ∈ u := by
  induction N with
  | zero =>
    have : Set.Ici (0 : ℕ) = Set.univ := by ext n; simp
    rw [this]; exact Filter.univ_mem
  | succ N ih =>
    have hsplit : Set.Ici N = ({N} : Set ℕ) ∪ Set.Ici (N + 1) := by
      ext n; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]; omega
    rw [hsplit, Ultrafilter.union_mem_iff] at ih
    exact ih.resolve_left (hnon N)

private lemma ultra_complete_nonprincipal {X : ℕ → Type} [∀ n, MetricSpace (X n)]
    {p : ∀ n, X n} (u : Ultrafilter ℕ) (hnon : ∀ n : ℕ, ({n} : Set ℕ) ∉ u) :
    let : PseudoMetricSpace (UltraSeq X p) := ultraPseudoMetricSpace X p u
    ∀ (y : ℕ → SeparationQuotient (UltraSeq X p)), CauchySeq y →
      ∃ a, Tendsto y atTop (𝓝 a) := by
  intro _ y hy
  have hIci := ultra_Ici_mem u hnon
  have hN_ex : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (y m) (y n) < (1 / 2 : ℝ) ^ (k + 1) :=
    fun k => Metric.cauchySeq_iff.mp hy ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  choose N hN using hN_ex
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k prev => max (prev + 1) (N (k + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_ge : ∀ k : ℕ, N k ≤ φ k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hφ_step : ∀ k : ℕ, dist (y (φ k)) (y (φ (k + 1))) < (1 / 2 : ℝ) ^ (k + 1) := fun k =>
    hN k (φ k) (hφ_ge k) (φ (k + 1)) (le_trans (hφ_ge k) (le_of_lt (hφ_mono (Nat.lt_succ_self k))))
  have hsurj : ∀ k : ℕ, ∃ x : UltraSeq X p, SeparationQuotient.mk x = y (φ k) := fun k =>
    SeparationQuotient.surjective_mk (y (φ k))
  choose x hx using hsurj
  let A : ℕ → Set ℕ := fun k => { n : ℕ | dist ((x k).seq n) ((x (k + 1)).seq n) < (1 / 2 : ℝ) ^ (k + 1) }
  have hA : ∀ k : ℕ, A k ∈ u := by
    intro k
    have ht := ultraDist_tendsto u (x k) (x (k + 1))
    have hlt : ultraDist u (x k) (x (k + 1)) < (1 / 2 : ℝ) ^ (k + 1) := by
      have := hφ_step k
      rwa [← hx k, ← hx (k + 1), SeparationQuotient.dist_mk] at this
    exact ht.eventually (gt_mem_nhds hlt)
  let S : ℕ → Set ℕ := Nat.rec Set.univ (fun k prev => prev ∩ A k ∩ Set.Ici (k + 1))
  have hS_mem : ∀ k : ℕ, S k ∈ u := by
    intro k
    induction k with
    | zero => exact Filter.univ_mem
    | succ k ih =>
      exact Filter.inter_mem (Filter.inter_mem ih (hA k)) (hIci (k + 1))
  have hS_anti : ∀ k : ℕ, S (k + 1) ⊆ S k := fun k _ hn => hn.1.1
  have hS_mono : ∀ {a b : ℕ}, a ≤ b → S b ⊆ S a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans (hS_anti _) ih
  have hS_not : ∀ n : ℕ, n ∉ S (n + 1) := by
    intro n hn
    have hge : n + 1 ≤ n := hn.2
    omega
  have hK_ex : ∀ n : ℕ, ∃ m : ℕ, n ∉ S m := fun n => ⟨n + 1, hS_not n⟩
  let M : ℕ → ℕ := fun n => @Nat.find (fun m => n ∉ S m) (Classical.decPred _) (hK_ex n)
  have hM_pos : ∀ n : ℕ, 0 < M n := by
    intro n
    by_contra h0
    have hM0 : M n = 0 := by omega
    have hnot : n ∉ S 0 := hM0 ▸ @Nat.find_spec (fun m => n ∉ S m) (Classical.decPred _) (hK_ex n)
    exact hnot (Set.mem_univ n)
  let K : ℕ → ℕ := fun n => M n - 1
  have hK_mem : ∀ n : ℕ, n ∈ S (K n) := by
    intro n
    have hlt : K n < M n := by have := hM_pos n; dsimp only [K]; omega
    by_contra hnot
    exact @Nat.find_min (fun m => n ∉ S m) (Classical.decPred _) (hK_ex n) (K n) hlt hnot
  have hK_iff : ∀ n k : ℕ, n ∈ S k ↔ k ≤ K n := by
    intro n k
    constructor
    · intro hnk
      by_contra hgt
      have hge : M n ≤ k := by have := hM_pos n; dsimp only [K] at hgt; omega
      exact @Nat.find_spec (fun m => n ∉ S m) (Classical.decPred _) (hK_ex n) (hS_mono hge hnk)
    · intro hle
      exact hS_mono hle (hK_mem n)
  have htele : ∀ n a b : ℕ, a ≤ b → b ≤ K n →
      dist ((x a).seq n) ((x b).seq n) ≤ (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ b := by
    intro n a b hab hbk
    induction hab with
    | refl => simp
    | @step m ham ih =>
      have hm_le : m ≤ K n := le_trans (Nat.le_succ m) hbk
      have h1 := ih hm_le
      have hmem_succ : n ∈ S (m + 1) := (hK_iff n (m + 1)).mpr hbk
      have hstep : dist ((x m).seq n) ((x (m + 1)).seq n) < (1 / 2 : ℝ) ^ (m + 1) := hmem_succ.1.2
      have htri := dist_triangle ((x a).seq n) ((x m).seq n) ((x (m + 1)).seq n)
      have hpow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; ring
      change dist ((x a).seq n) ((x (m + 1)).seq n) ≤ (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ (m + 1)
      linarith only [htri, h1, hstep, hpow]
  obtain ⟨M0, hM0⟩ := (x 0).bdd
  let zseq : ∀ n, X n := fun n => (x (K n)).seq n
  have zbdd : ∃ B : ℝ, ∀ n, dist (zseq n) (p n) ≤ B := by
    refine ⟨1 + M0, fun n => ?_⟩
    have h1 := htele n 0 (K n) (Nat.zero_le _) le_rfl
    have htri := dist_triangle (zseq n) ((x 0).seq n) (p n)
    rw [dist_comm (zseq n) ((x 0).seq n)] at htri
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K n := by positivity
    have h0 : (1 / 2 : ℝ) ^ 0 = 1 := pow_zero _
    linarith only [htri, h1, hM0 n, hpow_nn, h0]
  let z : UltraSeq X p := ⟨zseq, zbdd⟩
  refine ⟨SeparationQuotient.mk z, ?_⟩
  have hsub_tend : Tendsto (y ∘ φ) atTop (𝓝 (SeparationQuotient.mk z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hdist_le : ∀ k : ℕ, dist (y (φ k)) (SeparationQuotient.mk z) ≤ (1 / 2 : ℝ) ^ k := by
      intro k
      rw [← hx k, SeparationQuotient.dist_mk]
      have ht := ultraDist_tendsto u (x k) z
      have hev : ∀ᶠ n in u, dist ((x k).seq n) (z.seq n) ≤ (1 / 2 : ℝ) ^ k := by
        refine Filter.mem_of_superset (hS_mem k) fun n hnk => ?_
        have hkK : k ≤ K n := (hK_iff n k).mp hnk
        have h1 := htele n k (K n) hkK le_rfl
        have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K n := by positivity
        change dist ((x k).seq n) ((x (K n)).seq n) ≤ (1 / 2 : ℝ) ^ k
        linarith only [h1, hpow_nn]
      exact le_of_tendsto ht hev
    have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun k => dist_nonneg) hdist_le
  exact tendsto_nhds_of_cauchySeq_of_subseq hy hφ_mono.tendsto_atTop hsub_tend

private lemma ultra_complete {X : ℕ → Type} [∀ n, MetricSpace (X n)]
    [∀ n, CompleteSpace (X n)] {p : ∀ n, X n} (u : Ultrafilter ℕ) :
    let : PseudoMetricSpace (UltraSeq X p) := ultraPseudoMetricSpace X p u
    CompleteSpace (SeparationQuotient (UltraSeq X p)) := by
  let : PseudoMetricSpace (UltraSeq X p) := ultraPseudoMetricSpace X p u
  refine Metric.complete_of_cauchySeq_tendsto fun y hy => ?_
  by_cases hprinc : ∃ n₀ : ℕ, ({n₀} : Set ℕ) ∈ u
  · obtain ⟨n₀, hn₀⟩ := hprinc
    exact ultra_complete_principal u n₀ hn₀ y hy
  · push Not at hprinc
    exact ultra_complete_nonprincipal u hprinc y hy

private lemma ultra_seg_bdd {X : ℕ → Type} [∀ n, MetricSpace (X n)]
    [∀ n, SquaredMidpointSpace (X n)] {p : ∀ n, X n}
    (x y : UltraSeq X p) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ M : ℝ, ∀ n, dist (SquaredMidpointSpace.seg (x.seq n) (y.seq n) s) (p n) ≤ M := by
  obtain ⟨Mx, hMx⟩ := x.bdd
  obtain ⟨My, hMy⟩ := y.bdd
  refine ⟨2 * max Mx 0 + max My 0, fun n => ?_⟩
  have h1 : dist (SquaredMidpointSpace.seg (x.seq n) (y.seq n) s) (x.seq n) =
      s * dist (x.seq n) (y.seq n) := by
    rw [dist_comm]
    exact SquaredMidpointSpace.seg_dist_left (x.seq n) (y.seq n) s hs0 hs1
  have htri1 := dist_triangle (SquaredMidpointSpace.seg (x.seq n) (y.seq n) s) (x.seq n) (p n)
  have htri2 := dist_triangle (x.seq n) (p n) (y.seq n)
  rw [dist_comm (p n) (y.seq n)] at htri2
  have hMx' : dist (x.seq n) (p n) ≤ max Mx 0 := le_trans (hMx n) (le_max_left _ _)
  have hMy' : dist (y.seq n) (p n) ≤ max My 0 := le_trans (hMy n) (le_max_left _ _)
  have hxy_nn : 0 ≤ dist (x.seq n) (y.seq n) := dist_nonneg
  nlinarith only [htri1, htri2, h1, hMx', hMy', hxy_nn, hs0, hs1]

private lemma ultra_seg_congr {X : ℕ → Type} [∀ n, MetricSpace (X n)]
    [∀ n, SquaredMidpointSpace (X n)] {p : ∀ n, X n} (u : Ultrafilter ℕ)
    (x x' y y' : UltraSeq X p) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hx : ultraDist u x x' = 0) (hy : ultraDist u y y' = 0) :
    let : PseudoMetricSpace (UltraSeq X p) := ultraPseudoMetricSpace X p u
    SeparationQuotient.mk (⟨fun n => SquaredMidpointSpace.seg (x.seq n) (y.seq n) s,
        ultra_seg_bdd x y s hs0 hs1⟩ : UltraSeq X p) =
      SeparationQuotient.mk (⟨fun n => SquaredMidpointSpace.seg (x'.seq n) (y'.seq n) s,
        ultra_seg_bdd x' y' s hs0 hs1⟩ : UltraSeq X p) := by
  let : PseudoMetricSpace (UltraSeq X p) := ultraPseudoMetricSpace X p u
  apply dist_eq_zero.mp
  rw [SeparationQuotient.dist_mk]
  let z1 : UltraSeq X p := ⟨fun n => SquaredMidpointSpace.seg (x.seq n) (y.seq n) s,
    ultra_seg_bdd x y s hs0 hs1⟩
  let z2 : UltraSeq X p := ⟨fun n => SquaredMidpointSpace.seg (x'.seq n) (y'.seq n) s,
    ultra_seg_bdd x' y' s hs0 hs1⟩
  have h1 := ultraDist_tendsto u z1 z2
  have h2 : Tendsto (fun n => (1 - s) * dist (x.seq n) (x'.seq n) + s * dist (y.seq n) (y'.seq n))
      u (𝓝 0) := by
    have ht := ((tendsto_const_nhds (x := 1 - s)).mul (ultraDist_tendsto u x x')).add
      ((tendsto_const_nhds (x := s)).mul (ultraDist_tendsto u y y'))
    simpa only [hx, hy, mul_zero, add_zero] using ht
  have hle : ultraDist u z1 z2 ≤ 0 :=
    le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun n => busemann (x.seq n) (y.seq n) (x'.seq n) (y'.seq n) s hs0 hs1)
  have hge : 0 ≤ ultraDist u z1 z2 :=
    ge_of_tendsto' h1 (fun n => dist_nonneg)
  exact le_antisymm hle hge

private lemma ultra_barycenter_bdd {X : ℕ → Type} [∀ n, MetricSpace (X n)]
    {p : ∀ n, X n} {κ : Type} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (y : κ → { x : ∀ n, X n // ∃ M : ℝ, ∀ n, dist (x n) (p n) ≤ M }) (b : ∀ n, X n)
    (hb : ∀ n, ∀ z : X n,
      (∑ k, w k * dist (b n) ((y k).1 n) ^ 2) + dist z (b n) ^ 2 ≤
        ∑ k, w k * dist z ((y k).1 n) ^ 2) :
    ∃ R : ℝ, ∀ n, dist (b n) (p n) ≤ R := by
  have hM_ex : ∀ k : κ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n, dist ((y k).1 n) (p n) ≤ M := by
    intro k
    obtain ⟨M, hM⟩ := (y k).2
    exact ⟨max M 0, le_max_right _ _, fun n => le_trans (hM n) (le_max_left _ _)⟩
  choose M _ hM using hM_ex
  refine ⟨Real.sqrt (∑ k, w k * M k ^ 2), fun n => ?_⟩
  have hvar := hb n (p n)
  have hsum_nn : 0 ≤ ∑ k, w k * dist (b n) ((y k).1 n) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
  have hle_sq : dist (b n) (p n) ^ 2 ≤ ∑ k, w k * M k ^ 2 := by
    rw [dist_comm (b n) (p n)]
    calc dist (p n) (b n) ^ 2
        ≤ (∑ k, w k * dist (b n) ((y k).1 n) ^ 2) + dist (p n) (b n) ^ 2 := by
          linarith only [hsum_nn]
      _ ≤ ∑ k, w k * dist (p n) ((y k).1 n) ^ 2 := hvar
      _ ≤ ∑ k, w k * M k ^ 2 := Finset.sum_le_sum fun k _ => by
          refine mul_le_mul_of_nonneg_left ?_ (hw k)
          rw [dist_comm (p n)]
          exact pow_le_pow_left₀ dist_nonneg (hM k n) 2
  have hsq_nn : 0 ≤ ∑ k, w k * M k ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
  have hsqrt_sq : Real.sqrt (∑ k, w k * M k ^ 2) ^ 2 = ∑ k, w k * M k ^ 2 :=
    Real.sq_sqrt hsq_nn
  have hnn1 : 0 ≤ dist (b n) (p n) := dist_nonneg
  have hnn2 : 0 ≤ Real.sqrt (∑ k, w k * M k ^ 2) := Real.sqrt_nonneg _
  nlinarith only [hle_sq, hsqrt_sq, hnn1, hnn2]

private lemma pointed_ultralimit (X : ℕ → Type) [∀ n, MetricSpace (X n)]
    [∀ n, SquaredMidpointSpace (X n)] (p : ∀ n, X n) (u : Ultrafilter ℕ) :
    let B := { x : ∀ n, X n // ∃ M : ℝ, ∀ n, dist (x n) (p n) ≤ M }
    ∃ (Y : Type) (instM : MetricSpace Y) (instS : @SquaredMidpointSpace Y instM)
      (mk : B → Y),
      Function.Surjective mk ∧
      (∀ x y : B,
        Tendsto (fun n => dist (x.1 n) (y.1 n)) u (𝓝 (@dist Y instM.toDist (mk x) (mk y)))) ∧
      (∀ (x y : B) (s : ℝ), 0 ≤ s → s ≤ 1 →
        ∃ hseg : ∃ M : ℝ, ∀ n, dist (SquaredMidpointSpace.seg (x.1 n) (y.1 n) s) (p n) ≤ M,
          @SquaredMidpointSpace.seg Y instM instS (mk x) (mk y) s =
            mk ⟨fun n => SquaredMidpointSpace.seg (x.1 n) (y.1 n) s, hseg⟩) ∧
      (∀ {κ : Type} [Fintype κ] (w : κ → ℝ) (y : κ → B) (b : ∀ n, X n),
        (∀ k, 0 ≤ w k) → (∑ k, w k = 1) →
        (∀ n, ∀ z : X n,
          (∑ k, w k * dist (b n) ((y k).1 n) ^ 2) + dist z (b n) ^ 2 ≤
            ∑ k, w k * dist z ((y k).1 n) ^ 2) →
        ∃ hb : ∃ M : ℝ, ∀ n, dist (b n) (p n) ≤ M,
          ∀ z : Y,
            (∑ k, w k * @dist Y instM.toDist (mk ⟨b, hb⟩) (mk (y k)) ^ 2) +
              @dist Y instM.toDist z (mk ⟨b, hb⟩) ^ 2 ≤
              ∑ k, w k * @dist Y instM.toDist z (mk (y k)) ^ 2) := by
  intro B
  let : PseudoMetricSpace (UltraSeq X p) := ultraPseudoMetricSpace X p u
  let Y : Type := SeparationQuotient (UltraSeq X p)
  let instM : MetricSpace Y := SeparationQuotient.instMetricSpace
  let toU : B → UltraSeq X p := fun x => ⟨x.1, x.2⟩
  let mk : B → Y := fun x => SeparationQuotient.mk (toU x)
  have hsurj : Function.Surjective mk := by
    intro a
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk a
    exact ⟨⟨x.seq, x.bdd⟩, rfl⟩
  have hdist_tend : ∀ x y : B,
      Tendsto (fun n => dist (x.1 n) (y.1 n)) u (𝓝 (dist (mk x) (mk y))) := by
    intro x y
    change Tendsto (fun n => dist ((toU x).seq n) ((toU y).seq n)) u
      (𝓝 (dist (SeparationQuotient.mk (toU x)) (SeparationQuotient.mk (toU y))))
    rw [SeparationQuotient.dist_mk]
    exact ultraDist_tendsto u (toU x) (toU y)
  let rep : Y → UltraSeq X p := fun a => Classical.choose (SeparationQuotient.surjective_mk a)
  have hrep : ∀ a : Y, SeparationQuotient.mk (rep a) = a := fun a =>
    Classical.choose_spec (SeparationQuotient.surjective_mk a)
  let segY : Y → Y → ℝ → Y := fun a b s =>
    if h : 0 ≤ s ∧ s ≤ 1 then
      SeparationQuotient.mk (⟨fun n => SquaredMidpointSpace.seg ((rep a).seq n) ((rep b).seq n) s,
        ultra_seg_bdd (rep a) (rep b) s h.1 h.2⟩ : UltraSeq X p)
    else a
  have hseg_mk : ∀ (x y : UltraSeq X p) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
      segY (SeparationQuotient.mk x) (SeparationQuotient.mk y) s =
        SeparationQuotient.mk (⟨fun n => SquaredMidpointSpace.seg (x.seq n) (y.seq n) s,
          ultra_seg_bdd x y s hs0 hs1⟩ : UltraSeq X p) := by
    intro x y s hs0 hs1
    dsimp only [segY]
    rw [dif_pos ⟨hs0, hs1⟩]
    have hx0 : ultraDist u (rep (SeparationQuotient.mk x)) x = 0 := by
      have h := hrep (SeparationQuotient.mk x)
      have h' : dist (SeparationQuotient.mk (rep (SeparationQuotient.mk x)))
          (SeparationQuotient.mk x) = 0 := by rw [h, dist_self]
      rw [SeparationQuotient.dist_mk] at h'
      exact h'
    have hy0 : ultraDist u (rep (SeparationQuotient.mk y)) y = 0 := by
      have h := hrep (SeparationQuotient.mk y)
      have h' : dist (SeparationQuotient.mk (rep (SeparationQuotient.mk y)))
          (SeparationQuotient.mk y) = 0 := by rw [h, dist_self]
      rw [SeparationQuotient.dist_mk] at h'
      exact h'
    exact ultra_seg_congr u (rep (SeparationQuotient.mk x)) x (rep (SeparationQuotient.mk y)) y
      s hs0 hs1 hx0 hy0
  let instS : @SquaredMidpointSpace Y instM :=
    { complete := ultra_complete u
      seg := segY
      seg_dist_left := fun a b t ht0 ht1 => by
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk a
        obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk b
        rw [hseg_mk x y t ht0 ht1, SeparationQuotient.dist_mk, SeparationQuotient.dist_mk]
        have h1 := ultraDist_tendsto u x
          ⟨fun n => SquaredMidpointSpace.seg (x.seq n) (y.seq n) t, ultra_seg_bdd x y t ht0 ht1⟩
        have h2 := (tendsto_const_nhds (x := t)).mul (ultraDist_tendsto u x y)
        have h1' : Tendsto (fun n => t * dist (x.seq n) (y.seq n)) u
            (𝓝 (ultraDist u x ⟨fun n => SquaredMidpointSpace.seg (x.seq n) (y.seq n) t,
              ultra_seg_bdd x y t ht0 ht1⟩)) := by
          simpa only [SquaredMidpointSpace.seg_dist_left _ _ t ht0 ht1] using h1
        exact tendsto_nhds_unique h1' h2
      seg_dist_right := fun a b t ht0 ht1 => by
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk a
        obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk b
        rw [hseg_mk x y t ht0 ht1, SeparationQuotient.dist_mk, SeparationQuotient.dist_mk]
        have h1 := ultraDist_tendsto u
          ⟨fun n => SquaredMidpointSpace.seg (x.seq n) (y.seq n) t, ultra_seg_bdd x y t ht0 ht1⟩ y
        have h2 := (tendsto_const_nhds (x := 1 - t)).mul (ultraDist_tendsto u x y)
        have h1' : Tendsto (fun n => (1 - t) * dist (x.seq n) (y.seq n)) u
            (𝓝 (ultraDist u ⟨fun n => SquaredMidpointSpace.seg (x.seq n) (y.seq n) t,
              ultra_seg_bdd x y t ht0 ht1⟩ y)) := by
          simpa only [SquaredMidpointSpace.seg_dist_right _ _ t ht0 ht1] using h1
        exact tendsto_nhds_unique h1' h2
      squared_midpoint := fun a b c => by
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk a
        obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk b
        obtain ⟨z, rfl⟩ := SeparationQuotient.surjective_mk c
        rw [hseg_mk x y (1 / 2) (by norm_num) (by norm_num),
          SeparationQuotient.dist_mk, SeparationQuotient.dist_mk,
          SeparationQuotient.dist_mk, SeparationQuotient.dist_mk]
        let m : UltraSeq X p := ⟨fun n => SquaredMidpointSpace.seg (x.seq n) (y.seq n) (1 / 2),
          ultra_seg_bdd x y (1 / 2) (by norm_num) (by norm_num)⟩
        have hlhs := (ultraDist_tendsto u z m).pow 2
        have hrhs := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((ultraDist_tendsto u z x).pow 2)).add
          ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((ultraDist_tendsto u z y).pow 2))).sub
          ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul ((ultraDist_tendsto u x y).pow 2))
        exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n =>
          SquaredMidpointSpace.squared_midpoint (x.seq n) (y.seq n) (z.seq n)) }
  refine ⟨Y, instM, instS, mk, hsurj, hdist_tend, ?_, ?_⟩
  · intro x y s hs0 hs1
    refine ⟨ultra_seg_bdd (toU x) (toU y) s hs0 hs1, ?_⟩
    exact hseg_mk (toU x) (toU y) s hs0 hs1
  · intro κ _ w y b hw _ hb
    have hb_bdd := ultra_barycenter_bdd w hw y b hb
    refine ⟨hb_bdd, fun z => ?_⟩
    obtain ⟨zB, rfl⟩ := hsurj z
    let bB : B := ⟨b, hb_bdd⟩
    have hlhs : Tendsto (fun n =>
        (∑ k, w k * dist (bB.1 n) ((y k).1 n) ^ 2) + dist (zB.1 n) (bB.1 n) ^ 2) u
        (𝓝 ((∑ k, w k * dist (mk bB) (mk (y k)) ^ 2) + dist (mk zB) (mk bB) ^ 2)) := by
      refine (tendsto_finsetSum Finset.univ fun k _ => ?_).add ((hdist_tend zB bB).pow 2)
      exact (tendsto_const_nhds (x := w k)).mul ((hdist_tend bB (y k)).pow 2)
    have hrhs : Tendsto (fun n => ∑ k, w k * dist (zB.1 n) ((y k).1 n) ^ 2) u
        (𝓝 (∑ k, w k * dist (mk zB) (mk (y k)) ^ 2)) := by
      refine tendsto_finsetSum Finset.univ fun k _ => ?_
      exact (tendsto_const_nhds (x := w k)).mul ((hdist_tend zB (y k)).pow 2)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => hb n (zB.1 n))

end Part4b

end SimpleOmega94.SquaredMidpointConsequences

end

open SimpleOmega94.SquaredMidpointConsequences in
theorem solution :
    -- (1) Strong convexity for all s ∈ [0, 1] and geodesic properties
    (∀ (X : Type) [MetricSpace X] [SimpleOmega94.SquaredMidpointSpace X],
      (∀ (x y z : X) (s : ℝ), 0 ≤ s → s ≤ 1 →
        dist z (SimpleOmega94.SquaredMidpointSpace.seg x y s) ^ 2 ≤
          (1 - s) * dist z x ^ 2 + s * dist z y ^ 2 - s * (1 - s) * dist x y ^ 2) ∧
      (∀ (x y z : X) (s : ℝ), 0 ≤ s → s ≤ 1 →
        dist x z = s * dist x y → dist z y = (1 - s) * dist x y →
        z = SimpleOmega94.SquaredMidpointSpace.seg x y s) ∧
      (∀ x y : X,
        SimpleOmega94.SquaredMidpointSpace.seg x y 0 = x ∧
        SimpleOmega94.SquaredMidpointSpace.seg x y 1 = y ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          SimpleOmega94.SquaredMidpointSpace.seg x y s =
            SimpleOmega94.SquaredMidpointSpace.seg y x (1 - s)) ∧
      (∀ (x y : X) (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        dist (SimpleOmega94.SquaredMidpointSpace.seg x y a)
          (SimpleOmega94.SquaredMidpointSpace.seg x y b) =
          |b - a| * dist x y) ∧
      (∀ (x y : X) (a b t : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ t → t ≤ 1 →
        SimpleOmega94.SquaredMidpointSpace.seg
          (SimpleOmega94.SquaredMidpointSpace.seg x y a)
          (SimpleOmega94.SquaredMidpointSpace.seg x y b) t =
          SimpleOmega94.SquaredMidpointSpace.seg x y ((1 - t) * a + t * b)) ∧
      (∀ x y : X, ContinuousOn (SimpleOmega94.SquaredMidpointSpace.seg x y) (Set.Icc 0 1)) ∧
      (∀ (x y x' y' : X) (s : ℝ), 0 ≤ s → s ≤ 1 →
        dist (SimpleOmega94.SquaredMidpointSpace.seg x y s)
          (SimpleOmega94.SquaredMidpointSpace.seg x' y' s) ≤
          (1 - s) * dist x x' + s * dist y y') ∧
      (∀ C : Set X, IsClosed C →
        (∀ u ∈ C, ∀ v ∈ C, SimpleOmega94.SquaredMidpointSpace.seg u v (1 / 2) ∈ C) →
        ∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          SimpleOmega94.SquaredMidpointSpace.seg u v s ∈ C)) ∧
    -- (2) Unique minimizer + variance inequality; barycenters, circumcenters, projections
    (∀ (X : Type) [MetricSpace X] [SimpleOmega94.SquaredMidpointSpace X],
      (∀ (C : Set X), C.Nonempty → IsClosed C →
          (∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
            SimpleOmega94.SquaredMidpointSpace.seg u v s ∈ C) →
        ∀ (V : X → ℝ) (α : ℝ), ContinuousOn V C → (∀ z ∈ C, 0 ≤ V z) → 0 < α →
          (∀ z₁ ∈ C, ∀ z₂ ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
            V (SimpleOmega94.SquaredMidpointSpace.seg z₁ z₂ s) ≤
              (1 - s) * V z₁ + s * V z₂ - α * s * (1 - s) * dist z₁ z₂ ^ 2) →
          ∃! b : X, b ∈ C ∧ ∀ z ∈ C, V b + α * dist z b ^ 2 ≤ V z) ∧
      (∀ (C : Set X), C.Nonempty → IsClosed C →
          (∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
            SimpleOmega94.SquaredMidpointSpace.seg u v s ∈ C) →
        ∀ {ι : Type} [Fintype ι] (p : ι → ℝ) (y : ι → X),
          (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
          ∃! b : X, b ∈ C ∧ ∀ z ∈ C,
            (∑ i, p i * dist b (y i) ^ 2) + dist z b ^ 2 ≤ ∑ i, p i * dist z (y i) ^ 2) ∧
      (∀ (C : Set X), C.Nonempty → IsClosed C →
          (∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
            SimpleOmega94.SquaredMidpointSpace.seg u v s ∈ C) →
        ∀ (S : Set X), S.Nonempty → Bornology.IsBounded S →
          ∃! b : X, b ∈ C ∧ ∀ z ∈ C,
            sSup ((fun y => dist b y ^ 2) '' S) + dist z b ^ 2 ≤
              sSup ((fun y => dist z y ^ 2) '' S)) ∧
      (∀ (C : Set X), C.Nonempty → IsClosed C →
          (∀ u ∈ C, ∀ v ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
            SimpleOmega94.SquaredMidpointSpace.seg u v s ∈ C) →
        ∀ x : X, ∃! b : X, b ∈ C ∧ ∀ c ∈ C, dist x b ^ 2 + dist b c ^ 2 ≤ dist x c ^ 2)) ∧
    -- (3) Directional pairing `dirPairing`
    (∀ (X : Type) [MetricSpace X] [SimpleOmega94.SquaredMidpointSpace X] (o x y : X),
      (∀ a b t : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ t → t ≤ 1 →
        let f : ℝ → ℝ :=
          fun s => dist x (SimpleOmega94.SquaredMidpointSpace.seg o y s) ^ 2 - s ^ 2 * dist o y ^ 2
        f ((1 - t) * a + t * b) ≤ (1 - t) * f a + t * f b) ∧
      (∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ s₂ → s₂ ≤ 1 →
        (dist o x ^ 2 + s₂ ^ 2 * dist o y ^ 2 -
          dist x (SimpleOmega94.SquaredMidpointSpace.seg o y s₂) ^ 2) / (2 * s₂) ≤
        (dist o x ^ 2 + s₁ ^ 2 * dist o y ^ 2 -
          dist x (SimpleOmega94.SquaredMidpointSpace.seg o y s₁) ^ 2) / (2 * s₁)) ∧
      Tendsto (fun s : ℝ =>
        (dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
          dist x (SimpleOmega94.SquaredMidpointSpace.seg o y s) ^ 2) / (2 * s))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (SimpleOmega94.dirPairing o x y)) ∧
      (1 / 2) * (dist o x ^ 2 + dist o y ^ 2 - dist x y ^ 2) ≤ SimpleOmega94.dirPairing o x y ∧
      SimpleOmega94.dirPairing o x y ≤ dist o x * dist o y ∧
      SimpleOmega94.dirPairing o x x = dist o x ^ 2 ∧
      (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        dist o x ^ 2 - 2 * ρ * SimpleOmega94.dirPairing o x y + ρ ^ 2 * dist o y ^ 2 ≤
          dist x (SimpleOmega94.SquaredMidpointSpace.seg o y ρ) ^ 2)) ∧
    -- (4a) Weighted ℓ₂-products
    (∀ (ι : Type) [Fintype ι] (w : ι → ℝ), (∀ i, 0 < w i) →
      ∀ (X : ι → Type) [∀ i, MetricSpace (X i)] [∀ i, SimpleOmega94.SquaredMidpointSpace (X i)],
        ∃ (instM : MetricSpace (∀ i, X i))
          (instS : @SimpleOmega94.SquaredMidpointSpace (∀ i, X i) instM),
          (∀ f g : ∀ i, X i,
            @dist _ instM.toDist f g ^ 2 = ∑ i, w i * dist (f i) (g i) ^ 2) ∧
          (∀ (f g : ∀ i, X i) (s : ℝ) (i : ι),
            @SimpleOmega94.SquaredMidpointSpace.seg _ instM instS f g s i =
              SimpleOmega94.SquaredMidpointSpace.seg (f i) (g i) s) ∧
          (∀ {κ : Type} [Fintype κ] (p : κ → ℝ) (y : κ → ∀ i, X i) (b : ∀ i, X i),
            (∀ k, 0 ≤ p k) → (∑ k, p k = 1) →
            (∀ i, ∀ z : X i,
              (∑ k, p k * dist (b i) (y k i) ^ 2) + dist z (b i) ^ 2 ≤
                ∑ k, p k * dist z (y k i) ^ 2) →
            ∀ g : ∀ i, X i,
              (∑ k, p k * @dist _ instM.toDist b (y k) ^ 2) + @dist _ instM.toDist g b ^ 2 ≤
                ∑ k, p k * @dist _ instM.toDist g (y k) ^ 2)) ∧
    -- (4b) Pointed ultralimits
    (∀ (X : ℕ → Type) [∀ n, MetricSpace (X n)] [∀ n, SimpleOmega94.SquaredMidpointSpace (X n)]
        (p : ∀ n, X n) (u : Ultrafilter ℕ),
      let B := { x : ∀ n, X n // ∃ M : ℝ, ∀ n, dist (x n) (p n) ≤ M }
      ∃ (Y : Type) (instM : MetricSpace Y) (instS : @SimpleOmega94.SquaredMidpointSpace Y instM)
        (mk : B → Y),
        Function.Surjective mk ∧
        (∀ x y : B,
          Tendsto (fun n => dist (x.1 n) (y.1 n)) u (𝓝 (@dist Y instM.toDist (mk x) (mk y)))) ∧
        (∀ (x y : B) (s : ℝ), 0 ≤ s → s ≤ 1 →
          ∃ hseg : ∃ M : ℝ, ∀ n,
              dist (SimpleOmega94.SquaredMidpointSpace.seg (x.1 n) (y.1 n) s) (p n) ≤ M,
            @SimpleOmega94.SquaredMidpointSpace.seg Y instM instS (mk x) (mk y) s =
              mk ⟨fun n => SimpleOmega94.SquaredMidpointSpace.seg (x.1 n) (y.1 n) s, hseg⟩) ∧
        (∀ {κ : Type} [Fintype κ] (w : κ → ℝ) (y : κ → B) (b : ∀ n, X n),
          (∀ k, 0 ≤ w k) → (∑ k, w k = 1) →
          (∀ n, ∀ z : X n,
            (∑ k, w k * dist (b n) ((y k).1 n) ^ 2) + dist z (b n) ^ 2 ≤
              ∑ k, w k * dist z ((y k).1 n) ^ 2) →
          ∃ hb : ∃ M : ℝ, ∀ n, dist (b n) (p n) ≤ M,
            ∀ z : Y,
              (∑ k, w k * @dist Y instM.toDist (mk ⟨b, hb⟩) (mk (y k)) ^ 2) +
                @dist Y instM.toDist z (mk ⟨b, hb⟩) ^ 2 ≤
                ∑ k, w k * @dist Y instM.toDist z (mk (y k)) ^ 2)) :=
  ⟨fun _ _ _ =>
    ⟨strong_convex, seg_unique,
      fun x y => ⟨seg_zero x y, seg_one x y, seg_symm x y⟩,
      dist_seg_seg, seg_reparam, continuousOn_seg, busemann,
      seg_closed_of_midpoint_closed⟩,
   fun _ _ _ =>
    ⟨existsUnique_minimizer_of_strong_convex, existsUnique_barycenter,
      existsUnique_circumcenter, existsUnique_proj⟩,
   fun _ _ _ o x y =>
    ⟨dirPairing_convex o x y, dirPairing_quot_antitone o x y, dirPairing_tendsto o x y,
      dirPairing_ge_one o x y, dirPairing_le_mul o x y, dirPairing_self o x,
      dirPairing_dist_sq_ge o x y⟩,
   fun ι _ w hw X _ _ => weighted_l2_product ι w hw X,
   fun X _ _ p u => pointed_ultralimit X p u⟩
