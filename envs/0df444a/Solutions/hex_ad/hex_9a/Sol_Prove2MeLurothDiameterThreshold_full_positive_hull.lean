-- Prove2me | solution 1 for Prove2MeLurothDiameterThreshold.full_positive_hull
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:35:52.712893+00:00
-- url     : https://prove2.me/submissions/e3c6a77b-d124-41b8-b991-c6e5ea3a7692

import Definitions.hex_3b.hex_c3.Def_Prove2MeLurothDiameterThreshold

/-
The cylinder refinement is based on the mathematical outline in FORMALIZATION.md
(AlexisFimeyer). The alternating tail construction is from Cinna Davis's proof:
https://github.com/1337isnot1337/solved-conjectures/tree/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gravgaard-lee-diameter-condition

Here the lower endpoints increase to the target from strictly below. This gives
an infinite summand directly, without identifying the full compact closure.
-/
open Prove2MeLurothDiameterThreshold Finset Filter Topology

namespace PositiveHull
noncomputable section

private def r (d : ℕ) : ℝ := ((d : ℝ) * (d - 1))⁻¹
private def t (d : ℕ) : ℝ := (d : ℝ)⁻¹

variable {k l d : ℕ}

private lemma real_two (hd : 2 ≤ d) : (2 : ℝ) ≤ d := by exact_mod_cast hd

private lemma ratio (hd : 2 ≤ d) : 0 < r d ∧ r d ≤ 1 / 2 := by
  have h := real_two hd
  unfold r
  rw [← one_div]
  exact ⟨one_div_pos.mpr (by nlinarith), one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

private lemma digit (hd : 2 ≤ d) : t d = r d * (d - 1) := by
  have h := real_two hd
  have h' : 0 < (d : ℝ) - 1 := by linarith
  unfold t r
  field_simp

private lemma full (hd : 2 ≤ d) : (t d + r d) * (d - 1) = 1 := by
  have h := real_two hd
  have h' : 0 < (d : ℝ) - 1 := by linarith
  unfold t r
  field_simp
  ring

private lemma decreasing (hk : 2 ≤ k) (h : k ≤ d) : t d ≤ t k ∧ r d ≤ r k := by
  have hk' := real_two hk
  have h' : (k : ℝ) ≤ d := by exact_mod_cast h
  unfold t r
  simp only [← one_div]
  exact ⟨one_div_le_one_div_of_le (by linarith) h',
    one_div_le_one_div_of_le (by nlinarith) (by gcongr <;> linarith)⟩

private lemma fixed (hk : 2 ≤ k) : t k + r k * diameter k = diameter k := by
  have h := real_two hk
  have h' : 0 < (k : ℝ) - 1 := by linarith
  have h'' : 0 < (k : ℝ) * (k - 1) - 1 := by nlinarith
  unfold t r diameter
  field_simp
  ring

private lemma bounds (hk : 2 ≤ k) :
    0 < diameter k ∧ diameter k ≤ 1 ∧ diameter k * (k - 1) ≤ 1 := by
  have h := real_two hk
  have h' : 0 < (k : ℝ) - 1 := by linarith
  have h'' : 0 < (k : ℝ) * (k - 1) - 1 := by nlinarith
  unfold diameter
  refine ⟨by positivity, (div_le_iff₀ h'').2 (by nlinarith), ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ h'']
  nlinarith

private def term (a : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((a i : ℝ) * ∏ j ∈ range i, (a j : ℝ) * (a j - 1))⁻¹

private lemma shift (a : ℕ → ℕ) (i : ℕ) :
    term a (i + 1) = r (a 0) * term (fun j => a (j + 1)) i := by
  unfold term r
  rw [prod_range_succ']
  simp only [mul_inv_rev]
  ring

private lemma nonneg {a : ℕ → ℕ} (ha : ∀ i, 2 ≤ a i) : ∀ i, 0 ≤ term a i := by
  intro i
  unfold term
  refine inv_nonneg.mpr (mul_nonneg (by positivity) (prod_nonneg fun j _ => ?_))
  exact mul_nonneg (by positivity) (by linarith [real_two (ha j)])

private lemma partial_bound (hk : 2 ≤ k) (a : ℕ → ℕ) (ha : ∀ i, k ≤ a i) (n : ℕ) :
    ∑ i ∈ range n, term a i ≤ diameter k := by
  induction n generalizing a with
  | zero => simpa using (bounds hk).1.le
  | succ n ih =>
    rw [sum_range_succ']
    simp only [shift, ← mul_sum]
    have h0 : term a 0 = t (a 0) := by simp [term, t]
    rw [h0, add_comm]
    obtain ⟨h₁, h₂⟩ := decreasing hk (ha 0)
    exact (add_le_add h₁ ((mul_le_mul_of_nonneg_left (ih _ (fun i => ha (i+1)))
      (ratio (hk.trans (ha 0))).1.le).trans (mul_le_mul_of_nonneg_right h₂
        (bounds hk).1.le))).trans_eq (fixed hk)

private lemma unfold_value {a : ℕ → ℕ} (ha : ∀ i, 2 ≤ a i) :
    lurothValue a = t (a 0) + r (a 0) * lurothValue (fun j => a (j + 1)) := by
  have hs := summable_of_sum_range_le (nonneg ha) (partial_bound le_rfl a ha)
  change ∑' i, term a i = t (a 0) + r (a 0) * ∑' i, term (fun j => a (j+1)) i
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [shift, show term a 0 = t (a 0) by simp [term, t]]

private lemma code {a : ℕ → ℕ} (hk : 2 ≤ k) (ha : ∀ i, k ≤ a i) :
    lurothValue a ∈ lowerDigitSet k := ⟨a, fun i => ⟨hk.trans (ha i), ha i⟩, rfl⟩

private lemma peel {x : ℝ} (hx : x ∈ lowerDigitSet k) :
    ∃ d, k ≤ d ∧ ∃ y ∈ lowerDigitSet k, x = t d + r d * y := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a 0, (ha 0).2, _, ⟨fun i => a (i+1), fun i => ha (i+1), rfl⟩,
    unfold_value (fun i => (ha i).1)⟩

private lemma prepend (hk : 2 ≤ k) (hd : k ≤ d) {x : ℝ} (hx : x ∈ lowerDigitSet k) :
    t d + r d * x ∈ lowerDigitSet k := by
  obtain ⟨a, ha, rfl⟩ := hx
  let b : ℕ → ℕ := fun i => Nat.casesOn i d a
  have hb : ∀ i, k ≤ b i := by rintro (_|i); exact hd; exact (ha i).2
  have hu := unfold_value (fun i => hk.trans (hb i))
  exact hu ▸ code hk hb

private lemma value_bounds (hk : 2 ≤ k) {x : ℝ} (hx : x ∈ lowerDigitSet k) :
    0 < x ∧ x ≤ diameter k := by
  obtain ⟨a, ha, rfl⟩ := hx
  have h := nonneg (fun i => (ha i).1)
  have hb := partial_bound hk a (fun i => (ha i).2)
  refine ⟨?_, Real.tsum_le_of_sum_range_le h hb⟩
  have h0 : 0 < term a 0 := by
    have := real_two (ha 0).1
    simp only [term, range_zero, prod_empty, mul_one]
    positivity
  exact h0.trans_le ((summable_of_sum_range_le h hb).le_tsum 0 (fun i _ => h i))

private lemma unit_bound (hk : 2 ≤ k) {x : ℝ} (hx : x ∈ lowerDigitSet k) :
    x ≤ 1 ∧ x * (k - 1) ≤ 1 := by
  have h := (value_bounds hk hx).2
  exact ⟨h.trans (bounds hk).2.1, (mul_le_mul_of_nonneg_right h
    (by linarith [real_two hk])).trans (bounds hk).2.2⟩

/- A coding lemma for two synchronized digit streams. A zero second weight
also gives the one-stream case. -/
private structure Frame where
  p : ℝ
  q : ℝ
  z : ℝ

private lemma encode (hk : 2 ≤ k) (hl : 2 ≤ l) (T : Frame → Prop)
    (size : ∀ s, T s → 0 ≤ s.p ∧ 0 ≤ s.q ∧ 0 < s.z ∧ s.z ≤ s.p + s.q)
    (step : ∀ s, T s → ∃ d e, k ≤ d ∧ l ≤ e ∧
      T ⟨s.p * r d, s.q * r e, s.z - s.p * t d - s.q * t e⟩)
    (s : Frame) (hs : T s) :
    ∃ x ∈ lowerDigitSet k, ∃ y ∈ lowerDigitSet l, s.z = s.p * x + s.q * y := by
  let S := {s // T s}
  choose a b ha hb hnext using fun u : S => step u.val u.property
  let F : S → S := fun u => ⟨_, hnext u⟩
  let A := fun u : S => lurothValue (fun i => a (F^[i] u))
  let B := fun u : S => lurothValue (fun i => b (F^[i] u))
  have hA (u : S) : A u ∈ lowerDigitSet k := code hk fun i => ha _
  have hB (u : S) : B u ∈ lowerDigitSet l := code hl fun i => hb _
  have recA (u : S) : A u = t (a u) + r (a u) * A (F u) := by
    simpa only [Function.iterate_zero_apply, Function.iterate_succ_apply] using
      (unfold_value (a := fun i => a (F^[i] u)) (fun i => hk.trans (ha _)))
  have recB (u : S) : B u = t (b u) + r (b u) * B (F u) := by
    simpa only [Function.iterate_zero_apply, Function.iterate_succ_apply] using
      (unfold_value (a := fun i => b (F^[i] u)) (fun i => hl.trans (hb _)))
  let E (u : S) := u.val.z - (u.val.p * A u + u.val.q * B u)
  have err (n : ℕ) (u : S) : |E u| ≤ (1/2 : ℝ)^n * (u.val.p + u.val.q) := by
    obtain ⟨hp, hq, hz, hsum⟩ := size _ u.property
    induction n generalizing u with
    | zero =>
      have h₁ := mul_le_mul_of_nonneg_left (unit_bound hk (hA u)).1 hp
      have h₂ := mul_le_mul_of_nonneg_left (unit_bound hl (hB u)).1 hq
      unfold E
      rw [pow_zero, one_mul, abs_le]
      constructor <;> linarith [
        mul_nonneg hp (value_bounds hk (hA u)).1.le, mul_nonneg hq (value_bounds hl (hB u)).1.le]
    | succ n ih =>
      have eq : E u = E (F u) := by
        unfold E
        rw [recA u, recB u]
        change _ = u.val.z - u.val.p * t (a u) - u.val.q * t (b u) -
          (u.val.p * r (a u) * A (F u) + u.val.q * r (b u) * B (F u))
        ring
      rw [eq, pow_succ, mul_assoc]
      have hn := size _ (F u).property
      refine (ih (F u) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change u.val.p * r (a u) + u.val.q * r (b u) ≤ _
      linarith [mul_le_mul_of_nonneg_left (ratio (hk.trans (ha u))).2 hp,
        mul_le_mul_of_nonneg_left (ratio (hl.trans (hb u))).2 hq]
  let u : S := ⟨s, hs⟩
  refine ⟨_, hA u, _, hB u, sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_const (u.val.p + u.val.q)
  rw [zero_mul] at lim
  exact le_antisymm (ge_of_tendsto lim (Eventually.of_forall fun n => err n u)) (abs_nonneg _)

private lemma greedy (hk : 2 ≤ k) {p z : ℝ} (hz : 0 < z) (hp : z * (k - 1) ≤ p) :
    ∃ d, k ≤ d ∧ p * t d < z ∧ z ≤ p * (t d + r d) ∧ (z - p * t d) * d ≤ z := by
  have h := real_two hk
  have hp' : 0 < p := lt_of_lt_of_le (mul_pos hz (by linarith)) hp
  let d := ⌊p/z⌋₊ + 1
  have h₁ : p < z * d := by
    rw [mul_comm, ← div_lt_iff₀ hz]
    simpa [d] using Nat.lt_floor_add_one (p/z)
  have h₂ : z * (d - 1 : ℝ) ≤ p := by
    rw [mul_comm, ← le_div_iff₀ hz]
    simpa [d] using Nat.floor_le (show 0 ≤ p/z by positivity)
  have hd : k ≤ d := by
    by_contra! e
    have hd' : (d : ℝ) + 1 ≤ k := by exact_mod_cast e
    nlinarith
  have he := hk.trans hd
  have hh := real_two he
  have hd' : 0 < (d : ℝ) := by linarith
  have eq : p * t d * (d : ℝ) = p := by unfold t; field_simp
  refine ⟨d, hd, (mul_lt_mul_iff_left₀ hd').mp (by linarith), ?_, by linarith⟩
  apply (mul_le_mul_iff_left₀ (show 0 < (d : ℝ) - 1 by linarith)).mp
  rwa [mul_assoc p, full he, mul_one]

private lemma split_tail (hk : 2 ≤ k) (hl : 2 ≤ l) {p q z : ℝ} (hz : 0 < z)
    (hp : z * (k - 1) ≤ p) (hq : z * (l - 1) ≤ q) :
    ∃ x ∈ lowerDigitSet k, ∃ y ∈ lowerDigitSet l, z = p*x + q*y := by
  let T (s : Frame) := 0 < s.z ∧ s.z * (k - 1) ≤ s.p ∧ s.z ≤ s.q ∧
      (s.z * (l - 1) ≤ s.q ∨ s.z * (l - 1) ≤ s.p)
  have h₁ := real_two hk
  have h₂ := real_two hl
  refine encode hk hl T ?_ ?_ ⟨p,q,z⟩ ⟨hz, hp, by nlinarith, .inl hq⟩
  · rintro s ⟨h, a, b, _⟩
    exact ⟨by nlinarith, by linarith, h, by nlinarith⟩
  rintro s ⟨h, a, b, c⟩
  obtain ⟨d, hd, hd₁, hd₂, hd₃⟩ := greedy hk h a
  let u := s.z - s.p * t d
  have hu : 0 < u := sub_pos.mpr hd₁
  have hu₁ : u ≤ s.p * r d := by unfold u; linarith
  have hu₂ : u * (d : ℝ) ≤ s.z := hd₃
  have hd' : (k : ℝ) ≤ d := by exact_mod_cast hd
  have hu₃ : u * (l - 1) ≤ s.q := by
    rcases c with c | c
    · have : u ≤ s.z := by nlinarith
      nlinarith
    · have : (l : ℝ) - 1 ≤ d := by
        apply (mul_le_mul_iff_right₀ h).mp
        have heq : s.p * t d * d = s.p := by
          have : 0 < (d : ℝ) := by linarith
          unfold t
          field_simp
        nlinarith
      nlinarith
  obtain ⟨e, he, he₁, he₂, he₃⟩ := greedy hl hu hu₃
  let v := u - s.q * t e
  have hv : 0 < v := sub_pos.mpr he₁
  have hv₁ : v ≤ s.q * r e := by unfold v; linarith
  have hv₂ : v * e ≤ u := he₃
  have he' : (l : ℝ) ≤ e := by exact_mod_cast he
  have hde : (d : ℝ) ≤ e := by
    apply (mul_le_mul_iff_right₀ hu).mp
    have heq : s.q * t e * e = s.q := by
      have : 0 < (e : ℝ) := by linarith
      unfold t
      field_simp
    nlinarith
  exact ⟨d, e, hd, he, hv, show v * (k - 1) ≤ s.p * r d by nlinarith, hv₁,
    .inr (show v * (l - 1) ≤ s.p * r d by nlinarith)⟩

private def Live (k : ℕ) (x : ℝ) : Prop :=
  0 < x ∧ ∀ z < x, ∃ y ∈ lowerDigitSet k, z < y ∧ y < x

private lemma live_le (hk : 2 ≤ k) {x : ℝ} (h : Live k x) : x ≤ diameter k := by
  by_contra! e
  obtain ⟨_, hy, hz, _⟩ := h.2 _ e
  exact hz.not_ge (value_bounds hk hy).2

private lemma digit_order {e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e)
    (h : t e < t d + r d) : d ≤ e := by
  by_contra! h'
  have h'' : (e : ℝ) + 1 ≤ d := by exact_mod_cast h'
  have h₁ := real_two he
  have h₂ := real_two hd
  have ht : t e * e = 1 := by unfold t; field_simp
  have ht' : 0 < t e := by unfold t; positivity
  nlinarith [full hd, mul_lt_mul_of_pos_right h (show 0 < (d : ℝ) - 1 by linarith)]

private lemma live_step (hk : 2 ≤ k) {x : ℝ} (h : Live k x) :
    ∃ d, k ≤ d ∧ ∃ y, Live k y ∧ x = t d + r d * y := by
  obtain ⟨d, hd, h₁, h₂, _⟩ := greedy hk h.1
    ((mul_le_mul_of_nonneg_right (live_le hk h) (show 0 ≤ (k : ℝ) - 1 by
      linarith [real_two hk])).trans (bounds hk).2.2)
  rw [one_mul] at h₁ h₂
  have hr := (ratio (hk.trans hd)).1
  let y := (x - t d) / r d
  have hy : 0 < y := div_pos (sub_pos.mpr h₁) hr
  have eq : x = t d + r d * y := by
    unfold y
    field_simp
    ring
  refine ⟨d, hd, y, ⟨hy, ?_⟩, eq⟩
  intro z hz
  obtain ⟨w, hw, hw₁, hw₂⟩ := h.2 (max (t d) (t d + r d * z))
    (max_lt h₁ (by nlinarith))
  obtain ⟨hw₃, hw₄⟩ := max_lt_iff.mp hw₁
  obtain ⟨e, he, u, hu, rfl⟩ := peel hw
  have hr' := (ratio (hk.trans he)).1
  have hde : d = e := le_antisymm
    (digit_order (hk.trans hd) (hk.trans he) (by nlinarith [(value_bounds hk hu).1]))
    (digit_order (hk.trans he) (hk.trans hd) (by nlinarith [(unit_bound hk hu).1]))
  subst e
  exact ⟨u, hu, by nlinarith, by nlinarith⟩

private lemma live_mem (hk : 2 ≤ k) {x : ℝ} (h : Live k x) : x ∈ lowerDigitSet k := by
  let T (s : Frame) := 0 < s.p ∧ s.q = 0 ∧ ∃ y, Live k y ∧ s.z = s.p * y
  have hs : T ⟨1,0,x⟩ := ⟨one_pos, rfl, x, h, (one_mul x).symm⟩
  suffices ∃ u ∈ lowerDigitSet k, ∃ v ∈ lowerDigitSet 2, x = 1*u + 0*v by
    obtain ⟨u, hu, v, _, e⟩ := this
    simpa [e] using hu
  refine encode hk le_rfl T ?_ ?_ _ hs
  · rintro s ⟨hp,hq,y,hy,e⟩
    have hle := (live_le hk hy).trans (bounds hk).2.1
    exact ⟨hp.le, hq.ge, e.symm ▸ mul_pos hp hy.1, by nlinarith⟩
  rintro s ⟨hp,hq,y,hy,e⟩
  obtain ⟨d, hd, u, hu, hu'⟩ := live_step hk hy
  refine ⟨d,2,hd,le_rfl,mul_pos hp (ratio (hk.trans hd)).1, by simp [hq], u, hu, ?_⟩
  simp only [e, hq, hu']
  ring

private def Stem (k : ℕ) (u p : ℝ) : Prop :=
  0 < p ∧ ∀ y ∈ lowerDigitSet k, u + p*y ∈ lowerDigitSet k

private lemma rootStem (k : ℕ) : Stem k 0 1 := ⟨one_pos, by simp⟩

private lemma appendStem (hk : 2 ≤ k) {u p : ℝ} (h : Stem k u p) (hd : k ≤ d) :
    Stem k (u + p*t d) (p * r d) := by
  refine ⟨mul_pos h.1 (ratio (hk.trans hd)).1, fun y hy => ?_⟩
  convert h.2 _ (prepend hk hd hy) using 1
  ring

private lemma stem_small (hk : 2 ≤ k) {u p w : ℝ} (h : Stem k u p) (hw : u < w) :
    ∃ y ∈ lowerDigitSet k, u < y ∧ y < w := by
  obtain ⟨m, hm⟩ := exists_nat_gt (p / (w - u) + k)
  have hp := h.1
  have hp' := div_pos hp (sub_pos.mpr hw)
  have hm' : k ≤ m := by exact_mod_cast (show (k : ℝ) ≤ m by linarith)
  have hm'' := real_two (hk.trans hm')
  have hy : lurothValue (fun _ => m) ∈ lowerDigitSet m := code (hk.trans hm') fun _ => le_rfl
  have h₁ := (unit_bound (hk.trans hm') hy).2
  have h₂ := (value_bounds (hk.trans hm') hy).1
  have h₃ : p < ((m : ℝ) - 1) * (w-u) := (div_lt_iff₀ (sub_pos.mpr hw)).mp
    (by linarith [real_two hk])
  refine ⟨_, h.2 _ (code hk (a := fun _ => m) (fun _ => hm')), by nlinarith, ?_⟩
  nlinarith [mul_lt_mul_of_pos_right h₃ h₂, mul_le_mul_of_nonneg_right h₁ (sub_pos.mpr hw).le]

private lemma shrink (hk : 2 ≤ k) {x : ℝ} (hx : x ∈ lowerDigitSet k) (n : ℕ) :
    ∃ u p, Stem k u p ∧ p ≤ (1/2 : ℝ)^n ∧ ∃ y ∈ lowerDigitSet k, x = u + p*y := by
  induction n with
  | zero => exact ⟨0,1,rootStem k,by simp,x,hx,by ring⟩
  | succ n ih =>
    obtain ⟨u,p,hp,hb,y,hy,e⟩ := ih
    obtain ⟨d,hd,z,hz,rfl⟩ := peel hy
    refine ⟨_,_,appendStem hk hp hd, ?_,z,hz,by rw [e]; ring⟩
    rw [pow_succ]
    exact mul_le_mul hb (ratio (hk.trans hd)).2 (ratio (hk.trans hd)).1.le (by positivity)

private lemma repair (hk : 2 ≤ k) (hl : 2 ≤ l) {x u q : ℝ}
    (hx : x ∈ lowerDigitSet k) (hu : Stem l u q) :
    ∃ a ∈ lowerDigitSet k, ∃ b ∈ lowerDigitSet l, a + b = x + u := by
  have hs : 0 < (l : ℝ) - 1 := by linarith [real_two hl]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hu.1 hs) (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨v,p,hp,hb,y,hy,e⟩ := shrink hk hx n
  have h₁ := mul_le_mul_of_nonneg_left (unit_bound hk hy).2 hp.1.le
  have h₂ := mul_le_mul_of_nonneg_left (unit_bound hk hy).1 hp.1.le
  obtain ⟨a,ha,b,hb',h⟩ := split_tail hk hl (mul_pos hp.1 (value_bounds hk hy).1)
    (p := p) (q := q) (by linarith)
    ((le_div_iff₀ hs).mp (le_trans (by linarith) (hb.trans hn.le)))
  exact ⟨_,hp.2 _ ha,_,hu.2 _ hb',by linarith⟩

/- In a cell, digits less than d have been ruled out at the current prefix.
The scale of the child with digit d is b. -/
private structure Cell where
  x : ℝ
  p : ℝ
  d : ℕ

private def Cell.ok (c : Cell) (k : ℕ) : Prop :=
  Stem k c.x c.p ∧ 0 ≤ c.x ∧ c.p ≤ 1 ∧ k ≤ c.d
private def Cell.b (c : Cell) := c.p * r c.d
private def Cell.w (c : Cell) (k : ℕ) := c.p * t c.d + c.b * diameter k

private lemma ratio_le_digit (h : 2 ≤ d) : r d ≤ t d := by
  rw [digit h]
  nlinarith [(ratio h).1, real_two h]

private lemma width_bounds {c : Cell} (hk : 2 ≤ k) (hc : c.ok k) :
    0 < c.b ∧ 0 ≤ c.w k ∧ c.w k ^ 2 ≤ 4 * c.b := by
  have hd := hk.trans hc.2.2.2
  have h := real_two hd
  have hp := hc.1.1
  have hb : 0 < c.b := mul_pos hp (ratio hd).1
  have ht := mul_le_mul_of_nonneg_left (ratio_le_digit hd) hp.le
  have eq : t c.d ^ 2 + r c.d * t c.d = r c.d := by
    have : 0 < (c.d : ℝ) - 1 := by linarith
    unfold t r
    field_simp
    ring
  have hsq : t c.d ^ 2 ≤ r c.d := by
    nlinarith [(ratio hd).1, ratio_le_digit hd]
  have hsq' : (c.p * t c.d)^2 ≤ c.b := by
    rw [mul_pow]
    exact mul_le_mul (by nlinarith [hc.2.2.1]) hsq (sq_nonneg _) hp.le
  change c.b ≤ _ at ht
  have hw : 0 ≤ c.w k := add_nonneg (hb.le.trans ht) (mul_nonneg hb.le (bounds hk).1.le)
  have hle : c.w k ≤ 2 * (c.p * t c.d) := by
    unfold Cell.w
    nlinarith [(bounds hk).2.1]
  exact ⟨hb, hw, by nlinarith⟩

private lemma adjacent (hd : 2 ≤ d) :
    t (d+1) + r (d+1) = t d ∧ r d ≤ 3*r (d+1) := by
  have h := real_two hd
  have h' : 0 < (d : ℝ) - 1 := by linarith
  unfold t r
  push_cast
  simp only [add_sub_cancel_right]
  constructor
  · field_simp
  · field_simp
    nlinarith

private lemma split_cell {c : Cell} (hk : 2 ≤ k) (hc : c.ok k) {z H : ℝ}
    (hH : (1 - diameter k) * c.b ≤ H)
    (hz : c.x < z) (hz' : z ≤ c.x + c.w k + H) :
    ∃ v : Cell, v.ok k ∧ c.x ≤ v.x ∧ v.x < z ∧ z ≤ v.x + v.w k + H ∧
      v.b ≤ c.b ∧ diameter k * c.b ≤ v.w k ∧ c.b ≤ 3 * (c.w k - v.w k) := by
  obtain ⟨hp,hx,hp',hd⟩ := hc
  have h := hk.trans hd
  have hb : 0 < c.b := mul_pos hp.1 (ratio h).1
  have hb' : c.b ≤ c.p * t c.d := mul_le_mul_of_nonneg_left (ratio_le_digit h) hp.1.le
  have ha := bounds hk
  by_cases e : c.x + c.p * t c.d < z
  · let v : Cell := ⟨c.x + c.p * t c.d,c.b,k⟩
    have hw : v.w k = c.b * diameter k := by
      change c.b * t k + c.b * r k * diameter k = _
      rw [mul_assoc, ← mul_add, fixed hk]
    have h₁ : c.b ≤ 1 := by
      unfold Cell.b
      nlinarith [hp.1, (ratio h).2]
    have hv : v.ok k := ⟨appendStem hk hp hd, by dsimp [v]; linarith, h₁, le_rfl⟩
    refine ⟨v,hv,by dsimp [v]; linarith,e,?_,?_,?_,?_⟩
    · rw [hw]
      change z ≤ c.x + c.p * t c.d + c.b * diameter k + H
      unfold Cell.w at hz'
      linarith
    · change c.b * r k ≤ c.b
      nlinarith [(ratio hk).2]
    · rw [hw, mul_comm]
    · rw [hw]
      unfold Cell.w
      linarith
  · let v : Cell := ⟨c.x,c.p,c.d+1⟩
    have hv : v.ok k := ⟨hp,hx,hp',hd.trans (Nat.le_succ _)⟩
    have hv' : v.b ≤ c.b := mul_le_mul_of_nonneg_left
      (decreasing h (Nat.le_succ _)).2 hp.1.le
    have hv'' : c.b ≤ 3 * v.b := by
      change c.p * r c.d ≤ 3 * (c.p * r (c.d + 1))
      linarith [mul_le_mul_of_nonneg_left (adjacent h).2 hp.1.le]
    have hw : v.w k = c.p * t c.d - (1 - diameter k) * v.b := by
      change c.p * t (c.d+1) + (c.p * r (c.d+1)) * diameter k =
        c.p * t c.d - (1 - diameter k) * (c.p * r (c.d+1))
      rw [← (adjacent h).1]
      ring
    have hgap := mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr ha.2.1)
    refine ⟨v,hv,le_rfl,hz,?_,hv',?_,?_⟩
    · change z ≤ c.x + v.w k + H
      linarith
    · linarith
    · unfold Cell.w at *
      linarith [mul_le_mul_of_nonneg_left hv' ha.1.le]

variable {n : ℕ} {K : Fin n → ℕ}
private def total (K : Fin n → ℕ) (C : Fin n → Cell) := ∑ i, (C i).w (K i)
private def base (C : Fin n → Cell) := ∑ i, (C i).x
private def Safe (K : Fin n → ℕ) (x : ℝ) (C : Fin n → Cell) :=
  (∀ i, (C i).ok (K i)) ∧ base C < x ∧ x ≤ base C + total K C ∧
  ∀ i j, diameter (K i) * (C j).b ≤ (C i).w (K i)

private lemma replace_sum {α : Type} (f : Fin n → α → ℝ) (C : Fin n → α)
    (i : Fin n) (v : α) :
    ∑ j, f j (Function.update C i v j) = (∑ j, f j (C j)) - f i (C i) + f i v := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => f j (C j)) (mem_univ i)]
  rw [Function.update_self]
  have he : ∑ j ∈ univ.erase i, f j (Function.update C i v j) =
      ∑ j ∈ univ.erase i, f j (C j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  ring

private lemma refine_box [Nonempty (Fin n)] (hk : ∀ i, 2 ≤ K i) (h : 1 ≤ totalDiameter K)
    {x : ℝ} {C : Fin n → Cell} (hc : Safe K x C) :
    ∃ D, Safe K x D ∧ (∀ i, (C i).x ≤ (D i).x) ∧
      (∀ i, (C i).w (K i)^2 ≤ 12 * (total K C - total K D)) := by
  obtain ⟨i, _, hm⟩ := exists_max_image univ (fun i => (C i).b) univ_nonempty
  have hb := (width_bounds (hk i) (hc.1 i)).1
  have hH : (1 - diameter (K i)) * (C i).b ≤ total K C - (C i).w (K i) := by
    have h₁ : 1 - diameter (K i) ≤ ∑ j ∈ univ.erase i, diameter (K j) := by
      unfold totalDiameter at h
      rw [← add_sum_erase _ _ (mem_univ i)] at h
      linarith
    refine (mul_le_mul_of_nonneg_right h₁ hb.le).trans ?_
    unfold total
    rw [sum_mul, ← add_sum_erase univ (fun j => (C j).w (K j)) (mem_univ i),
      add_sub_cancel_left]
    exact sum_le_sum fun j _ => hc.2.2.2 j i
  obtain ⟨v,hv,hv₁,hv₂,hv₃,hv₄,hv₅,hv₆⟩ := split_cell (hk i) (hc.1 i) hH
    (z := x - base C + (C i).x) (by linarith [hc.2.1]) (by linarith [hc.2.2.1])
  let D := Function.update C i v
  have hd : D i = v := Function.update_self ..
  have hd' (j) (e : j ≠ i) : D j = C j := Function.update_of_ne e ..
  have h₁ : base D = base C - (C i).x + v.x := replace_sum (fun _ (c : Cell) => c.x) C i v
  have h₂ : total K D = total K C - (C i).w (K i) + v.w (K i) :=
    replace_sum (fun j (c : Cell) => c.w (K j)) C i v
  have h₃ (j) : (D j).b ≤ (C i).b := by
    by_cases e : j = i
    · subst j; rwa [hd]
    · rw [hd' j e]; exact hm _ (mem_univ _)
  refine ⟨D, ⟨?_, by linarith, by linarith, ?_⟩, ?_, ?_⟩
  · intro j
    by_cases e : j = i
    · subst j; rwa [hd]
    · rw [hd' j e]; exact hc.1 j
  · intro j m
    refine (mul_le_mul_of_nonneg_left (h₃ m) (bounds (hk j)).1.le).trans ?_
    by_cases e : j = i
    · subst j; rwa [hd]
    · rw [hd' j e]; exact hc.2.2.2 j i
  · intro j
    by_cases e : j = i
    · subst j; rwa [hd]
    · rw [hd' j e]
  · intro j
    linarith [(width_bounds (hk j) (hc.1 j)).2.2, hm j (mem_univ j)]

private lemma representation [Nonempty (Fin n)] (hk : ∀ i, 2 ≤ K i) (h : 1 ≤ totalDiameter K)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 (totalDiameter K)) :
    ∃ y : Fin n → ℝ, x = ∑ i, y i ∧ (∃ i, y i ∈ lowerDigitSet (K i)) ∧
      ∀ i, y i ∈ lowerDigitSet (K i) ∨ ∃ p, Stem (K i) (y i) p := by
  let R (i : Fin n) : Cell := ⟨0,1,K i⟩
  have hR : Safe K x R := by
    have hw (i) : (R i).w (K i) = diameter (K i) := by
      simpa [R, Cell.w, Cell.b] using fixed (hk i)
    have hb : base R = 0 := by simp [base,R]
    refine ⟨fun i => ⟨rootStem _,le_rfl,le_rfl,le_rfl⟩, hb.symm ▸ hx.1, ?_, ?_⟩
    · rw [hb, zero_add]
      simpa only [total, hw, totalDiameter] using hx.2
    · intro i j
      rw [hw]
      change diameter (K i) * (1 * r (K j)) ≤ diameter (K i)
      nlinarith [(bounds (hk i)).1, (ratio (hk j)).2]
  let S := {C // Safe K x C}
  choose next hsafe hmono hstep using fun c : S => refine_box hk h c.property
  let F : S → S := fun c => ⟨_,hsafe c⟩
  let U (m : ℕ) := F^[m] (⟨R,hR⟩ : S)
  let C (m : ℕ) := (U m).val
  have good (m) : Safe K x (C m) := (U m).property
  have succ (m) : C (m+1) = next (U m) := by
    unfold C U
    rw [Function.iterate_succ_apply']
  let W (m : ℕ) := total K (C m)
  have wn (m i) : 0 ≤ (C m i).w (K i) :=
    (width_bounds (hk i) ((good m).1 i)).2.1
  have wd (m i) : (C m i).w (K i)^2 ≤ 12 * (W m - W (m+1)) := by
    unfold W
    rw [succ]
    exact hstep (U m) i
  have wa : Antitone W := by
    apply antitone_nat_of_succ_le
    intro m
    obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    nlinarith [wd m i]
  have wb : BddBelow (Set.range W) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m,rfl⟩
    exact sum_nonneg fun i _ => wn m i
  have wl := tendsto_atTop_ciInf wa wb
  have diff := ((wl.sub (wl.comp (tendsto_add_atTop_nat 1))).const_mul 12).sqrt
  rw [sub_self, mul_zero, Real.sqrt_zero] at diff
  have small (i) : Tendsto (fun m => (C m i).w (K i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds diff
      (fun m => wn m i) (fun m => Real.le_sqrt_of_sq_le (wd m i))
  have wt : Tendsto W atTop (𝓝 0) := by
    simpa [W, total] using tendsto_finsetSum univ (fun i _ => small i)
  let f (i : Fin n) (m : ℕ) := (C m i).x
  have fm (i) : Monotone (f i) := by
    apply monotone_nat_of_le_succ
    intro m
    unfold f
    rw [succ]
    exact hmono (U m) i
  have fb (i) : BddAbove (Set.range (f i)) := by
    refine ⟨x, ?_⟩
    rintro _ ⟨m,rfl⟩
    exact le_trans (single_le_sum (f := fun j => f j m)
      (fun j _ => ((good m).1 j).2.1) (mem_univ i)) (good m).2.1.le
  let y (i : Fin n) := ⨆ m, f i m
  have fy (i m) : f i m ≤ y i := le_ciSup (fb i) m
  have fl (i) : Tendsto (f i) atTop (𝓝 (y i)) := tendsto_atTop_ciSup (fm i) (fb i)
  have bl : Tendsto (fun m => base (C m)) atTop (𝓝 (∑ i, y i)) :=
    tendsto_finsetSum univ fun i _ => fl i
  have eq : x = ∑ i, y i := by
    have lo := bl.add wt
    rw [add_zero] at lo
    exact le_antisymm (ge_of_tendsto lo (Eventually.of_forall fun m => (good m).2.2.1))
      (le_of_tendsto bl (Eventually.of_forall fun m => (good m).2.1.le))
  have live (i) (hi : ∀ m, f i m < y i) : y i ∈ lowerDigitSet (K i) := by
    refine live_mem (hk i) ⟨lt_of_le_of_lt (((good 0).1 i).2.1) (hi 0), ?_⟩
    intro z hz
    obtain ⟨m,hm⟩ := ((fl i).eventually (lt_mem_nhds hz)).exists
    obtain ⟨a,ha,h₁,h₂⟩ := stem_small (hk i) (((good m).1 i).1) (hi m)
    exact ⟨a,ha,lt_trans hm h₁,h₂⟩
  refine ⟨y,eq,?_,?_⟩
  · by_contra! bad
    have stable : ∀ᶠ m in atTop, ∀ i, f i m = y i := by
      rw [eventually_all]
      intro i
      have hne := mt (live i) (bad i)
      push Not at hne
      obtain ⟨m,hm⟩ := hne
      exact (eventually_ge_atTop m).mono fun a ha => le_antisymm (fy i a) (hm.trans (fm i ha))
    obtain ⟨m,hm⟩ := stable.exists
    have he : base (C m) = ∑ i, y i := sum_congr rfl fun i _ => hm i
    exact (good m).2.1.ne (he.trans eq.symm)
  · intro i
    by_cases hi : ∀ m, f i m < y i
    · exact .inl (live i hi)
    push Not at hi
    obtain ⟨m,hm⟩ := hi
    rw [le_antisymm hm (fy i m)]
    exact .inr ⟨_,((good m).1 i).1⟩

private lemma finish (hk : ∀ i, 2 ≤ K i) (i : Fin n) (s : Finset (Fin n))
    (y : Fin n → ℝ) (hi : y i ∈ lowerDigitSet (K i))
    (hy : ∀ j, y j ∈ lowerDigitSet (K j) ∨ j ∈ s ∧ ∃ p, Stem (K j) (y j) p) :
    (∑ j, y j) ∈ familySum K := by
  induction s using Finset.induction_on generalizing y with
  | empty => exact ⟨y,by simpa using hy,rfl⟩
  | @insert j s hj ih =>
    by_cases e : y j ∈ lowerDigitSet (K j)
    · refine ih y hi fun m => ?_
      by_cases hm : m = j
      · subst m; exact .inl e
      simpa [hm] using hy m
    have ne : j ≠ i := by rintro rfl; contradiction
    obtain ⟨p,hp⟩ := ((hy j).resolve_left e).2
    obtain ⟨a,ha,b,hb,h⟩ := repair (hk i) (hk j) hi hp
    let z := Function.update (Function.update y i a) j b
    have zi : z i = a := by simp [z,ne.symm]
    have zj : z j = b := by simp [z]
    have eq : (∑ m, z m) = ∑ m, y m := by
      have h₁ := replace_sum (fun _ (v : ℝ) => v) y i a
      have h₂ := replace_sum (fun _ (v : ℝ) => v) (Function.update y i a) j b
      rw [Function.update_of_ne ne] at h₂
      unfold z
      linarith
    rw [← eq]
    refine ih z (by rwa [zi]) fun m => ?_
    by_cases h₁ : m = j
    · subst m; exact .inl (by rwa [zj])
    by_cases h₂ : m = i
    · subst m; exact .inl (by rwa [zi])
    simpa [z,h₁,h₂] using hy m

end
end PositiveHull

open PositiveHull

theorem solution (n : ℕ) (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i)
    (h : 1 ≤ totalDiameter k) :
    familySum k = Set.Ioc 0 (totalDiameter k) := by
  have hn : Nonempty (Fin n) := by
    by_contra e
    have := not_nonempty_iff.mp e
    norm_num [totalDiameter] at h
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨sum_pos (fun i _ => (value_bounds (hk i) (hy i)).1) univ_nonempty,
      sum_le_sum (fun i _ => (value_bounds (hk i) (hy i)).2)⟩
  · intro hx
    obtain ⟨y,rfl,⟨i,hi⟩,hy⟩ := representation hk h hx
    exact finish hk i univ y hi (by simpa using hy)
