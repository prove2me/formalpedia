-- Prove2me | solution 1 for RobustFracMP.claim_3_21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:38:19.639196+00:00
-- url     : https://prove2.me/submissions/5c18f357-d22c-4656-99df-1b0235209352

import Mathlib
import Definitions.hex_fe.hex_c9.Def_RobustFracMP_fracCost
import Definitions.hex_8c.hex_90.Def_RobustFracMP_optFL
import Definitions.hex_e0.hex_c9.Def_RobustFracMP_mpOutput
import Definitions.hex_07.hex_51.Def_RobustFracMP_ball
import Definitions.hex_79.hex_a0.Def_RobustFracMP_ring
import Definitions.hex_b5.hex_85.Def_RobustFracMP_xBeta

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RobustFracMP
namespace Core

/-- the left-hand side of (8) -/
noncomputable def Phi {P : Type*} [Fintype P] (z : ℕ) (D : P → P → ℝ) (β : ℝ) (p : P) (r : ℝ) :
    ℝ := ∑ q, max (r - β * D p q ^ z) 0

section
variable {P : Type*} [Fintype P] (z : ℕ) (D : P → P → ℝ) (β : ℝ) (p : P)

theorem Phi_mono {r s : ℝ} (h : r ≤ s) : Phi z D β p r ≤ Phi z D β p s := by
  unfold Phi
  apply Finset.sum_le_sum
  intro q _
  exact max_le_max (by linarith) le_rfl

theorem Phi_le_add {r s : ℝ} (h : r ≤ s) :
    Phi z D β p s ≤ Phi z D β p r + (Fintype.card P : ℝ) * (s - r) := by
  unfold Phi
  have : ∀ q, max (s - β * D p q ^ z) 0 ≤ max (r - β * D p q ^ z) 0 + (s - r) := by
    intro q
    rcases le_total (s - β * D p q ^ z) 0 with h1 | h1
    · rw [max_eq_right h1]; have := le_max_right (r - β * D p q ^ z) 0; linarith
    · rw [max_eq_left h1]; have := le_max_left (r - β * D p q ^ z) 0; linarith
  calc ∑ q, max (s - β * D p q ^ z) 0 ≤ ∑ q, (max (r - β * D p q ^ z) 0 + (s - r)) :=
        Finset.sum_le_sum (fun q _ => this q)
    _ = _ := by rw [Finset.sum_add_distrib]; simp; ring

theorem Phi_nonneg (r : ℝ) : 0 ≤ Phi z D β p r :=
  Finset.sum_nonneg (fun q _ => le_max_right _ _)

variable {z D β p}

theorem Phi_neg_eq (hβ : 0 ≤ β) (hD : ∀ p q, 0 ≤ D p q) {r : ℝ} (hr : r ≤ 0) :
    Phi z D β p r = 0 := by
  unfold Phi
  apply Finset.sum_eq_zero
  intro q _
  have : 0 ≤ β * D p q ^ z := mul_nonneg hβ (pow_nonneg (hD p q) z)
  exact max_eq_right (by linarith)

theorem Phi_add_le (hz : 1 ≤ z) (hDpp : D p p = 0) {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    Phi z D β p r + (s - r) ≤ Phi z D β p s := by
  classical
  unfold Phi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hp : ∀ t : ℝ, 0 ≤ t → max (t - β * D p p ^ z) 0 = t := by
    intro t ht
    rw [hDpp, zero_pow (by omega), mul_zero, sub_zero, max_eq_left ht]
  rw [hp r hr, hp s (le_trans hr h)]
  have : ∑ x ∈ Finset.univ.erase p, max (r - β * D p x ^ z) 0 ≤
      ∑ x ∈ Finset.univ.erase p, max (s - β * D p x ^ z) 0 :=
    Finset.sum_le_sum (fun q _ => max_le_max (by linarith) le_rfl)
  linarith

/-- Hypotheses on the distance function under which (8) is well posed. -/
structure Good (z : ℕ) (D : P → P → ℝ) (β lam : ℝ) : Prop where
  hz : 1 ≤ z
  hβ : 0 < β
  hlam : 0 < lam
  hD : ∀ p q, 0 ≤ D p q
  hDpp : ∀ p, D p p = 0

variable {lam : ℝ}

theorem Phi_ge_self (hg : Good z D β lam) {r : ℝ} (hr : 0 ≤ r) : r ≤ Phi z D β p r := by
  have := Phi_add_le (z := z) (D := D) (β := β) (p := p) hg.hz (hg.hDpp p) le_rfl hr
  have h0 := Phi_neg_eq (z := z) (D := D) (β := β) (p := p) hg.hβ.le hg.hD (le_refl (0:ℝ))
  linarith

theorem bdd (hg : Good z D β lam) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∑ q, max (r - β * D p q ^ z) 0 ≤ lam} := by
  refine ⟨lam, fun r hr => ?_⟩
  have := Phi_ge_self (p := p) hg hr.1
  unfold Phi at this
  linarith [hr.2]

theorem mem_zero (hg : Good z D β lam) :
    (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ ∑ q, max (r - β * D p q ^ z) 0 ≤ lam} := by
  refine ⟨le_rfl, ?_⟩
  have := Phi_neg_eq (z := z) (D := D) (β := β) (p := p) hg.hβ.le hg.hD (le_refl (0:ℝ))
  unfold Phi at this; rw [this]; exact hg.hlam.le

/-- (i): any `r ≥ 0` with `Φ(r) ≤ λ` is at most the radius. -/
theorem le_radius (hg : Good z D β lam) {r : ℝ} (hr : 0 ≤ r) (h : Phi z D β p r ≤ lam) :
    r ≤ mpRadius z D β lam p :=
  le_csSup (bdd hg) ⟨hr, h⟩

theorem radius_nonneg (hg : Good z D β lam) : 0 ≤ mpRadius z D β lam p :=
  le_csSup (bdd hg) (mem_zero hg)

theorem radius_le_lam (hg : Good z D β lam) : mpRadius z D β lam p ≤ lam :=
  csSup_le ⟨0, mem_zero hg⟩ (fun r hr => by
    have := Phi_ge_self (p := p) hg hr.1
    unfold Phi at this
    linarith [hr.2])

theorem Phi_radius_le (hg : Good z D β lam) : Phi z D β p (mpRadius z D β lam p) ≤ lam := by
  set R := mpRadius z D β lam p
  have hc : (0 : ℝ) < Fintype.card P := by
    have : Nonempty P := ⟨p⟩
    exact_mod_cast Fintype.card_pos
  by_contra hcon
  push Not at hcon
  set δ := (Phi z D β p R - lam) / (Fintype.card P : ℝ)
  have hδ : 0 < δ := div_pos (by linarith) hc
  obtain ⟨r, hrS, hr⟩ := exists_lt_of_lt_csSup ⟨0, mem_zero hg⟩ (show R - δ < R by linarith)
  have hrR : r ≤ R := le_csSup (bdd hg) hrS
  have h1 := Phi_le_add z D β p hrR
  have h2 : Phi z D β p r ≤ lam := hrS.2
  have h3 : (Fintype.card P : ℝ) * (R - r) < (Fintype.card P : ℝ) * δ :=
    mul_lt_mul_of_pos_left (by linarith) hc
  have h4 : (Fintype.card P : ℝ) * δ = Phi z D β p R - lam := by
    simp only [δ]; field_simp
  linarith

theorem Phi_radius_ge (hg : Good z D β lam) : lam ≤ Phi z D β p (mpRadius z D β lam p) := by
  set R := mpRadius z D β lam p
  have hc : (0 : ℝ) < Fintype.card P := by
    have : Nonempty P := ⟨p⟩
    exact_mod_cast Fintype.card_pos
  by_contra hcon
  push Not at hcon
  set s := R + (lam - Phi z D β p R) / (Fintype.card P : ℝ)
  have hδ : 0 < (lam - Phi z D β p R) / (Fintype.card P : ℝ) := div_pos (by linarith) hc
  have h1 := Phi_le_add z D β p (show R ≤ s by linarith)
  have h4 : (Fintype.card P : ℝ) * (s - R) = lam - Phi z D β p R := by
    simp only [s]; field_simp; ring
  have hs : s ≤ R := le_radius hg (by linarith [radius_nonneg (p := p) hg]) (by linarith)
  linarith

theorem Phi_radius (hg : Good z D β lam) : Phi z D β p (mpRadius z D β lam p) = lam :=
  le_antisymm (Phi_radius_le hg) (Phi_radius_ge hg)

theorem radius_pos (hg : Good z D β lam) : 0 < mpRadius z D β lam p := by
  rcases (radius_nonneg (p := p) hg).lt_or_eq with h | h
  · exact h
  · have := Phi_radius (p := p) hg
    rw [← h, Phi_neg_eq hg.hβ.le hg.hD le_rfl] at this
    exact absurd this hg.hlam.ne

/-- (ii): any `r` with `Φ(r) ≥ λ` is at least the radius. -/
theorem radius_le (hg : Good z D β lam) {r : ℝ} (h : lam ≤ Phi z D β p r) :
    mpRadius z D β lam p ≤ r := by
  by_contra hcon
  push Not at hcon
  set R := mpRadius z D β lam p
  rcases le_or_gt r 0 with hr | hr
  · rw [Phi_neg_eq hg.hβ.le hg.hD hr] at h
    exact absurd h (not_le.2 hg.hlam)
  · have := Phi_add_le (z := z) (D := D) (β := β) (p := p) hg.hz (hg.hDpp p) hr.le hcon.le
    rw [Phi_radius hg] at this
    linarith

/-- (iii): `Φ(r) < λ` and `r ≥ 0` give `r < R`. -/
theorem lt_radius (hg : Good z D β lam) {r : ℝ} (h : Phi z D β p r < lam) :
    r < mpRadius z D β lam p := by
  by_contra hcon
  push Not at hcon
  have := Phi_mono z D β p hcon
  rw [Phi_radius hg] at this
  linarith

theorem radius_unique (hg : Good z D β lam) {r : ℝ} (h : Phi z D β p r = lam) :
    r = mpRadius z D β lam p := by
  apply le_antisymm
  · rcases le_or_gt r 0 with hr | hr
    · exact le_trans hr (radius_nonneg hg)
    · exact le_radius hg hr.le h.le
  · exact radius_le hg h.ge

end

section metric
variable {P : Type*} [Fintype P] [MetricSpace P]

theorem good_dist {z : ℕ} {β lam : ℝ} (hz : 1 ≤ z) (hβ : 0 < β) (hlam : 0 < lam) :
    Good z (dist : P → P → ℝ) β lam :=
  ⟨hz, hβ, hlam, fun _ _ => dist_nonneg, fun _ => dist_self _⟩

/-- the sum over the ball -/
theorem Phi_eq_sum_ball {z : ℕ} {β : ℝ} (p : P) (r : ℝ) :
    Phi z dist β p r = ∑ q ∈ ball z β p r, (r - β * dist p q ^ z) := by
  unfold Phi
  rw [ball, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  split_ifs with hq
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by push Not at hq; linarith)]

/-- eq. (12) -/
theorem eq12 {z : ℕ} {β lam : ℝ} (hz : 1 ≤ z) (hβ : 0 < β) (hlam : 0 < lam) (p : P) :
    ∑ q ∈ ball z β p (mpRadius z dist β lam p), (mpRadius z dist β lam p - β * dist p q ^ z)
      = lam := by
  rw [← Phi_eq_sum_ball]
  exact Phi_radius (good_dist (P := P) hz hβ hlam)

end metric

theorem add_pow_succ_le (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (k + 1) ≤ 2 ^ k * (a ^ (k + 1) + b ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 : 0 ≤ (a - b) * (a ^ (k + 1) - b ^ (k + 1)) := by
      rcases le_total a b with h | h
      · have := pow_le_pow_left₀ ha h (k + 1)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have := pow_le_pow_left₀ hb h (k + 1)
        exact mul_nonneg (by linarith) (by linarith)
    have h2 : (a + b) * (a ^ (k + 1) + b ^ (k + 1)) ≤ 2 * (a ^ (k + 2) + b ^ (k + 2)) := by
      have e : 2 * (a ^ (k + 2) + b ^ (k + 2)) - (a + b) * (a ^ (k + 1) + b ^ (k + 1))
          = (a - b) * (a ^ (k + 1) - b ^ (k + 1)) := by ring
      linarith
    calc (a + b) ^ (k + 1 + 1) = (a + b) * (a + b) ^ (k + 1) := by ring
      _ ≤ (a + b) * (2 ^ k * (a ^ (k + 1) + b ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = 2 ^ k * ((a + b) * (a ^ (k + 1) + b ^ (k + 1))) := by ring
      _ ≤ 2 ^ k * (2 * (a ^ (k + 2) + b ^ (k + 2))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ (k + 1) * (a ^ (k + 1 + 1) + b ^ (k + 1 + 1)) := by ring

/-- Fact 2.1 -/
theorem fact21 {P : Type*} [MetricSpace P] {z : ℕ} (hz : 1 ≤ z) (p q t : P) :
    dist p q ^ z ≤ 2 ^ (z - 1) * (dist p t ^ z + dist t q ^ z) := by
  obtain ⟨k, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by omega⟩
  calc dist p q ^ (k + 1) ≤ (dist p t + dist t q) ^ (k + 1) :=
        pow_le_pow_left₀ dist_nonneg (dist_triangle p t q) _
    _ ≤ 2 ^ k * (dist p t ^ (k + 1) + dist t q ^ (k + 1)) :=
        add_pow_succ_le k _ _ dist_nonneg dist_nonneg
    _ = 2 ^ (k + 1 - 1) * (dist p t ^ (k + 1) + dist t q ^ (k + 1)) := by simp

end Core
end RobustFracMP


set_option autoImplicit false

namespace RobustFracMP
namespace DIS321
open RobustFracMP.Core

variable {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]

/-- second form of Lemma 3.7 -/
theorem loc {z : ℕ} (hz : 1 ≤ z) {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (p q : P) :
    mpRadius z dist β lam p ≤ 2 ^ (z - 1) * (mpRadius z dist β lam q + β * dist p q ^ z) := by
  have hg := good_dist (P := P) hz hβ hlam
  apply radius_le hg
  have hq := Phi_radius (p := q) hg
  have ha : (1:ℝ) ≤ 2 ^ (z - 1) := one_le_pow₀ (by norm_num)
  have h1 : 2 ^ (z - 1) * Phi z dist β q (mpRadius z dist β lam q) ≤
      Phi z dist β p (2 ^ (z - 1) * (mpRadius z dist β lam q + β * dist p q ^ z)) := by
    unfold Phi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have hf := fact21 (P := P) hz p t q
    have : 2 ^ (z - 1) * (mpRadius z dist β lam q - β * dist q t ^ z) ≤
        2 ^ (z - 1) * (mpRadius z dist β lam q + β * dist p q ^ z) - β * dist p t ^ z := by
      have := mul_le_mul_of_nonneg_left hf hβ.le
      nlinarith
    rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2 ^ (z - 1)), mul_zero]
    exact max_le_max (by linarith) le_rfl
  rw [hq] at h1
  nlinarith

/-- Lemma 3.5 at radius r/2 -/
theorem card_half {z : ℕ} (hz : 1 ≤ z) {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (q : P) :
    ((ball z β q (mpRadius z dist β lam q / 2)).card : ℝ) * mpRadius z dist β lam q ≤ 2 * lam := by
  have hg := good_dist (P := P) hz hβ hlam
  have hq := Phi_radius (p := q) hg
  unfold Phi at hq
  have : ∑ t ∈ ball z β q (mpRadius z dist β lam q / 2), mpRadius z dist β lam q / 2 ≤
      ∑ t, max (mpRadius z dist β lam q - β * dist q t ^ z) 0 := by
    calc ∑ t ∈ ball z β q (mpRadius z dist β lam q / 2), mpRadius z dist β lam q / 2
        ≤ ∑ t ∈ ball z β q (mpRadius z dist β lam q / 2),
            max (mpRadius z dist β lam q - β * dist q t ^ z) 0 := by
          apply Finset.sum_le_sum
          intro t ht
          simp only [ball, Finset.mem_filter] at ht
          exact le_max_of_le_left (by linarith [ht.2])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun t _ _ => le_max_right _ _)
  rw [Finset.sum_const, nsmul_eq_mul, hq] at this
  linarith

theorem key (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (x : P → P → ℝ)
    (hx : Feasible x (mpOutput (P := P) z dist (1 / 2 ^ (z + 1)) lam))
    (yt : P → ℝ) (hyt : ∀ q, yt q ≤ mpOutput (P := P) z dist (1 / 2 ^ (z + 1)) lam q) :
    ∑ p, ∑ q ∈ Finset.univ.filter (fun q =>
        1 / 2 ^ (z + 1) * dist p q ^ z ≤
          1 / (3 * 2 ^ (z - 1)) * mpRadius z dist (1 / 2 ^ (z + 1)) lam p),
      max (x p q - yt q) 0 * mpRadius z dist (1 / 2 ^ (z + 1)) lam p ≤
    3 * 2 ^ (z - 1) * lam *
      (∑ p, mpOutput (P := P) z dist (1 / 2 ^ (z + 1)) lam p - ∑ p, yt p) := by
  set b : ℝ := 1 / 2 ^ (z + 1) with hb
  have hb0 : 0 < b := by positivity
  set a : ℝ := 2 ^ (z - 1) with ha
  have ha0 : 0 < a := by positivity
  set R : P → ℝ := fun p => mpRadius z dist b lam p with hR
  set ys : P → ℝ := mpOutput (P := P) z dist b lam with hys
  have hg := good_dist (P := P) hz hb0 hlam
  have hR0 : ∀ p, 0 ≤ R p := fun p => radius_nonneg hg
  have hdiff : ∀ q, 0 ≤ ys q - yt q := fun q => by linarith [hyt q]
  -- g p q
  let g : P → P → ℝ := fun p q =>
    if b * dist q p ^ z ≤ R q / 2 then (ys q - yt q) * (3 / 2 * a * R q) else 0
  have hfg : ∀ p q, q ∈ Finset.univ.filter (fun q => b * dist p q ^ z ≤ 1 / (3 * a) * R p) →
      max (x p q - yt q) 0 * R p ≤ g p q := by
    intro p q hq
    rw [Finset.mem_filter] at hq
    have hc := hq.2
    have hl := loc (P := P) hz hb0 hlam p q
    change R p ≤ a * (R q + b * dist p q ^ z) at hl
    have h3 : a * (b * dist p q ^ z) ≤ R p / 3 := by
      have := mul_le_mul_of_nonneg_left hc ha0.le
      have e : a * (1 / (3 * a) * R p) = R p / 3 := by field_simp
      linarith
    have hRp : R p ≤ 3 / 2 * a * R q := by nlinarith
    have hclose : b * dist q p ^ z ≤ R q / 2 := by
      rw [dist_comm]
      have : 1 / (3 * a) * R p ≤ 1 / (3 * a) * (3 / 2 * a * R q) :=
        mul_le_mul_of_nonneg_left hRp (by positivity)
      have e : 1 / (3 * a) * (3 / 2 * a * R q) = R q / 2 := by field_simp
      linarith
    simp only [g, if_pos hclose]
    have hm : max (x p q - yt q) 0 ≤ ys q - yt q :=
      max_le (by linarith [hx.2.2 p q]) (hdiff q)
    calc max (x p q - yt q) 0 * R p ≤ (ys q - yt q) * R p :=
          mul_le_mul_of_nonneg_right hm (hR0 p)
      _ ≤ (ys q - yt q) * (3 / 2 * a * R q) := mul_le_mul_of_nonneg_left hRp (hdiff q)
  have hg0 : ∀ p q, 0 ≤ g p q := by
    intro p q; simp only [g]; split_ifs
    · exact mul_nonneg (hdiff q) (by have := hR0 q; positivity)
    · exact le_rfl
  have step1 : ∑ p, ∑ q ∈ Finset.univ.filter (fun q => b * dist p q ^ z ≤ 1 / (3 * a) * R p),
      max (x p q - yt q) 0 * R p ≤ ∑ p, ∑ q, g p q := by
    apply Finset.sum_le_sum; intro p _
    calc _ ≤ ∑ q ∈ Finset.univ.filter (fun q => b * dist p q ^ z ≤ 1 / (3 * a) * R p), g p q :=
          Finset.sum_le_sum (fun q hq => hfg p q hq)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun q _ _ => hg0 p q)
  have step2 : ∀ q, ∑ p, g p q ≤ 3 * a * lam * (ys q - yt q) := by
    intro q
    have e : ∑ p, g p q = ((ball z b q (R q / 2)).card : ℝ) * ((ys q - yt q) * (3 / 2 * a * R q)) := by
      simp only [g]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [e]
    have hc := card_half (P := P) hz hb0 hlam q
    change ((ball z b q (R q / 2)).card : ℝ) * R q ≤ 2 * lam at hc
    have : ((ball z b q (R q / 2)).card : ℝ) * ((ys q - yt q) * (3 / 2 * a * R q))
        = (((ball z b q (R q / 2)).card : ℝ) * R q) * ((ys q - yt q) * (3 / 2 * a)) := by ring
    rw [this]
    calc _ ≤ (2 * lam) * ((ys q - yt q) * (3 / 2 * a)) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg (hdiff q) (by positivity))
      _ = _ := by ring
  calc _ = ∑ p, ∑ q ∈ Finset.univ.filter (fun q => b * dist p q ^ z ≤ 1 / (3 * a) * R p),
      max (x p q - yt q) 0 * R p := rfl
    _ ≤ ∑ p, ∑ q, g p q := step1
    _ = ∑ q, ∑ p, g p q := Finset.sum_comm
    _ ≤ ∑ q, 3 * a * lam * (ys q - yt q) := Finset.sum_le_sum (fun q _ => step2 q)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]

end DIS321
end RobustFracMP

theorem solution {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (x : P → P → ℝ)
    (hx : RobustFracMP.Feasible x (RobustFracMP.mpOutput (P := P) z dist (1 / 2 ^ (z + 1)) lam))
    (yt : P → ℝ) (hyt : ∀ q, yt q ≤ RobustFracMP.mpOutput (P := P) z dist (1 / 2 ^ (z + 1)) lam q) :
    ∑ p, ∑ q ∈ Finset.univ.filter (fun q =>
        1 / 2 ^ (z + 1) * dist p q ^ z ≤
          1 / (3 * 2 ^ (z - 1)) * RobustFracMP.mpRadius z dist (1 / 2 ^ (z + 1)) lam p),
      max (x p q - yt q) 0 * RobustFracMP.mpRadius z dist (1 / 2 ^ (z + 1)) lam p ≤
    3 * 2 ^ (z - 1) * lam *
      (∑ p, RobustFracMP.mpOutput (P := P) z dist (1 / 2 ^ (z + 1)) lam p - ∑ p, yt p) :=
  RobustFracMP.DIS321.key z hz lam hlam x hx yt hyt
