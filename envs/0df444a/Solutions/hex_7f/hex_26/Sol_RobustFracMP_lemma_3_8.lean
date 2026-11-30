-- Prove2me | solution 1 for RobustFracMP.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:37:08.774345+00:00
-- url     : https://prove2.me/submissions/78081f6a-d046-41c3-bbca-3883619341ae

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
namespace L38
open RobustFracMP.Core

/-- splitting the ball of radius `r` into the half ball and the ring -/
theorem ball_split {P : Type*} [Fintype P] [MetricSpace P] (z : ℕ) (β : ℝ) (q : P) (r : ℝ)
    (hr : 0 < r) (f : P → ℝ) :
    ∑ t ∈ ball z β q r, f t = ∑ t ∈ ball z β q (r / 2), f t + ∑ t ∈ ring z β q (r / 2), f t := by
  classical
  simp only [ball, ring, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h1 : β * dist q t ^ z ≤ r / 2
  · rw [if_pos (show β * dist q t ^ z ≤ r by linarith), if_pos h1,
      if_neg (show ¬ (r / 2 < β * dist q t ^ z ∧ β * dist q t ^ z ≤ 2 * (r / 2)) by
        intro h; linarith [h.1]), add_zero]
  · by_cases h0 : β * dist q t ^ z ≤ r
    · rw [if_pos h0, if_neg h1, if_pos (show r / 2 < β * dist q t ^ z ∧
        β * dist q t ^ z ≤ 2 * (r / 2) from ⟨by linarith, by linarith⟩), zero_add]
    · rw [if_neg h0, if_neg h1, if_neg (show ¬ (r / 2 < β * dist q t ^ z ∧
        β * dist q t ^ z ≤ 2 * (r / 2)) by intro h; linarith [h.2]), add_zero]

theorem lemma38 {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (β : ℝ) (hβ : 0 < β) (p q : P) :
    mpRadius z dist β lam p ≤
      mpRadius z dist β lam q + 2 ^ (z - 1) * β * dist p q ^ z +
        1 / ((ball z β q (mpRadius z dist β lam q / 2)).card : ℝ) *
          (∑ t ∈ ball z β q (mpRadius z dist β lam q / 2), (2 ^ (z - 1) - 1) * β * dist t q ^ z +
            ∑ t ∈ ring z β q (mpRadius z dist β lam q / 2),
              (mpRadius z dist β lam q - β * dist t q ^ z)) := by
  classical
  have hg := good_dist (P := P) hz hβ hlam
  have hrqpos : 0 < mpRadius z dist β lam q := radius_pos hg
  have heq := eq12 (P := P) hz hβ hlam q
  rw [ball_split z β q _ hrqpos] at heq
  generalize mpRadius z dist β lam q = rq at hrqpos heq ⊢
  have hqB : q ∈ ball z β q (rq / 2) := by
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, dist_self,
      zero_pow (show z ≠ 0 by omega), mul_zero]
    linarith
  have hcard : (0:ℝ) < (ball z β q (rq / 2)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨q, hqB⟩
  generalize hB : ball z β q (rq / 2) = B at hqB hcard heq ⊢
  generalize hR : ring z β q (rq / 2) = R at heq ⊢
  set S := ∑ t ∈ B, (2 ^ (z - 1) - 1) * β * dist t q ^ z + ∑ t ∈ R, (rq - β * dist t q ^ z)
    with hS
  set X := rq + 2 ^ (z - 1) * β * dist p q ^ z + 1 / (B.card : ℝ) * S with hX
  apply radius_le hg
  have key : ∀ t, rq + 1 / (B.card : ℝ) * S - 2 ^ (z - 1) * β * dist q t ^ z ≤
      X - β * dist p t ^ z := by
    intro t
    have h := fact21 hz p t q
    have h2 : β * dist p t ^ z ≤ 2 ^ (z - 1) * β * dist p q ^ z + 2 ^ (z - 1) * β * dist q t ^ z :=
      calc β * dist p t ^ z ≤ β * (2 ^ (z - 1) * (dist p q ^ z + dist q t ^ z)) :=
            mul_le_mul_of_nonneg_left h hβ.le
        _ = _ := by ring
    rw [hX]; linarith
  have hlow : ∑ t ∈ B, (rq + 1 / (B.card : ℝ) * S - 2 ^ (z - 1) * β * dist q t ^ z) ≤
      Phi z dist β p X := by
    unfold Phi
    calc ∑ t ∈ B, (rq + 1 / (B.card : ℝ) * S - 2 ^ (z - 1) * β * dist q t ^ z)
        ≤ ∑ t ∈ B, max (X - β * dist p t ^ z) 0 :=
          Finset.sum_le_sum (fun t _ => le_trans (key t) (le_max_left _ _))
      _ ≤ ∑ t, max (X - β * dist p t ^ z) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => le_max_right _ _)
  have e1 : ∑ t ∈ B, (rq + 1 / (B.card : ℝ) * S - 2 ^ (z - 1) * β * dist q t ^ z) =
      ∑ t ∈ B, (rq - β * dist q t ^ z) - ∑ t ∈ B, (2 ^ (z - 1) - 1) * β * dist t q ^ z +
        (B.card : ℝ) * (1 / (B.card : ℝ) * S) := by
    rw [← Finset.sum_sub_distrib, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [dist_comm t q]; push_cast; ring
  have e2 : (B.card : ℝ) * (1 / (B.card : ℝ) * S) = S := by field_simp
  have e3 : ∑ t ∈ R, (rq - β * dist t q ^ z) = ∑ t ∈ R, (rq - β * dist q t ^ z) :=
    Finset.sum_congr rfl (fun t _ => by rw [dist_comm t q])
  rw [hS] at e2
  linarith

end L38
end RobustFracMP

theorem solution {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (β : ℝ) (hβ : 0 < β) (p q : P) :
    RobustFracMP.mpRadius z dist β lam p ≤
      RobustFracMP.mpRadius z dist β lam q + 2 ^ (z - 1) * β * dist p q ^ z +
        1 / ((RobustFracMP.ball z β q (RobustFracMP.mpRadius z dist β lam q / 2)).card : ℝ) *
          (∑ t ∈ RobustFracMP.ball z β q (RobustFracMP.mpRadius z dist β lam q / 2),
              (2 ^ (z - 1) - 1) * β * dist t q ^ z +
            ∑ t ∈ RobustFracMP.ring z β q (RobustFracMP.mpRadius z dist β lam q / 2),
              (RobustFracMP.mpRadius z dist β lam q - β * dist t q ^ z)) :=
  RobustFracMP.L38.lemma38 z hz lam hlam β hβ p q
