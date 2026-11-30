-- Prove2me | solution 2 for RobustFracMP.claim_3_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:39:28.720152+00:00
-- url     : https://prove2.me/submissions/e55ee57e-f5d7-43f3-8d5b-7d56d13d514e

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
namespace Den
open RobustFracMP.Core

variable {P : Type*} [Fintype P] [MetricSpace P]

theorem mem_ball {z : ℕ} {β : ℝ} {p q : P} {r : ℝ} : q ∈ ball z β p r ↔ β * dist p q ^ z ≤ r := by
  simp [ball]

theorem ball_mono {z : ℕ} {β : ℝ} (p : P) {r s : ℝ} (h : r ≤ s) : ball z β p r ⊆ ball z β p s := by
  intro q hq
  rw [mem_ball] at hq ⊢
  linarith

theorem tri {z : ℕ} (hz : 1 ≤ z) {β : ℝ} (hβ : 0 < β) (p q t : P) :
    β * dist p q ^ z ≤ 2 ^ (z - 1) * (β * dist p t ^ z + β * dist t q ^ z) := by
  calc β * dist p q ^ z ≤ β * (2 ^ (z - 1) * (dist p t ^ z + dist t q ^ z)) :=
        mul_le_mul_of_nonneg_left (fact21 hz p q t) hβ.le
    _ = _ := by ring

theorem claim310 {z : ℕ} (hz : 1 ≤ z) {lam : ℝ} (hlam : 0 < lam) {β : ℝ} (hβ : 0 < β) (p : P) :
    1 / 2 ^ z * lam ≤
      ∑ q ∈ ball z β p (2 ^ z * mpRadius z dist β lam p), mpRadius z dist β lam q := by
  classical
  set r : P → ℝ := fun q => mpRadius z dist β lam q with hr
  have hg := good_dist (P := P) hz hβ hlam
  have rnn : ∀ q, 0 ≤ r q := fun q => radius_nonneg hg
  have h2z : (1:ℝ) ≤ 2 ^ z := one_le_pow₀ (by norm_num)
  have h2z1 : (2:ℝ) ^ (z-1) ≤ 2 ^ z := pow_le_pow_right₀ (by norm_num) (by omega)
  suffices H : ∀ n, ∀ p : P, (Finset.univ.filter (fun q => r q < r p)).card = n →
      1 / 2 ^ z * lam ≤ ∑ q ∈ ball z β p (2 ^ z * r p), r q from H _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hn
  by_cases hcase : ∀ q ∈ ball z β p (r p), 1 / 2 ^ z * (r p - β * dist p q ^ z) ≤ r q
  · have e12 : ∑ q ∈ ball z β p (r p), (r p - β * dist p q ^ z) = lam := eq12 hz hβ hlam p
    calc 1 / 2 ^ z * lam = ∑ q ∈ ball z β p (r p), 1 / 2 ^ z * (r p - β * dist p q ^ z) := by
          rw [← Finset.mul_sum, e12]
      _ ≤ ∑ q ∈ ball z β p (r p), r q := Finset.sum_le_sum hcase
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (ball_mono p (le_mul_of_one_le_left (rnn p) h2z)) (fun q _ _ => rnn q)
  · push Not at hcase
    obtain ⟨t, ht, hlt⟩ := hcase
    rw [mem_ball] at ht
    have hdnn : 0 ≤ β * dist p t ^ z := by positivity
    have htp : r t < r p := by
      have h0 : 0 ≤ r p - β * dist p t ^ z := by linarith
      have : 1 / 2 ^ z * (r p - β * dist p t ^ z) ≤ r p - β * dist p t ^ z := by
        calc _ ≤ 1 * (r p - β * dist p t ^ z) :=
              mul_le_mul_of_nonneg_right (by rw [div_le_one (by positivity)]; exact h2z) h0
          _ = _ := one_mul _
      linarith
    have hsub : Finset.univ.filter (fun q => r q < r t) ⊂
        Finset.univ.filter (fun q => r q < r p) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨t, by simp [htp], by simp⟩
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        linarith
    have IH := ih _ (hn ▸ Finset.card_lt_card hsub) t rfl
    refine le_trans IH (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => rnn q))
    intro q hq
    rw [mem_ball] at hq ⊢
    have h2t : 2 ^ z * r t < r p - β * dist p t ^ z := by
      have := mul_lt_mul_of_pos_left hlt (show (0:ℝ) < 2 ^ z by positivity)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
      linarith
    calc β * dist p q ^ z ≤ 2 ^ (z - 1) * (β * dist p t ^ z + β * dist t q ^ z) := tri hz hβ p q t
      _ ≤ 2 ^ (z - 1) * r p := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 2 ^ z * r p := mul_le_mul_of_nonneg_right h2z1 (rnn p)

theorem claim311 {z : ℕ} (hz : 1 ≤ z) {lam : ℝ} (hlam : 0 < lam) {α γ : ℝ} (hα0 : 0 < α)
    (hγ : 1 ≤ γ)
    (h13 : ∀ β : ℝ, 0 < β → ∀ p : P,
      α * lam ≤ ∑ q ∈ ball z β p (γ * mpRadius z dist β lam p), mpRadius z dist β lam q) :
    ∀ β : ℝ, 0 < β → ∀ p : P,
      min (2 * α) 1 * lam ≤
        ∑ q ∈ ball z β p (2 ^ (2 * z) * γ * mpRadius z dist β lam p), mpRadius z dist β lam q := by
  classical
  intro β hβ p
  set r : P → ℝ := fun q => mpRadius z dist β lam q with hr
  have hg := good_dist (P := P) hz hβ hlam
  have rnn : ∀ q, 0 ≤ r q := fun q => radius_nonneg hg
  have h13' : ∀ q, α * lam ≤ ∑ x ∈ ball z β q (γ * r q), r x := fun q => h13 β hβ q
  have h2z : (1:ℝ) ≤ 2 ^ z := one_le_pow₀ (by norm_num)
  have e1 : (2:ℝ) ^ z = 2 ^ (z - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  have e2 : (2:ℝ) ^ (2 * z) = 2 ^ z * 2 ^ z := by rw [two_mul, pow_add]
  have hmin : min (2 * α) 1 * lam ≤ lam := by
    have := min_le_right (2 * α) 1
    nlinarith
  have hγr : r p ≤ γ * r p := le_mul_of_one_le_left (rnn p) hγ
  have h0 : 0 ≤ γ * r p := le_trans (rnn p) hγr
  have hBig : γ * r p ≤ 2 ^ z * γ * r p := by
    rw [mul_assoc]; exact le_mul_of_one_le_left h0 h2z
  have pmem : p ∈ ball z β p (2 ^ z * γ * r p) := by
    rw [mem_ball, dist_self, zero_pow (by omega), mul_zero]
    exact le_trans h0 hBig
  obtain ⟨qs, hqs, hmin_q⟩ := Finset.exists_min_image (ball z β p (2 ^ z * γ * r p)) r ⟨p, pmem⟩
  have hqp : r qs ≤ r p := hmin_q p pmem
  rw [mem_ball] at hqs
  by_cases hcase : ∀ t ∈ ball z β qs (r qs), r qs ≤ r t
  · have hsub : ball z β qs (r qs) ⊆ ball z β p (2 ^ (2 * z) * γ * r p) := by
      intro t ht
      rw [mem_ball] at ht ⊢
      calc β * dist p t ^ z ≤ 2 ^ (z - 1) * (β * dist p qs ^ z + β * dist qs t ^ z) :=
            tri hz hβ p t qs
        _ ≤ 2 ^ (z - 1) * (2 ^ z * γ * r p + 2 ^ z * γ * r p) :=
            mul_le_mul_of_nonneg_left (add_le_add hqs (by linarith)) (by positivity)
        _ = 2 ^ (2 * z) * γ * r p := by rw [e2, e1]; ring
    have e12 : ∑ t ∈ ball z β qs (r qs), (r qs - β * dist qs t ^ z) = lam := eq12 hz hβ hlam qs
    calc min (2 * α) 1 * lam ≤ lam := hmin
      _ = ∑ t ∈ ball z β qs (r qs), (r qs - β * dist qs t ^ z) := e12.symm
      _ ≤ ∑ t ∈ ball z β qs (r qs), r t := Finset.sum_le_sum (fun t ht => by
          have := hcase t ht
          have : 0 ≤ β * dist qs t ^ z := by positivity
          linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => rnn q)
  · push Not at hcase
    obtain ⟨t, ht, htlt⟩ := hcase
    rw [mem_ball] at ht
    have htp : r t < r p := lt_of_lt_of_le htlt hqp
    have hγt : γ * r t ≤ γ * r p := mul_le_mul_of_nonneg_left htp.le (by linarith)
    have hdisj : Disjoint (ball z β t (γ * r t)) (ball z β p (γ * r p)) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [mem_ball] at hq1 hq2
      have hm : t ∈ ball z β p (2 ^ z * γ * r p) := by
        rw [mem_ball]
        calc β * dist p t ^ z ≤ 2 ^ (z - 1) * (β * dist p q ^ z + β * dist q t ^ z) :=
              tri hz hβ p t q
          _ ≤ 2 ^ (z - 1) * (γ * r p + γ * r p) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [dist_comm q t]
              linarith
          _ = 2 ^ z * γ * r p := by rw [e1]; ring
      have := hmin_q t hm
      linarith
    have hsub1 : ball z β t (γ * r t) ⊆ ball z β p (2 ^ (2 * z) * γ * r p) := by
      intro q hq
      rw [mem_ball] at hq ⊢
      have hB' : β * dist qs q ^ z ≤ 2 ^ (z - 1) * (2 * (γ * r p)) := by
        calc _ ≤ 2 ^ (z - 1) * (β * dist qs t ^ z + β * dist t q ^ z) := tri hz hβ qs q t
          _ ≤ 2 ^ (z - 1) * (2 * (γ * r p)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith
      calc β * dist p q ^ z ≤ 2 ^ (z - 1) * (β * dist p qs ^ z + β * dist qs q ^ z) :=
            tri hz hβ p q qs
        _ ≤ 2 ^ (z - 1) * (2 ^ z * γ * r p + 2 ^ (z - 1) * (2 * (γ * r p))) :=
            mul_le_mul_of_nonneg_left (add_le_add hqs hB') (by positivity)
        _ = 2 ^ (2 * z) * γ * r p := by rw [e2, e1]; ring
    have hsub2 : ball z β p (γ * r p) ⊆ ball z β p (2 ^ (2 * z) * γ * r p) := by
      apply ball_mono
      rw [mul_assoc]
      exact le_mul_of_one_le_left h0 (one_le_pow₀ (by norm_num))
    calc min (2 * α) 1 * lam ≤ 2 * α * lam := mul_le_mul_of_nonneg_right (min_le_left _ _) hlam.le
      _ = α * lam + α * lam := by ring
      _ ≤ ∑ x ∈ ball z β t (γ * r t), r x + ∑ x ∈ ball z β p (γ * r p), r x :=
          add_le_add (h13' t) (h13' p)
      _ = ∑ x ∈ ball z β t (γ * r t) ∪ ball z β p (γ * r p), r x := (Finset.sum_union hdisj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub1 hsub2)
          (fun q _ _ => rnn q)

theorem lemma39_iter {z : ℕ} (hz : 1 ≤ z) {lam : ℝ} (hlam : 0 < lam) :
    ∀ i : ℕ, ∀ β : ℝ, 0 < β → ∀ p : P,
      min ((2:ℝ) ^ i / 2 ^ z) 1 * lam ≤
        ∑ q ∈ ball z β p (2 ^ ((2 * i + 1) * z) * mpRadius z dist β lam p),
          mpRadius z dist β lam q := by
  intro i
  induction i with
  | zero =>
    intro β hβ p
    have := claim310 hz hlam hβ p
    simp only [pow_zero, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
    rw [min_eq_left (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))]
    exact this
  | succ i ih =>
    intro β hβ p
    have e : (2 * (i + 1) + 1) * z = 2 * z + (2 * i + 1) * z := by ring
    have hpow : (2:ℝ) ^ ((2 * (i + 1) + 1) * z) = 2 ^ (2 * z) * 2 ^ ((2 * i + 1) * z) := by
      rw [e, pow_add]
    rw [hpow]
    by_cases hα : (2:ℝ) ^ i / 2 ^ z < 1
    · have hα0 : 0 < (2:ℝ) ^ i / 2 ^ z := by positivity
      have h := claim311 hz hlam hα0 (γ := 2 ^ ((2 * i + 1) * z)) (one_le_pow₀ (by norm_num))
        (fun β hβ p => by have := ih β hβ p; rwa [min_eq_left hα.le] at this) β hβ p
      have e2 : (2:ℝ) ^ (i + 1) / 2 ^ z = 2 * (2 ^ i / 2 ^ z) := by rw [pow_succ]; ring
      rw [e2]
      exact h
    · push Not at hα
      have h1 : 1 ≤ (2:ℝ) ^ (i + 1) / 2 ^ z := by
        refine le_trans hα ?_
        rw [pow_succ]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : (0:ℝ) < 2 ^ i := by positivity
        linarith
      rw [min_eq_right h1, one_mul]
      have := ih β hβ p
      rw [min_eq_right hα, one_mul] at this
      have hg := good_dist (P := P) hz hβ hlam
      refine le_trans this (Finset.sum_le_sum_of_subset_of_nonneg (ball_mono p ?_)
        (fun q _ _ => radius_nonneg hg))
      have h5 : (0:ℝ) ≤ 2 ^ ((2 * i + 1) * z) * mpRadius z dist β lam p :=
        mul_nonneg (by positivity) (radius_nonneg hg)
      rw [mul_assoc]
      exact le_mul_of_one_le_left h5 (one_le_pow₀ (by norm_num))

theorem lemma39 {z : ℕ} (hz : 1 ≤ z) {lam : ℝ} (hlam : 0 < lam) {β : ℝ} (hβ : 0 < β) (p : P) :
    lam ≤ ∑ q ∈ ball z β p (2 ^ (2 * z ^ 2 + z) * mpRadius z dist β lam p),
      mpRadius z dist β lam q := by
  have := lemma39_iter hz hlam z β hβ p
  rw [div_self (by positivity), min_self, one_mul] at this
  have e : (2 * z + 1) * z = 2 * z ^ 2 + z := by ring
  rw [e] at this
  exact this

end Den
end RobustFracMP

open RobustFracMP in
theorem solution {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (α γ : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 1 ≤ γ)
    (h13 : ∀ β : ℝ, 0 < β → ∀ p : P,
      α * lam ≤ ∑ q ∈ ball z β p (γ * mpRadius z dist β lam p), mpRadius z dist β lam q) :
    ∀ β : ℝ, 0 < β → ∀ p : P,
      min (2 * α) 1 * lam ≤
        ∑ q ∈ ball z β p (2 ^ (2 * z) * γ * mpRadius z dist β lam p), mpRadius z dist β lam q :=
  RobustFracMP.Den.claim311 hz hlam hα0 hγ h13
