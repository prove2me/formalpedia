-- Prove2me | solution 1 for RobustFracMP.lemma_3_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:05:19.078133+00:00
-- url     : https://prove2.me/submissions/8b9d329e-f8b8-483e-820c-3da8393d0963

import Mathlib
import Definitions.hex_fe.hex_c9.Def_RobustFracMP_fracCost
import Definitions.hex_8c.hex_90.Def_RobustFracMP_optFL
import Definitions.hex_e0.hex_c9.Def_RobustFracMP_mpOutput
import Definitions.hex_07.hex_51.Def_RobustFracMP_ball
import Definitions.hex_79.hex_a0.Def_RobustFracMP_ring
import Definitions.hex_b5.hex_85.Def_RobustFracMP_xBeta
import Theorems.hex_fd.hex_c6.Thm_RobustFracMP_claim_3_13
import Theorems.hex_87.hex_ba.Thm_RobustFracMP_lemma_3_9
import Theorems.hex_7f.hex_26.Thm_RobustFracMP_lemma_3_8
import Theorems.hex_7d.hex_60.Thm_RobustFracMP_lemma_3_7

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
namespace L316
open RobustFracMP.Core

/-- Claim 3.17, pointwise (far pairs). -/
theorem far_arith (lam rp rq β d a : ℝ) (hlam : 0 < lam) (hrp : 0 ≤ rp) (hrq : 0 ≤ rq)
    (hbd : 0 ≤ β * d) (ha : 1 ≤ a) (hfar : ¬ 3 * (2 * a) * (β * d) ≤ 2 * rp) :
    max (1 / lam * max (rp - β * d) 0 - rq / lam) 0 * rp ≤
      3 * (2 * a) * (1 / lam * max (rp - β * d) 0) * (β * d) := by
  push Not at hfar
  have hx : 0 ≤ 1 / lam * max (rp - β * d) 0 := mul_nonneg (by positivity) (le_max_right _ _)
  generalize 1 / lam * max (rp - β * d) 0 = x at hx ⊢
  generalize β * d = bd at hbd hfar ⊢
  have hy : 0 ≤ rq / lam := div_nonneg hrq hlam.le
  have h1 : max (x - rq / lam) 0 ≤ x := max_le (by linarith) hx
  calc max (x - rq / lam) 0 * rp ≤ x * rp := mul_le_mul_of_nonneg_right h1 hrp
    _ ≤ x * (3 * a * bd) := mul_le_mul_of_nonneg_left (by linarith) hx
    _ ≤ 3 * (2 * a) * x * bd := by
      nlinarith [mul_nonneg (mul_nonneg hx hbd) (show (0:ℝ) ≤ a by linarith)]

/-- Claim 3.18, pointwise (close pairs). -/
theorem close_arith (lam rp rq β d S n a : ℝ) (hlam : 0 < lam) (hrp : 0 ≤ rp) (hrq : 0 < rq)
    (hbd : 0 ≤ β * d) (hS : 0 ≤ S) (hn : 0 < n) (ha : 1 ≤ a)
    (h7 : rp ≤ a * (rq + β * d)) (h8 : rp ≤ rq + a * β * d + 1 / n * S)
    (hclose : 3 * (2 * a) * (β * d) ≤ 2 * rp) :
    β * d ≤ rq / 2 ∧
    max (1 / lam * max (rp - β * d) 0 - rq / lam) 0 * rp ≤
      3 * (2 * a) * (1 / lam * max (rp - β * d) 0) * (β * d) + 2 * a * rq / lam * (1 / n * S) := by
  have h8' : rp ≤ rq + a * (β * d) + 1 / n * S := by
    have : a * β * d = a * (β * d) := by ring
    linarith
  have hSn : 0 ≤ 1 / n * S := mul_nonneg (by positivity) hS
  generalize 1 / n * S = T at h8' hSn ⊢
  generalize β * d = bd at hbd hclose h7 h8' ⊢
  have hbd3 : bd ≤ rp / 3 := by nlinarith [mul_nonneg (sub_nonneg.2 ha) hbd]
  have habd : 3 * (a * bd) ≤ rp := by nlinarith
  have h7' : rp ≤ a * rq + a * bd := by nlinarith
  have hrp2 : rp ≤ 3 / 2 * (a * rq) := by linarith
  have hbdq : bd ≤ rq / 2 := by
    by_contra hc
    push Not at hc
    have : 0 < a * (6 * bd - 3 * rq) := mul_pos (by linarith) (by linarith)
    nlinarith
  refine ⟨hbdq, ?_⟩
  rw [max_eq_left (show 0 ≤ rp - bd by linarith)]
  set W := (a - 1) * bd + T with hW
  have hW0 : 0 ≤ W := by nlinarith [mul_nonneg (sub_nonneg.2 ha) hbd]
  have hstep : 1 / lam * (rp - bd) - rq / lam ≤ W / lam := by
    rw [show 1 / lam * (rp - bd) - rq / lam = (rp - bd - rq) / lam by ring]
    exact div_le_div_of_nonneg_right (by rw [hW]; linarith) hlam.le
  have hmax : max (1 / lam * (rp - bd) - rq / lam) 0 ≤ W / lam :=
    max_le hstep (div_nonneg hW0 hlam.le)
  have hnum : (a - 1) * bd * rp + T * rp ≤ 3 * (2 * a) * (rp - bd) * bd + 2 * a * rq * T := by
    have e1 : (a - 1) * bd * rp ≤ 3 * (2 * a) * (rp - bd) * bd := by
      have hr15 : rp ≤ 3 / 2 * (rp - bd) := by linarith
      have hab : 0 ≤ (a - 1) * bd := mul_nonneg (by linarith) hbd
      calc (a - 1) * bd * rp ≤ (a - 1) * bd * (3 / 2 * (rp - bd)) :=
            mul_le_mul_of_nonneg_left hr15 hab
        _ ≤ 3 * (2 * a) * (rp - bd) * bd := by
          nlinarith [mul_nonneg hbd (show 0 ≤ rp - bd by linarith)]
    have e2 : T * rp ≤ 2 * a * rq * T := by
      have : rp ≤ 2 * a * rq := by nlinarith
      nlinarith
    linarith
  calc max (1 / lam * (rp - bd) - rq / lam) 0 * rp ≤ W / lam * rp :=
        mul_le_mul_of_nonneg_right hmax hrp
    _ = 1 / lam * ((a - 1) * bd * rp + T * rp) := by rw [hW]; ring
    _ ≤ 1 / lam * (3 * (2 * a) * (rp - bd) * bd + 2 * a * rq * T) :=
        mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = _ := by ring

/-- the per-point bound used to absorb the neighbourhood term of Lemma 3.8 -/
theorem t_arith (lam rq β d a : ℝ) (hlam : 0 < lam) (hrq : 0 < rq) (hβ : 0 < β) (hd : 0 ≤ d)
    (ha : 1 ≤ a) :
    rq * ((if β * d ≤ rq / 2 then (a - 1) * β * d else 0) +
        (if rq / 2 < β * d ∧ β * d ≤ 2 * (rq / 2) then rq - β * d else 0)) ≤
      2 * a * lam * β * ((1 / lam * max (rq - β * d) 0) * d) := by
  have hbd : 0 ≤ β * d := mul_nonneg hβ.le hd
  have eR : 2 * a * lam * β * ((1 / lam * max (rq - β * d) 0) * d) =
      2 * a * max (rq - β * d) 0 * (β * d) := by field_simp
  rw [eR]
  have e1 : (a - 1) * β * d = (a - 1) * (β * d) := by ring
  rw [e1]
  generalize β * d = e at hbd ⊢
  by_cases h1 : e ≤ rq / 2
  · rw [if_pos h1, if_neg (by intro h; linarith [h.1]), add_zero,
      max_eq_left (by linarith)]
    have : rq ≤ 2 * (rq - e) := by linarith
    have hae : 0 ≤ (a - 1) * e := mul_nonneg (by linarith) hbd
    calc rq * ((a - 1) * e) ≤ 2 * (rq - e) * ((a - 1) * e) := mul_le_mul_of_nonneg_right this hae
      _ ≤ 2 * a * (rq - e) * e := by nlinarith [mul_nonneg hbd (show 0 ≤ rq - e by linarith)]
  · rw [if_neg h1, zero_add]
    by_cases h2 : e ≤ rq
    · rw [if_pos ⟨by linarith, by linarith⟩, max_eq_left (by linarith)]
      have h3 : 0 ≤ rq - e := by linarith
      calc rq * (rq - e) ≤ 2 * e * (rq - e) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ ≤ 2 * a * (rq - e) * e := by nlinarith [mul_nonneg hbd h3]
    · rw [if_neg (by intro h; linarith [h.2]), max_eq_right (by linarith)]
      simp

/-- the final constant -/
theorem const_bound (z : ℕ) (hz : 1 ≤ z) :
    1 + (2:ℝ) ^ (2 * z ^ 2 + z) * (6 * 2 ^ (z - 1) + 4 * (2 ^ (z - 1)) ^ 2) ≤
      (2:ℝ) ^ (8 * z ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e : 8 * (k + 1) ^ 2 = (2 * (k + 1) ^ 2 + (k + 1)) + k + k + 4 + (6 * k ^ 2 + 9 * k + 1) := by
    ring
  rw [show (2:ℝ) ^ (8 * (k + 1) ^ 2) = 2 ^ (2 * (k + 1) ^ 2 + (k + 1)) * 2 ^ k * 2 ^ k * 2 ^ 4 *
      2 ^ (6 * k ^ 2 + 9 * k + 1) by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, e]]
  set g := (2:ℝ) ^ (2 * (k + 1) ^ 2 + (k + 1))
  set a := (2:ℝ) ^ k
  have hg : 1 ≤ g := one_le_pow₀ (by norm_num)
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hr : 2 ≤ (2:ℝ) ^ (6 * k ^ 2 + 9 * k + 1) := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h16 : (2:ℝ) ^ 4 = 16 := by norm_num
  rw [h16]
  have hga : 1 ≤ g * a := one_le_mul_of_one_le_of_one_le hg ha
  have hgaa : g * a ≤ g * a * a := le_mul_of_one_le_right (by linarith) ha
  have : 1 + g * (6 * a + 4 * a ^ 2) ≤ g * a * a * 16 * 2 := by nlinarith
  calc 1 + g * (6 * a + 4 * a ^ 2) ≤ g * a * a * 16 * 2 := this
    _ ≤ g * a * a * 16 * 2 ^ (6 * k ^ 2 + 9 * k + 1) :=
      mul_le_mul_of_nonneg_left hr (by positivity)

theorem main_bound {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (β : ℝ) (hβ : 0 < β) :
    1 ≤ ∑ p, mpOutput (P := P) z dist β lam p ∧
    fracCost z (mpOutput (P := P) z dist β lam) ≤
      (1 + (2:ℝ) ^ (2 * z ^ 2 + z) * (6 * 2 ^ (z - 1) + 4 * (2 ^ (z - 1)) ^ 2)) *
        assignCost z (xBeta (P := P) z β lam) := by
  classical
  have hg := good_dist (P := P) hz hβ hlam
  set a : ℝ := 2 ^ (z - 1) with ha_def
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  set γ : ℝ := 2 ^ (2 * z ^ 2 + z) with hγ_def
  have hγ : 1 ≤ γ := one_le_pow₀ (by norm_num)
  have hr0 : ∀ p : P, 0 < mpRadius z dist β lam p := fun p => radius_pos hg
  set y := mpOutput (P := P) z dist β lam with hy_def
  set x := xBeta (P := P) z β lam with hx_def
  have hyq : ∀ q, y q = mpRadius z dist β lam q / lam := fun q => rfl
  have hxpq : ∀ p q, x p q = 1 / lam * max (mpRadius z dist β lam p - β * dist p q ^ z) 0 :=
    fun p q => rfl
  have hy0 : ∀ q, 0 ≤ y q := fun q => by rw [hyq]; exact div_nonneg (hr0 q).le hlam.le
  have hx0 : ∀ p q, 0 ≤ x p q := fun p q => by
    rw [hxpq]; exact mul_nonneg (by positivity) (le_max_right _ _)
  have hσ0 : 0 ≤ assignCost z x :=
    Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ =>
      mul_nonneg (hx0 p q) (pow_nonneg dist_nonneg z)))
  -- the ball of Lemma 3.9 as a distance filter
  set μ : P → ℝ := fun p => γ * β⁻¹ * mpRadius z dist β lam p with hμ_def
  have hfilt : ∀ p, Finset.univ.filter (fun q => dist p q ^ z ≤ μ p) =
      ball z β p (γ * mpRadius z dist β lam p) := by
    intro p
    unfold ball
    apply Finset.filter_congr
    intro q _
    simp only [hμ_def]
    rw [show γ * β⁻¹ * mpRadius z dist β lam p = γ * mpRadius z dist β lam p / β by
      field_simp, le_div_iff₀ hβ, mul_comm]
  have h1 : ∀ p, 1 ≤ ∑ q ∈ Finset.univ.filter (fun q => dist p q ^ z ≤ μ p), y q := by
    intro p
    rw [hfilt p]
    have h9 := lemma_3_9 z hz lam hlam β hβ p
    simp only [hyq]
    rw [← Finset.sum_div, le_div_iff₀ hlam, one_mul]
    exact h9
  have h2 : ∀ p, ∑ q, x p q = 1 := by
    intro p
    simp only [hxpq]
    rw [← Finset.mul_sum]
    have := Phi_radius (p := p) hg
    unfold Phi at this
    rw [this]; field_simp
  have h3 : ∀ p q, 0 < x p q → dist p q ^ z ≤ μ p := by
    intro p q hpos
    rw [hxpq] at hpos
    have hm : 0 < max (mpRadius z dist β lam p - β * dist p q ^ z) 0 :=
      pos_of_mul_pos_right hpos (by positivity)
    have hlt : β * dist p q ^ z < mpRadius z dist β lam p := by
      rcases le_total (mpRadius z dist β lam p - β * dist p q ^ z) 0 with h | h
      · rw [max_eq_right h] at hm; exact absurd hm (lt_irrefl 0)
      · rw [max_eq_left h] at hm; linarith
    show dist p q ^ z ≤ γ * β⁻¹ * mpRadius z dist β lam p
    rw [show γ * β⁻¹ * mpRadius z dist β lam p = γ * mpRadius z dist β lam p / β by
      field_simp, le_div_iff₀ hβ]
    nlinarith [hr0 p]
  have hμ0 : ∀ p, 0 ≤ μ p := fun p => by
    simp only [hμ_def]; exact mul_nonneg (mul_nonneg (by linarith) (inv_nonneg.2 hβ.le))
      (hr0 p).le
  have h13 := claim_3_13 z hz y x μ hy0 hx0 hμ0 h1 h2 h3
  -- the sum Σ [x - y]_+ r_p
  set E := ∑ p, ∑ q, max (x p q - y q) 0 * mpRadius z dist β lam p with hE
  have hEμ : ∑ p, ∑ q, max (x p q - y q) 0 * μ p = γ * β⁻¹ * E := by
    rw [hE, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    simp only [hμ_def]; ring
  -- notation for the neighbourhood term of Lemma 3.8
  set B : P → Finset P := fun q => ball z β q (mpRadius z dist β lam q / 2) with hB
  set S : P → ℝ := fun q => ∑ t ∈ B q, (2 ^ (z - 1) - 1) * β * dist t q ^ z +
      ∑ t ∈ ring z β q (mpRadius z dist β lam q / 2), (mpRadius z dist β lam q - β * dist t q ^ z)
    with hS
  have hqB : ∀ q, q ∈ B q := by
    intro q
    simp only [hB, ball, Finset.mem_filter, Finset.mem_univ, true_and, dist_self,
      zero_pow (show z ≠ 0 by omega), mul_zero]
    linarith [hr0 q]
  have hcard : ∀ q, (0:ℝ) < (B q).card := fun q => by exact_mod_cast Finset.card_pos.2 ⟨q, hqB q⟩
  have hSsum : ∀ q, S q = ∑ t, ((if β * dist q t ^ z ≤ mpRadius z dist β lam q / 2 then
        (a - 1) * β * dist q t ^ z else 0) +
      (if mpRadius z dist β lam q / 2 < β * dist q t ^ z ∧
          β * dist q t ^ z ≤ 2 * (mpRadius z dist β lam q / 2) then
        mpRadius z dist β lam q - β * dist q t ^ z else 0)) := by
    intro q
    simp only [hS, hB, ball, ring, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [dist_comm t q]
  have hS0 : ∀ q, 0 ≤ S q := by
    intro q
    rw [hSsum q]
    apply Finset.sum_nonneg
    intro t _
    have hbd : 0 ≤ β * dist q t ^ z := mul_nonneg hβ.le (pow_nonneg dist_nonneg z)
    apply add_nonneg
    · split_ifs
      · have : (a - 1) * β * dist q t ^ z = (a - 1) * (β * dist q t ^ z) := by ring
        rw [this]; exact mul_nonneg (by linarith) hbd
      · exact le_rfl
    · split_ifs with h
      · linarith [h.2]
      · exact le_rfl
  -- pointwise bound
  have hpair : ∀ p q, max (x p q - y q) 0 * mpRadius z dist β lam p ≤
      3 * (2 * a) * x p q * (β * dist p q ^ z) +
        (if p ∈ B q then 2 * a * mpRadius z dist β lam q / lam * (1 / ((B q).card : ℝ) * S q)
          else 0) := by
    intro p q
    rw [hxpq, hyq]
    have hbd : 0 ≤ β * dist p q ^ z := mul_nonneg hβ.le (pow_nonneg dist_nonneg z)
    by_cases hclose : 3 * (2 * a) * (β * dist p q ^ z) ≤ 2 * mpRadius z dist β lam p
    · have h7 := (lemma_3_7 z hz lam hlam β hβ p q)
      have h7' := le_trans h7.1 h7.2
      have h8 := lemma_3_8 z hz lam hlam β hβ p q
      obtain ⟨hbq, hterm⟩ := close_arith lam _ _ β (dist p q ^ z) (S q) ((B q).card : ℝ) a hlam
        (hr0 p).le (hr0 q) hbd (hS0 q) (hcard q) ha h7' h8 hclose
      have hmem : p ∈ B q := by
        simp only [hB, ball, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dist_comm]; exact hbq
      rw [if_pos hmem]
      exact hterm
    · have hf := far_arith lam _ _ β (dist p q ^ z) a hlam (hr0 p).le (hr0 q).le hbd ha hclose
      have hnn : 0 ≤ (if p ∈ B q then 2 * a * mpRadius z dist β lam q / lam *
          (1 / ((B q).card : ℝ) * S q) else 0) := by
        split_ifs
        · have : 0 ≤ 1 / ((B q).card : ℝ) * S q := mul_nonneg (by positivity) (hS0 q)
          have : 0 ≤ 2 * a * mpRadius z dist β lam q / lam := by
            have := hr0 q; positivity
          positivity
        · exact le_rfl
      linarith
  have hE1 : E ≤ ∑ p, ∑ q, (3 * (2 * a) * x p q * (β * dist p q ^ z) +
        (if p ∈ B q then 2 * a * mpRadius z dist β lam q / lam * (1 / ((B q).card : ℝ) * S q)
          else 0)) :=
    Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => hpair p q))
  have hsplit : ∑ p, ∑ q, (3 * (2 * a) * x p q * (β * dist p q ^ z) +
        (if p ∈ B q then 2 * a * mpRadius z dist β lam q / lam * (1 / ((B q).card : ℝ) * S q)
          else 0)) =
      3 * (2 * a) * β * assignCost z x +
        ∑ q, 2 * a * mpRadius z dist β lam q / lam * S q := by
    simp only [Finset.sum_add_distrib]
    congr 1
    · unfold assignCost
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have := hcard q
      field_simp
  have hnb : ∀ q, 2 * a * mpRadius z dist β lam q / lam * S q ≤
      2 * a * (2 * a) * β * ∑ t, x q t * dist q t ^ z := by
    intro q
    have hrw : 2 * a * mpRadius z dist β lam q / lam * S q =
        2 * a / lam * (mpRadius z dist β lam q * S q) := by ring
    rw [hrw, hSsum q, Finset.mul_sum]
    have hle : ∀ t ∈ (Finset.univ : Finset P),
        mpRadius z dist β lam q * ((if β * dist q t ^ z ≤ mpRadius z dist β lam q / 2 then
          (a - 1) * β * dist q t ^ z else 0) +
        (if mpRadius z dist β lam q / 2 < β * dist q t ^ z ∧
            β * dist q t ^ z ≤ 2 * (mpRadius z dist β lam q / 2) then
          mpRadius z dist β lam q - β * dist q t ^ z else 0)) ≤
        2 * a * lam * β * (x q t * dist q t ^ z) := by
      intro t _
      rw [hxpq]
      exact t_arith lam _ β _ a hlam (hr0 q) hβ (pow_nonneg dist_nonneg z) ha
    calc 2 * a / lam * ∑ t, _ ≤ 2 * a / lam * ∑ t, 2 * a * lam * β * (x q t * dist q t ^ z) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle) (by positivity)
      _ = 2 * a * (2 * a) * β * ∑ t, x q t * dist q t ^ z := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro t _
          field_simp
  have hnbsum : ∑ q, 2 * a * mpRadius z dist β lam q / lam * S q ≤
      2 * a * (2 * a) * β * assignCost z x := by
    calc ∑ q, 2 * a * mpRadius z dist β lam q / lam * S q
        ≤ ∑ q, 2 * a * (2 * a) * β * ∑ t, x q t * dist q t ^ z := Finset.sum_le_sum (fun q _ => hnb q)
      _ = _ := by rw [← Finset.mul_sum]; rfl
  have hEb : E ≤ (6 * a + 4 * a ^ 2) * β * assignCost z x := by
    have := hE1.trans_eq hsplit
    nlinarith
  refine ⟨?_, ?_⟩
  · -- ‖y‖₁ ≥ 1
    obtain ⟨p0⟩ := (inferInstance : Nonempty P)
    have := h1 p0
    calc (1:ℝ) ≤ _ := this
      _ ≤ ∑ q, y q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun q _ _ => hy0 q)
  · rw [hEμ] at h13
    have hγβ : 0 ≤ γ * β⁻¹ := mul_nonneg (by linarith) (inv_nonneg.2 hβ.le)
    have := mul_le_mul_of_nonneg_left hEb hγβ
    have e : γ * β⁻¹ * ((6 * a + 4 * a ^ 2) * β * assignCost z x) =
        γ * (6 * a + 4 * a ^ 2) * assignCost z x := by field_simp
    calc fracCost z y ≤ assignCost z x + γ * β⁻¹ * E := h13
      _ ≤ assignCost z x + γ * (6 * a + 4 * a ^ 2) * assignCost z x := by linarith
      _ = (1 + γ * (6 * a + 4 * a ^ 2)) * assignCost z x := by ring

end L316
end RobustFracMP

theorem solution.{u} : ∃ C : ℝ, ∀ (P : Type u) [Fintype P] [Nonempty P] [MetricSpace P] (z : ℕ),
    1 ≤ z → ∀ lam : ℝ, 0 < lam → ∀ β : ℝ, 0 < β → β ≤ 1 / 2 ^ (z + 1) →
      1 ≤ ∑ p, RobustFracMP.mpOutput (P := P) z dist β lam p ∧
      RobustFracMP.fracCost z (RobustFracMP.mpOutput (P := P) z dist β lam) ≤
        (2 : ℝ) ^ (C * (z : ℝ) ^ 2) *
          RobustFracMP.assignCost z (RobustFracMP.xBeta (P := P) z β lam) := by
  refine ⟨8, fun P _ _ _ z hz lam hlam β hβ _ => ?_⟩
  obtain ⟨h1, h2⟩ := RobustFracMP.L316.main_bound (P := P) z hz lam hlam β hβ
  refine ⟨h1, h2.trans ?_⟩
  have hσ0 : 0 ≤ RobustFracMP.assignCost z (RobustFracMP.xBeta (P := P) z β lam) := by
    unfold RobustFracMP.assignCost RobustFracMP.xBeta
    exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ =>
      mul_nonneg (mul_nonneg (by positivity) (le_max_right _ _)) (pow_nonneg dist_nonneg z)))
  apply mul_le_mul_of_nonneg_right _ hσ0
  have e : (2 : ℝ) ^ ((8 : ℝ) * (z : ℝ) ^ 2) = (2 : ℝ) ^ (8 * z ^ 2) := by
    rw [← Real.rpow_natCast]; push_cast; ring_nf; norm_cast
  rw [e]
  exact RobustFracMP.L316.const_bound z hz
