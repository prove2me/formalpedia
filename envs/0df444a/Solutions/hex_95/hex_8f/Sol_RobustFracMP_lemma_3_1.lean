-- Prove2me | solution 1 for RobustFracMP.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:45:26.31515+00:00
-- url     : https://prove2.me/submissions/144bba16-67c6-4abe-8d03-74d42d7fcadb

import Mathlib
import Definitions.hex_fe.hex_c9.Def_RobustFracMP_fracCost
import Definitions.hex_8c.hex_90.Def_RobustFracMP_optFL
import Definitions.hex_e0.hex_c9.Def_RobustFracMP_mpOutput
import Definitions.hex_07.hex_51.Def_RobustFracMP_ball
import Definitions.hex_79.hex_a0.Def_RobustFracMP_ring
import Definitions.hex_b5.hex_85.Def_RobustFracMP_xBeta
import Theorems.hex_66.hex_87.Thm_RobustFracMP_lemma_3_12
import Theorems.hex_87.hex_ba.Thm_RobustFracMP_lemma_3_9
import Theorems.hex_e1.hex_51.Thm_RobustFracMP_lemma_3_6
import Theorems.hex_f7.hex_29.Thm_RobustFracMP_lemma_3_1_sandwich
import Theorems.hex_fd.hex_c6.Thm_RobustFracMP_claim_3_13
import Theorems.hex_77.hex_bc.Thm_RobustFracMP_claim_3_20
import Theorems.hex_79.hex_48.Thm_RobustFracMP_claim_3_21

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
namespace DISopt
open Classical

variable {P : Type*} [Fintype P] [MetricSpace P]

theorem assignCost_cont (z : ℕ) : Continuous (fun x : P → P → ℝ => assignCost z x) := by
  unfold assignCost; fun_prop

theorem feas_closed (y : P → ℝ) : IsClosed {x : P → P → ℝ | Feasible x y} := by
  have e : {x : P → P → ℝ | Feasible x y} =
      (⋂ p, ⋂ q, {x : P → P → ℝ | 0 ≤ x p q}) ∩ (⋂ p, {x : P → P → ℝ | 1 ≤ ∑ q, x p q}) ∩
        (⋂ p, ⋂ q, {x : P → P → ℝ | x p q ≤ y q}) := by
    ext x; simp [Feasible, and_assoc]
  rw [e]
  refine ((isClosed_iInter fun p => isClosed_iInter fun q => isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_iInter fun p => isClosed_le continuous_const (by fun_prop))).inter
    (isClosed_iInter fun p => isClosed_iInter fun q => isClosed_le (by fun_prop) continuous_const)

theorem feas_compact (y : P → ℝ) : IsCompact {x : P → P → ℝ | Feasible x y} := by
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi (fun p => isCompact_univ_pi (fun q => isCompact_Icc (a := (0:ℝ)) (b := y q))))
    (feas_closed y)
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  exact fun p q => ⟨hx.1 p q, hx.2.2 p q⟩

theorem fracCost_nonneg (z : ℕ) (y : P → ℝ) : 0 ≤ fracCost z y := by
  apply Real.sInf_nonneg
  rintro c ⟨x, hx, rfl⟩
  unfold assignCost
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (hx.1 p q) (pow_nonneg dist_nonneg _)

theorem sum_single_row (f : P → P → ℝ) (p q : P) (δ : ℝ) :
    ∑ a, ∑ b, (if a = p then (if b = q then δ else 0) else 0) * f a b = δ * f p q := by
  rw [Finset.sum_eq_single p]
  · simp
  · intro a _ ha; simp [ha]
  · simp

theorem row_single (a p q : P) (δ : ℝ) :
    ∑ b, (if a = p then (if b = q then δ else 0) else 0) = if a = p then δ else 0 := by
  by_cases ha : a = p <;> simp [ha]

/-- An optimal assignment for `y` with rows summing to 1 and supported on the `μ`-near points. -/
theorem exists_opt (z : ℕ) (hz : 1 ≤ z) (y μ : P → ℝ) (hy : ∀ p, 0 ≤ y p)
    (hsum : 1 ≤ ∑ p, y p)
    (hnear : ∀ p, 1 ≤ ∑ q ∈ Finset.univ.filter (fun q => dist p q ^ z ≤ μ p), y q) :
    ∃ x : P → P → ℝ, Feasible x y ∧ assignCost z x = fracCost z y ∧ (∀ p, ∑ q, x p q = 1) ∧
      ∀ p q, 0 < x p q → dist p q ^ z ≤ μ p := by
  set S := {x : P → P → ℝ | Feasible x y}
  have hne : S.Nonempty := ⟨fun _ q => y q, fun p q => hy q, fun p => hsum, fun p q => le_rfl⟩
  obtain ⟨x0, hx0, hmin⟩ := (feas_compact y).exists_isMinOn hne (assignCost_cont z).continuousOn
  have hmin' : ∀ x, Feasible x y → assignCost z x0 ≤ assignCost z x :=
    fun x hx => isMinOn_iff.mp hmin x hx
  have hval : ∀ x, Feasible x y → assignCost z x ≤ assignCost z x0 → assignCost z x = fracCost z y := by
    intro x hx hle
    have h1 : fracCost z y ≤ assignCost z x := csInf_le ⟨assignCost z x0, by
      rintro c ⟨w, hw, rfl⟩; exact hmin' w hw⟩ ⟨x, hx, rfl⟩
    have h2 : assignCost z x0 ≤ fracCost z y := le_csInf ⟨_, ⟨x0, hx0, rfl⟩⟩ (by
      rintro c ⟨w, hw, rfl⟩; exact hmin' w hw)
    linarith
  -- row normalization
  set s : P → ℝ := fun p => ∑ q, x0 p q
  have hs1 : ∀ p, 1 ≤ s p := hx0.2.1
  set x1 : P → P → ℝ := fun p q => x0 p q / s p
  have hx1le : ∀ p q, x1 p q ≤ x0 p q := fun p q =>
    div_le_self (hx0.1 p q) (hs1 p)
  have hx1nn : ∀ p q, 0 ≤ x1 p q := fun p q => div_nonneg (hx0.1 p q) (by linarith [hs1 p])
  have hrow : ∀ p, ∑ q, x1 p q = 1 := by
    intro p; simp only [x1]; rw [← Finset.sum_div]; exact div_self (by linarith [hs1 p])
  have hx1F : Feasible x1 y := ⟨hx1nn, fun p => (hrow p).ge, fun p q => (hx1le p q).trans (hx0.2.2 p q)⟩
  have hc1 : assignCost z x1 ≤ assignCost z x0 := by
    unfold assignCost
    exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_right (hx1le p q) (pow_nonneg dist_nonneg _)
  have hopt1 := hval x1 hx1F hc1
  refine ⟨x1, hx1F, hopt1, hrow, ?_⟩
  intro p q hpos
  by_contra hfar
  push Not at hfar
  set N := Finset.univ.filter (fun q => dist p q ^ z ≤ μ p)
  have hqN : q ∉ N := by simp [N]; exact hfar
  -- some near point is unsaturated
  obtain ⟨q', hq'N, hq'lt⟩ : ∃ q' ∈ N, x1 p q' < y q' := by
    by_contra hall
    push Not at hall
    have h1 : ∑ q' ∈ N, y q' ≤ ∑ q' ∈ N, x1 p q' := Finset.sum_le_sum hall
    have h2 : ∑ q' ∈ insert q N, x1 p q' ≤ ∑ q', x1 p q' :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hx1nn p b)
    rw [Finset.sum_insert hqN, hrow] at h2
    linarith [hnear p]
  have hqq : q' ≠ q := fun h => hqN (h ▸ hq'N)
  have hd' : dist p q' ^ z ≤ μ p := (Finset.mem_filter.mp hq'N).2
  set δ := min (x1 p q) (y q' - x1 p q')
  have hδ : 0 < δ := lt_min hpos (by linarith)
  set x2 : P → P → ℝ := fun a b => x1 a b + (if a = p then (if b = q' then δ else 0) else 0) -
    (if a = p then (if b = q then δ else 0) else 0)
  have hqq' : q ≠ q' := fun h => hqq h.symm
  have hδ1 : δ ≤ x1 p q := min_le_left _ _
  have hδ2 : δ ≤ y q' - x1 p q' := min_le_right _ _
  have hx2F : Feasible x2 y := by
    refine ⟨fun a b => ?_, fun a => ?_, fun a b => ?_⟩
    · simp only [x2]
      by_cases ha : a = p
      · subst ha
        by_cases hb : b = q
        · subst hb; simp only [if_true, if_neg hqq']; linarith
        · by_cases hb' : b = q'
          · subst hb'; simp only [if_true, if_neg hb]; linarith [hx1nn a b]
          · simp only [if_true, if_neg hb, if_neg hb']; linarith [hx1nn a b]
      · simp only [if_neg ha]; linarith [hx1nn a b]
    · simp only [x2]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, row_single, row_single, hrow]
      linarith
    · simp only [x2]
      by_cases ha : a = p
      · subst ha
        by_cases hb : b = q
        · subst hb; simp only [if_true, if_neg hqq']; linarith [hx1F.2.2 a b]
        · by_cases hb' : b = q'
          · subst hb'; simp only [if_true, if_neg hb]; linarith
          · simp only [if_true, if_neg hb, if_neg hb']; linarith [hx1F.2.2 a b]
      · simp only [if_neg ha]; linarith [hx1F.2.2 a b]
  have hcost : assignCost z x2 = assignCost z x1 + δ * dist p q' ^ z - δ * dist p q ^ z := by
    unfold assignCost
    simp only [x2, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_single_row (fun a b => dist a b ^ z), sum_single_row (fun a b => dist a b ^ z)]
  have := hmin' x2 hx2F
  have h1 : assignCost z x0 ≤ assignCost z x1 := hmin' x1 hx1F
  have : δ * dist p q' ^ z < δ * dist p q ^ z := mul_lt_mul_of_pos_left (by linarith) hδ
  linarith

end DISopt
end RobustFracMP



namespace RobustFracMP
namespace DISarith

theorem arith (z : ℕ) (hz : 1 ≤ z) (C12 e lam cs ct A B : ℝ) (he0 : 0 < e) (he1 : e ≤ 1)
    (hlam : 0 < lam) (hcs : 0 ≤ cs) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : cs ≤ (2:ℝ) ^ (C12 * (z:ℝ) ^ 2) * (1 / 2 ^ (z + 1))⁻¹ * A)
    (h2 : ct ≤ cs + (2:ℝ) ^ (2 * z ^ 2 + z) * (1 / 2 ^ (z + 1) * e)⁻¹ *
      (3 / 4 * cs + 3 * 2 ^ (z - 1) * lam * B)) :
    ct ≤ (2:ℝ) ^ ((max C12 0 + 10) * (z:ℝ) ^ 2) * e⁻¹ * (A + lam * B) := by
  set g : ℝ := (2:ℝ) ^ (2 * z ^ 2 + z) with hg
  set u : ℝ := (2:ℝ) ^ (z + 1) with hu
  set a : ℝ := (2:ℝ) ^ (z - 1) with ha
  set K0 : ℝ := (2:ℝ) ^ (C12 * (z:ℝ) ^ 2) with hK0
  set K1 : ℝ := (2:ℝ) ^ (max C12 0 * (z:ℝ) ^ 2) with hK1
  set W : ℝ := (2:ℝ) ^ ((10:ℝ) * (z:ℝ) ^ 2) with hW
  have hua : u = 4 * a := by
    obtain ⟨k, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by omega⟩
    simp only [hu, ha, Nat.add_sub_cancel]; ring
  have ha0 : 0 < a := by positivity
  have hg1 : 1 ≤ g := one_le_pow₀ (by norm_num)
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hK0p : 0 < K0 := by positivity
  have hK01 : K0 ≤ K1 := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hK1p : 1 ≤ K1 := Real.one_le_rpow (by norm_num) (mul_nonneg (le_max_right _ _) (by positivity))
  have hQ : g * u * u * 2 = (2:ℝ) ^ (2 * z ^ 2 + 3 * z + 3) := by
    rw [show 2 * z ^ 2 + 3 * z + 3 = (2 * z ^ 2 + z) + (z + 1) + (z + 1) + 1 by ring]
    simp only [pow_add, pow_one, hg, hu]
  have hQW : g * u * u * 2 ≤ W := by
    rw [hQ, hW, show ((10:ℝ) * (z:ℝ) ^ 2) = ((10 * z ^ 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hW0 : 0 < W := by positivity
  have hsplit : (2:ℝ) ^ ((max C12 0 + 10) * (z:ℝ) ^ 2) = K1 * W := by
    rw [hK1, hW, ← Real.rpow_add (by norm_num)]; ring_nf
  rw [hsplit]
  have hh1 : (1 / u)⁻¹ = u := by field_simp
  have hh2 : (1 / u * e)⁻¹ = u / e := by field_simp
  rw [hh1] at h1
  rw [hh2] at h2
  set G : ℝ := g * (u / e) with hG
  have hG1 : 1 ≤ G := by
    rw [hG, ← mul_div_assoc, le_div_iff₀ he0]
    have := one_le_mul_of_one_le_of_one_le hg1 hu1
    linarith
  have hstep : ct ≤ 2 * G * cs + 3 * a * G * (lam * B) := by
    have : (1 + 3 / 4 * G) * cs ≤ 2 * G * cs := mul_le_mul_of_nonneg_right (by linarith) hcs
    have e : G * (3 / 4 * cs + 3 * a * lam * B) = 3 / 4 * G * cs + 3 * a * G * (lam * B) := by ring
    linarith
  set M : ℝ := K1 * W * e⁻¹ with hM
  have c1 : 2 * G * (K0 * u) ≤ M := by
    have e1 : 2 * G * (K0 * u) = (g * u * u * 2) * K0 / e := by rw [hG]; field_simp
    rw [e1, hM, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ he0.le
    calc g * u * u * 2 * K0 ≤ W * K1 := mul_le_mul hQW hK01 hK0p.le hW0.le
      _ = K1 * W := by ring
  have c2 : 3 * a * G ≤ M := by
    have e1 : 3 * a * G = (3 * a * g * u) / e := by rw [hG]; field_simp
    rw [e1, hM, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ he0.le
    have : 3 * a * g * u ≤ g * u * u * 2 := by
      rw [hua]
      have e : g * (4 * a) * (4 * a) * 2 - 3 * a * g * (4 * a) = 20 * (g * (a * a)) := by ring
      have := mul_pos (by linarith : (0:ℝ) < g) (mul_pos ha0 ha0)
      linarith
    calc 3 * a * g * u ≤ W := le_trans this hQW
      _ ≤ K1 * W := le_mul_of_one_le_left hW0.le hK1p
  have hlB : 0 ≤ lam * B := mul_nonneg hlam.le hB
  have hG0 : 0 ≤ G := by linarith
  calc ct ≤ 2 * G * cs + 3 * a * G * (lam * B) := hstep
    _ ≤ 2 * G * (K0 * u * A) + 3 * a * G * (lam * B) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * G)
        linarith
    _ = 2 * G * (K0 * u) * A + 3 * a * G * (lam * B) := by ring
    _ ≤ M * A + M * (lam * B) := by
        have := mul_le_mul_of_nonneg_right c1 hA
        have := mul_le_mul_of_nonneg_right c2 hlB
        linarith
    _ = K1 * W * e⁻¹ * (A + lam * B) := by rw [hM]; ring

end DISarith
end RobustFracMP

namespace RobustFracMP
namespace DISglue

theorem assemble {P : Type*} [Fintype P] [Nonempty P] [MetricSpace P]
    (z : ℕ) (hz : 1 ≤ z) (lam : ℝ) (hlam : 0 < lam) (bs β γ : ℝ) (hβ0 : 0 < β) (hγ : 0 ≤ γ)
    (yt : P → ℝ) (hyt0 : ∀ p, 0 ≤ yt p)
    (hyts : ∀ q, yt q ≤ mpOutput (P := P) z dist bs lam q)
    (hytb : ∀ q, mpOutput (P := P) z dist β lam q ≤ yt q)
    (hys0 : ∀ p, 0 ≤ mpOutput (P := P) z dist bs lam p)
    (hsums : 1 ≤ ∑ p, mpOutput (P := P) z dist bs lam p)
    (hrbs : ∀ p : P, mpRadius z dist β lam p ≤ mpRadius z dist bs lam p)
    (hrb0 : ∀ p : P, 0 ≤ mpRadius z dist β lam p)
    (h9 : ∀ p : P, lam ≤ ∑ q ∈ ball z β p (γ * mpRadius z dist β lam p), mpRadius z dist β lam q)
    (H20 : ∀ x : P → P → ℝ, Feasible x (mpOutput (P := P) z dist bs lam) →
      assignCost z x = fracCost z (mpOutput (P := P) z dist bs lam) →
      ∀ yt : P → ℝ, (∀ q, 0 ≤ yt q) →
      ∑ p, ∑ q ∈ Finset.univ.filter (fun q =>
        1 / (3 * 2 ^ (z - 1)) * mpRadius z dist bs lam p < bs * dist p q ^ z),
      max (x p q - yt q) 0 * mpRadius z dist bs lam p ≤
        3 / 4 * fracCost z (mpOutput (P := P) z dist bs lam))
    (H21 : ∀ x : P → P → ℝ, Feasible x (mpOutput (P := P) z dist bs lam) →
      ∀ yt : P → ℝ, (∀ q, yt q ≤ mpOutput (P := P) z dist bs lam q) →
      ∑ p, ∑ q ∈ Finset.univ.filter (fun q =>
        bs * dist p q ^ z ≤ 1 / (3 * 2 ^ (z - 1)) * mpRadius z dist bs lam p),
      max (x p q - yt q) 0 * mpRadius z dist bs lam p ≤
        3 * 2 ^ (z - 1) * lam * (∑ p, mpOutput (P := P) z dist bs lam p - ∑ p, yt p)) :
    fracCost z yt ≤ fracCost z (mpOutput (P := P) z dist bs lam) +
      γ * β⁻¹ * (3 / 4 * fracCost z (mpOutput (P := P) z dist bs lam) +
        3 * 2 ^ (z - 1) * lam * (∑ p, mpOutput (P := P) z dist bs lam p - ∑ p, yt p)) := by
  have hc0 : 0 ≤ γ * β⁻¹ := mul_nonneg hγ (inv_nonneg.2 hβ0.le)
  let μ : P → ℝ := fun p => γ * β⁻¹ * mpRadius z dist β lam p
  have hμ0 : ∀ p, 0 ≤ μ p := fun p => mul_nonneg hc0 (hrb0 p)
  have hnear_t : ∀ p, 1 ≤ ∑ q ∈ Finset.univ.filter (fun q => dist p q ^ z ≤ μ p), yt q := by
    intro p
    have h9' := h9 p
    have hf : ball z β p (γ * mpRadius z dist β lam p) =
        Finset.univ.filter (fun q => dist p q ^ z ≤ μ p) := by
      unfold ball
      apply Finset.filter_congr
      intro q _
      simp only [μ]
      rw [show γ * β⁻¹ * mpRadius z dist β lam p = (γ * mpRadius z dist β lam p) / β by ring,
        le_div_iff₀ hβ0]
      constructor <;> intro h <;> linarith [mul_comm β (dist p q ^ z)]
    rw [hf] at h9'
    have e : ∑ q ∈ Finset.univ.filter (fun q => dist p q ^ z ≤ μ p), mpOutput (P := P) z dist β lam q
        = (∑ q ∈ Finset.univ.filter (fun q => dist p q ^ z ≤ μ p), mpRadius z dist β lam q) / lam := by
      simp only [mpOutput]; rw [Finset.sum_div]
    have h1 : 1 ≤ ∑ q ∈ Finset.univ.filter (fun q => dist p q ^ z ≤ μ p), mpOutput (P := P) z dist β lam q := by
      rw [e, le_div_iff₀ hlam]; linarith
    exact h1.trans (Finset.sum_le_sum fun q _ => hytb q)
  have hnear_s : ∀ p, 1 ≤ ∑ q ∈ Finset.univ.filter (fun q => dist p q ^ z ≤ μ p),
      mpOutput (P := P) z dist bs lam q :=
    fun p => (hnear_t p).trans (Finset.sum_le_sum fun q _ => hyts q)
  obtain ⟨x, hxF, hxopt, hxrow, hxsupp⟩ := DISopt.exists_opt z hz _ μ hys0 hsums hnear_s
  have h13 := claim_3_13 z hz yt x μ hyt0 hxF.1 hμ0 hnear_t hxrow hxsupp
  rw [hxopt] at h13
  have h20 := H20 x hxF hxopt yt hyt0
  have h21 := H21 x hxF yt hyts
  set R : P → ℝ := fun p => mpRadius z dist bs lam p with hR
  have hb1 : ∑ p, ∑ q, max (x p q - yt q) 0 * μ p ≤
      γ * β⁻¹ * ∑ p, ∑ q, max (x p q - yt q) 0 * R p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro q _
    simp only [μ, R]
    have hm : 0 ≤ max (x p q - yt q) 0 := le_max_right _ _
    have := mul_le_mul_of_nonneg_left (hrbs p) hc0
    calc max (x p q - yt q) 0 * (γ * β⁻¹ * mpRadius z dist β lam p)
        ≤ max (x p q - yt q) 0 * (γ * β⁻¹ * mpRadius z dist bs lam p) :=
          mul_le_mul_of_nonneg_left this hm
      _ = _ := by ring
  have hsplit : ∑ p, ∑ q, max (x p q - yt q) 0 * R p =
      (∑ p, ∑ q ∈ Finset.univ.filter (fun q =>
        1 / (3 * 2 ^ (z - 1)) * mpRadius z dist bs lam p < bs * dist p q ^ z),
        max (x p q - yt q) 0 * mpRadius z dist bs lam p) +
      ∑ p, ∑ q ∈ Finset.univ.filter (fun q =>
        bs * dist p q ^ z ≤ 1 / (3 * 2 ^ (z - 1)) * mpRadius z dist bs lam p),
        max (x p q - yt q) 0 * mpRadius z dist bs lam p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q => 1 / (3 * 2 ^ (z - 1)) * mpRadius z dist bs lam p < bs * dist p q ^ z)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro q _
    exact not_lt
  have := mul_le_mul_of_nonneg_left (show ∑ p, ∑ q, max (x p q - yt q) 0 * R p ≤
      3 / 4 * fracCost z (mpOutput (P := P) z dist bs lam) +
        3 * 2 ^ (z - 1) * lam * (∑ p, mpOutput (P := P) z dist bs lam p - ∑ p, yt p) by
      rw [hsplit]; linarith) hc0
  linarith

end DISglue
end RobustFracMP

open RobustFracMP in
theorem solution.{u} : ∃ C : ℝ, ∀ (P : Type u) [Fintype P] [Nonempty P] [MetricSpace P] (z : ℕ),
    1 ≤ z → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ lam : ℝ, 0 < lam → ∀ distT : P → P → ℝ,
      (∀ p q, dist p q ≤ distT p q ∧ distT p q ≤ (ε ^ 2)⁻¹ * dist p q) →
      (∀ p, 0 ≤ mpOutput z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p) ∧
      1 ≤ ∑ p, mpOutput z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p ∧
      fracCost z (mpOutput z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam) ≤
        (2 : ℝ) ^ (C * (z : ℝ) ^ 2) * (ε ^ (2 * z))⁻¹ *
          (optFL P z lam - lam * ∑ p, mpOutput z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p) := by
  obtain ⟨C12, h12⟩ := lemma_3_12.{u}
  refine ⟨max C12 0 + 10, ?_⟩
  intro P _ _ _ z hz ε hε0 hε1 lam hlam distT h9
  have hbs : (0:ℝ) < 1 / 2 ^ (z + 1) := by positivity
  have he0 : 0 < ε ^ (2 * z) := by positivity
  have he1 : ε ^ (2 * z) ≤ 1 := pow_le_one₀ hε0.le hε1.le
  have hβ0 : 0 < 1 / 2 ^ (z + 1) * ε ^ (2 * z) := mul_pos hbs he0
  have hβle : 1 / 2 ^ (z + 1) * ε ^ (2 * z) ≤ 1 / 2 ^ (z + 1) := mul_le_of_le_one_right hbs.le he1
  obtain ⟨hr, hy⟩ := lemma_3_1_sandwich z hz lam hlam ε hε0 hε1 distT h9
  obtain ⟨hyβ0, hsumβ, -⟩ := h12 P z hz lam hlam _ hβ0 hβle
  obtain ⟨hys0, hsums, hcosts⟩ := h12 P z hz lam hlam _ hbs le_rfl
  have hyt0 : ∀ p, 0 ≤ mpOutput z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p :=
    fun p => (hyβ0 p).trans (hy p).1
  have hsumt : 1 ≤ ∑ p, mpOutput z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p :=
    hsumβ.trans (Finset.sum_le_sum fun p _ => (hy p).1)
  refine ⟨hyt0, hsumt, ?_⟩
  have hasm := DISglue.assemble z hz lam hlam (1 / 2 ^ (z + 1)) (1 / 2 ^ (z + 1) * ε ^ (2 * z))
    ((2:ℝ) ^ (2 * z ^ 2 + z)) hβ0 (by positivity) _ hyt0 (fun q => (hy q).2) (fun q => (hy q).1)
    hys0 hsums (fun p => ((lemma_3_6 z hz lam hlam _ _ hβ0 hβle) p).2)
    (fun p => Core.radius_nonneg (Core.good_dist hz hβ0 hlam))
    (fun p => lemma_3_9 z hz lam hlam _ hβ0 p)
    (claim_3_20 z hz lam hlam) (claim_3_21 z hz lam hlam)
  have hcs0 := DISopt.fracCost_nonneg z (mpOutput (P := P) z dist (1 / 2 ^ (z + 1)) lam)
  have hK : (0:ℝ) < (2:ℝ) ^ (C12 * (z:ℝ) ^ 2) * (1 / 2 ^ (z + 1))⁻¹ := by positivity
  have hA : 0 ≤ optFL P z lam - lam * ∑ p, mpOutput (P := P) z dist (1 / 2 ^ (z + 1)) lam p := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hK hneg
    linarith
  have hB : 0 ≤ ∑ p, mpOutput (P := P) z dist (1 / 2 ^ (z + 1)) lam p -
      ∑ p, mpOutput z distT (1 / 2 ^ (z + 1) * ε ^ (2 * z)) lam p := by
    have := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => (hy p).2
    linarith
  have hfin := DISarith.arith z hz C12 (ε ^ (2 * z)) lam _ _ _ _ he0 he1 hlam hcs0 hA hB hcosts hasm
  calc _ ≤ _ := hfin
    _ = _ := by ring
