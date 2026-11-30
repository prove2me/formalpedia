-- Prove2me | solution 1 for ExactKMeans.ProductReduction.selector_gap_inequality
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-28T23:37:33.027202+00:00
-- url     : https://prove2.me/submissions/023aab92-8160-46a4-bd6c-b9a555700486

import Definitions.hex_9c.hex_ab.Def_ExactKMeans_ProductReduction_Selector
import Theorems.hex_82.hex_56.Thm_ExactKMeans_ProductReduction_alpha_spec
import Theorems.hex_90.hex_70.Thm_ExactKMeans_ProductReduction_plane_defect_bound

open scoped BigOperators
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL15

/-! ### Per-plane combinatorics (imported from `plane_defect_bound`) -/

def bz (x : Bool) : ℤ := if x then 1 else 0

lemma bz_cases (x : Bool) : (bz x = 0 ∧ x = false) ∨ (bz x = 1 ∧ x = true) := by
  cases x <;> simp [bz]

def eps (P R : ℕ → Bool) (s l : ℕ) : ℤ := bz (P l) - bz (R l) - (if l < s then 1 else -1)
def wt (s l : ℕ) : ℤ := if l < s then 2 * (s : ℤ) - 2 * l - 1 else 2 * (l : ℤ) - 2 * s + 1
def kk (P R : ℕ → Bool) (l : ℕ) : ℤ := bz (P l) + bz (R l) - 1
def defect (P R : ℕ → Bool) (s L : ℕ) : ℤ :=
  2 * ∑ l ∈ range L, |eps P R s l| * wt s l - (∑ l ∈ range L, eps P R s l) ^ 2

lemma plane_defect (L s : ℕ) (hs : s ≤ L) (P R : ℕ → Bool) :
    (∑ l ∈ range L, kk P R l) ^ 2 ≤ defect P R s L ∧
      (((range L).filter (fun l => P l = true)).card = s → defect P R s L = 0 →
        ∀ l < L, (P l = true ↔ l < s) ∧ (R l = true ↔ s ≤ l)) :=
  ExactKMeans.ProductReduction.plane_defect_bound L s hs P R

variable (p : Parameters)

noncomputable def th (l : ℕ) : ℝ := 2 * ((l : ℝ) + 1 - (p.t : ℝ) / 2) * p.alpha
noncomputable def ph (s : ℕ) : ℝ := 2 * ((s : ℝ) - ((p.t : ℝ) - 1) / 2) * p.alpha
def sgn (s l : ℕ) : ℝ := if l < s then 1 else -1
def cnt (P : ℕ → Bool) : ℕ := ((range (p.t - 1)).filter (fun l => P l = true)).card

/-- The two arc-sum identities of one coordinate plane (supplied by Lemma 14). -/
def ArcId : Prop := ∀ s ≤ p.t - 1,
  (p.lam : ℝ) - ∑ l ∈ range (p.t - 1), sgn s l * Real.sin (th p l) =
      Real.cos (ph p s) / Real.sin p.alpha ∧
    ∑ l ∈ range (p.t - 1), sgn s l * Real.cos (th p l) = Real.sin (ph p s) / Real.sin p.alpha

/-- Coordinates of the cluster sum in the `e_j`, `e'_j` frame. -/
noncomputable def xco (hp hm : ℕ) (P R : Fin p.b → ℕ → Bool) (j : Fin p.b) : ℝ :=
  ((hp : ℝ) - hm) / p.b - ∑ l ∈ range (p.t - 1), ((bz (P j l) - bz (R j l) : ℤ) : ℝ) * Real.sin (th p l)
noncomputable def yco (P R : Fin p.b → ℕ → Bool) (j : Fin p.b) : ℝ :=
  ∑ l ∈ range (p.t - 1), ((bz (P j l) - bz (R j l) : ℤ) : ℝ) * Real.cos (th p l)
noncomputable def mm (hp hm : ℕ) (P R : Fin p.b → ℕ → Bool) : ℝ :=
  (hp : ℝ) + hm + ∑ j, ∑ l ∈ range (p.t - 1), ((bz (P j l) + bz (R j l) : ℤ) : ℝ)

/-- Numerical facts about the Section 5 constants. -/
lemma numerics :
    2 ≤ (p.t : ℝ) - 1 ∧ (p.N : ℝ) ^ 12 = p.lam + ((p.t : ℝ) - 1) ∧
      (p.N : ℝ) ^ 12 ≤ 2 * (p.lam : ℝ) ∧ 2 * (p.t : ℝ) ≤ p.lam ∧
      136 * p.b * (p.t : ℝ) ^ 4 ≤ (p.N : ℝ) ^ 12 ∧ 14 * p.b * ((p.t : ℝ) - 1) ^ 2 + 1 ≤ p.lam ∧
      0 < p.alpha ∧ p.alpha * p.lam < 1 ∧ 0 < Real.sin p.alpha ∧ Real.sin p.alpha ≤ p.alpha ∧
      (p.lam : ℝ) * Real.sin p.alpha = Real.cos (((p.t : ℝ) - 1) * p.alpha) := by
  obtain ⟨hα, -, hαL, hdef, hsin, -⟩ := alpha_spec p
  have ht3 := p.t_ge
  have hb1 := p.b_pos
  -- natural-number estimates on `N`
  have hNbt : p.b * p.t ≤ p.N := by
    unfold Parameters.N; rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ p.a_pos
  have hN6 : 6 ≤ p.N := by
    unfold Parameters.N; have := p.q_ge; nlinarith
  have hbig : 136 * p.b * p.t ^ 4 ≤ p.N ^ 12 := by
    have h1 : (p.b * p.t) ^ 4 ≤ p.N ^ 4 := Nat.pow_le_pow_left hNbt 4
    have h2 : 6 ^ 8 ≤ p.N ^ 8 := Nat.pow_le_pow_left hN6 8
    have h3 : p.b ≤ p.b ^ 4 := Nat.le_self_pow (by norm_num) _
    have : p.N ^ 12 = p.N ^ 8 * p.N ^ 4 := by ring
    rw [this]
    calc 136 * p.b * p.t ^ 4 ≤ 6 ^ 8 * (p.b ^ 4 * p.t ^ 4) := by
          have := Nat.mul_le_mul_right (p.t ^ 4) h3
          have h4 : 136 * p.b * p.t ^ 4 ≤ 6 ^ 8 * (p.b * p.t ^ 4) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
          exact h4.trans (Nat.mul_le_mul_left _ this)
      _ = 6 ^ 8 * (p.b * p.t) ^ 4 := by ring
      _ ≤ p.N ^ 8 * p.N ^ 4 := Nat.mul_le_mul h2 h1
  have hlam : p.lam + p.t = p.N ^ 12 + 1 := by
    unfold Parameters.lam
    have : p.t ≤ p.N ^ 12 := by
      have : p.t ≤ p.t ^ 4 := Nat.le_self_pow (by norm_num) _
      nlinarith
    omega
  have hbigR : 136 * (p.b : ℝ) * (p.t : ℝ) ^ 4 ≤ (p.N : ℝ) ^ 12 := by exact_mod_cast hbig
  have hlamR : (p.lam : ℝ) + p.t = (p.N : ℝ) ^ 12 + 1 := by exact_mod_cast hlam
  have htR : (3 : ℝ) ≤ p.t := by exact_mod_cast ht3
  have hbR : (1 : ℝ) ≤ p.b := by exact_mod_cast hb1
  have ht2 : 9 ≤ (p.t : ℝ) ^ 2 := by nlinarith
  have ht3' : 27 ≤ (p.t : ℝ) ^ 3 := by
    have : (p.t : ℝ) ^ 3 = p.t * p.t ^ 2 := by ring
    rw [this]; nlinarith
  have ht4 : 27 * (p.t : ℝ) ≤ (p.t : ℝ) ^ 4 := by
    have : (p.t : ℝ) ^ 4 = p.t * p.t ^ 3 := by ring
    rw [this]; nlinarith
  have ht42 : 9 * (p.t : ℝ) ^ 2 ≤ (p.t : ℝ) ^ 4 := by
    have : (p.t : ℝ) ^ 4 = p.t ^ 2 * p.t ^ 2 := by ring
    rw [this]; nlinarith
  have hbt4 : (p.t : ℝ) ^ 4 ≤ p.b * (p.t : ℝ) ^ 4 := by nlinarith
  refine ⟨by linarith, by linarith, by nlinarith,
    by nlinarith, hbigR, ?_, hα, hαL, hsin, Real.sin_le hα.le, hdef⟩
  have : p.b * ((p.t : ℝ) - 1) ^ 2 ≤ p.b * (p.t : ℝ) ^ 2 := by nlinarith
  nlinarith


lemma eps_split (P R : ℕ → Bool) (s l : ℕ) :
    ((bz (P l) - bz (R l) : ℤ) : ℝ) = sgn s l + (eps P R s l : ℝ) := by
  unfold eps sgn; split_ifs <;> push_cast <;> ring

lemma eps_hi (P R : ℕ → Bool) (s l : ℕ) (h : s ≤ l) : 0 ≤ eps P R s l ∧ eps P R s l ≤ 2 := by
  unfold eps; rw [if_neg (by omega)]
  rcases bz_cases (P l) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases bz_cases (R l) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> norm_num

lemma eps_lo (P R : ℕ → Bool) (s l : ℕ) (h : l < s) : -2 ≤ eps P R s l ∧ eps P R s l ≤ 0 := by
  unfold eps; rw [if_pos h]
  rcases bz_cases (P l) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases bz_cases (R l) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> norm_num

lemma abs_eps (P R : ℕ → Bool) (s l : ℕ) : |(eps P R s l : ℝ)| ≤ 2 := by
  have : |eps P R s l| ≤ 2 := by
    rcases lt_or_ge l s with h | h
    · have := eps_lo P R s l h; rw [abs_le]; omega
    · have := eps_hi P R s l h; rw [abs_le]; omega
  exact_mod_cast this

lemma abs_kk (P R : ℕ → Bool) (l : ℕ) : |(kk P R l : ℝ)| ≤ 1 := by
  have : |kk P R l| ≤ 1 := by
    unfold kk
    rcases bz_cases (P l) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases bz_cases (R l) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> norm_num
  exact_mod_cast this

lemma wt_bounds (s l L : ℕ) (hs : s ≤ L) (hl : l < L) :
    (1 : ℝ) ≤ wt s l ∧ (wt s l : ℝ) ≤ 2 * L := by
  have : 1 ≤ wt s l ∧ wt s l ≤ 2 * L := by unfold wt; split_ifs <;> omega
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

lemma gamma_term (P R : ℕ → Bool) (s l : ℕ) :
    (eps P R s l : ℝ) * Real.sin (th p l - ph p s) =
      |(eps P R s l : ℝ)| * Real.sin ((wt s l : ℝ) * p.alpha) := by
  have hd : th p l - ph p s = (2 * (l : ℝ) - 2 * s + 1) * p.alpha := by unfold th ph; ring
  rw [hd]
  rcases lt_or_ge l s with h | h
  · have he := eps_lo P R s l h
    have he' : (eps P R s l : ℝ) ≤ 0 := by exact_mod_cast he.2
    rw [abs_of_nonpos he']
    have hw : (wt s l : ℝ) = 2 * (s : ℝ) - 2 * l - 1 := by
      unfold wt; rw [if_pos h]; push_cast; ring
    rw [hw, show (2 * (l : ℝ) - 2 * s + 1) * p.alpha = -((2 * (s : ℝ) - 2 * l - 1) * p.alpha) by ring,
      Real.sin_neg]; ring
  · have he := eps_hi P R s l h
    have he' : (0 : ℝ) ≤ eps P R s l := by exact_mod_cast he.1
    rw [abs_of_nonneg he']
    have hw : (wt s l : ℝ) = 2 * (l : ℝ) - 2 * s + 1 := by
      unfold wt; rw [if_neg (by omega)]; push_cast; ring
    rw [hw]

/-- `(2/σ) sin(wα) ≥ 2w − w³α²/3` for `1 ≤ w`, `wα ≤ 1`. -/
lemma sin_lower (w : ℝ) (hw : 1 ≤ w) (hwα : w * p.alpha ≤ 1) :
    2 * w - w ^ 3 * p.alpha ^ 2 / 3 ≤ 2 / Real.sin p.alpha * Real.sin (w * p.alpha) := by
  obtain ⟨-, -, -, -, -, -, hα, -, hσ, hσα, -⟩ := numerics p
  have hx : 0 < w * p.alpha := by positivity
  have h1 := Real.sin_gt_sub_cube hx
  have hx2 : (w * p.alpha) ^ 2 ≤ 1 := by nlinarith
  have hx3 : (w * p.alpha) ^ 3 ≤ w * p.alpha := by
    have := mul_le_mul_of_nonneg_left hx2 hx.le; nlinarith
  have hs0 : 0 ≤ Real.sin (w * p.alpha) := by linarith
  have h2 : 2 / p.alpha * Real.sin (w * p.alpha) ≤ 2 / Real.sin p.alpha * Real.sin (w * p.alpha) := by
    apply mul_le_mul_of_nonneg_right _ hs0
    exact div_le_div_of_nonneg_left (by norm_num) hσ hσα
  have h3 : 2 * w - w ^ 3 * p.alpha ^ 2 / 3 = 2 / p.alpha * (w * p.alpha - (w * p.alpha) ^ 3 / 6) := by
    field_simp; ring
  rw [h3]
  refine le_trans ?_ h2
  exact mul_le_mul_of_nonneg_left h1.le (by positivity)

/-- Perturbation bound for one plane: `A² + B² ≤ (Σε)² + 9U²T²`. -/
lemma ab_bound (U : ℕ) (e θ : ℕ → ℝ) (T : ℝ) (he : ∀ l, |e l| ≤ 2) (hθ : ∀ l < U, |θ l| ≤ T)
    (hT0 : 0 ≤ T) (hT : T ≤ 1) :
    (∑ l ∈ range U, e l * Real.sin (θ l)) ^ 2 + (∑ l ∈ range U, e l * Real.cos (θ l)) ^ 2 ≤
      (∑ l ∈ range U, e l) ^ 2 + 9 * (U : ℝ) ^ 2 * T ^ 2 := by
  have hA : |∑ l ∈ range U, e l * Real.sin (θ l)| ≤ 2 * U * T := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ l ∈ range U, |e l * Real.sin (θ l)| ≤ 2 * T := by
      intro l hl
      rw [abs_mul]
      exact mul_le_mul (he l) ((Real.abs_sin_le_abs).trans (hθ l (mem_range.mp hl)))
        (abs_nonneg _) (by norm_num)
    refine (sum_le_sum this).trans (le_of_eq ?_)
    simp [sum_const, card_range]; ring
  set D := ∑ l ∈ range U, e l * (1 - Real.cos (θ l)) with hD
  have hcos : ∑ l ∈ range U, e l * Real.cos (θ l) = ∑ l ∈ range U, e l - D := by
    rw [hD, ← sum_sub_distrib]; refine sum_congr rfl fun l _ => by ring
  have hDb : |D| ≤ U * T ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ l ∈ range U, |e l * (1 - Real.cos (θ l))| ≤ T ^ 2 := by
      intro l hl
      have h1 : 0 ≤ 1 - Real.cos (θ l) := by linarith [Real.cos_le_one (θ l)]
      have h2 : 1 - Real.cos (θ l) ≤ θ l ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ l)]
      have h3 : θ l ^ 2 ≤ T ^ 2 := by
        have := hθ l (mem_range.mp hl); rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [abs_mul, abs_of_nonneg h1]
      nlinarith [he l, abs_nonneg (e l)]
    refine (sum_le_sum this).trans (le_of_eq ?_)
    simp [sum_const, card_range]
  have hS : |∑ l ∈ range U, e l| ≤ 2 * U := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun l _ => he l).trans (le_of_eq ?_)
    simp [sum_const, card_range]; ring
  rw [hcos]
  set S := ∑ l ∈ range U, e l
  set A := ∑ l ∈ range U, e l * Real.sin (θ l)
  have hUT : (U : ℝ) * T ^ 2 ≤ U * T := by
    have : T ^ 2 ≤ T := by nlinarith
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have hA2 : A ^ 2 ≤ 4 * U ^ 2 * T ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg A) hA 2; rw [sq_abs] at this; nlinarith
  have hcross : |2 * S * D| ≤ 4 * U ^ 2 * T ^ 2 := by
    rw [abs_mul, abs_mul]
    have : |(2 : ℝ)| = 2 := by norm_num
    rw [this]
    have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    nlinarith [abs_nonneg S, abs_nonneg D]
  have hD2 : D ^ 2 ≤ U ^ 2 * T ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg D) (hDb.trans hUT) 2; rw [sq_abs] at this; nlinarith
  nlinarith [neg_abs_le (2 * S * D)]

/-- `r² b = 1/(N¹² sin α)²` is at most `1 − 1/N¹²`. -/
lemma rB_bound : 1 / (p.N : ℝ) ^ 12 ≤ 1 - p.r ^ 2 * p.b := by
  obtain ⟨hu2, hN12, hN2L, h2tL, hbig, h14, hα, hαL, hσ, hσα, hdef⟩ := numerics p
  have hb0 : (0 : ℝ) < p.b := by exact_mod_cast p.b_pos
  have ht3 : (3 : ℝ) ≤ p.t := by exact_mod_cast p.t_ge
  set u : ℝ := (p.t : ℝ) - 1 with hu
  set L : ℝ := (p.lam : ℝ) with hL
  set N12 : ℝ := (p.N : ℝ) ^ 12 with hN
  set σ := Real.sin p.alpha
  have hL0 : 0 < L := by linarith
  have ht2 : 9 ≤ (p.t : ℝ) ^ 2 := by nlinarith
  have ht3' : 27 ≤ (p.t : ℝ) ^ 3 := by
    have : (p.t : ℝ) ^ 3 = p.t * p.t ^ 2 := by ring
    rw [this]; nlinarith
  have ht4 : 27 * (p.t : ℝ) ≤ (p.t : ℝ) ^ 4 := by
    have : (p.t : ℝ) ^ 4 = p.t * p.t ^ 3 := by ring
    rw [this]; nlinarith
  have hbt : (p.t : ℝ) ^ 4 ≤ p.b * (p.t : ℝ) ^ 4 :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.b_pos)
  have hL8 : 8 * u ≤ L := by linarith
  set v : ℝ := u / L with hv
  have hv0 : 0 < v := by positivity
  have hv8 : v ≤ 1 / 8 := by rw [hv, div_le_iff₀ hL0]; linarith
  have huα : u * p.alpha ≤ v := by
    rw [hv, le_div_iff₀ hL0]; nlinarith
  have hc0 : 1 - v ^ 2 / 2 ≤ Real.cos (u * p.alpha) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := u * p.alpha)
    have h2 : (u * p.alpha) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by positivity) huα 2
    linarith
  -- X = N¹² sin α = (1+v) cos(uα)
  have hX : N12 * σ = (1 + v) * Real.cos (u * p.alpha) := by
    rw [← hdef, hN12, hv]; field_simp
  have hXlow : 1 + 7 * v / 8 ≤ N12 * σ := by
    rw [hX]
    have h1 := mul_le_mul_of_nonneg_left hc0 (by linarith : (0 : ℝ) ≤ 1 + v)
    have h2 : v ^ 3 ≤ v ^ 2 / 8 := by
      have : v ^ 3 = v * v ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg v]
    have h3 : v ^ 2 ≤ v / 8 := by
      have : v ^ 2 = v * v := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hv8 hv0.le |>.trans (by linarith)
    have e : (1 + v) * (1 - v ^ 2 / 2) = 1 + v - v ^ 2 / 2 - v ^ 3 / 2 := by ring
    rw [e] at h1
    linarith
  have hX2 : 1 + 7 * v / 4 ≤ (N12 * σ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ 1 + 7 * v / 8 := by linarith
    have h1 := pow_le_pow_left₀ h0 hXlow 2
    have e : (1 + 7 * v / 8) ^ 2 = 1 + 7 * v / 4 + 49 * v ^ 2 / 64 := by ring
    rw [e] at h1
    linarith [sq_nonneg v]
  have hr : p.r ^ 2 * p.b = 1 / (N12 * σ) ^ 2 := by
    unfold Parameters.r
    rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hb0.le, hN]
    have : Real.sin p.alpha = σ := rfl
    rw [this]
    field_simp
  rw [hr]
  have hXpos : 0 < (N12 * σ) ^ 2 := by linarith
  have hinv : 1 / (N12 * σ) ^ 2 ≤ 1 - v := by
    rw [div_le_iff₀ hXpos]
    have h1 := mul_le_mul_of_nonneg_left hX2 (by linarith : (0 : ℝ) ≤ 1 - v)
    have h3 : v * v ≤ v / 8 := mul_le_mul_of_nonneg_left hv8 hv0.le |>.trans (by linarith)
    have e : (1 - v) * (1 + 7 * v / 4) = 1 + 3 * v / 4 - 7 * (v * v) / 4 := by ring
    rw [e] at h1
    linarith
  have hvN : 1 / N12 ≤ v := by
    rw [hv, div_le_div_iff₀ (by linarith) hL0]
    have : N12 ≤ u * N12 := le_mul_of_one_le_left (by linarith) (by linarith)
    linarith
  linarith


/-! ### Per-plane quantities relative to the states `s_j = #P_j` -/
section planes
variable (hp hm : ℕ) (P R : Fin p.b → ℕ → Bool)

noncomputable def εv (j : Fin p.b) (l : ℕ) : ℝ := (eps (P j) (R j) (cnt p (P j)) l : ℝ)
noncomputable def Kv : ℝ := ((p.b * p.lam : ℕ) : ℝ) - hp + hm
noncomputable def Av (j : Fin p.b) : ℝ :=
  Kv p hp hm / p.b + ∑ l ∈ range (p.t - 1), εv p P R j l * Real.sin (th p l)
noncomputable def Bv (j : Fin p.b) : ℝ := ∑ l ∈ range (p.t - 1), εv p P R j l * Real.cos (th p l)
noncomputable def Γv (j : Fin p.b) : ℝ :=
  ∑ l ∈ range (p.t - 1), |εv p P R j l| * Real.sin ((wt (cnt p (P j)) l : ℝ) * p.alpha)
noncomputable def cv (j : Fin p.b) : ℝ := Real.cos (ph p (cnt p (P j)))
noncomputable def dv (j : Fin p.b) : ℝ := Real.sin (ph p (cnt p (P j)))
noncomputable def kv (j : Fin p.b) : ℝ := ∑ l ∈ range (p.t - 1), (kk (P j) (R j) l : ℝ)
noncomputable def Ev (j : Fin p.b) : ℝ := (defect (P j) (R j) (cnt p (P j)) (p.t - 1) : ℝ)

lemma cnt_le (j : Fin p.b) : cnt p (P j) ≤ p.t - 1 := by
  unfold cnt; exact (card_filter_le _ _).trans (by rw [card_range])

lemma hUR : ((p.t - 1 : ℕ) : ℝ) = (p.t : ℝ) - 1 := by
  rw [Nat.cast_sub (by have := p.t_ge; omega)]; simp

lemma split_delta (j : Fin p.b) (f : ℕ → ℝ) :
    ∑ l ∈ range (p.t - 1), ((bz (P j l) - bz (R j l) : ℤ) : ℝ) * f l =
      ∑ l ∈ range (p.t - 1), sgn (cnt p (P j)) l * f l +
        ∑ l ∈ range (p.t - 1), εv p P R j l * f l := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun l _ => by rw [εv, eps_split (P j) (R j) (cnt p (P j)) l]; ring

lemma hx_eq (harc : ArcId p) (j : Fin p.b) :
    xco p hp hm P R j = cv p P j / Real.sin p.alpha - Av p hp hm P R j := by
  obtain ⟨h1, -⟩ := harc (cnt p (P j)) (cnt_le p P j)
  have hσ := (numerics p).2.2.2.2.2.2.2.2.1
  have hb0 : (p.b : ℝ) ≠ 0 := by have := p.b_pos; positivity
  unfold xco Av Kv cv
  rw [split_delta]
  have h1' : ∑ l ∈ range (p.t - 1), sgn (cnt p (P j)) l * Real.sin (th p l) =
      p.lam - Real.cos (ph p (cnt p (P j))) / Real.sin p.alpha := by linarith
  rw [h1']
  push_cast
  field_simp
  ring

lemma hy_eq (harc : ArcId p) (j : Fin p.b) :
    yco p P R j = dv p P j / Real.sin p.alpha + Bv p P R j := by
  obtain ⟨-, h2⟩ := harc (cnt p (P j)) (cnt_le p P j)
  unfold yco Bv dv
  rw [split_delta, h2]

lemma plane_id (harc : ArcId p) (j : Fin p.b) :
    xco p hp hm P R j ^ 2 + yco p P R j ^ 2 =
      1 / Real.sin p.alpha ^ 2 -
        2 / Real.sin p.alpha * (cv p P j * Kv p hp hm / p.b + Γv p P R j) +
          (Av p hp hm P R j ^ 2 + Bv p P R j ^ 2) := by
  have hσ := (numerics p).2.2.2.2.2.2.2.2.1
  rw [hx_eq p hp hm P R harc j, hy_eq p P R harc j]
  have hcd : cv p P j ^ 2 + dv p P j ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hg : cv p P j * (∑ l ∈ range (p.t - 1), εv p P R j l * Real.sin (th p l)) -
      dv p P j * Bv p P R j = Γv p P R j := by
    unfold Bv Γv
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [εv, ← gamma_term p (P j) (R j) (cnt p (P j)) l, Real.sin_sub]
    unfold cv dv; ring
  have hg' : cv p P j * Av p hp hm P R j - dv p P j * Bv p P R j =
      cv p P j * Kv p hp hm / p.b + Γv p P R j := by
    rw [← hg]; unfold Av; ring
  have e1 : ∀ c d A B σ : ℝ, σ ≠ 0 → (c / σ - A) ^ 2 + (d / σ + B) ^ 2 =
      (c ^ 2 + d ^ 2) / σ ^ 2 - 2 / σ * (c * A - d * B) + (A ^ 2 + B ^ 2) := by
    intro c d A B σ hσ; field_simp; ring
  rw [e1 _ _ _ _ _ hσ.ne', hcd, hg']

lemma sum_id (harc : ArcId p) :
    ∑ j, (xco p hp hm P R j ^ 2 + yco p P R j ^ 2) =
      p.b / Real.sin p.alpha ^ 2 -
        2 / Real.sin p.alpha * ∑ j, (cv p P j * Kv p hp hm / p.b + Γv p P R j) +
          ∑ j, (Av p hp hm P R j ^ 2 + Bv p P R j ^ 2) := by
  rw [sum_congr rfl fun j _ => plane_id p hp hm P R harc j, sum_add_distrib, sum_sub_distrib,
    ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma k_id : mm p hp hm P R - p.b * (p.N : ℝ) ^ 12 =
    ((hp : ℝ) + hm - p.b * p.lam) + ∑ j, kv p P R j := by
  have hN12 := (numerics p).2.1
  unfold mm
  have hterm : ∀ j, ∑ l ∈ range (p.t - 1), ((bz (P j l) + bz (R j l) : ℤ) : ℝ) =
      kv p P R j + ((p.t - 1 : ℕ) : ℝ) := by
    intro j
    unfold kv
    rw [show ((p.t - 1 : ℕ) : ℝ) = ∑ _l ∈ range (p.t - 1), (1 : ℝ) by simp, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by unfold kk; push_cast; ring
  rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hUR, hN12]
  ring

lemma rhs_id (m : ℝ) : p.r ^ 2 * m * (2 * (p.b * (p.N : ℝ) ^ 12) - m) =
    p.b / Real.sin p.alpha ^ 2 - p.r ^ 2 * (m - p.b * (p.N : ℝ) ^ 12) ^ 2 := by
  have hσ := (numerics p).2.2.2.2.2.2.2.2.1
  have hb0 : (0 : ℝ) < p.b := by exact_mod_cast p.b_pos
  have hN0 : (p.N : ℝ) ≠ 0 := by
    have : 0 < p.N := by unfold Parameters.N; have := p.a_pos; have := p.b_pos; have := p.t_ge; positivity
    positivity
  have : p.r ^ 2 * (p.b * (p.N : ℝ) ^ 12) ^ 2 = p.b / Real.sin p.alpha ^ 2 := by
    unfold Parameters.r
    rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hb0.le]
    field_simp
  linear_combination this

lemma tα_le : 2 * (p.t : ℝ) * p.alpha ≤ 1 := by
  obtain ⟨-, -, -, h2tL, -, -, hα, hαL, -⟩ := numerics p
  have := mul_le_mul_of_nonneg_right h2tL hα.le
  linarith

lemma wtα_le (j : Fin p.b) (l : ℕ) (hl : l < p.t - 1) :
    1 ≤ (wt (cnt p (P j)) l : ℝ) ∧ (wt (cnt p (P j)) l : ℝ) * p.alpha ≤ 1 := by
  have hw := wt_bounds (cnt p (P j)) l (p.t - 1) (cnt_le p P j) hl
  have hα := (numerics p).2.2.2.2.2.2.1
  rw [hUR] at hw
  refine ⟨hw.1, ?_⟩
  have := mul_le_mul_of_nonneg_right (show (wt (cnt p (P j)) l : ℝ) ≤ 2 * p.t by linarith [hw.2]) hα.le
  linarith [tα_le p]

lemma Γ_nonneg (j : Fin p.b) : 0 ≤ Γv p P R j := by
  refine sum_nonneg fun l hl => mul_nonneg (abs_nonneg _) ?_
  have h := wtα_le p P j l (mem_range.mp hl)
  have hα := (numerics p).2.2.2.2.2.2.1
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith)
  linarith [Real.pi_gt_three]

lemma th_le (l : ℕ) (hl : l < p.t - 1) : |th p l| ≤ (p.t : ℝ) * p.alpha := by
  have hα := (numerics p).2.2.2.2.2.2.1
  unfold th
  have hl' : (l : ℝ) + 2 ≤ (p.t : ℝ) := by
    have : l + 2 ≤ p.t := by omega
    exact_mod_cast this
  rw [abs_mul, abs_of_pos hα]
  apply mul_le_mul_of_nonneg_right _ hα.le
  rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) l]

end planes

section cases
variable (hp hm : ℕ) (P R : Fin p.b → ℕ → Bool)

lemma perfect_plane (hK0 : Kv p hp hm = 0) (j : Fin p.b) :
    Ev p P R j - 15 * (p.t : ℝ) ^ 4 * p.alpha ^ 2 ≤
      2 / Real.sin p.alpha * Γv p P R j - (Av p hp hm P R j ^ 2 + Bv p P R j ^ 2) := by
  have hα := (numerics p).2.2.2.2.2.2.1
  have htα := tα_le p
  have ht3 : (3 : ℝ) ≤ p.t := by exact_mod_cast p.t_ge
  have hA : Av p hp hm P R j = ∑ l ∈ range (p.t - 1), εv p P R j l * Real.sin (th p l) := by
    unfold Av; rw [hK0]; simp
  have hab := ab_bound (p.t - 1) (εv p P R j) (th p) ((p.t : ℝ) * p.alpha)
    (fun l => abs_eps _ _ _ l) (th_le p) (by positivity) (by linarith)
  have hB : Bv p P R j = ∑ l ∈ range (p.t - 1), εv p P R j l * Real.cos (th p l) := rfl
  rw [← hA, ← hB] at hab
  have hΓl : 2 * ∑ l ∈ range (p.t - 1), |εv p P R j l| * (wt (cnt p (P j)) l : ℝ) -
      ∑ l ∈ range (p.t - 1), |εv p P R j l| * ((wt (cnt p (P j)) l : ℝ) ^ 3 * p.alpha ^ 2 / 3) ≤
        2 / Real.sin p.alpha * Γv p P R j := by
    unfold Γv
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun l hl => ?_
    have hw := wtα_le p P j l (mem_range.mp hl)
    have h := sin_lower p (wt (cnt p (P j)) l) hw.1 hw.2
    have ha := abs_nonneg (εv p P R j l)
    have := mul_le_mul_of_nonneg_left h ha
    linarith
  have hcube : ∑ l ∈ range (p.t - 1), |εv p P R j l| * ((wt (cnt p (P j)) l : ℝ) ^ 3 * p.alpha ^ 2 / 3) ≤
      6 * (p.t : ℝ) ^ 4 * p.alpha ^ 2 := by
    have hterm : ∀ l ∈ range (p.t - 1), |εv p P R j l| * ((wt (cnt p (P j)) l : ℝ) ^ 3 * p.alpha ^ 2 / 3) ≤
        2 * ((2 * (p.t : ℝ)) ^ 3 * p.alpha ^ 2 / 3) := by
      intro l hl
      have hw := wt_bounds (cnt p (P j)) l (p.t - 1) (cnt_le p P j) (mem_range.mp hl)
      rw [hUR] at hw
      have h3 : (wt (cnt p (P j)) l : ℝ) ^ 3 ≤ (2 * (p.t : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by linarith [hw.1]) (by linarith [hw.2]) 3
      have h4 : (wt (cnt p (P j)) l : ℝ) ^ 3 * p.alpha ^ 2 / 3 ≤ (2 * (p.t : ℝ)) ^ 3 * p.alpha ^ 2 / 3 := by
        have := mul_le_mul_of_nonneg_right h3 (sq_nonneg p.alpha); linarith
      exact mul_le_mul (abs_eps _ _ _ l) h4
        (div_nonneg (mul_nonneg (pow_nonneg (by linarith [hw.1]) 3) (sq_nonneg _)) (by norm_num))
        (by norm_num)
    refine (sum_le_sum hterm).trans ?_
    simp only [sum_const, card_range, nsmul_eq_mul, hUR]
    have h1 : ((p.t : ℝ) - 1) * (2 * ((2 * (p.t : ℝ)) ^ 3 * p.alpha ^ 2 / 3)) ≤
        (p.t : ℝ) * (2 * ((2 * (p.t : ℝ)) ^ 3 * p.alpha ^ 2 / 3)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (p.t : ℝ) * (2 * ((2 * (p.t : ℝ)) ^ 3 * p.alpha ^ 2 / 3)) = 16 / 3 * (p.t : ℝ) ^ 4 * p.alpha ^ 2 := by
      ring
    have h3 : 0 ≤ (p.t : ℝ) ^ 4 * p.alpha ^ 2 := by positivity
    linarith
  have hEcast : Ev p P R j = 2 * ∑ l ∈ range (p.t - 1), |εv p P R j l| * (wt (cnt p (P j)) l : ℝ) -
      (∑ l ∈ range (p.t - 1), εv p P R j l) ^ 2 := by
    unfold Ev εv defect; push_cast; rfl
  have hU9 : 9 * ((p.t - 1 : ℕ) : ℝ) ^ 2 * ((p.t : ℝ) * p.alpha) ^ 2 ≤ 9 * (p.t : ℝ) ^ 4 * p.alpha ^ 2 := by
    rw [hUR]
    have h1 : ((p.t : ℝ) - 1) ^ 2 ≤ (p.t : ℝ) ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 9 * ((p.t : ℝ) * p.alpha) ^ 2)
    have e1 : (p.t : ℝ) ^ 2 * (9 * ((p.t : ℝ) * p.alpha) ^ 2) = 9 * (p.t : ℝ) ^ 4 * p.alpha ^ 2 := by ring
    linarith
  linarith

/-- Final arithmetic of the perfectly split case. -/
lemma perfect_arith (Q S k r2 B N12 small : ℝ) (hS : 1 ≤ S) (_hB : 0 < B)
    (hlow : S - B * small ≤ Q) (hk : r2 * k ^ 2 ≤ r2 * B * S) (hr : 1 / N12 ≤ 1 - r2 * B)
    (hsmall : B * small ≤ 1 / (2 * N12)) (hN : 0 < N12) :
    1 / (2 * N12) ≤ Q - r2 * k ^ 2 := by
  have hfac : 0 ≤ 1 - r2 * B := le_trans (by positivity) hr
  have h3 : 1 - r2 * B ≤ (1 - r2 * B) * S := by nlinarith
  have h5 : 1 / N12 = 2 * (1 / (2 * N12)) := by field_simp
  nlinarith

lemma gap_perfect (hK0 : Kv p hp hm = 0)
    (hk : mm p hp hm P R - p.b * (p.N : ℝ) ^ 12 = ∑ j, kv p P R j)
    (hE1 : 1 ≤ ∑ j, Ev p P R j) (hEk : ∀ j, kv p P R j ^ 2 ≤ Ev p P R j) :
    1 / (2 * (p.N : ℝ) ^ 12) ≤
      2 / Real.sin p.alpha * ∑ j, (cv p P j * Kv p hp hm / p.b + Γv p P R j) -
        ∑ j, (Av p hp hm P R j ^ 2 + Bv p P R j ^ 2) -
          p.r ^ 2 * (mm p hp hm P R - p.b * (p.N : ℝ) ^ 12) ^ 2 := by
  obtain ⟨hu2, hN12, hN2L, h2tL, hbig, h14, hα, hαL, hσ, hσα, hdef⟩ := numerics p
  have hb0 : (0 : ℝ) < p.b := by exact_mod_cast p.b_pos
  have hN0 : (0 : ℝ) < (p.N : ℝ) ^ 12 := by linarith
  have hlow : ∑ j, Ev p P R j - p.b * (15 * (p.t : ℝ) ^ 4 * p.alpha ^ 2) ≤
      2 / Real.sin p.alpha * ∑ j, (cv p P j * Kv p hp hm / p.b + Γv p P R j) -
        ∑ j, (Av p hp hm P R j ^ 2 + Bv p P R j ^ 2) := by
    have h := sum_le_sum fun j (_ : j ∈ univ) => perfect_plane p hp hm P R hK0 j
    rw [sum_sub_distrib, sum_sub_distrib] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h
    simp only [hK0, mul_zero, zero_div, zero_add]
    linarith
  have hkk : p.r ^ 2 * (mm p hp hm P R - p.b * (p.N : ℝ) ^ 12) ^ 2 ≤
      p.r ^ 2 * p.b * ∑ j, Ev p P R j := by
    rw [hk, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin p.b))) (f := kv p P R)
    simp only [card_univ, Fintype.card_fin] at this
    exact this.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hEk j) hb0.le)
  have hsmall : p.b * (15 * (p.t : ℝ) ^ 4 * p.alpha ^ 2) ≤ 1 / (2 * (p.N : ℝ) ^ 12) := by
    have hL0 : 0 < (p.lam : ℝ) := by linarith
    have h1 : p.alpha ≤ 2 / (p.N : ℝ) ^ 12 := by
      rw [le_div_iff₀ hN0]
      have := mul_le_mul_of_nonneg_left hN2L hα.le
      linarith
    have hα2 : p.alpha ^ 2 ≤ 4 / ((p.N : ℝ) ^ 12) ^ 2 := by
      have := pow_le_pow_left₀ hα.le h1 2
      rw [div_pow] at this; linarith
    have h2 := mul_le_mul_of_nonneg_left hα2 (by positivity : (0 : ℝ) ≤ 15 * p.b * (p.t : ℝ) ^ 4)
    have e : 15 * (p.b : ℝ) * (p.t : ℝ) ^ 4 * (4 / ((p.N : ℝ) ^ 12) ^ 2) =
        60 * (p.b * (p.t : ℝ) ^ 4) / ((p.N : ℝ) ^ 12) ^ 2 := by ring
    have h3 : 60 * (p.b * (p.t : ℝ) ^ 4) / ((p.N : ℝ) ^ 12) ^ 2 ≤ 1 / (2 * (p.N : ℝ) ^ 12) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (p.N : ℝ) ^ 12 := hN0.le
      nlinarith
    have e2 : p.b * (15 * (p.t : ℝ) ^ 4 * p.alpha ^ 2) = 15 * p.b * (p.t : ℝ) ^ 4 * p.alpha ^ 2 := by ring
    linarith
  exact perfect_arith _ _ _ _ _ _ _ hE1 hb0 hlow hkk (rB_bound p) hsmall hN0

lemma cv_ge (j : Fin p.b) : Real.cos (((p.t : ℝ) - 1) * p.alpha) ≤ cv p P j := by
  have hα := (numerics p).2.2.2.2.2.2.1
  have htα := tα_le p
  unfold cv
  rw [← Real.cos_abs (ph p (cnt p (P j)))]
  have hsj : ((cnt p (P j) : ℕ) : ℝ) ≤ (p.t : ℝ) - 1 := by
    have := cnt_le p P j; rw [← hUR]; exact_mod_cast this
  have hph : |ph p (cnt p (P j))| ≤ ((p.t : ℝ) - 1) * p.alpha := by
    unfold ph
    rw [show 2 * ((cnt p (P j) : ℝ) - ((p.t : ℝ) - 1) / 2) * p.alpha =
        (2 * (cnt p (P j) : ℝ) - ((p.t : ℝ) - 1)) * p.alpha by ring, abs_mul, abs_of_pos hα]
    apply mul_le_mul_of_nonneg_right _ hα.le
    rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (cnt p (P j))]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) _ hph
  nlinarith [Real.pi_gt_three]

lemma sum_eps_le (j : Fin p.b) (f : ℕ → ℝ) (hf : ∀ l, |f l| ≤ 1) :
    |∑ l ∈ range (p.t - 1), εv p P R j l * f l| ≤ 2 * ((p.t - 1 : ℕ) : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ l ∈ range (p.t - 1), |εv p P R j l * f l| ≤ 2 := fun l _ => by
    rw [abs_mul]
    have := mul_le_mul (abs_eps (P j) (R j) (cnt p (P j)) l) (hf l) (abs_nonneg _) (by norm_num)
    unfold εv; linarith
  refine (sum_le_sum this).trans (le_of_eq ?_)
  simp [sum_const, card_range]; ring

lemma kv_le (j : Fin p.b) : |kv p P R j| ≤ ((p.t - 1 : ℕ) : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun l _ => abs_kk (P j) (R j) l).trans (le_of_eq ?_)
  simp

lemma mis_main (hK0 : 0 ≤ Kv p hp hm) :
    2 * Kv p hp hm * p.lam ≤
      2 / Real.sin p.alpha * ∑ j, (cv p P j * Kv p hp hm / p.b + Γv p P R j) := by
  have hσ := (numerics p).2.2.2.2.2.2.2.2.1
  have hdef := (numerics p).2.2.2.2.2.2.2.2.2.2
  have hb0 : (0 : ℝ) < p.b := by exact_mod_cast p.b_pos
  set K := Kv p hp hm
  have h1 : (p.b : ℝ) * (Real.cos (((p.t : ℝ) - 1) * p.alpha) * K / p.b) ≤
      ∑ j, (cv p P j * K / p.b + Γv p P R j) := by
    have hterm : ∀ j ∈ (univ : Finset (Fin p.b)),
        Real.cos (((p.t : ℝ) - 1) * p.alpha) * K / p.b ≤ cv p P j * K / p.b + Γv p P R j := by
      intro j _
      have h2 := mul_le_mul_of_nonneg_right (cv_ge p P j) hK0
      have h3 := div_le_div_of_nonneg_right h2 hb0.le
      linarith [Γ_nonneg p P R j]
    have := sum_le_sum hterm
    simpa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have h2 : (p.b : ℝ) * (Real.cos (((p.t : ℝ) - 1) * p.alpha) * K / p.b) =
      p.lam * Real.sin p.alpha * K := by
    rw [← hdef]; field_simp
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / Real.sin p.alpha)
  have h4 : 2 / Real.sin p.alpha * (p.lam * Real.sin p.alpha * K) = 2 * K * p.lam := by
    field_simp
  linarith

lemma mis_AB : ∑ j, (Av p hp hm P R j ^ 2 + Bv p P R j ^ 2) ≤
    2 * Kv p hp hm ^ 2 / p.b + 12 * p.b * ((p.t - 1 : ℕ) : ℝ) ^ 2 := by
  have hb0 : (0 : ℝ) < p.b := by exact_mod_cast p.b_pos
  set K := Kv p hp hm
  set U : ℝ := ((p.t - 1 : ℕ) : ℝ)
  have hterm : ∀ j ∈ (univ : Finset (Fin p.b)),
      Av p hp hm P R j ^ 2 + Bv p P R j ^ 2 ≤ 2 * (K / p.b) ^ 2 + 12 * U ^ 2 := by
    intro j _
    have h1 := sum_eps_le p P R j (fun l => Real.sin (th p l)) (fun l => Real.abs_sin_le_one _)
    have h2 := sum_eps_le p P R j (fun l => Real.cos (th p l)) (fun l => Real.abs_cos_le_one _)
    have hA : Av p hp hm P R j = K / p.b + ∑ l ∈ range (p.t - 1), εv p P R j l * Real.sin (th p l) := rfl
    have hB : Bv p P R j = ∑ l ∈ range (p.t - 1), εv p P R j l * Real.cos (th p l) := rfl
    rw [hA, hB]
    set a := ∑ l ∈ range (p.t - 1), εv p P R j l * Real.sin (th p l)
    set c := ∑ l ∈ range (p.t - 1), εv p P R j l * Real.cos (th p l)
    have ha2 : a ^ 2 ≤ (2 * U) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hc2 : c ^ 2 ≤ (2 * U) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have e : 2 * (K / p.b) ^ 2 + 2 * a ^ 2 - (K / p.b + a) ^ 2 = (K / p.b - a) ^ 2 := by ring
    have e2 : (2 * U) ^ 2 = 4 * U ^ 2 := by ring
    linarith [sq_nonneg (K / p.b - a)]
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma mis_k (hhp : hp ≤ p.b * p.lam) (hK0 : 0 ≤ Kv p hp hm) :
    p.r ^ 2 * (mm p hp hm P R - p.b * (p.N : ℝ) ^ 12) ^ 2 ≤
      2 * Kv p hp hm ^ 2 / p.b + 2 * p.b * ((p.t - 1 : ℕ) : ℝ) ^ 2 := by
  have hb0 : (0 : ℝ) < p.b := by exact_mod_cast p.b_pos
  have hN0 : (0 : ℝ) < (p.N : ℝ) ^ 12 := by
    have : 0 < p.N := by unfold Parameters.N; have := p.a_pos; have := p.b_pos; have := p.t_ge; positivity
    positivity
  set K := Kv p hp hm with hKdef
  set U : ℝ := ((p.t - 1 : ℕ) : ℝ) with hU
  have hkb : |mm p hp hm P R - p.b * (p.N : ℝ) ^ 12| ≤ K + p.b * U := by
    rw [k_id]
    have h1 : |(hp : ℝ) + hm - p.b * p.lam| ≤ K := by
      rw [abs_le]
      have : (hp : ℝ) ≤ ((p.b * p.lam : ℕ) : ℝ) := by exact_mod_cast hhp
      have hm0 : (0 : ℝ) ≤ hm := Nat.cast_nonneg _
      have hbl : ((p.b * p.lam : ℕ) : ℝ) = p.b * p.lam := by push_cast; ring
      rw [hKdef, Kv]
      constructor <;> linarith
    have h2 : |∑ j, kv p P R j| ≤ p.b * U := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun j _ => kv_le p P R j).trans (le_of_eq ?_)
      simp [sum_const, card_univ, hU]
    exact (abs_add_le _ _).trans (by linarith)
  have hr2B : p.r ^ 2 ≤ 1 / p.b := by
    have := rB_bound p
    rw [le_div_iff₀ hb0]
    have : 0 < 1 / (p.N : ℝ) ^ 12 := by positivity
    linarith
  have h1 : (mm p hp hm P R - p.b * (p.N : ℝ) ^ 12) ^ 2 ≤ (K + p.b * U) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hkb 2
  have h2 := mul_le_mul hr2B h1 (sq_nonneg _) (by positivity)
  refine h2.trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb0]
  have e : (2 * K ^ 2 / p.b + 2 * p.b * U ^ 2) * p.b = 2 * K ^ 2 + 2 * (p.b * U) ^ 2 := by
    field_simp
  rw [e]
  have e2 : 2 * K ^ 2 + 2 * (p.b * U) ^ 2 - (K + p.b * U) ^ 2 = (K - p.b * U) ^ 2 := by ring
  linarith [sq_nonneg (K - p.b * U)]

lemma gap_misplaced (hhp : hp ≤ p.b * p.lam) (hK1 : 1 ≤ Kv p hp hm)
    (hK : 4 * Kv p hp hm ≤ ((p.b * p.lam : ℕ) : ℝ)) :
    1 / (2 * (p.N : ℝ) ^ 12) ≤
      2 / Real.sin p.alpha * ∑ j, (cv p P j * Kv p hp hm / p.b + Γv p P R j) -
        ∑ j, (Av p hp hm P R j ^ 2 + Bv p P R j ^ 2) -
          p.r ^ 2 * (mm p hp hm P R - p.b * (p.N : ℝ) ^ 12) ^ 2 := by
  have h14 := (numerics p).2.2.2.2.2.1
  have hlam := (numerics p).2.2.2.1
  have hb0 : (0 : ℝ) < p.b := by exact_mod_cast p.b_pos
  have ht0 : (0 : ℝ) < p.t := by exact_mod_cast (show 0 < p.t by have := p.t_ge; omega)
  have hN0 : (0 : ℝ) < (p.N : ℝ) ^ 12 := by
    have : 0 < p.N := by unfold Parameters.N; have := p.a_pos; have := p.b_pos; have := p.t_ge; positivity
    positivity
  have hK0 : 0 ≤ Kv p hp hm := by linarith
  have h1 := mis_main p hp hm P R hK0
  have h2 := mis_AB p hp hm P R
  have h3 := mis_k p hp hm P R hhp hK0
  set K := Kv p hp hm
  set U : ℝ := ((p.t - 1 : ℕ) : ℝ) with hU
  have hbl : ((p.b * p.lam : ℕ) : ℝ) = p.b * p.lam := by push_cast; ring
  have hKK : 4 * K ^ 2 / p.b ≤ K * p.lam := by
    rw [div_le_iff₀ hb0]
    have h4K : 4 * K ≤ p.b * p.lam := by rw [← hbl]; exact hK
    have := mul_le_mul_of_nonneg_left h4K hK0
    have e : K * (4 * K) = 4 * K ^ 2 := by ring
    have e2 : K * (p.b * p.lam) = K * p.lam * p.b := by ring
    linarith
  have hU2 : 14 * p.b * U ^ 2 + 1 ≤ p.lam := by rw [hU, hUR]; exact h14
  have hfin : 1 ≤ K * p.lam - 14 * p.b * U ^ 2 := by
    have := mul_le_mul_of_nonneg_right hK1 (by linarith : (0 : ℝ) ≤ p.lam)
    linarith
  have hhalf : 1 / (2 * (p.N : ℝ) ^ 12) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (p.N : ℝ) ^ 12 := by
      have := (numerics p).2.2.2.2.1
      have : (1 : ℝ) ≤ 136 * p.b * (p.t : ℝ) ^ 4 := by
        have hb1 : (1 : ℝ) ≤ p.b := by exact_mod_cast p.b_pos
        have ht1 : (1 : ℝ) ≤ (p.t : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ p.t by have := p.t_ge; omega))
        nlinarith
      linarith
    linarith
  have e2 : 2 * K ^ 2 / p.b = (4 * K ^ 2 / p.b) / 2 := by ring
  linarith

end cases

theorem analytic_core (hp hm : ℕ) (hhp : hp ≤ p.b * p.lam) (hhm : hm ≤ p.b * p.lam)
    (P R : Fin p.b → ℕ → Bool) (harc : ArcId p)
    (hK : 4 * (((p.b * p.lam : ℕ) : ℝ) - hp + hm) ≤ ((p.b * p.lam : ℕ) : ℝ))
    (hnp : ¬ (hp = p.b * p.lam ∧ hm = 0 ∧ ∀ j, ∀ l < p.t - 1,
      (P j l = true ↔ l < cnt p (P j)) ∧ (R j l = true ↔ cnt p (P j) ≤ l))) :
    ∑ j, (xco p hp hm P R j ^ 2 + yco p P R j ^ 2) ≤
      p.r ^ 2 * mm p hp hm P R * (2 * (p.b * (p.N : ℝ) ^ 12) - mm p hp hm P R) -
        1 / (2 * (p.N : ℝ) ^ 12) := by
  rw [sum_id p hp hm P R harc, rhs_id p]
  suffices h : 1 / (2 * (p.N : ℝ) ^ 12) ≤
      2 / Real.sin p.alpha * ∑ j, (cv p P j * Kv p hp hm / p.b + Γv p P R j) -
        ∑ j, (Av p hp hm P R j ^ 2 + Bv p P R j ^ 2) -
          p.r ^ 2 * (mm p hp hm P R - p.b * (p.N : ℝ) ^ 12) ^ 2 by linarith
  have hpd := fun j => plane_defect (p.t - 1) (cnt p (P j)) (cnt_le p P j) (P j) (R j)
  by_cases h0 : hp = p.b * p.lam ∧ hm = 0
  · obtain ⟨h0p, h0m⟩ := h0
    have hK0 : Kv p hp hm = 0 := by unfold Kv; rw [h0p, h0m]; push_cast; ring
    have hk : mm p hp hm P R - p.b * (p.N : ℝ) ^ 12 = ∑ j, kv p P R j := by
      rw [k_id, h0p, h0m]; push_cast; ring
    have hEk : ∀ j, kv p P R j ^ 2 ≤ Ev p P R j := by
      intro j; unfold kv Ev; exact_mod_cast (hpd j).1
    have hE0 : ∀ j, 0 ≤ Ev p P R j := fun j => (sq_nonneg _).trans (hEk j)
    have hE1 : 1 ≤ ∑ j, Ev p P R j := by
      have : ∃ j, ¬ ∀ l < p.t - 1,
          (P j l = true ↔ l < cnt p (P j)) ∧ (R j l = true ↔ cnt p (P j) ≤ l) := by
        by_contra hcon
        exact hnp ⟨h0p, h0m, fun j => by
          by_contra hj; exact hcon ⟨j, hj⟩⟩
      obtain ⟨j, hj⟩ := this
      have hne : defect (P j) (R j) (cnt p (P j)) (p.t - 1) ≠ 0 := fun h => hj ((hpd j).2 rfl h)
      have hge : 0 ≤ defect (P j) (R j) (cnt p (P j)) (p.t - 1) := (sq_nonneg _).trans (hpd j).1
      have h1 : (1 : ℝ) ≤ Ev p P R j := by
        unfold Ev; exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
      exact h1.trans (single_le_sum (fun i _ => hE0 i) (mem_univ j))
    exact gap_perfect p hp hm P R hK0 hk hE1 hEk
  · have hK1 : 1 ≤ Kv p hp hm := by
      have h1 : 1 ≤ (p.b * p.lam - hp + hm : ℕ) := by
        by_contra hcon; push_neg at hcon
        exact h0 ⟨by omega, by omega⟩
      have h2 : (1 : ℝ) ≤ ((p.b * p.lam - hp + hm : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_add, Nat.cast_sub hhp] at h2
      unfold Kv; linarith
    exact gap_misplaced p hp hm P R hhp hK1 hK
end KMeansL15

open KMeansL15 in
theorem solution (p : Parameters) (hp hm : ℕ) (hhp : hp ≤ p.b * p.lam)
    (hhm : hm ≤ p.b * p.lam) (P R : Fin p.b → ℕ → Bool) :
    let bz : Bool → ℤ := fun x => if x then 1 else 0
    let th : ℕ → ℝ := fun l => 2 * ((l : ℝ) + 1 - (p.t : ℝ) / 2) * p.alpha
    let ph : ℕ → ℝ := fun s => 2 * ((s : ℝ) - ((p.t : ℝ) - 1) / 2) * p.alpha
    let sgn : ℕ → ℕ → ℝ := fun s l => if l < s then 1 else -1
    let cnt : (ℕ → Bool) → ℕ := fun Q => ((range (p.t - 1)).filter (fun l => Q l = true)).card
    let x : Fin p.b → ℝ := fun j => ((hp : ℝ) - hm) / p.b -
      ∑ l ∈ range (p.t - 1), ((bz (P j l) - bz (R j l) : ℤ) : ℝ) * Real.sin (th l)
    let y : Fin p.b → ℝ := fun j =>
      ∑ l ∈ range (p.t - 1), ((bz (P j l) - bz (R j l) : ℤ) : ℝ) * Real.cos (th l)
    let m : ℝ := (hp : ℝ) + hm + ∑ j, ∑ l ∈ range (p.t - 1), ((bz (P j l) + bz (R j l) : ℤ) : ℝ)
    (∀ s ≤ p.t - 1,
      (p.lam : ℝ) - ∑ l ∈ range (p.t - 1), sgn s l * Real.sin (th l) =
          Real.cos (ph s) / Real.sin p.alpha ∧
        ∑ l ∈ range (p.t - 1), sgn s l * Real.cos (th l) = Real.sin (ph s) / Real.sin p.alpha) →
    4 * (((p.b * p.lam : ℕ) : ℝ) - hp + hm) ≤ ((p.b * p.lam : ℕ) : ℝ) →
    ¬ (hp = p.b * p.lam ∧ hm = 0 ∧ ∀ j, ∀ l < p.t - 1,
      (P j l = true ↔ l < cnt (P j)) ∧ (R j l = true ↔ cnt (P j) ≤ l)) →
    ∑ j, (x j ^ 2 + y j ^ 2) ≤
      p.r ^ 2 * m * (2 * (p.b * (p.N : ℝ) ^ 12) - m) - 1 / (2 * (p.N : ℝ) ^ 12) := by
  intro bz th ph sgn cnt x y m harc hK hnp
  exact analytic_core p hp hm hhp hhm P R harc hK hnp
