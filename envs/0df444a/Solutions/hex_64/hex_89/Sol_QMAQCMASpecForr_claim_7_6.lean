-- Prove2me | solution 1 for QMAQCMASpecForr.claim_7_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:14:57.725974+00:00
-- url     : https://prove2.me/submissions/8130caca-52a8-41e5-9881-985c7eac6e9c

import Mathlib
import Definitions.hex_33.hex_8f.Def_QMAQCMASpecForr_Strong

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace Claim76Proof

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The product weight of a random subset `U ⊆ Y` with independent memberships `ℙ[y ∈ U] = p y`. -/
noncomputable def wt (p : Y → ℝ) (U : Finset Y) : ℝ := ∏ y, if y ∈ U then p y else 1 - p y

/-- The centered sum `Z(U) = ∑_y a_y (p_y − 1_{y ∈ U})`. -/
noncomputable def zsum (p a : Y → ℝ) (U : Finset Y) : ℝ :=
  ∑ y, a y * (p y - if y ∈ U then 1 else 0)

lemma sum_prod_ite (f g : Y → ℝ) :
    ∑ U : Finset Y, ∏ y, (if y ∈ U then f y else g y) = ∏ y, (f y + g y) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.prod_ite]
  congr 1
  · congr 1
    ext y
    simp
  · congr 1
    ext y
    simp

lemma wt_nonneg (p : Y → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∀ y, p y ≤ 1) (U : Finset Y) :
    0 ≤ wt p U := by
  unfold wt
  apply Finset.prod_nonneg
  intro y _
  split_ifs
  · exact hp0 y
  · linarith [hp1 y]

/-- Convexity of `exp`: `e^{μ v} ≤ ((1+v)/2) e^μ + ((1−v)/2) e^{−μ}` for `|v| ≤ 1`. -/
lemma exp_mul_le (μ v : ℝ) (hv : |v| ≤ 1) :
    Real.exp (μ * v) ≤ (1 + v) / 2 * Real.exp μ + (1 - v) / 2 * Real.exp (-μ) := by
  have h1 : 0 ≤ (1 + v) / 2 := by linarith [neg_abs_le v]
  have h2 : 0 ≤ (1 - v) / 2 := by linarith [le_abs_self v]
  have := convexOn_exp.2 (Set.mem_univ μ) (Set.mem_univ (-μ)) h1 h2 (by ring)
  simp only [smul_eq_mul] at this
  have e : μ * v = (1 + v) / 2 * μ + (1 - v) / 2 * -μ := by ring
  rw [e]
  exact this

/-- The moment generating function of one centered bounded summand. -/
lemma factor_le (p a μ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : |a| ≤ 1) :
    p * Real.exp (μ * (a * (p - 1))) + (1 - p) * Real.exp (μ * (a * p)) ≤
      Real.exp (μ ^ 2 / 2) := by
  have hv1 : |a * (p - 1)| ≤ 1 := by
    rw [abs_mul]
    have : |p - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc |a| * |p - 1| ≤ 1 * 1 := mul_le_mul ha this (abs_nonneg _) zero_le_one
      _ = 1 := by ring
  have hv2 : |a * p| ≤ 1 := by
    rw [abs_mul]
    have : |p| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc |a| * |p| ≤ 1 * 1 := mul_le_mul ha this (abs_nonneg _) zero_le_one
      _ = 1 := by ring
  have e1 := exp_mul_le μ _ hv1
  have e2 := exp_mul_le μ _ hv2
  calc p * Real.exp (μ * (a * (p - 1))) + (1 - p) * Real.exp (μ * (a * p))
      ≤ p * ((1 + a * (p - 1)) / 2 * Real.exp μ + (1 - a * (p - 1)) / 2 * Real.exp (-μ)) +
        (1 - p) * ((1 + a * p) / 2 * Real.exp μ + (1 - a * p) / 2 * Real.exp (-μ)) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hp0)
          (mul_le_mul_of_nonneg_left e2 (by linarith))
    _ = (Real.exp μ + Real.exp (-μ)) / 2 := by ring
    _ = Real.cosh μ := by rw [Real.cosh_eq]
    _ ≤ Real.exp (μ ^ 2 / 2) := Real.cosh_le_exp_half_sq μ

/-- The moment generating function of `Z`. -/
lemma mgf_le (p a : Y → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∀ y, p y ≤ 1) (ha : ∀ y, |a y| ≤ 1)
    (μ : ℝ) :
    ∑ U : Finset Y, wt p U * Real.exp (μ * zsum p a U) ≤
      Real.exp ((Fintype.card Y : ℝ) * (μ ^ 2 / 2)) := by
  have key : ∀ U : Finset Y, wt p U * Real.exp (μ * zsum p a U) =
      ∏ y, (if y ∈ U then p y * Real.exp (μ * (a y * (p y - 1)))
        else (1 - p y) * Real.exp (μ * (a y * p y))) := by
    intro U
    unfold wt zsum
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro y _
    split_ifs <;> simp
  simp_rw [key]
  rw [sum_prod_ite]
  calc ∏ y, (p y * Real.exp (μ * (a y * (p y - 1))) + (1 - p y) * Real.exp (μ * (a y * p y)))
      ≤ ∏ _y : Y, Real.exp (μ ^ 2 / 2) := by
        apply Finset.prod_le_prod
        · intro y _
          have := hp0 y
          have := hp1 y
          have : 0 ≤ 1 - p y := by linarith
          positivity
        · intro y _
          exact factor_le _ _ _ (hp0 y) (hp1 y) (ha y)
    _ = Real.exp ((Fintype.card Y : ℝ) * (μ ^ 2 / 2)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]

/-- One-sided Hoeffding bound. -/
lemma tail_le (p a : Y → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∀ y, p y ≤ 1) (ha : ∀ y, |a y| ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (hY : 0 < Fintype.card Y) :
    ∑ U : Finset Y, (if t < zsum p a U then wt p U else 0) ≤
      Real.exp (-(t ^ 2 / (2 * (Fintype.card Y : ℝ)))) := by
  have hN : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hY
  set N : ℝ := (Fintype.card Y : ℝ) with hNdef
  set μ := t / N with hμdef
  have hμ : 0 ≤ μ := div_nonneg ht hN.le
  calc ∑ U : Finset Y, (if t < zsum p a U then wt p U else 0)
      ≤ ∑ U : Finset Y, wt p U * Real.exp (μ * zsum p a U - μ * t) := by
        apply Finset.sum_le_sum
        intro U _
        split_ifs with h
        · have : 1 ≤ Real.exp (μ * zsum p a U - μ * t) := Real.one_le_exp (by nlinarith)
          nlinarith [wt_nonneg p hp0 hp1 U]
        · exact mul_nonneg (wt_nonneg p hp0 hp1 U) (Real.exp_pos _).le
    _ = Real.exp (-(μ * t)) * ∑ U : Finset Y, wt p U * Real.exp (μ * zsum p a U) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro U _
        rw [sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ Real.exp (-(μ * t)) * Real.exp (N * (μ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (mgf_le p a hp0 hp1 ha μ) (Real.exp_pos _).le
    _ = Real.exp (-(t ^ 2 / (2 * N))) := by
        rw [← Real.exp_add]
        congr 1
        rw [hμdef]
        field_simp
        ring

/-- Two-sided Hoeffding bound. -/
lemma tail_abs_le (p a : Y → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∀ y, p y ≤ 1)
    (ha : ∀ y, |a y| ≤ 1) (t : ℝ) (ht : 0 ≤ t) (hY : 0 < Fintype.card Y) :
    ∑ U : Finset Y, (if t < |zsum p a U| then wt p U else 0) ≤
      2 * Real.exp (-(t ^ 2 / (2 * (Fintype.card Y : ℝ)))) := by
  have h1 := tail_le p a hp0 hp1 ha t ht hY
  have h2 := tail_le p (fun y => -a y) hp0 hp1 (fun y => by rw [abs_neg]; exact ha y) t ht hY
  have hneg : ∀ U, zsum p (fun y => -a y) U = -zsum p a U := by
    intro U
    unfold zsum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp only [hneg] at h2
  calc ∑ U : Finset Y, (if t < |zsum p a U| then wt p U else 0)
      ≤ ∑ U : Finset Y, ((if t < zsum p a U then wt p U else 0) +
          (if t < -zsum p a U then wt p U else 0)) := by
        apply Finset.sum_le_sum
        intro U _
        have hw := wt_nonneg p hp0 hp1 U
        by_cases h : t < |zsum p a U|
        · rw [if_pos h]
          rcases lt_abs.mp h with h' | h'
          · rw [if_pos h']
            split_ifs <;> linarith
          · rw [if_pos h']
            split_ifs <;> linarith
        · rw [if_neg h]
          split_ifs <;> linarith
    _ = (∑ U : Finset Y, if t < zsum p a U then wt p U else 0) +
          ∑ U : Finset Y, (if t < -zsum p a U then wt p U else 0) := Finset.sum_add_distrib
    _ ≤ 2 * Real.exp (-(t ^ 2 / (2 * (Fintype.card Y : ℝ)))) := by linarith

end Claim76Proof

open Claim76Proof

/-- **Claim 7.6** (proof of Lemma 7.3; arXiv:2511.09551v2, p. 34). -/
theorem solution (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (s : Fin ℓ → Cube n) :
    uProb κ s (fun U => ∃ x ∈ elems s, ∃ x' ∈ elems s, ρ < ‖MSfull κ s x x' - HUH U x x'‖) ≤
      2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / 2)) := by
  -- membership probabilities
  set p : Cube n → ℝ := fun y => pIn κ s y with hpdef
  have hγ : ∀ y, 0 ≤ gammaS s y := by
    intro y
    unfold gammaS
    positivity
  have hp0 : ∀ y, 0 ≤ p y := by
    intro y
    simp only [hpdef, pIn]
    have : Real.exp (-κ * gammaS s y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hγ y]
    linarith
  have hp1 : ∀ y, p y ≤ 1 := by
    intro y
    simp only [hpdef, pIn]
    have := Real.exp_pos (-κ * gammaS s y)
    linarith
  have hw : ∀ U, uWeight κ s U = wt p U := fun U => rfl
  -- signs
  set σ : Cube n → Cube n → Cube n → ℝ := fun x x' y =>
    (if dotC x y then -1 else 1) * (if dotC y x' then -1 else 1) with hσdef
  have hσ : ∀ x x' y, |σ x x' y| ≤ 1 := by
    intro x x' y
    simp only [hσdef]
    split_ifs <;> norm_num
  have hcard : Fintype.card (Cube n) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcpos : 0 < Fintype.card (Cube n) := by rw [hcard]; positivity
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- the entries
  have hHH : ∀ x y x' : Cube n, QMAQCMASpecForr.hadamard n x y * QMAQCMASpecForr.hadamard n y x' =
      (((2 : ℝ) ^ n)⁻¹ * σ x x' y : ℝ) := by
    intro x y x'
    have hs : ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) =
        (((2 : ℝ) ^ n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h2n.le]
    have hs0 : ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      positivity
    simp only [QMAQCMASpecForr.hadamard, hσdef, sgnC]
    rw [show ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * (if dotC x y = true then -1 else 1) *
        (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * (if dotC y x' = true then -1 else 1)) =
        (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ))⁻¹ *
        ((if dotC x y = true then -1 else 1) * (if dotC y x' = true then -1 else 1)) by
          rw [mul_inv]; ring, hs]
    split_ifs <;> push_cast <;> ring
  have hentry : ∀ (x x' : Cube n) (U : Finset (Cube n)),
      ‖MSfull κ s x x' - HUH U x x'‖ = ((2 : ℝ) ^ n)⁻¹ * |zsum p (σ x x') U| := by
    intro x x' U
    have h1 : MSfull κ s x x' - HUH U x x' =
        ((((2 : ℝ) ^ n)⁻¹ * zsum p (σ x x') U : ℝ) : ℂ) := by
      have hHDH : ∀ d : Cube n → ℂ, (QMAQCMASpecForr.hadamard n * Matrix.diagonal d *
          QMAQCMASpecForr.hadamard n) x x' = ∑ y, QMAQCMASpecForr.hadamard n x y * d y *
            QMAQCMASpecForr.hadamard n y x' := by
        intro d
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_diagonal]
      simp only [MSfull, HUH, proj]
      rw [hHDH, hHDH, ← Finset.sum_sub_distrib]
      unfold zsum
      rw [Finset.mul_sum]
      push_cast
      apply Finset.sum_congr rfl
      intro y _
      rw [show QMAQCMASpecForr.hadamard n x y * (pIn κ s y : ℂ) * QMAQCMASpecForr.hadamard n y x' -
          QMAQCMASpecForr.hadamard n x y * (if y ∈ U then 1 else 0) *
            QMAQCMASpecForr.hadamard n y x' =
          (QMAQCMASpecForr.hadamard n x y * QMAQCMASpecForr.hadamard n y x') *
            ((pIn κ s y : ℂ) - if y ∈ U then 1 else 0) by ring, hHH]
      simp only [hpdef]
      split_ifs <;> push_cast <;> ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr h2n)]
  -- one pair
  have hpair : ∀ x x' : Cube n,
      (∑ U : Finset (Cube n), if ρ < ‖MSfull κ s x x' - HUH U x x'‖ then uWeight κ s U else 0) ≤
        2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / 2)) := by
    intro x x'
    have ht : 0 ≤ (2 : ℝ) ^ n * ρ := by positivity
    have hh := tail_abs_le p (σ x x') hp0 hp1 (hσ x x') ((2 : ℝ) ^ n * ρ) ht hcpos
    rw [hcard] at hh
    push_cast at hh
    calc (∑ U : Finset (Cube n), if ρ < ‖MSfull κ s x x' - HUH U x x'‖ then uWeight κ s U else 0)
        = ∑ U : Finset (Cube n), if (2 : ℝ) ^ n * ρ < |zsum p (σ x x') U| then wt p U else 0 := by
          apply Finset.sum_congr rfl
          intro U _
          rw [hentry, hw]
          have hiff : ρ < ((2 : ℝ) ^ n)⁻¹ * |zsum p (σ x x') U| ↔
              (2 : ℝ) ^ n * ρ < |zsum p (σ x x') U| := by
            rw [inv_mul_eq_div, lt_div_iff₀ h2n, mul_comm]
          by_cases h : (2 : ℝ) ^ n * ρ < |zsum p (σ x x') U|
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
      _ ≤ 2 * Real.exp (-(((2 : ℝ) ^ n * ρ) ^ 2 / (2 * (2 : ℝ) ^ n))) := hh
      _ = 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / 2)) := by
          congr 2
          field_simp
          try ring
  -- union bound over the pairs
  have hE : (elems s).card ≤ ℓ := by
    unfold elems
    exact (Finset.card_image_le).trans (by simp)
  unfold uProb
  calc _ ≤ ∑ U : Finset (Cube n), ∑ x ∈ elems s, ∑ x' ∈ elems s,
          (if ρ < ‖MSfull κ s x x' - HUH U x x'‖ then uWeight κ s U else 0) := by
        apply Finset.sum_le_sum
        intro U _
        have hwU := wt_nonneg p hp0 hp1 U
        rw [← hw] at hwU
        have hnn : ∀ x x', 0 ≤ (if ρ < ‖MSfull κ s x x' - HUH U x x'‖ then uWeight κ s U
            else 0) := by
          intro x x'
          split_ifs
          · exact hwU
          · exact le_refl 0
        split_ifs with h
        · obtain ⟨x, hx, x', hx', hlt⟩ := h
          calc uWeight κ s U
              = (if ρ < ‖MSfull κ s x x' - HUH U x x'‖ then uWeight κ s U else 0) := by
                rw [if_pos hlt]
            _ ≤ ∑ x'' ∈ elems s, (if ρ < ‖MSfull κ s x x'' - HUH U x x''‖ then uWeight κ s U
                else 0) :=
                Finset.single_le_sum (f := fun x'' => if ρ < ‖MSfull κ s x x'' - HUH U x x''‖
                  then uWeight κ s U else 0) (fun x'' _ => hnn x x'') hx'
            _ ≤ ∑ x₀ ∈ elems s, ∑ x'' ∈ elems s,
                (if ρ < ‖MSfull κ s x₀ x'' - HUH U x₀ x''‖ then uWeight κ s U else 0) :=
                Finset.single_le_sum (f := fun x₀ => ∑ x'' ∈ elems s,
                  (if ρ < ‖MSfull κ s x₀ x'' - HUH U x₀ x''‖ then uWeight κ s U else 0))
                  (fun x₀ _ => Finset.sum_nonneg fun x'' _ => hnn x₀ x'') hx
        · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ => hnn x x'
    _ = ∑ x ∈ elems s, ∑ x' ∈ elems s, ∑ U : Finset (Cube n),
          (if ρ < ‖MSfull κ s x x' - HUH U x x'‖ then uWeight κ s U else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
    _ ≤ ∑ _x ∈ elems s, ∑ _x' ∈ elems s, 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / 2)) := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro x' _
        exact hpair x x'
    _ = ((elems s).card : ℝ) ^ 2 * (2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / 2))) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ ≤ (ℓ : ℝ) ^ 2 * (2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / 2))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : ((elems s).card : ℝ) ≤ ℓ := by exact_mod_cast hE
        have h0 : (0 : ℝ) ≤ (elems s).card := Nat.cast_nonneg _
        nlinarith
    _ = 2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / 2)) := by ring
