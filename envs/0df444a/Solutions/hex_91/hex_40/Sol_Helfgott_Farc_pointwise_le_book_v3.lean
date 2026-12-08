-- Prove2me | solution 1 for Helfgott.Farc_pointwise_le_book_v3
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T11:54:18.116279+00:00
-- url     : https://prove2.me/submissions/8190df10-8476-4125-a09a-9c0ab9ba1a89

import Theorems.hex_ad.hex_d3.Thm_Helfgott_totient_mul_sum_units_lift_book
import Theorems.hex_fe.hex_6b.Thm_Helfgott_sum_Bset_eq_units_book
import Theorems.hex_dd.hex_0a.Thm_Helfgott_Gq_mR_le_book
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
import Mathlib

open MeasureTheory Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

/-! ### Compatibility shims (Lean 4.33 lacks `ite_eq_left` / `ite_eq_right`) -/

private theorem ite_left_v2 {c : Prop} [Decidable c] (h : c) {α : Sort*} {a b : α} :
    (if c then a else b) = a := if_pos h

private theorem ite_right_v2 {c : Prop} [Decidable c] (h : ¬c) {α : Sort*} {a b : α} :
    (if c then a else b) = b := if_neg h

/-! ### Elementary facts about `qt`, `kap`, `Gq`, `mR` -/

theorem qt_ge_v2 (q : ℕ) : q ≤ qt q := by unfold qt; split_ifs <;> omega

theorem two_le_qt_v2 {q : ℕ} (hq : 1 ≤ q) : 2 ≤ qt q := by
  unfold qt; split_ifs with h
  · obtain ⟨k, rfl⟩ := h; omega
  · omega

theorem even_qt_v2 (q : ℕ) : Even (qt q) := by
  unfold qt; split_ifs with h
  · exact h
  · exact even_two_mul q

theorem dvd_qt_v2 (q : ℕ) : q ∣ qt q := by
  unfold qt; split_ifs
  · exact dvd_rfl
  · exact dvd_mul_left q 2

theorem kap_nonneg_v2 (c : ℕ) : 0 ≤ kap c := by unfold kap; split_ifs <;> norm_num

theorem Gq_nonneg_v2 (q : ℕ) (R : ℝ) : 0 ≤ Gq q R := by
  unfold Gq
  exact Finset.sum_nonneg fun r _ => by positivity

theorem Gq_mono_v2 {q : ℕ} {R R' : ℝ} (h : ⌊R⌋₊ ≤ ⌊R'⌋₊) : Gq q R ≤ Gq q R' := by
  unfold Gq
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => by positivity
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
  exact ⟨⟨hr.1.1, hr.1.2.trans h⟩, hr.2⟩

theorem Gq_eq_zero_v2 {q : ℕ} {R : ℝ} (h : R < 1) : Gq q R = 0 := by
  unfold Gq
  rw [Finset.sum_eq_zero]
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_Icc] at hr
  have h0 : ⌊R⌋₊ = 0 := Nat.floor_eq_zero.2 h
  omega

theorem one_le_Gq_two_v2 {R : ℝ} (hR : 1 ≤ R) : 1 ≤ Gq 2 R := by
  unfold Gq
  have h1 : 1 ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r 2) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Nat.le_floor (by exact_mod_cast hR)⟩, Nat.coprime_one_left 2⟩
  refine le_trans ?_ (Finset.single_le_sum (fun r _ => by positivity) h1)
  simp

theorem mR_le_v2 (δ₀ R x β : ℝ) : mR δ₀ R x β ≤ ⌊2 * R⌋₊ := Nat.findGreatest_le _

theorem mR_spec_v2 {δ₀ R x β : ℝ} (h : mR δ₀ R x β ≠ 0) :
    ((mR δ₀ R x β : ℕ) : ℝ) * |β| * x < δ₀ * R := Nat.findGreatest_of_ne_zero rfl h

theorem active_iff_v2 {δ₀ R x β : ℝ} (hx : 0 < x) {q : ℕ} (hq : 1 ≤ q) :
    ((qt q : ℝ) ≤ 2 * R ∧ |β| < wrad δ₀ R x q) ↔ qt q ≤ mR δ₀ R x β := by
  have hqt : (0 : ℝ) < (qt q : ℝ) := by
    have h2 := two_le_qt_v2 hq
    exact_mod_cast (by omega : 0 < qt q)
  have hw : |β| < wrad δ₀ R x q ↔ (qt q : ℝ) * |β| * x < δ₀ * R := by
    unfold wrad
    rw [lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith [abs_nonneg β, le_of_lt hx]
  rw [hw]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.le_findGreatest (Nat.le_floor h1) h2
  · intro h
    have hm0 : mR δ₀ R x β ≠ 0 := by
      have h2 := two_le_qt_v2 hq
      omega
    have hP := mR_spec_v2 hm0
    have hmle := mR_le_v2 δ₀ R x β
    have hR : ((mR δ₀ R x β : ℕ) : ℝ) ≤ 2 * R := by
      have h2R : (0 : ℝ) ≤ 2 * R := by
        by_contra hneg
        push Not at hneg
        have : ⌊2 * R⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
        omega
      exact le_trans (by exact_mod_cast hmle) (Nat.floor_le h2R)
    have hqr : (qt q : ℝ) ≤ (mR δ₀ R x β : ℕ) := by exact_mod_cast h
    refine ⟨hqr.trans hR, ?_⟩
    calc (qt q : ℝ) * |β| * x = (qt q : ℝ) * (|β| * x) := by ring
      _ ≤ (mR δ₀ R x β : ℕ) * (|β| * x) :=
          mul_le_mul_of_nonneg_right hqr (by positivity)
      _ = (mR δ₀ R x β : ℕ) * |β| * x := by ring
      _ < δ₀ * R := hP

theorem Qset_filter_eq_v2 {δ₀ R x β : ℝ} (hx : 0 < x) :
    (Qset R).filter (fun q => |β| < wrad δ₀ R x q) =
      (Finset.Icc 1 ⌊((mR δ₀ R x β : ℕ) : ℝ)⌋₊).filter
        (fun q => (qt q : ℝ) ≤ (mR δ₀ R x β : ℕ)) := by
  ext q
  simp only [Qset, Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast]
  constructor
  · rintro ⟨⟨⟨hq1, -⟩, hqR⟩, hβ⟩
    have h := (active_iff_v2 hx hq1).1 ⟨hqR, hβ⟩
    exact ⟨⟨hq1, (qt_ge_v2 q).trans h⟩, by exact_mod_cast h⟩
  · rintro ⟨⟨hq1, -⟩, hqm⟩
    have h : qt q ≤ mR δ₀ R x β := by exact_mod_cast hqm
    obtain ⟨hqR, hβ⟩ := (active_iff_v2 hx hq1).2 h
    exact ⟨⟨⟨hq1, ((qt_ge_v2 q).trans h).trans (mR_le_v2 δ₀ R x β)⟩, hqR⟩, hβ⟩

/-! ### The character weights -/

theorem moebius_sq_real_v2 (r : ℕ) : ((μ r : ℝ)) ^ 2 = if Squarefree r then 1 else 0 := by
  have := ArithmeticFunction.moebius_sq (n := r)
  split_ifs at this ⊢ <;> exact_mod_cast this

theorem weight_sum_r_v2 (c : ℕ) (hc : 1 ≤ c) (X : ℝ) :
    ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun q => (qt q : ℝ) ≤ X),
        (if c ∣ q then wq q c else 0) / q.totient =
      c / c.totient * ∑ r ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun r => (qt (c * r) : ℝ) ≤ X ∧ Nat.Coprime r c),
        (μ r : ℝ) ^ 2 / r.totient := by
  have hc0 : 0 < c := hc
  set R := (Finset.Icc 1 ⌊X⌋₊).filter (fun r => (qt (c * r) : ℝ) ≤ X) with hRdef
  have hR : (Finset.Icc 1 ⌊X⌋₊).filter (fun r => (qt (c * r) : ℝ) ≤ X ∧ Nat.Coprime r c) =
      R.filter (fun r => Nat.Coprime r c) := by
    rw [hRdef, filter_filter]
  have hL : ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun q => (qt q : ℝ) ≤ X),
        (if c ∣ q then wq q c else 0) / q.totient =
      ∑ q ∈ ((Finset.Icc 1 ⌊X⌋₊).filter (fun q => (qt q : ℝ) ≤ X)).filter (c ∣ ·),
        wq q c / q.totient := by
    rw [Finset.sum_filter (p := (c ∣ ·))]
    refine sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have hRR : c / c.totient * ∑ r ∈ R.filter (fun r => Nat.Coprime r c), (μ r : ℝ) ^ 2 / r.totient =
      ∑ r ∈ R, if Nat.Coprime r c then c / c.totient * ((μ r : ℝ) ^ 2 / r.totient) else 0 := by
    rw [Finset.sum_filter (p := fun r => Nat.Coprime r c), mul_sum]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [hR, hL, hRR]
  refine Finset.sum_nbij' (fun q => q / c) (fun r => c * r) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨hq1, hqX⟩, hqt⟩, hdvd⟩ := hq
    obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left _ hc0]
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hq1)
    simp only [R, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hk, le_trans (Nat.le_mul_of_pos_left k hc0) hqX⟩, hqt⟩
  · intro r hr
    simp only [R, Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨⟨hr1, -⟩, hrt⟩ := hr
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨⟨Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩, hrt⟩, dvd_mul_right _ _⟩
    have h1 : ((c * r : ℕ) : ℝ) ≤ qt (c * r) := by
      unfold qt; split_ifs <;> push_cast <;> nlinarith [show (0 : ℝ) ≤ c * r by positivity]
    exact Nat.le_floor (h1.trans hrt)
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact Nat.mul_div_cancel' hq.2
  · intro r _
    exact Nat.mul_div_cancel_left _ hc0
  · intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨k, rfl⟩ := hq.2
    rw [Nat.mul_div_cancel_left _ hc0, wq, Nat.mul_div_cancel_left _ hc0,
      moebius_sq_real_v2]
    by_cases hcop : Nat.Coprime k c
    · rw [ite_left_v2 hcop, Nat.totient_mul (Nat.coprime_comm.1 hcop)]
      by_cases hs : Squarefree k
      · rw [ite_left_v2 ⟨hs, hcop⟩, ite_left_v2 hs]; push_cast; field_simp
      · rw [ite_right_v2 (fun h => hs h.1), ite_right_v2 hs]; simp
    · rw [ite_right_v2 hcop, ite_right_v2 (fun h => hcop h.2), zero_div]

theorem le_floor_div_iff_v2 {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (X : ℝ) :
    r ≤ ⌊X / d⌋₊ ↔ ((d * r : ℕ) : ℝ) ≤ X := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · intro h
    have hX : (1 : ℝ) ≤ X / d := by
      have : (1 : ℕ) ≤ ⌊X / d⌋₊ := hr.trans h
      exact_mod_cast (Nat.one_le_floor_iff _).1 this
    have := (Nat.le_floor_iff (by linarith)).1 h
    push_cast
    rw [le_div_iff₀ hd0] at this; linarith
  · intro h
    apply Nat.le_floor
    rw [le_div_iff₀ hd0]; push_cast at h; linarith

theorem moebius_sq_div_totient_two_mul_v2 (r : ℕ) :
    ((μ (2 * r) : ℝ)) ^ 2 / (2 * r).totient =
      if Nat.Coprime r 2 then (μ r : ℝ) ^ 2 / r.totient else 0 := by
  split_ifs with h
  · have h2 : Nat.Coprime 2 r := Nat.coprime_comm.1 h
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h2, Nat.totient_mul h2,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    simp
  · have : ¬ Squarefree (2 * r) := by
      intro hs
      apply h
      rw [Nat.coprime_two_right]
      by_contra hev
      rw [Nat.not_odd_iff_even] at hev
      obtain ⟨k, rfl⟩ := hev
      have := hs 2 ⟨k, by ring⟩
      simp at this
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree this]; simp

theorem weight_sum_v2 (c : ℕ) (hc : 1 ≤ c) (X : ℝ) :
    ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun q => (qt q : ℝ) ≤ X),
        (if c ∣ q then wq q c else 0) / q.totient =
      c / c.totient * (kap c * Gq (qt c) (X / qt c)) := by
  rw [weight_sum_r_v2 c hc X]
  congr 1
  unfold Gq
  rcases Nat.even_or_odd c with hce | hco
  · have hqt : ∀ r, qt (c * r) = c * r := fun r => by
      unfold qt; rw [ite_left_v2 (hce.mul_right r)]
    rw [kap, ite_left_v2 hce, one_mul, show qt c = c by unfold qt; rw [ite_left_v2 hce]]
    refine sum_congr ?_ fun _ _ => rfl
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, hqt]
    constructor
    · rintro ⟨⟨hr1, -⟩, hrX, hcop⟩
      exact ⟨⟨hr1, (le_floor_div_iff_v2 hr1 hc X).2 hrX⟩, hcop⟩
    · rintro ⟨⟨hr1, hrX⟩, hcop⟩
      have h := (le_floor_div_iff_v2 hr1 hc X).1 hrX
      refine ⟨⟨hr1, Nat.le_floor (le_trans ?_ h)⟩, h, hcop⟩
      exact_mod_cast Nat.le_mul_of_pos_left r hc
  · have hc2 : ¬ Even c := Nat.not_even_iff_odd.2 hco
    rw [kap, ite_right_v2 hc2, show qt c = 2 * c by unfold qt; rw [ite_right_v2 hc2]]
    set A := (Finset.Icc 1 ⌊X⌋₊).filter (fun r => (qt (c * r) : ℝ) ≤ X ∧ Nat.Coprime r c) with hAdef
    set B := (Finset.Icc 1 ⌊X / ((2 * c : ℕ) : ℝ)⌋₊).filter (fun r => Nat.Coprime r (2 * c)) with hBdef
    rw [← sum_filter_add_sum_filter_not A (fun r => Odd r), two_mul]
    congr 1
    · refine sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [A, B, Finset.mem_filter, Finset.mem_Icc, Nat.coprime_mul_iff_right, Nat.coprime_two_right]
      constructor
      · rintro ⟨⟨⟨hr1, -⟩, hrX, hcop⟩, hodd⟩
        have hq : qt (c * r) = 2 * c * r := by
          unfold qt; rw [ite_right_v2 (Nat.not_even_iff_odd.2 (hco.mul hodd))]; ring
        rw [hq] at hrX
        exact ⟨⟨hr1, (le_floor_div_iff_v2 hr1 (by omega) X).2 hrX⟩, hodd, hcop⟩
      · rintro ⟨⟨hr1, hrX⟩, hodd, hcop⟩
        have hq : qt (c * r) = 2 * c * r := by
          unfold qt; rw [ite_right_v2 (Nat.not_even_iff_odd.2 (hco.mul hodd))]; ring
        have h := (le_floor_div_iff_v2 hr1 (by omega) X).1 hrX
        refine ⟨⟨⟨hr1, Nat.le_floor (le_trans ?_ h)⟩, by rw [hq]; exact h, hcop⟩, hodd⟩
        exact_mod_cast Nat.le_mul_of_pos_left r (by omega)
    · have hB : ∑ r ∈ B, (μ r : ℝ) ^ 2 / r.totient =
          ∑ r' ∈ (Finset.Icc 1 ⌊X / ((2 * c : ℕ) : ℝ)⌋₊).filter (fun r => Nat.Coprime r c),
            ((μ (2 * r') : ℝ)) ^ 2 / (2 * r').totient := by
        simp_rw [moebius_sq_div_totient_two_mul_v2]
        rw [← sum_filter, filter_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext r
        simp only [B, Finset.mem_filter, Nat.coprime_mul_iff_right]
        tauto
      rw [hB]
      refine Finset.sum_nbij' (fun r => r / 2) (fun r' => 2 * r') ?_ ?_ ?_ ?_ ?_
      · intro r hr
        simp only [A, Finset.mem_filter, Finset.mem_Icc, Nat.not_odd_iff_even] at hr ⊢
        obtain ⟨⟨⟨hr1, -⟩, hrX, hcop⟩, hev⟩ := hr
        obtain ⟨k, rfl⟩ := hev
        have hk : k + k = 2 * k := by ring
        rw [hk] at hr1 hrX hcop ⊢
        rw [Nat.mul_div_cancel_left _ (by norm_num)]
        have hk1 : 1 ≤ k := by omega
        have hq : qt (c * (2 * k)) = 2 * c * k := by
          unfold qt; rw [ite_left_v2 ((even_two_mul k).mul_left c)]; ring
        rw [hq] at hrX
        exact ⟨⟨hk1, (le_floor_div_iff_v2 hk1 (by omega) X).2 hrX⟩,
          Nat.Coprime.coprime_mul_left hcop⟩
      · intro r' hr'
        simp only [A, Finset.mem_filter, Finset.mem_Icc, Nat.not_odd_iff_even] at hr' ⊢
        obtain ⟨⟨hr1, hrX⟩, hcop⟩ := hr'
        have hq : qt (c * (2 * r')) = 2 * c * r' := by
          unfold qt; rw [ite_left_v2 ((even_two_mul r').mul_left c)]; ring
        have h := (le_floor_div_iff_v2 hr1 (by omega) X).1 hrX
        refine ⟨⟨⟨by omega, Nat.le_floor (le_trans ?_ h)⟩, by rw [hq]; exact h, ?_⟩, even_two_mul r'⟩
        · push_cast; nlinarith [show (1 : ℝ) ≤ c by exact_mod_cast hc, show (0 : ℝ) ≤ r' by positivity]
        · exact Nat.Coprime.mul_left ((Nat.coprime_two_left).2 hco) hcop
      · intro r hr
        simp only [A, Finset.mem_filter, Nat.not_odd_iff_even] at hr
        obtain ⟨k, rfl⟩ := hr.2
        omega
      · intro r' _; omega
      · intro r hr
        simp only [A, Finset.mem_filter, Nat.not_odd_iff_even] at hr
        obtain ⟨k, rfl⟩ := hr.2
        rw [show k + k = 2 * k by ring, Nat.mul_div_cancel_left _ (by norm_num)]

/-! ### Character expansion of `Farc` -/

theorem Farc_eq_v2 {L : ℕ} [NeZero L] {a : ℕ → ℂ} {δ₀ R x β : ℝ} (hx : 0 < x)
    (hqL : ∀ q ∈ Qset R, q ∣ L) (ha : Summable fun n => ‖a n‖)
    (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n L) :
    Farc a δ₀ R x β = ∑ Ψ : DirichletCharacter ℂ L, ‖Schar Ψ⁻¹ a β‖ ^ 2 *
      (Ψ.conductor / Ψ.conductor.totient *
        (kap Ψ.conductor * Gq (qt Ψ.conductor) ((mR δ₀ R x β : ℕ) / qt Ψ.conductor))) := by
  classical
  have hT : ∀ q ∈ Qset R,
      ∑ b ∈ Bset q, ‖expSum a (((b : ℝ) / (q : ℝ) + β : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 =
        ∑ Ψ : DirichletCharacter ℂ L,
          (if Ψ.conductor ∣ q then wq q Ψ.conductor else 0) / q.totient *
            ‖Schar Ψ⁻¹ a β‖ ^ 2 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1
    haveI : NeZero q := ⟨by omega⟩
    have hφ : (0 : ℝ) < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.2 (by omega)
    rw [sum_Bset_eq_units_book (fun t : ℝ => ‖expSum a (t : AddCircle (1 : ℝ))‖ ^ 2) β]
    have key := totient_mul_sum_units_lift_book (q := q) (L := L) (hqL q hq) ha hcop β
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← key]
    field_simp
  unfold Farc
  rw [Finset.sum_congr rfl fun q hq => by rw [hT q hq], ← Finset.sum_filter,
    Qset_filter_eq_v2 hx, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Ψ _ => ?_
  have hc1 : 1 ≤ Ψ.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero Ψ)
  rw [← Finset.sum_mul, weight_sum_v2 Ψ.conductor hc1 ((mR δ₀ R x β : ℕ) : ℝ)]
  ring

theorem Farc_le_v2 {L : ℕ} [NeZero L] {a : ℕ → ℂ} {δ₀ Q₀ Q x β C : ℝ} (hx : 0 < x)
    (hQ₀ : 1 ≤ Q₀) (hQQ : Q₀ ≤ Q) (hC0 : 0 ≤ C)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * Q₀ → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * Q₀ / q →
      Gq q (2 * Q₀ / (s * q)) ≤ C * Gq q (2 * Q / (s * q)))
    (hqL₀ : ∀ q ∈ Qset Q₀, q ∣ L) (hqL : ∀ q ∈ Qset Q, q ∣ L)
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n L) :
    Farc a δ₀ Q₀ x β ≤ C * Farc a δ₀ Q x β := by
  rw [Farc_eq_v2 hx hqL₀ ha hcop, Farc_eq_v2 hx hqL ha hcop, Finset.mul_sum]
  refine Finset.sum_le_sum fun Ψ _ => ?_
  have hc1 : 1 ≤ Ψ.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero Ψ)
  have hG := Gq_mR_le_book (δ₀ := δ₀) (x := x) (β := β) hx hQ₀ hQQ hC0 hC Ψ.conductor hc1
  have h1 : 0 ≤ ‖Schar Ψ⁻¹ a β‖ ^ 2 := by positivity
  have h2 : 0 ≤ (Ψ.conductor : ℝ) / Ψ.conductor.totient := by positivity
  have h3 := kap_nonneg_v2 Ψ.conductor
  calc ‖Schar Ψ⁻¹ a β‖ ^ 2 * (Ψ.conductor / Ψ.conductor.totient *
        (kap Ψ.conductor * Gq (qt Ψ.conductor) ((mR δ₀ Q₀ x β : ℕ) / qt Ψ.conductor)))
      ≤ ‖Schar Ψ⁻¹ a β‖ ^ 2 * (Ψ.conductor / Ψ.conductor.totient *
        (kap Ψ.conductor * (C * Gq (qt Ψ.conductor) ((mR δ₀ Q x β : ℕ) / qt Ψ.conductor)))) := by
        gcongr
    _ = _ := by ring

/-! ### Monotonicity in the scale -/

theorem Farc_nonneg_v2 (a : ℕ → ℂ) (δ₀ R x β : ℝ) : 0 ≤ Farc a δ₀ R x β := by
  unfold Farc
  refine Finset.sum_nonneg fun q _ => ?_
  split_ifs with h
  · exact Finset.sum_nonneg fun b _ => by positivity
  · exact le_rfl

theorem Qset_mono_v2 {R R' : ℝ} (h : R ≤ R') : Qset R ⊆ Qset R' := by
  intro q hq
  simp only [Qset, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
  obtain ⟨⟨hq1, hq2⟩, hqt⟩ := hq
  exact ⟨⟨hq1, hq2.trans (Nat.floor_le_floor (by linarith))⟩, by linarith⟩

theorem Farc_mono_v2 {a : ℕ → ℂ} {δ₀ R R' x β : ℝ} (hδ₀ : 0 < δ₀) (hx : 0 < x) (hRR : R ≤ R') :
    Farc a δ₀ R x β ≤ Farc a δ₀ R' x β := by
  have hsub : Qset R ⊆ Qset R' := Qset_mono_v2 hRR
  have hfin : (Qset R').filter (fun q => q ∈ Qset R) = Qset R := by
    ext q
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  have hind : ∀ q ∈ Qset R, |β| < wrad δ₀ R x q → |β| < wrad δ₀ R' x q := by
    intro q hq hb
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1
    have hqt0 : (0 : ℝ) < (qt q : ℝ) := by
      have h2 := two_le_qt_v2 hq1
      exact_mod_cast (by omega : 0 < qt q)
    have hden : (0 : ℝ) < (qt q : ℝ) * x := by positivity
    have hnum : δ₀ * R ≤ δ₀ * R' := by nlinarith
    have hle : wrad δ₀ R x q ≤ wrad δ₀ R' x q := by
      unfold wrad
      exact (div_le_div_iff_of_pos_right hden).2 hnum
    exact lt_of_lt_of_le hb hle
  unfold Farc
  calc ∑ q ∈ Qset R, (if |β| < wrad δ₀ R x q then
          ∑ b ∈ Bset q, ‖expSum a (((b : ℝ) / (q : ℝ) + β : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 else 0)
      = ∑ q ∈ (Qset R').filter (fun q => q ∈ Qset R), (if |β| < wrad δ₀ R x q then
          ∑ b ∈ Bset q, ‖expSum a (((b : ℝ) / (q : ℝ) + β : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 else 0) := by
        rw [hfin]
    _ = ∑ q ∈ Qset R', if q ∈ Qset R then (if |β| < wrad δ₀ R x q then
          ∑ b ∈ Bset q, ‖expSum a (((b : ℝ) / (q : ℝ) + β : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 else 0) else 0 := by
        rw [Finset.sum_filter]
    _ ≤ ∑ q ∈ Qset R', (if |β| < wrad δ₀ R' x q then
          ∑ b ∈ Bset q, ‖expSum a (((b : ℝ) / (q : ℝ) + β : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 else 0) := by
        refine Finset.sum_le_sum fun q hq => ?_
        by_cases hqR : q ∈ Qset R
        · rw [if_pos hqR]
          by_cases hb : |β| < wrad δ₀ R x q
          · rw [if_pos hb, if_pos (hind q hqR hb)]
          · rw [if_neg hb]
            split_ifs <;> positivity
        · rw [if_neg hqR]
          split_ifs <;> positivity

/-! ### The pointwise comparison -/

theorem Farc_pointwise_le_aux_v3 {a : ℕ → ℂ} {δ₀ Q₀ Q x β C : ℝ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hx : 0 < x) (hx4 : 4 ≤ x) (hδ₀ : 0 < δ₀)
    (hQ₀ : 1 ≤ Q₀) (hQQ : Q₀ ≤ Q) (hQx : Q ≤ √x) (hC0 : 0 ≤ C)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * Q₀ → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * Q₀ / q →
      Gq q (2 * Q₀ / (s * q)) ≤ C * Gq q (2 * Q / (s * q)))
    (ha : Summable fun n => ‖a n‖) :
    Farc a δ₀ Q₀ x β ≤ C * Farc a δ₀ Q x β := by
  set L := ∏ q ∈ Qset Q, q with hL
  have hL0 : L ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => by
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1
    omega
  haveI : NeZero L := ⟨hL0⟩
  have hqL₀ : ∀ q ∈ Qset Q₀, q ∣ L := fun q hq =>
    Finset.dvd_prod_of_mem _ (Qset_mono_v2 hQQ hq)
  have hqL : ∀ q ∈ Qset Q, q ∣ L := fun q hq => Finset.dvd_prod_of_mem _ hq
  have hcop : ∀ n, a n ≠ 0 → Nat.Coprime n L := by
    intro n hn
    obtain ⟨hp, hnx⟩ := hprime n hn
    have h2x : (2 : ℝ) ≤ √x := by
      calc (2 : ℝ) = √(2 ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
        _ = √4 := by norm_num
        _ ≤ √x := Real.sqrt_le_sqrt (by linarith)
    have hn2 : n ≠ 2 := by
      rintro rfl; push_cast at hnx; linarith
    have hodd : Odd n := hp.odd_of_ne_two hn2
    refine Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨hq1, hqt⟩ := Finset.mem_filter.1 hq
    have hq1' := (Finset.mem_Icc.1 hq1).1
    refine (Nat.coprime_or_dvd_of_prime hp q).resolve_right fun hdvd => ?_
    have h2n : 2 * n ∣ qt q :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.2 hodd)
        (even_qt_v2 q).two_dvd (hdvd.trans (dvd_qt_v2 q))
    have hle := Nat.le_of_dvd (by have := two_le_qt_v2 hq1'; omega) h2n
    have h : ((2 * n : ℕ) : ℝ) ≤ 2 * Q := le_trans (by exact_mod_cast hle) hqt
    push_cast at h
    linarith
  exact Farc_le_v2 hx hQ₀ hQQ hC0 hC hqL₀ hqL ha hcop

end Helfgott

open Helfgott

theorem solution {a : ℕ → ℂ} {δ₀ Q₀ Q x β C : ℝ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hx : 0 < x) (hx4 : 4 ≤ x) (hδ₀ : 0 < δ₀)
    (hQ₀ : 1 ≤ Q₀) (hQQ : Q₀ ≤ Q) (hQx : Q ≤ √x) (hC0 : 0 ≤ C)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * Q₀ → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * Q₀ / q →
      Gq q (2 * Q₀ / (s * q)) ≤ C * Gq q (2 * Q / (s * q)))
    (ha : Summable fun n => ‖a n‖) :
    Farc a δ₀ Q₀ x β ≤ C * Farc a δ₀ Q x β :=
  Farc_pointwise_le_aux_v3 hprime hx hx4 hδ₀ hQ₀ hQQ hQx hC0 hC ha
