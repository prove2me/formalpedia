-- Prove2me | solution 1 for LowRankMisspec.RankOne.rounding_claim
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T14:38:36.481492+00:00
-- url     : https://prove2.me/submissions/ba573659-65b8-4172-bc7f-6cef5e2fc022

import Mathlib
import Definitions.hex_b5.hex_86.Def_LowRankMisspec_RankOne_Laws
import Definitions.hex_72.hex_bf.Def_LowRankMisspec_RankOne_Rounding

namespace LRAux

open LowRankMisspec.RankOne

variable {σ : ℕ}

lemma sum_x {b : ℕ} {p : Fin σ → ℝ} (hp : IsLaw p) : ∑ a, (2 : ℝ) ^ b * p a = 2 ^ b := by
  rw [← Finset.mul_sum, hp.2, mul_one]

lemma x_nonneg {b : ℕ} {p : Fin σ → ℝ} (hp : IsLaw p) (a : Fin σ) : 0 ≤ (2 : ℝ) ^ b * p a :=
  mul_nonneg (by positivity) (hp.1 a)

lemma floor_sum_le {b : ℕ} {p : Fin σ → ℝ} (hp : IsLaw p) :
    ∑ a, ⌊(2 : ℝ) ^ b * p a⌋₊ ≤ 2 ^ b := by
  have h : ((∑ a, ⌊(2 : ℝ) ^ b * p a⌋₊ : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
    push_cast
    calc ∑ a, ((⌊(2 : ℝ) ^ b * p a⌋₊ : ℕ) : ℝ) ≤ ∑ a, (2 : ℝ) ^ b * p a :=
          Finset.sum_le_sum fun a _ => Nat.floor_le (x_nonneg hp a)
      _ = 2 ^ b := sum_x hp
  exact_mod_cast h

lemma fract_eq {x : ℝ} (hx : 0 ≤ x) : Int.fract x = x - (⌊x⌋₊ : ℝ) := by
  rw [natCast_floor_eq_intCast_floor hx]
  rfl

lemma R_eq {b : ℕ} {p : Fin σ → ℝ} (hp : IsLaw p) :
    ((2 ^ b - ∑ a, ⌊(2 : ℝ) ^ b * p a⌋₊ : ℕ) : ℝ) = ∑ a, Int.fract ((2 : ℝ) ^ b * p a) := by
  rw [Nat.cast_sub (floor_sum_le hp)]
  push_cast
  have e : ∀ a, Int.fract ((2 : ℝ) ^ b * p a) = (2 : ℝ) ^ b * p a - (⌊(2 : ℝ) ^ b * p a⌋₊ : ℝ) :=
    fun a => fract_eq (x_nonneg hp a)
  simp_rw [e]
  rw [Finset.sum_sub_distrib, sum_x hp]

lemma R_lt {b : ℕ} {p : Fin σ → ℝ} (hp : IsLaw p)
    (hR : 0 < 2 ^ b - ∑ a, ⌊(2 : ℝ) ^ b * p a⌋₊) :
    2 ^ b - ∑ a, ⌊(2 : ℝ) ^ b * p a⌋₊ <
      (Finset.univ.filter fun a => 0 < Int.fract ((2 : ℝ) ^ b * p a)).card := by
  have h1 := R_eq (b := b) hp
  have h2 : ∑ a, Int.fract ((2 : ℝ) ^ b * p a) =
      ∑ a ∈ Finset.univ.filter (fun a => 0 < Int.fract ((2 : ℝ) ^ b * p a)),
        Int.fract ((2 : ℝ) ^ b * p a) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs with h
    · rfl
    · exact le_antisymm (not_lt.mp h) (Int.fract_nonneg _)
  have hpos : (0 : ℝ) < ((2 ^ b - ∑ a, ⌊(2 : ℝ) ^ b * p a⌋₊ : ℕ) : ℝ) := by exact_mod_cast hR
  have hne : (Finset.univ.filter fun a => 0 < Int.fract ((2 : ℝ) ^ b * p a)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [h1, h2, he, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  have h3 : ∑ a ∈ Finset.univ.filter (fun a => 0 < Int.fract ((2 : ℝ) ^ b * p a)),
      Int.fract ((2 : ℝ) ^ b * p a) <
      ∑ a ∈ Finset.univ.filter (fun a => 0 < Int.fract ((2 : ℝ) ^ b * p a)), (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun a _ => Int.fract_lt_one _
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  have h4 : ((2 ^ b - ∑ a, ⌊(2 : ℝ) ^ b * p a⌋₊ : ℕ) : ℝ) <
      ((Finset.univ.filter fun a => 0 < Int.fract ((2 : ℝ) ^ b * p a)).card : ℝ) := by
    rw [h1, h2]
    exact h3
  exact_mod_cast h4

lemma partA {b : ℕ} {p : Fin σ → ℝ} {n : Fin σ → ℕ} (hp : IsLaw p) (hn : IsLRRounding b p n) :
    ∑ a, n a = 2 ^ b ∧ (∀ a, |dyadicRow b n a - p a| ≤ 1 / 2 ^ b) ∧ (∀ a, p a = 0 → n a = 0) := by
  obtain ⟨S, hcard, hS, hna⟩ := hn
  refine ⟨?_, ?_, ?_⟩
  · have h1 := floor_sum_le (b := b) hp
    have h2 : ∑ a, n a = ∑ a, ⌊(2 : ℝ) ^ b * p a⌋₊ + S.card := by
      simp only [hna, Finset.sum_add_distrib]
      congr 1
      simp
    rw [h2, hcard]
    omega
  · intro a
    have hx := x_nonneg (b := b) hp a
    have h1 := Nat.floor_le hx
    have h2 := Nat.lt_floor_add_one ((2 : ℝ) ^ b * p a)
    have hpow : (0 : ℝ) < 2 ^ b := by positivity
    have e : dyadicRow b n a - p a = ((n a : ℝ) - 2 ^ b * p a) / 2 ^ b := by
      unfold dyadicRow
      field_simp
    rw [e, abs_div, abs_of_pos hpow]
    apply div_le_div_of_nonneg_right _ hpow.le
    rw [hna a, abs_le]
    by_cases hmem : a ∈ S
    · rw [if_pos hmem]
      push_cast
      constructor <;> linarith
    · rw [if_neg hmem]
      push_cast
      constructor <;> linarith
  · intro a ha
    have hfl : ⌊(2 : ℝ) ^ b * p a⌋₊ = 0 := by rw [ha, mul_zero, Nat.floor_zero]
    have haS : a ∉ S := by
      intro hmem
      have hfa : Int.fract ((2 : ℝ) ^ b * p a) = 0 := by rw [ha, mul_zero, Int.fract_zero]
      have hsub : (Finset.univ.filter fun a => 0 < Int.fract ((2 : ℝ) ^ b * p a)) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨a, hmem, by simp [hfa]⟩
        · intro a' ha'
          by_contra hns
          have h5 := hS a hmem a' hns
          rw [hfa] at h5
          have h0 := (Finset.mem_filter.mp ha').2
          linarith
      have hlt := Finset.card_lt_card hsub
      have hR : 0 < 2 ^ b - ∑ a, ⌊(2 : ℝ) ^ b * p a⌋₊ := by
        rw [← hcard]
        exact Finset.card_pos.mpr ⟨a, hmem⟩
      have h6 := R_lt hp hR
      omega
    rw [hna a, hfl, if_neg haS]

lemma tot {T : ℕ} (p : Fin T → Fin σ → ℝ) (hp : ∀ t, IsLaw (p t)) :
    ∑ x : Fin T → Fin σ, ∏ t, p t (x t) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset (Fin σ)))
    (fun t a => p t a)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_eq_one fun t _ => (hp t).2

lemma hyb : ∀ (T : ℕ) (p q : Fin T → Fin σ → ℝ), (∀ t, IsLaw (p t)) → (∀ t, IsLaw (q t)) →
    ∑ x : Fin T → Fin σ, |∏ t, p t (x t) - ∏ t, q t (x t)| ≤ ∑ t, ∑ a, |p t a - q t a| := by
  intro T
  induction T with
  | zero =>
    intro p q _ _
    simp
  | succ T ih =>
    intro p q hp hq
    rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (T + 1) => Fin σ)).symm _
      (fun z : Fin σ × (Fin T → Fin σ) =>
        |p 0 z.1 * ∏ t, p t.succ (z.2 t) - q 0 z.1 * ∏ t, q t.succ (z.2 t)|)
      (fun x => by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        rfl),
      Fintype.sum_prod_type, Fin.sum_univ_succ]
    have hI := ih (fun t => p t.succ) (fun t => q t.succ) (fun t => hp _) (fun t => hq _)
    have hP1 := tot (fun t => p t.succ) (fun t => hp _)
    have hb : ∀ (a : Fin σ) (y : Fin T → Fin σ),
        |p 0 a * ∏ t, p t.succ (y t) - q 0 a * ∏ t, q t.succ (y t)| ≤
          |p 0 a - q 0 a| * ∏ t, p t.succ (y t) +
            q 0 a * |∏ t, p t.succ (y t) - ∏ t, q t.succ (y t)| := by
      intro a y
      have hPn : 0 ≤ ∏ t, p t.succ (y t) := Finset.prod_nonneg fun t _ => (hp _).1 _
      have e : p 0 a * ∏ t, p t.succ (y t) - q 0 a * ∏ t, q t.succ (y t) =
          (p 0 a - q 0 a) * ∏ t, p t.succ (y t) +
            q 0 a * (∏ t, p t.succ (y t) - ∏ t, q t.succ (y t)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hPn, abs_of_nonneg ((hq 0).1 a)]
    calc ∑ a, ∑ y : Fin T → Fin σ,
          |p 0 a * ∏ t, p t.succ (y t) - q 0 a * ∏ t, q t.succ (y t)|
        ≤ ∑ a, ∑ y : Fin T → Fin σ, (|p 0 a - q 0 a| * ∏ t, p t.succ (y t) +
            q 0 a * |∏ t, p t.succ (y t) - ∏ t, q t.succ (y t)|) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun y _ => hb a y
      _ = (∑ a, |p 0 a - q 0 a|) * (∑ y : Fin T → Fin σ, ∏ t, p t.succ (y t)) +
            (∑ a, q 0 a) * ∑ y : Fin T → Fin σ, |∏ t, p t.succ (y t) - ∏ t, q t.succ (y t)| := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ _ := by
          rw [hP1, (hq 0).2, mul_one, one_mul]
          linarith

lemma partB {T b : ℕ} (p : Fin T → Fin σ → ℝ) (n : Fin T → Fin σ → ℕ) (hp : ∀ t, IsLaw (p t))
    (hn : ∀ t, IsLRRounding b (p t) (n t)) :
    l1 (prodLaw p) (prodLaw fun t => dyadicRow b (n t)) ≤ (T : ℝ) * σ / 2 ^ b := by
  have hpow : (0 : ℝ) < 2 ^ b := by positivity
  have hq : ∀ t, IsLaw (dyadicRow b (n t)) := by
    intro t
    refine ⟨fun a => div_nonneg (Nat.cast_nonneg _) hpow.le, ?_⟩
    have h1 := (partA (hp t) (hn t)).1
    unfold dyadicRow
    rw [← Finset.sum_div, ← Nat.cast_sum, h1]
    push_cast
    exact div_self hpow.ne'
  have h := hyb T p (fun t => dyadicRow b (n t)) hp hq
  unfold l1 prodLaw
  refine h.trans ?_
  calc ∑ t, ∑ a, |p t a - dyadicRow b (n t) a|
      ≤ ∑ _t : Fin T, ∑ _a : Fin σ, (1 / 2 ^ b : ℝ) :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun a _ => by
          rw [abs_sub_comm]
          exact (partA (hp t) (hn t)).2.1 a
    _ = (T : ℝ) * σ / 2 ^ b := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        ring

lemma partC {T b : ℕ} (η : ℝ) (hη : 0 < η) (hb : b = ⌈Real.logb 2 (2 * T * σ / η)⌉₊) :
    (T : ℝ) * σ / 2 ^ b ≤ η / 2 := by
  have hpow : (0 : ℝ) < 2 ^ b := by positivity
  have hTσ : (0 : ℝ) ≤ (T : ℝ) * σ := by positivity
  rcases hTσ.eq_or_lt with h0 | hpos
  · rw [← h0, zero_div]
    linarith
  · have h2pos : 0 < 2 * (T : ℝ) * σ := by linarith
    have hy : 0 < 2 * (T : ℝ) * σ / η := div_pos h2pos hη
    have h1 : Real.logb 2 (2 * T * σ / η) ≤ (b : ℝ) := by
      rw [hb]
      exact Nat.le_ceil _
    have h2 : 2 * (T : ℝ) * σ / η ≤ 2 ^ b := by
      calc 2 * (T : ℝ) * σ / η = (2 : ℝ) ^ Real.logb 2 (2 * T * σ / η) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hy).symm
        _ ≤ (2 : ℝ) ^ (b : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = 2 ^ b := Real.rpow_natCast 2 b
    have h3 : 2 * (T : ℝ) * σ ≤ 2 ^ b * η := (div_le_iff₀ hη).mp h2
    rw [div_le_div_iff₀ hpow (by norm_num)]
    linarith

end LRAux

open LowRankMisspec.RankOne

theorem solution {σ T : ℕ} (b : ℕ) :
    (∀ (p : Fin σ → ℝ) (n : Fin σ → ℕ), IsLaw p → IsLRRounding b p n →
      ∑ a, n a = 2 ^ b ∧
      (∀ a, |dyadicRow b n a - p a| ≤ 1 / 2 ^ b) ∧
      (∀ a, p a = 0 → n a = 0) ∧
      (0 < 2 ^ b - ∑ a, ⌊(2 : ℝ) ^ b * p a⌋₊ →
        2 ^ b - ∑ a, ⌊(2 : ℝ) ^ b * p a⌋₊ <
          (Finset.univ.filter fun a => 0 < Int.fract ((2 : ℝ) ^ b * p a)).card)) ∧
    (∀ (p : Fin T → Fin σ → ℝ) (n : Fin T → Fin σ → ℕ), (∀ t, IsLaw (p t)) →
      (∀ t, IsLRRounding b (p t) (n t)) →
      l1 (prodLaw p) (prodLaw fun t => dyadicRow b (n t)) ≤ (T : ℝ) * σ / 2 ^ b) ∧
    (∀ η : ℝ, 0 < η → η ≤ 1 → b = ⌈Real.logb 2 (2 * T * σ / η)⌉₊ →
      (T : ℝ) * σ / 2 ^ b ≤ η / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p n hp hn
    obtain ⟨h1, h2, h3⟩ := LRAux.partA hp hn
    exact ⟨h1, h2, h3, fun hR => LRAux.R_lt hp hR⟩
  · intro p n hp hn
    exact LRAux.partB p n hp hn
  · intro η hη _ hb
    exact LRAux.partC η hη hb
