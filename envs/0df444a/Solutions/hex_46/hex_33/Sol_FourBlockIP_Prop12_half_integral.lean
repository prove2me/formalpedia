-- Prove2me | solution 1 for FourBlockIP.Prop12.half_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:57:55.43791+00:00
-- url     : https://prove2.me/submissions/54567e00-8658-43a9-81ee-f023e14458ca

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
open scoped Pointwise
namespace FourBlockIP.Prop12.Aux
open Finset
def Qf (T a c : ℕ) : ℤ := if c ≤ a then (-1) ^ (a - c) else (-1) ^ (a + (2 * T + 1) - c)
def pv (T a : ℕ) : ℕ := if a = 0 then 2 * T else a - 1
theorem entry (T a c : ℕ) (ha : a < 2 * T + 1) (hc : c < 2 * T + 1) :
    Qf T a c + Qf T (pv T a) c = if c = a then 2 else 0 := by
  unfold Qf pv
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hc0 : c = 0
    · subst hc0
      simp only [le_refl, if_true, Nat.sub_self, pow_zero, Nat.zero_le]
      rw [show 2 * T - 0 = 2 * T by omega, pow_mul]; norm_num
    · have h1 : ¬ c ≤ 0 := by omega
      have h2 : c ≤ 2 * T := by omega
      simp only [h1, h2, if_true, if_false, hc0, if_true]
      rw [show 0 + (2 * T + 1) - c = (2 * T - c) + 1 by omega, pow_succ]; ring
  · simp only [ha0, if_false]
    rcases lt_trichotomy c a with h | h | h
    · have h1 : c ≤ a := by omega
      have h2 : c ≤ a - 1 := by omega
      have h3 : c ≠ a := by omega
      simp only [h1, h2, h3, if_true, if_false]
      rw [show a - c = (a - 1 - c) + 1 by omega, pow_succ]; ring
    · subst h
      have h2 : ¬ c ≤ c - 1 := by omega
      simp only [le_refl, h2, if_true, if_false, Nat.sub_self, pow_zero]
      rw [show c - 1 + (2 * T + 1) - c = 2 * T by omega, pow_mul]; norm_num
    · have h1 : ¬ c ≤ a := by omega
      have h2 : ¬ c ≤ a - 1 := by omega
      have h3 : c ≠ a := by omega
      simp only [h1, h2, h3, if_false]
      rw [show a + (2 * T + 1) - c = (a - 1 + (2 * T + 1) - c) + 1 by omega, pow_succ]; ring
theorem qrel (T : ℕ) (x : ℕ → ℤ) (a : ℕ) (ha : a < 2 * T + 1) :
    (∑ c ∈ range (2 * T + 1), Qf T a c * x c) + (∑ c ∈ range (2 * T + 1), Qf T (pv T a) c * x c)
      = 2 * x a := by
  rw [← sum_add_distrib]
  have : ∀ c ∈ range (2 * T + 1), Qf T a c * x c + Qf T (pv T a) c * x c =
      if c = a then 2 * x a else 0 := by
    intro c hc
    rw [← add_mul, entry T a c ha (mem_range.mp hc)]
    split_ifs with h
    · rw [h]
    · simp
  rw [sum_congr rfl this, sum_ite_eq' (range (2 * T + 1)) a, if_pos (mem_range.mpr ha)]
theorem pv_lt (T a : ℕ) (ha : a < 2 * T + 1) : pv T a < 2 * T + 1 := by
  unfold pv; split_ifs <;> omega
theorem const_of_pv (T : ℕ) (f : ℕ → ℤ) (h : ∀ a, a < 2 * T + 1 → f a = f (pv T a)) :
    ∀ a, a < 2 * T + 1 → f a = f 0 := by
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro ha
    have := h (a + 1) ha
    simp only [pv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at this
    rw [this]; exact ih (by omega)
theorem key (T : ℕ) (x u : ℕ → ℤ) (hx : ∀ a, a < 2 * T + 1 → x a = 0 ∨ x a = 1)
    (hu : ∀ a, a < 2 * T + 1 → u a = 0 ∨ u a = 1)
    (hQ : ∀ a, a < 2 * T + 1 → ∑ c ∈ range (2 * T + 1), Qf T a c * x c = u a) :
    (∀ a, a < 2 * T + 1 → x a = u a) ∧ ∀ a, a < 2 * T + 1 → x a = x 0 := by
  have h2 : ∀ a, a < 2 * T + 1 → u a + u (pv T a) = 2 * x a := by
    intro a ha
    rw [← hQ a ha, ← hQ _ (pv_lt T a ha)]; exact qrel T x a ha
  have hxu : ∀ a, a < 2 * T + 1 → x a = u a ∧ u (pv T a) = u a := by
    intro a ha
    have e := h2 a ha
    rcases hx a ha with h | h <;> rcases hu a ha with h' | h' <;>
      rcases hu _ (pv_lt T a ha) with h'' | h'' <;> omega
  refine ⟨fun a ha => (hxu a ha).1, ?_⟩
  have hc := const_of_pv T u (fun a ha => ((hxu a ha).2).symm)
  intro a ha
  rw [(hxu a ha).1, (hxu 0 (by omega)).1, hc a ha]
theorem rowsum (T a : ℕ) (ha : a < 2 * T + 1) : ∑ c ∈ range (2 * T + 1), Qf T a c = 1 := by
  set s : ℕ → ℤ := fun a => ∑ c ∈ range (2 * T + 1), Qf T a c with hs
  have h2 : ∀ a, a < 2 * T + 1 → s a + s (pv T a) = 2 := by
    intro a ha
    have := qrel T (fun _ => 1) a ha
    simpa [hs] using this
  have halt : ∀ a, a < 2 * T + 1 → s a - 1 = (-1) ^ a * (s 0 - 1) := by
    intro a
    induction a with
    | zero => intro _; simp
    | succ a ih =>
      intro ha
      have e := h2 (a + 1) ha
      simp only [pv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at e
      rw [pow_succ, mul_comm ((-1 : ℤ) ^ a) (-1), mul_assoc, ← ih (by omega)]; linarith
  have e0 := h2 0 (by omega)
  simp only [pv, if_true] at e0
  have eK := halt (2 * T) (by omega)
  rw [pow_mul] at eK; norm_num at eK
  have : s 0 = 1 := by linarith
  have := halt a ha
  rw [‹s 0 = 1›, sub_self, mul_zero] at this
  show s a = 1; linarith
end FourBlockIP.Prop12.Aux
namespace FourBlockIP.Prop12.Aux
open Finset FourBlockIP.FPT
abbrev KK (T : ℕ) : ℕ := 2 * T + 1
def Amat (T : ℕ) : Matrix (Fin (KK T * KK T + 1)) (Fin (KK T + KK T)) ℤ := fun r c =>
  if r.val < KK T * KK T then
    (if c.val < KK T then Qf T (r.val % KK T) c.val
      else if c.val = KK T + r.val % KK T then -1 else 0)
  else (if c.val < KK T then 1 else 0)
def Wx (T : ℕ) (w : Fin (KK T + KK T) → ℤ) (a : ℕ) : ℤ :=
  if h : a < KK T then w (Fin.castAdd (KK T) ⟨a, h⟩) else 0
def Wu (T : ℕ) (w : Fin (KK T + KK T) → ℤ) (a : ℕ) : ℤ :=
  if h : a < KK T then w (Fin.natAdd (KK T) ⟨a, h⟩) else 0
theorem KK_pos (T : ℕ) : 0 < KK T := by unfold KK; omega
theorem rowA (T : ℕ) (w : Fin (KK T + KK T) → ℤ) (r : Fin (KK T * KK T + 1))
    (hr : r.val < KK T * KK T) :
    ∑ c, Amat T r c * w c =
      (∑ a ∈ range (KK T), Qf T (r.val % KK T) a * Wx T w a) - Wu T w (r.val % KK T) := by
  have hi : r.val % KK T < KK T := Nat.mod_lt _ (KK_pos T)
  rw [Fin.sum_univ_add]
  have h1 : ∑ a : Fin (KK T), Amat T r (Fin.castAdd (KK T) a) * w (Fin.castAdd (KK T) a) =
      ∑ a ∈ range (KK T), Qf T (r.val % KK T) a * Wx T w a := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => Qf T (r.val % KK T) a * Wx T w a)]
    apply sum_congr rfl
    intro a _
    simp only [Amat, Fin.coe_castAdd, hr, if_true, a.isLt, Wx, dif_pos]
  have h2 : ∑ a : Fin (KK T), Amat T r (Fin.natAdd (KK T) a) * w (Fin.natAdd (KK T) a) =
      - Wu T w (r.val % KK T) := by
    have : ∀ a : Fin (KK T), Amat T r (Fin.natAdd (KK T) a) * w (Fin.natAdd (KK T) a) =
        if a = ⟨r.val % KK T, hi⟩ then - w (Fin.natAdd (KK T) a) else 0 := by
      intro a
      simp only [Amat, Fin.coe_natAdd, hr, if_true]
      have : ¬ KK T + a.val < KK T := by omega
      rw [if_neg this]
      by_cases ha : a = ⟨r.val % KK T, hi⟩
      · rw [if_pos (by rw [ha]), if_pos ha]; ring
      · rw [if_neg (fun h => ha (Fin.ext (by simp at h ⊢; omega))), if_neg ha]; ring
    rw [sum_congr rfl (fun a _ => this a), sum_ite_eq' univ, if_pos (mem_univ _)]
    simp [Wu, hi]
  rw [h1, h2]; ring
theorem rowLast (T : ℕ) (w : Fin (KK T + KK T) → ℤ) (r : Fin (KK T * KK T + 1))
    (hr : ¬ r.val < KK T * KK T) :
    ∑ c, Amat T r c * w c = ∑ a ∈ range (KK T), Wx T w a := by
  rw [Fin.sum_univ_add, ← Fin.sum_univ_eq_sum_range (fun a => Wx T w a)]
  have h2 : ∑ a : Fin (KK T), Amat T r (Fin.natAdd (KK T) a) * w (Fin.natAdd (KK T) a) = 0 := by
    apply sum_eq_zero; intro a _
    simp only [Amat, Fin.coe_natAdd, hr, if_false]
    rw [if_neg (by omega)]; ring
  rw [h2, add_zero]
  apply sum_congr rfl; intro a _
  simp only [Amat, Fin.coe_castAdd, hr, if_false, a.isLt, if_true, one_mul, Wx, dif_pos]
def Pset (T : ℕ) (b : Fin (KK T * KK T + 1) → ℤ) : Set (Fin (KK T + KK T + (KK T * KK T + 1)) → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ ∀ r, (∑ c, (Amat T r c : ℝ) * y (Fin.castAdd (KK T * KK T + 1) c)) +
    y (Fin.natAdd (KK T + KK T) r) = b r}
theorem memP (T : ℕ) (b : Fin (KK T * KK T + 1) → ℤ) (n : ℕ) (hn : 0 < n)
    (z : Fin (KK T + KK T + (KK T * KK T + 1)) → ℤ) :
    castVec z ∈ (n : ℝ) • Pset T b ↔ (∀ j, 0 ≤ z j) ∧
      ∀ r, (∑ c, Amat T r c * z (Fin.castAdd (KK T * KK T + 1) c)) +
        z (Fin.natAdd (KK T + KK T) r) = n * b r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hn'.ne']
  simp only [Pset, Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, castVec]
  have e : ∀ r, ∑ c, (Amat T r c : ℝ) * ((n : ℝ)⁻¹ * (z (Fin.castAdd (KK T * KK T + 1) c) : ℝ)) +
      (n : ℝ)⁻¹ * (z (Fin.natAdd (KK T + KK T) r) : ℝ) =
      (n : ℝ)⁻¹ * (((∑ c, Amat T r c * z (Fin.castAdd (KK T * KK T + 1) c) +
        z (Fin.natAdd (KK T + KK T) r) : ℤ)) : ℝ) := by
    intro r; push_cast; rw [mul_add ((n : ℝ)⁻¹), Finset.mul_sum (s := univ) (a := (n : ℝ)⁻¹)]
    congr 1; apply sum_congr rfl; intro c _; ring
  simp only [e]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun r => ?_⟩
    · have := h1 j
      have : (0 : ℝ) ≤ z j := (mul_nonneg_iff_of_pos_left (inv_pos.mpr hn')).mp this
      exact_mod_cast this
    · have := h2 r
      field_simp at this
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hn'.le) (by exact_mod_cast h1 j), fun r => ?_⟩
    rw [h2 r]; push_cast; field_simp
end FourBlockIP.Prop12.Aux
namespace FourBlockIP.Prop12.Aux
open Finset FourBlockIP.FPT
def cost (T : ℕ) (t : ℤ) (z : Fin (KK T + KK T) → Bool) : ℤ :=
  ∑ r : Fin (KK T * KK T + 1),
    |(if r.val = KK T * KK T then t else 0) - ∑ c, Amat T r c * (if z c then 1 else 0)|
def hv (T : ℕ) (t : ℤ) : ℤ := Finset.univ.inf' Finset.univ_nonempty (cost T t)
def lastRow (T : ℕ) : Fin (KK T * KK T + 1) := ⟨KK T * KK T, by omega⟩
theorem single_last (T : ℕ) (f : Fin (KK T * KK T + 1) → ℤ)
    (h : ∀ r, r.val < KK T * KK T → f r = 0) : ∑ r, f r = f (lastRow T) := by
  rw [sum_eq_single (lastRow T)]
  · intro r _ hr; apply h; have := r.isLt
    have : r.val ≠ KK T * KK T := fun e => hr (Fin.ext e)
    omega
  · simp
theorem cost_const (T : ℕ) (t : ℤ) (bit : Bool) :
    cost T t (fun _ => bit) = |t - (if bit then (KK T : ℤ) else 0)| := by
  unfold cost
  rw [single_last]
  · simp only [lastRow, if_true]
    rw [rowLast T _ _ (by simp [lastRow])]
    simp only [Wx]
    rw [sum_congr rfl (fun a ha => dif_pos (mem_range.mp ha))]
    cases bit <;> simp
  · intro r hr
    have hr' : r.val ≠ KK T * KK T := by omega
    simp only [hr', if_false, zero_sub, abs_neg, abs_eq_zero]
    rw [rowA T _ r hr]
    have hi : r.val % KK T < KK T := Nat.mod_lt _ (KK_pos T)
    simp only [Wx, Wu, hi, dif_pos]
    rw [sum_congr rfl (fun a ha => by rw [dif_pos (mem_range.mp ha)])]
    cases bit
    · simp
    · simp only [if_true, mul_one]; rw [rowsum T _ hi]; ring
theorem cost_lower (T : ℕ) (z : Fin (KK T + KK T) → Bool) : (T : ℤ) ≤ cost T T z := by
  set w : Fin (KK T + KK T) → ℤ := fun c => if z c then 1 else 0 with hw
  have hwb : ∀ c, w c = 0 ∨ w c = 1 := by intro c; simp only [hw]; split_ifs <;> simp
  have hnn : ∀ r : Fin (KK T * KK T + 1), 0 ≤
      |(if r.val = KK T * KK T then (T : ℤ) else 0) - ∑ c, Amat T r c * w c| := fun r => abs_nonneg _
  by_cases hQ : ∀ a, a < KK T → ∑ c ∈ range (KK T), Qf T a c * Wx T w c = Wu T w a
  · have hk := key T (Wx T w) (Wu T w)
      (fun a ha => by simp only [Wx, dif_pos ha]; exact hwb _)
      (fun a ha => by simp only [Wu, dif_pos ha]; exact hwb _) hQ
    have hlast : cost T T z ≥ |(T : ℤ) - ∑ a ∈ range (KK T), Wx T w a| := by
      unfold cost
      have := single_le_sum (f := fun r : Fin (KK T * KK T + 1) =>
        |(if r.val = KK T * KK T then (T : ℤ) else 0) - ∑ c, Amat T r c * w c|)
        (fun r _ => hnn r) (mem_univ (lastRow T))
      simp only [lastRow, if_true] at this
      rw [rowLast T w _ (by simp)] at this
      exact this
    have hsum : ∑ a ∈ range (KK T), Wx T w a = KK T * Wx T w 0 := by
      rw [sum_congr rfl (fun a ha => hk.2 a (mem_range.mp ha)), sum_const, card_range, nsmul_eq_mul]
    rw [hsum] at hlast
    have h0 : Wx T w 0 = 0 ∨ Wx T w 0 = 1 := by
      simp only [Wx, dif_pos (KK_pos T)]; exact hwb _
    rcases h0 with h0 | h0 <;> rw [h0] at hlast <;> simp only [KK] at hlast <;> push_cast at hlast
    · simp at hlast; linarith
    · rw [abs_of_neg (by linarith)] at hlast; linarith
  · push Not at hQ
    obtain ⟨a, ha, hne⟩ := hQ
    let emb : Fin (KK T) ↪ Fin (KK T * KK T + 1) := ⟨fun q => ⟨q.val * KK T + a, by
        have := q.isLt; nlinarith⟩, by
        intro q q' e; simp only [Fin.mk.injEq] at e
        exact Fin.ext (by nlinarith [KK_pos T])⟩
    have hrow : ∀ q : Fin (KK T), 1 ≤
        |(if (emb q).val = KK T * KK T then (T : ℤ) else 0) - ∑ c, Amat T (emb q) c * w c| := by
      intro q
      have hlt : (emb q).val < KK T * KK T := by
        show q.val * KK T + a < KK T * KK T; have := q.isLt; nlinarith
      have hmod : (emb q).val % KK T = a := by
        show (q.val * KK T + a) % KK T = a
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
      rw [if_neg (by omega), rowA T w _ hlt, hmod, zero_sub, abs_neg]
      exact Int.one_le_abs (sub_ne_zero.mpr hne)
    calc (T : ℤ) ≤ ∑ q : Fin (KK T), (1 : ℤ) := by simp [KK]; omega
      _ ≤ ∑ q : Fin (KK T), |(if (emb q).val = KK T * KK T then (T : ℤ) else 0) -
            ∑ c, Amat T (emb q) c * w c| := sum_le_sum (fun q _ => hrow q)
      _ = ∑ r ∈ univ.map emb, |(if r.val = KK T * KK T then (T : ℤ) else 0) -
            ∑ c, Amat T r c * w c| := by rw [sum_map]
      _ ≤ cost T T z := by
          unfold cost
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => hnn r)
theorem bullet3 (T : ℕ) (M : ℕ) (hM : 1 ≤ M) (hMT : M ≤ T) :
    hv T ((T : ℤ) - M) + hv T ((T : ℤ) + M) < 2 * hv T T := by
  have h1 : hv T ((T : ℤ) - M) ≤ (T : ℤ) - M := by
    have := inf'_le (cost T ((T : ℤ) - M)) (mem_univ (fun _ => false))
    rw [cost_const] at this; simp only [Bool.false_eq_true, if_false, sub_zero] at this
    rw [abs_of_nonneg (by omega)] at this; unfold hv; exact this
  have h2 : hv T ((T : ℤ) + M) ≤ (T : ℤ) + 1 - M := by
    have := inf'_le (cost T ((T : ℤ) + M)) (mem_univ (fun _ => true))
    rw [cost_const] at this; simp only [if_true, KK] at this; push_cast at this
    rw [abs_of_nonpos (by omega)] at this; unfold hv; linarith
  have h3 : (T : ℤ) ≤ hv T T := le_inf' _ _ (fun z _ => cost_lower T z)
  linarith
def bstar (T : ℕ) : Fin (KK T * KK T + 1) → ℤ := fun r => if r.val = KK T * KK T then 1 else 0
theorem bullet2 (T : ℕ) (M : ℕ) (hM : 1 ≤ M) (hMT : M ≤ T) :
    ¬ HasIDP ((M : ℝ) • Pset T (bstar T)) := by
  intro hI
  have hK := KK_pos T
  set ystar : Fin (KK T + KK T + (KK T * KK T + 1)) → ℤ := fun j =>
    if j.val < KK T + KK T then 1
    else if j.val = KK T + KK T + KK T * KK T then ((KK T : ℤ) * M - KK T) else 0 with hy
  have hyc : ∀ c : Fin (KK T + KK T), ystar (Fin.castAdd (KK T * KK T + 1) c) = 1 := by
    intro c; simp [hy, c.isLt]
  have hys : ∀ r : Fin (KK T * KK T + 1), ystar (Fin.natAdd (KK T + KK T) r) =
      if r.val = KK T * KK T then ((KK T : ℤ) * M - KK T) else 0 := by
    intro r
    simp only [hy, Fin.coe_natAdd]
    rw [if_neg (by omega)]
    by_cases h : r.val = KK T * KK T
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  have w1sum : ∀ r : Fin (KK T * KK T + 1),
      ∑ c, Amat T r c * ystar (Fin.castAdd (KK T * KK T + 1) c) =
        if r.val < KK T * KK T then 0 else (KK T : ℤ) := by
    intro r
    rw [sum_congr rfl (fun c _ => by rw [hyc c])]
    split_ifs with hr
    · rw [rowA T _ r hr]
      have hi : r.val % KK T < KK T := Nat.mod_lt _ hK
      simp only [Wx, Wu, hi, dif_pos]
      rw [sum_congr rfl (fun a ha => by rw [dif_pos (mem_range.mp ha)])]
      simp only [mul_one]; rw [rowsum T _ hi]; ring
    · rw [rowLast T _ r hr]
      rw [sum_congr rfl (fun a ha => by simp only [Wx]; rw [dif_pos (mem_range.mp ha)])]
      simp
  have hmem : castVec ystar ∈ (KK T : ℝ) • ((M : ℝ) • Pset T (bstar T)) := by
    rw [smul_smul, show (KK T : ℝ) * (M : ℝ) = ((KK T * M : ℕ) : ℝ) by push_cast; ring,
      memP T (bstar T) _ (Nat.mul_pos hK hM)]
    refine ⟨fun j => ?_, fun r => ?_⟩
    · simp only [hy]; split_ifs
      · norm_num
      · have : (KK T : ℤ) ≤ (KK T : ℤ) * M := by
          have : (1 : ℤ) ≤ M := by exact_mod_cast hM
          nlinarith
        linarith
      · exact le_refl 0
    · rw [w1sum, hys]
      simp only [bstar]
      by_cases hr : r.val < KK T * KK T
      · rw [if_pos hr, if_neg (by omega), if_neg (by omega)]; simp
      · have : r.val = KK T * KK T := by have := r.isLt; omega
        rw [if_neg hr, if_pos this, if_pos this]; push_cast; ring
  obtain ⟨xs, hxs, hsum⟩ := hI (KK T) ystar hmem
  have hp : ∀ j, (∀ q, 0 ≤ xs j q) ∧ ∀ r, (∑ c, Amat T r c * xs j (Fin.castAdd (KK T * KK T + 1) c)) +
      xs j (Fin.natAdd (KK T + KK T) r) = M * bstar T r :=
    fun j => (memP T (bstar T) M hM (xs j)).mp (hxs j)
  have hle : ∀ j q, xs j q ≤ ystar q := by
    intro j q
    have e := congrFun hsum q
    simp only [Finset.sum_apply] at e
    rw [e]
    exact single_le_sum (f := fun j => xs j q) (fun j _ => (hp j).1 q) (mem_univ j)
  have piece : ∀ j, ∀ a, a < KK T →
      Wx T (fun c => xs j (Fin.castAdd (KK T * KK T + 1) c)) a =
        Wx T (fun c => xs j (Fin.castAdd (KK T * KK T + 1) c)) 0 := by
    intro j
    set w : Fin (KK T + KK T) → ℤ := fun c => xs j (Fin.castAdd (KK T * KK T + 1) c) with hw
    have hwb : ∀ c, w c = 0 ∨ w c = 1 := by
      intro c
      have h1 := (hp j).1 (Fin.castAdd (KK T * KK T + 1) c)
      have h2 := hle j (Fin.castAdd (KK T * KK T + 1) c)
      rw [hyc] at h2
      simp only [hw]; omega
    have hQ : ∀ a, a < KK T → ∑ c ∈ range (KK T), Qf T a c * Wx T w c = Wu T w a := by
      intro a ha
      have har : a < KK T * KK T + 1 := by nlinarith
      have hr : a < KK T * KK T := by nlinarith
      have e := (hp j).2 ⟨a, har⟩
      have hs0 : xs j (Fin.natAdd (KK T + KK T) ⟨a, har⟩) = 0 := by
        have h1 := (hp j).1 (Fin.natAdd (KK T + KK T) ⟨a, har⟩)
        have h2 := hle j (Fin.natAdd (KK T + KK T) ⟨a, har⟩)
        rw [hys] at h2; simp only at h2; rw [if_neg (by omega)] at h2; omega
      rw [hs0, add_zero, rowA T _ _ hr] at e
      simp only [bstar] at e
      rw [if_neg (show ¬ a = KK T * KK T by omega), mul_zero, Nat.mod_eq_of_lt ha] at e
      linarith
    exact (key T (Wx T w) (Wu T w)
      (fun a ha => by simp only [Wx, dif_pos ha]; exact hwb _)
      (fun a ha => by simp only [Wu, dif_pos ha]; exact hwb _) hQ).2
  have hx0 : ∃ j, xs j (Fin.castAdd (KK T * KK T + 1) (Fin.castAdd (KK T) ⟨0, hK⟩)) = 1 := by
    by_contra hcon
    push Not at hcon
    have e := congrFun hsum (Fin.castAdd (KK T * KK T + 1) (Fin.castAdd (KK T) ⟨0, hK⟩))
    simp only [Finset.sum_apply] at e
    rw [hyc] at e
    have : ∑ j, xs j (Fin.castAdd (KK T * KK T + 1) (Fin.castAdd (KK T) ⟨0, hK⟩)) = 0 := by
      apply sum_eq_zero; intro j _
      have h1 := (hp j).1 (Fin.castAdd (KK T * KK T + 1) (Fin.castAdd (KK T) ⟨0, hK⟩))
      have h2 := hle j (Fin.castAdd (KK T * KK T + 1) (Fin.castAdd (KK T) ⟨0, hK⟩))
      rw [hyc] at h2
      have h3 := hcon j
      omega
    rw [this] at e; exact absurd e (by norm_num)
  obtain ⟨j0, hj0⟩ := hx0
  have e := (hp j0).2 (lastRow T)
  rw [rowLast T _ _ (by simp [lastRow])] at e
  have hconst := piece j0
  have hW0 : Wx T (fun c => xs j0 (Fin.castAdd (KK T * KK T + 1) c)) 0 = 1 := by
    simp only [Wx, dif_pos hK]; exact hj0
  rw [sum_congr rfl (fun a ha => by rw [hconst a (mem_range.mp ha), hW0])] at e
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, bstar, lastRow, if_true] at e
  have hs := (hp j0).1 (Fin.natAdd (KK T + KK T) (lastRow T))
  simp only [lastRow] at hs
  have : (KK T : ℤ) ≤ M := by linarith
  have : KK T ≤ M := by exact_mod_cast this
  simp only [KK] at this; omega
end FourBlockIP.Prop12.Aux
namespace FourBlockIP.Prop12.Aux
open Finset
abbrev Zs : AddSubgroup ℝ := (Int.castAddHom ℝ).range
theorem int_mem_Zs (z : ℤ) : (z : ℝ) ∈ Zs := ⟨z, by simp⟩
theorem pm_mem (k : ℕ) (x : ℝ) (hx : x ∈ Zs) : (-1 : ℝ) ^ k * x ∈ Zs := by
  rcases neg_one_pow_eq_or ℝ k with h | h
  · rw [h, one_mul]; exact hx
  · rw [h, neg_one_mul]; exact neg_mem hx
theorem alt_sum_range (m : ℕ) : ∑ k ∈ range m, (-1 : ℝ) ^ k = if Even m then 0 else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd m with h | h
    · have h' : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
      rw [if_pos h, if_neg h', h.neg_one_pow]; ring
    · have h' : Even (m + 1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr h)
      rw [if_neg (Nat.not_even_iff_odd.mpr h), if_pos h', h.neg_one_pow]; ring
theorem alt_sum_Ico (l m : ℕ) : ∑ t ∈ Ico l (l + m), (-1 : ℝ) ^ t = 0 ∨
    ∑ t ∈ Ico l (l + m), (-1 : ℝ) ^ t = (-1) ^ l := by
  rw [sum_Ico_eq_sum_range, show l + m - l = m by omega]
  simp_rw [pow_add]; rw [← mul_sum, alt_sum_range]
  split_ifs <;> simp
def conn (τ : ℕ → Prop) (i t : ℕ) : Prop := ∀ e, min i t ≤ e → e < max i t → τ e
theorem conn_symm (τ : ℕ → Prop) (i t : ℕ) : conn τ i t ↔ conn τ t i := by
  unfold conn; rw [min_comm, max_comm]
theorem conn_self (τ : ℕ → Prop) (i : ℕ) : conn τ i i := fun e h1 h2 => by
  simp only [min_self, max_self] at h1 h2; omega
theorem conn_step (τ : ℕ → Prop) (i e : ℕ) (he : τ e) : conn τ i e ↔ conn τ i (e + 1) := by
  constructor
  · intro h e' h1 h2
    by_cases hee : e' = e
    · rw [hee]; exact he
    · apply h e' <;> omega
  · intro h e' h1 h2
    by_cases hee : e' = e
    · rw [hee]; exact he
    · apply h e' <;> omega
theorem alt_chain (n : ℕ) (w : ℕ → ℝ) (τ : ℕ → Prop)
    (hτ : ∀ t, t + 1 < n → τ t → w t + w (t + 1) = 0) (a : ℕ) :
    ∀ d, a + d < n → (∀ e, a ≤ e → e < a + d → τ e) →
      (-1 : ℝ) ^ a * w a = (-1) ^ (a + d) * w (a + d) := by
  intro d
  induction d with
  | zero => intros; simp
  | succ d ih =>
    intro hn hall
    rw [ih (by omega) (fun e h1 h2 => hall e h1 (by omega))]
    have h := hτ (a + d) (by omega) (hall _ (by omega) (by omega))
    rw [show a + (d + 1) = a + d + 1 by omega, pow_succ]
    have : w (a + d + 1) = - w (a + d) := by linarith
    rw [this]; ring
theorem conn_rel (n : ℕ) (w : ℕ → ℝ) (τ : ℕ → Prop)
    (hτ : ∀ t, t + 1 < n → τ t → w t + w (t + 1) = 0) (i t : ℕ) (hi : i < n) (ht : t < n)
    (hc : conn τ i t) : (-1 : ℝ) ^ t * w t = (-1) ^ i * w i := by
  rcases le_total i t with h | h
  · have := alt_chain n w τ hτ i (t - i) (by omega)
      (fun e h1 h2 => hc e (by omega) (by omega))
    rw [show i + (t - i) = t by omega] at this; exact this.symm
  · have := alt_chain n w τ hτ t (i - t) (by omega)
      (fun e h1 h2 => hc e (by omega) (by omega))
    rw [show t + (i - t) = i by omega] at this; exact this
theorem path_int (n : ℕ) (w : ℕ → ℝ) (τ Pin : ℕ → Prop) (L : Prop)
    (hτ : ∀ t, t + 1 < n → τ t → w t + w (t + 1) = 0)
    (hP : ∀ t, t < n → Pin t → w t ∈ Zs)
    (hL : L → ∑ t ∈ range n, w t ∈ Zs)
    (hU : ∀ δ : ℕ → ℝ, (∀ t, t + 1 < n → τ t → δ t + δ (t + 1) = 0) →
      (∀ t, t < n → Pin t → δ t = 0) → (L → ∑ t ∈ range n, δ t = 0) → ∀ t, t < n → δ t = 0) :
    ∀ i, i < n → w i ∈ Zs := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨i, hi, hwi⟩ := hcon
  let alt : ℕ → ℕ → ℝ := fun i t => if conn τ i t then (-1 : ℝ) ^ t else 0
  have A1 : ∀ i t, t + 1 < n → τ t → alt i t + alt i (t + 1) = 0 := by
    intro i t _ h
    have hs := conn_step τ i t h
    simp only [alt]
    by_cases hc : conn τ i t
    · rw [if_pos hc, if_pos (hs.mp hc), pow_succ]; ring
    · rw [if_neg hc, if_neg (fun h' => hc (hs.mpr h'))]; ring
  have A2 : ∀ i, i < n → w i ∉ Zs → ∀ t, t < n → Pin t → alt i t = 0 := by
    intro i hi hw t ht hp
    simp only [alt]
    split_ifs with hc
    · exfalso; apply hw
      have h1 := conn_rel n w τ hτ i t hi ht hc
      have hsq : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
      have : w i = (-1) ^ (i + t) * w t := by
        calc w i = ((-1 : ℝ) ^ i * (-1) ^ i) * w i := by rw [hsq, one_mul]
          _ = (-1) ^ i * ((-1) ^ i * w i) := by ring
          _ = _ := by rw [← h1, pow_add]; ring
      rw [this]; exact pm_mem _ _ (hP t ht hp)
    · rfl
  have A3 : ∀ i, alt i i = (-1 : ℝ) ^ i := fun i => by simp only [alt, if_pos (conn_self τ i)]
  have A4 : ∀ i, i < n → ∑ t ∈ range n, (if conn τ i t then w t else 0) =
      (-1) ^ i * w i * ∑ t ∈ range n, alt i t := by
    intro i hi
    rw [mul_sum]; apply sum_congr rfl; intro t ht
    simp only [alt]; split_ifs with hc
    · have h1 := conn_rel n w τ hτ i t hi (mem_range.mp ht) hc
      have hsq : ((-1 : ℝ) ^ t) * (-1) ^ t = 1 := by rw [← mul_pow]; simp
      calc w t = ((-1 : ℝ) ^ t * (-1) ^ t) * w t := by rw [hsq, one_mul]
        _ = (-1) ^ t * ((-1) ^ t * w t) := by ring
        _ = _ := by rw [h1]; ring
    · ring
  have A5 : ∀ i, i < n → ∑ t ∈ range n, alt i t = 0 ∨ ∑ t ∈ range n, alt i t = 1 ∨
      ∑ t ∈ range n, alt i t = -1 := by
    intro i hi
    set C := (range n).filter (fun t => conn τ i t) with hC
    have hiC : i ∈ C := by simp [hC, hi, conn_self]
    have hne : C.Nonempty := ⟨i, hiC⟩
    set l := C.min' hne
    set r := C.max' hne
    have hl := C.min'_mem hne
    have hr := C.max'_mem hne
    have hli : l ≤ i := C.min'_le i hiC
    have hir : i ≤ r := C.le_max' i hiC
    have hlC : conn τ i l := (mem_filter.mp hl).2
    have hrC : conn τ i r := (mem_filter.mp hr).2
    have hrn : r < n := mem_range.mp (mem_filter.mp hr).1
    have hCeq : C = Ico l (l + (r + 1 - l)) := by
      ext t; constructor
      · intro ht
        have := C.min'_le t ht
        have := C.le_max' t ht
        simp only [mem_Ico]; omega
      · intro ht
        simp only [mem_Ico] at ht
        simp only [hC, mem_filter, mem_range]
        refine ⟨by omega, fun e h1 h2 => ?_⟩
        rcases le_total t i with h | h
        · exact hlC e (by omega) (by omega)
        · exact hrC e (by omega) (by omega)
    have hsum : ∑ t ∈ range n, alt i t = ∑ t ∈ C, (-1 : ℝ) ^ t := by
      rw [hC, sum_filter]
    rw [hsum, hCeq]
    rcases alt_sum_Ico l (r + 1 - l) with h | h
    · left; exact h
    · rw [h]; rcases neg_one_pow_eq_or ℝ l with h' | h'
      · right; left; exact h'
      · right; right; exact h'
  set S : ℕ → ℝ := fun i => ∑ t ∈ range n, alt i t with hS
  by_cases hcase : L → S i = 0
  · have := hU (alt i) (A1 i) (A2 i hi hwi) hcase i hi
    rw [A3] at this; exact pow_ne_zero _ (by norm_num) this
  · push_neg at hcase
    obtain ⟨hLt, hSi⟩ := hcase
    obtain ⟨t, ht, hnc, hwt⟩ : ∃ t, t < n ∧ ¬ conn τ i t ∧ w t ∉ Zs := by
      by_contra hno
      push_neg at hno
      have hsum := hL hLt
      have split : ∑ t ∈ range n, w t = ∑ t ∈ range n, (if conn τ i t then w t else 0) +
          ∑ t ∈ range n, (if conn τ i t then 0 else w t) := by
        rw [← sum_add_distrib]; apply sum_congr rfl; intro t _; split_ifs <;> ring
      have h2 : ∑ t ∈ range n, (if conn τ i t then 0 else w t) ∈ Zs := by
        apply AddSubgroup.sum_mem; intro t ht'
        split_ifs with hc
        · exact zero_mem _
        · exact hno t (mem_range.mp ht') hc
      have h3 : (-1) ^ i * w i * S i ∈ Zs := by
        rw [hS, ← A4 i hi]
        have := sub_mem hsum h2
        rwa [split, add_sub_cancel_right] at this
      apply hwi
      have hsq : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
      rcases A5 i hi with h | h | h
      · exact absurd h hSi
      · rw [show S i = 1 from h, mul_one] at h3
        have := pm_mem i _ h3
        rwa [← mul_assoc, hsq, one_mul] at this
      · rw [show S i = -1 from h, mul_neg_one] at h3
        have := pm_mem i _ (neg_mem h3)
        rwa [neg_neg, ← mul_assoc, hsq, one_mul] at this
    let δ : ℕ → ℝ := fun s => S t * alt i s - S i * alt t s
    have := hU δ
      (fun s hs hτs => by
        simp only [δ]
        linear_combination (S t) * A1 i s hs hτs - (S i) * A1 t s hs hτs)
      (fun s hs hp => by
        simp only [δ]; rw [A2 i hi hwi s hs hp, A2 t ht hwt s hs hp]; ring)
      (fun _ => by
        simp only [δ]; rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
        show S t * S i - S i * S t = 0; ring) t ht
    simp only [δ, A3] at this
    have hz : alt i t = 0 := by simp only [alt]; rw [if_neg hnc]
    rw [hz, mul_zero, zero_sub, neg_eq_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hSi h
    · exact pow_ne_zero _ (by norm_num) h
def nodeF (T c t : ℕ) : ℕ := if c + t < 2 * T + 1 then c + t else c + t - (2 * T + 1)
def invF (T c a : ℕ) : ℕ := if c ≤ a then a - c else a + (2 * T + 1) - c
theorem cycle_int (T : ℕ) (w : ℕ → ℝ) (E Pin : ℕ → Prop) (L : Prop)
    (hE : ∀ j, j < 2 * T + 1 → E j → w j + w (pv T j) = 0)
    (hP : ∀ i, i < 2 * T + 1 → Pin i → w i ∈ Zs)
    (hL : L → ∑ a ∈ range (2 * T + 1), w a ∈ Zs)
    (hU : ∀ δ : ℕ → ℝ, (∀ j, j < 2 * T + 1 → E j → δ j + δ (pv T j) = 0) →
      (∀ i, i < 2 * T + 1 → Pin i → δ i = 0) → (L → ∑ a ∈ range (2 * T + 1), δ a = 0) →
      ∀ a, a < 2 * T + 1 → δ a = 0) :
    ∀ a, a < 2 * T + 1 → w a ∈ Zs := by
  by_cases hall : ∀ j, j < 2 * T + 1 → E j
  · have halt : ∀ a, a < 2 * T + 1 → w a = (-1) ^ a * w 0 := by
      intro a
      induction a with
      | zero => intro _; simp
      | succ a ih =>
        intro ha
        have e := hE (a + 1) ha (hall _ ha)
        simp only [pv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at e
        rw [pow_succ, ih (by omega)] at *
        linarith
    have e0 := hE 0 (by omega) (hall 0 (by omega))
    simp only [pv, if_true] at e0
    rw [halt (2 * T) (by omega), pow_mul] at e0
    norm_num at e0
    have hw0 : w 0 = 0 := by linarith
    intro a ha
    rw [halt a ha, hw0, mul_zero]; exact zero_mem _
  · push_neg at hall
    obtain ⟨c, hc, hEc⟩ := hall
    have node_lt : ∀ t, t < 2 * T + 1 → nodeF T c t < 2 * T + 1 := by
      intro t ht; unfold nodeF; split_ifs <;> omega
    have inv_lt : ∀ a, a < 2 * T + 1 → invF T c a < 2 * T + 1 := by
      intro a ha; unfold invF; split_ifs <;> omega
    have node_inv : ∀ a, a < 2 * T + 1 → nodeF T c (invF T c a) = a := by
      intro a ha; unfold nodeF invF; split_ifs <;> omega
    have inv_node : ∀ t, t < 2 * T + 1 → invF T c (nodeF T c t) = t := by
      intro t ht; unfold nodeF invF; split_ifs <;> omega
    have pv_node : ∀ t, t + 1 < 2 * T + 1 → pv T (nodeF T c (t + 1)) = nodeF T c t := by
      intro t ht; unfold nodeF pv; split_ifs <;> (try contradiction) <;> omega
    have sum_node : ∀ f : ℕ → ℝ, ∑ t ∈ range (2 * T + 1), f (nodeF T c t) =
        ∑ a ∈ range (2 * T + 1), f a := by
      intro f
      apply sum_nbij' (nodeF T c) (invF T c)
      · intro t ht; simp only [mem_range] at ht ⊢; exact node_lt t ht
      · intro a ha; simp only [mem_range] at ha ⊢; exact inv_lt a ha
      · intro t ht; simp only [mem_range] at ht; exact inv_node t ht
      · intro a ha; simp only [mem_range] at ha; exact node_inv a ha
      · intro t _; rfl
    have key := path_int (2 * T + 1) (fun t => w (nodeF T c t)) (fun t => E (nodeF T c (t + 1)))
      (fun t => Pin (nodeF T c t)) L
      (fun t ht hτ => by
        have := hE _ (node_lt _ ht) hτ
        rw [pv_node t ht] at this; linarith)
      (fun t ht hp => hP _ (node_lt t ht) hp)
      (fun hl => by rw [sum_node w]; exact hL hl)
      (fun δ' h1 h2 h3 => by
        have hz := hU (fun a => δ' (invF T c a))
          (fun j hj hEj => by
            have hjc : j ≠ c := fun h => hEc (h ▸ hEj)
            have hi1 : 1 ≤ invF T c j := by unfold invF; split_ifs <;> omega
            have hij : invF T c j - 1 + 1 = invF T c j := by omega
            have hnj : nodeF T c (invF T c j - 1 + 1) = j := by rw [hij]; exact node_inv j hj
            have hpv : invF T c (pv T j) = invF T c j - 1 := by
              have := pv_node (invF T c j - 1) (by rw [hij]; exact inv_lt j hj)
              rw [hnj] at this; rw [this, inv_node _ (by have := inv_lt j hj; omega)]
            have := h1 (invF T c j - 1) (by rw [hij]; exact inv_lt j hj) (by
              show E (nodeF T c (invF T c j - 1 + 1)); rw [hnj]; exact hEj)
            simp only [hpv]; rw [hij] at this; linarith)
          (fun i hi hp => h2 _ (inv_lt i hi) (by show Pin (nodeF T c (invF T c i)); rw [node_inv i hi]; exact hp))
          (fun hl => by
            rw [← sum_node (fun a => δ' (invF T c a))]
            rw [sum_congr rfl (fun t ht => by rw [inv_node t (mem_range.mp ht)])]
            exact h3 hl)
        intro t ht
        have := hz (nodeF T c t) (node_lt t ht)
        simp only [inv_node t ht] at this; exact this)
    intro a ha
    have := key (invF T c a) (inv_lt a ha)
    simp only [node_inv a ha] at this; exact this
end FourBlockIP.Prop12.Aux
namespace FourBlockIP.Prop12.Aux
open Finset FourBlockIP.FPT
def VX (T : ℕ) (v : Fin (KK T + KK T) → ℝ) (a : ℕ) : ℝ :=
  if h : a < KK T then v (Fin.castAdd (KK T) ⟨a, h⟩) else 0
def VU (T : ℕ) (v : Fin (KK T + KK T) → ℝ) (a : ℕ) : ℝ :=
  if h : a < KK T then v (Fin.natAdd (KK T) ⟨a, h⟩) else 0
theorem rowAR (T : ℕ) (v : Fin (KK T + KK T) → ℝ) (r : Fin (KK T * KK T + 1))
    (hr : r.val < KK T * KK T) :
    ∑ c, (Amat T r c : ℝ) * v c =
      (∑ a ∈ range (KK T), (Qf T (r.val % KK T) a : ℝ) * VX T v a) - VU T v (r.val % KK T) := by
  have hi : r.val % KK T < KK T := Nat.mod_lt _ (KK_pos T)
  rw [Fin.sum_univ_add]
  have h1 : ∑ a : Fin (KK T), (Amat T r (Fin.castAdd (KK T) a) : ℝ) * v (Fin.castAdd (KK T) a) =
      ∑ a ∈ range (KK T), (Qf T (r.val % KK T) a : ℝ) * VX T v a := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => (Qf T (r.val % KK T) a : ℝ) * VX T v a)]
    apply sum_congr rfl
    intro a _
    simp only [Amat, Fin.coe_castAdd, hr, if_true, a.isLt, VX, dif_pos]
  have h2 : ∑ a : Fin (KK T), (Amat T r (Fin.natAdd (KK T) a) : ℝ) * v (Fin.natAdd (KK T) a) =
      - VU T v (r.val % KK T) := by
    have : ∀ a : Fin (KK T), (Amat T r (Fin.natAdd (KK T) a) : ℝ) * v (Fin.natAdd (KK T) a) =
        if a = ⟨r.val % KK T, hi⟩ then - v (Fin.natAdd (KK T) a) else 0 := by
      intro a
      simp only [Amat, Fin.coe_natAdd, hr, if_true]
      have : ¬ KK T + a.val < KK T := by omega
      rw [if_neg this]
      by_cases ha : a = ⟨r.val % KK T, hi⟩
      · rw [if_pos (by rw [ha]), if_pos ha]; push_cast; ring
      · rw [if_neg (fun h => ha (Fin.ext (by simp at h ⊢; omega))), if_neg ha]; push_cast; ring
    rw [sum_congr rfl (fun a _ => this a), sum_ite_eq' univ, if_pos (mem_univ _)]
    simp [VU, hi]
  rw [h1, h2]; ring
theorem rowLastR (T : ℕ) (v : Fin (KK T + KK T) → ℝ) (r : Fin (KK T * KK T + 1))
    (hr : ¬ r.val < KK T * KK T) :
    ∑ c, (Amat T r c : ℝ) * v c = ∑ a ∈ range (KK T), VX T v a := by
  rw [Fin.sum_univ_add, ← Fin.sum_univ_eq_sum_range (fun a => VX T v a)]
  have h2 : ∑ a : Fin (KK T), (Amat T r (Fin.natAdd (KK T) a) : ℝ) * v (Fin.natAdd (KK T) a) = 0 := by
    apply sum_eq_zero; intro a _
    simp only [Amat, Fin.coe_natAdd, hr, if_false]
    rw [if_neg (by omega)]; push_cast; ring
  rw [h2, add_zero]
  apply sum_congr rfl; intro a _
  simp only [Amat, Fin.coe_castAdd, hr, if_false, a.isLt, if_true, VX, dif_pos]
  push_cast; ring
def nx (T c : ℕ) : ℕ := if c = 2 * T then 0 else c + 1
theorem entry2 (T a c : ℕ) (ha : a < 2 * T + 1) (hc : c < 2 * T + 1) :
    Qf T a c + Qf T a (nx T c) = if a = c then 2 else 0 := by
  unfold Qf nx
  by_cases hc2 : c = 2 * T
  · subst hc2
    simp only [if_true, Nat.zero_le, Nat.sub_zero]
    by_cases ha2 : a = 2 * T
    · subst ha2; simp only [le_refl, if_true, Nat.sub_self, pow_zero]; rw [pow_mul]; norm_num
    · have h1 : ¬ 2 * T ≤ a := by omega
      rw [if_neg h1, if_neg ha2]
      rw [show a + (2 * T + 1) - 2 * T = a + 1 by omega, pow_succ]; ring
  · simp only [hc2, if_false]
    rcases lt_trichotomy c a with h | h | h
    · have h1 : c ≤ a := by omega
      have h2 : c + 1 ≤ a := by omega
      have h3 : a ≠ c := by omega
      simp only [h1, h2, h3, if_true, if_false]
      rw [show a - c = (a - (c + 1)) + 1 by omega, pow_succ]; ring
    · subst h
      have h2 : ¬ c + 1 ≤ c := by omega
      simp only [le_refl, h2, if_true, if_false, Nat.sub_self, pow_zero]
      rw [show c + (2 * T + 1) - (c + 1) = 2 * T by omega, pow_mul]; norm_num
    · have h1 : ¬ c ≤ a := by omega
      have h2 : ¬ c + 1 ≤ a := by omega
      have h3 : a ≠ c := by omega
      simp only [h1, h2, h3, if_false]
      rw [show a + (2 * T + 1) - c = (a + (2 * T + 1) - (c + 1)) + 1 by omega, pow_succ]; ring
theorem nx_lt (T c : ℕ) (hc : c < 2 * T + 1) : nx T c < 2 * T + 1 := by
  unfold nx; split_ifs <;> omega
theorem pv_nx (T c : ℕ) (hc : c < 2 * T + 1) : pv T (nx T c) = c := by
  unfold nx pv; split_ifs <;> (try contradiction) <;> omega
theorem nx_pv (T c : ℕ) (hc : c < 2 * T + 1) : nx T (pv T c) = c := by
  unfold nx pv; split_ifs <;> (try contradiction) <;> omega
theorem sum_pv (T : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ range (2 * T + 1), f (pv T a) = ∑ a ∈ range (2 * T + 1), f a := by
  apply sum_nbij' (pv T) (nx T)
  · intro a ha; simp only [mem_range] at ha ⊢; exact pv_lt T a ha
  · intro a ha; simp only [mem_range] at ha ⊢; exact nx_lt T a ha
  · intro a ha; simp only [mem_range] at ha; exact nx_pv T a ha
  · intro a ha; simp only [mem_range] at ha; exact pv_nx T a ha
  · intro a _; rfl
theorem qrelR (T : ℕ) (x : ℕ → ℝ) (a : ℕ) (ha : a < 2 * T + 1) :
    (∑ c ∈ range (2 * T + 1), (Qf T a c : ℝ) * x c) +
      (∑ c ∈ range (2 * T + 1), (Qf T (pv T a) c : ℝ) * x c) = 2 * x a := by
  rw [← sum_add_distrib]
  have : ∀ c ∈ range (2 * T + 1), (Qf T a c : ℝ) * x c + (Qf T (pv T a) c : ℝ) * x c =
      if c = a then 2 * x a else 0 := by
    intro c hc
    rw [← add_mul, ← Int.cast_add, entry T a c ha (mem_range.mp hc)]
    split_ifs with h
    · rw [h]; push_cast; ring
    · simp
  rw [sum_congr rfl this, sum_ite_eq' (range (2 * T + 1)) a, if_pos (mem_range.mpr ha)]
theorem colQ (T : ℕ) (δ : ℕ → ℝ) (a : ℕ) (ha : a < 2 * T + 1) :
    ∑ c ∈ range (2 * T + 1), (Qf T a c : ℝ) * ((δ c + δ (pv T c)) / 2) = δ a := by
  have e1 : ∑ c ∈ range (2 * T + 1), (Qf T a c : ℝ) * δ (pv T c) =
      ∑ c ∈ range (2 * T + 1), (Qf T a (nx T c) : ℝ) * δ c := by
    apply sum_nbij' (pv T) (nx T)
    · intro c hc; simp only [mem_range] at hc ⊢; exact pv_lt T c hc
    · intro c hc; simp only [mem_range] at hc ⊢; exact nx_lt T c hc
    · intro c hc; simp only [mem_range] at hc; exact nx_pv T c hc
    · intro c hc; simp only [mem_range] at hc; exact pv_nx T c hc
    · intro c hc; simp only [mem_range] at hc; rw [nx_pv T c hc]
  have e2 : ∑ c ∈ range (2 * T + 1), (Qf T a c : ℝ) * ((δ c + δ (pv T c)) / 2) =
      (∑ c ∈ range (2 * T + 1), (Qf T a c : ℝ) * δ c +
        ∑ c ∈ range (2 * T + 1), (Qf T a c : ℝ) * δ (pv T c)) / 2 := by
    rw [← sum_add_distrib, sum_div]; apply sum_congr rfl; intro c _; ring
  rw [e2, e1, ← sum_add_distrib]
  have : ∀ c ∈ range (2 * T + 1), (Qf T a c : ℝ) * δ c + (Qf T a (nx T c) : ℝ) * δ c =
      if a = c then 2 * δ a else 0 := by
    intro c hc
    rw [← add_mul, ← Int.cast_add, entry2 T a c ha (mem_range.mp hc)]
    split_ifs with h
    · rw [h]; push_cast; ring
    · simp
  rw [sum_congr rfl this, sum_ite_eq (range (2 * T + 1)) a, if_pos (mem_range.mpr ha)]; ring
theorem eps_exists {ι : Type} [Fintype ι] (y d : ι → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hd : ∀ j, y j = 0 → d j = 0) : ∃ ε : ℝ, 0 < ε ∧ ∀ j, ε * |d j| ≤ y j := by
  set S := ∑ j, |d j| / y j with hS
  have hS0 : 0 ≤ S := sum_nonneg (fun j _ => div_nonneg (abs_nonneg _) (hy j))
  refine ⟨1 / (1 + S), by positivity, fun j => ?_⟩
  rcases (hy j).eq_or_lt with h | h
  · rw [hd j h.symm, abs_zero, mul_zero]; exact hy j
  · have h1 : |d j| / y j ≤ S :=
      single_le_sum (f := fun j => |d j| / y j) (fun j _ => div_nonneg (abs_nonneg _) (hy j))
        (mem_univ j)
    have h2 : |d j| ≤ S * y j := by rwa [div_le_iff₀ h] at h1
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
theorem ext_dir (T : ℕ) (b : Fin (KK T * KK T + 1) → ℤ)
    (y : Fin (KK T + KK T + (KK T * KK T + 1)) → ℝ) (hy : y ∈ Set.extremePoints ℝ (Pset T b))
    (d : Fin (KK T + KK T + (KK T * KK T + 1)) → ℝ)
    (h1 : ∀ r, (∑ c, (Amat T r c : ℝ) * d (Fin.castAdd (KK T * KK T + 1) c)) +
      d (Fin.natAdd (KK T + KK T) r) = 0)
    (h2 : ∀ j, y j = 0 → d j = 0) : d = 0 := by
  rw [mem_extremePoints] at hy
  obtain ⟨⟨hy0, hyr⟩, hext⟩ := hy
  obtain ⟨ε, hε, hεd⟩ := eps_exists y d hy0 h2
  have mem : ∀ s : ℝ, |s| ≤ ε → (y + s • d) ∈ Pset T b := by
    intro s hs
    refine ⟨fun j => ?_, fun r => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : |s * d j| ≤ y j := by
        rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) (hεd j)
      have := neg_abs_le (s * d j)
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
      have e1 : ∑ c, (Amat T r c : ℝ) * (s * d (Fin.castAdd (KK T * KK T + 1) c)) =
          s * ∑ c, (Amat T r c : ℝ) * d (Fin.castAdd (KK T * KK T + 1) c) := by
        rw [mul_sum]; apply sum_congr rfl; intro c _; ring
      rw [e1]
      linear_combination (hyr r) + s * (h1 r)
  have hm1 := mem ε (by rw [abs_of_pos hε])
  have hm2 := mem (-ε) (by rw [abs_neg, abs_of_pos hε])
  have hseg : y ∈ openSegment ℝ (y + ε • d) (y + (-ε) • d) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have := (hext _ hm1 _ hm2 hseg).1
  ext j
  have hj := congrFun this j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
  have : ε * d j = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hε.ne'
theorem DL (T : ℕ) (b : Fin (KK T * KK T + 1) → ℤ)
    (y : Fin (KK T + KK T + (KK T * KK T + 1)) → ℝ) (hy : y ∈ Set.extremePoints ℝ (Pset T b))
    (δX δU : ℕ → ℝ)
    (hX : ∀ a : Fin (KK T), y (Fin.castAdd _ (Fin.castAdd (KK T) a)) = 0 → δX a = 0)
    (hU : ∀ a : Fin (KK T), y (Fin.castAdd _ (Fin.natAdd (KK T) a)) = 0 → δU a = 0)
    (hS : ∀ r : Fin (KK T * KK T + 1), r.val < KK T * KK T → y (Fin.natAdd _ r) = 0 →
      ∑ c ∈ range (KK T), (Qf T (r.val % KK T) c : ℝ) * δX c - δU (r.val % KK T) = 0)
    (hL : ∀ r : Fin (KK T * KK T + 1), ¬ r.val < KK T * KK T → y (Fin.natAdd _ r) = 0 →
      ∑ a ∈ range (KK T), δX a = 0) :
    ∀ a, a < KK T → δX a = 0 ∧ δU a = 0 := by
  set dv : Fin (KK T + KK T) → ℝ :=
    Fin.append (fun a : Fin (KK T) => δX a.val) (fun a : Fin (KK T) => δU a.val) with hdv
  set ds : Fin (KK T * KK T + 1) → ℝ := fun r => if r.val < KK T * KK T then
    δU (r.val % KK T) - ∑ c ∈ range (KK T), (Qf T (r.val % KK T) c : ℝ) * δX c
    else - ∑ a ∈ range (KK T), δX a with hds
  set d := Fin.append dv ds with hd
  have hVX : ∀ a, a < KK T → VX T dv a = δX a := by
    intro a ha; simp only [VX, dif_pos ha, hdv, Fin.append_left]
  have hVU : ∀ a, a < KK T → VU T dv a = δU a := by
    intro a ha; simp only [VU, dif_pos ha, hdv, Fin.append_right]
  have hd0 : d = 0 := by
    apply ext_dir T b y hy d
    · intro r
      simp only [hd, Fin.append_left, Fin.append_right]
      by_cases hr : r.val < KK T * KK T
      · rw [rowAR T dv r hr, sum_congr rfl (fun a ha => by rw [hVX a (mem_range.mp ha)]),
          hVU _ (Nat.mod_lt _ (KK_pos T))]
        simp only [hds, if_pos hr]; ring
      · rw [rowLastR T dv r hr, sum_congr rfl (fun a ha => by rw [hVX a (mem_range.mp ha)])]
        simp only [hds, if_neg hr]; ring
    · intro j hj
      induction j using Fin.addCases with
      | left c =>
        induction c using Fin.addCases with
        | left a => simp only [hd, hdv, Fin.append_left]; exact hX a hj
        | right a => simp only [hd, hdv, Fin.append_left, Fin.append_right]; exact hU a hj
      | right r =>
        simp only [hd, Fin.append_right, hds]
        by_cases hr : r.val < KK T * KK T
        · rw [if_pos hr]; have := hS r hr hj; linarith
        · rw [if_neg hr, hL r hr hj, neg_zero]
  intro a ha
  have e1 := congrFun hd0 (Fin.castAdd _ (Fin.castAdd (KK T) ⟨a, ha⟩))
  have e2 := congrFun hd0 (Fin.castAdd _ (Fin.natAdd (KK T) ⟨a, ha⟩))
  simp only [hd, hdv, Fin.append_left, Fin.append_right, Pi.zero_apply] at e1 e2
  exact ⟨e1, e2⟩
theorem half_main (T : ℕ) (b : Fin (KK T * KK T + 1) → ℤ)
    (y : Fin (KK T + KK T + (KK T * KK T + 1)) → ℝ) (hy : y ∈ Set.extremePoints ℝ (Pset T b)) :
    ∀ j, ∃ n : ℤ, y j = n / 2 := by
  obtain ⟨hy0, hyr⟩ := hy.1
  set v : Fin (KK T + KK T) → ℝ := fun c => y (Fin.castAdd _ c) with hv
  set X := VX T v with hX
  set U := VU T v with hU
  set S : Fin (KK T * KK T + 1) → ℝ := fun r => y (Fin.natAdd (KK T + KK T) r) with hS
  have hK := KK_pos T
  have rowC : ∀ r : Fin (KK T * KK T + 1), r.val < KK T * KK T →
      (∑ c ∈ range (KK T), (Qf T (r.val % KK T) c : ℝ) * X c) - U (r.val % KK T) + S r = b r := by
    intro r hr; have := hyr r; rw [rowAR T v r hr] at this; exact this
  have rowL : ∀ r : Fin (KK T * KK T + 1), ¬ r.val < KK T * KK T →
      ∑ a ∈ range (KK T), X a + S r = b r := by
    intro r hr; have := hyr r; rw [rowLastR T v r hr] at this; exact this
  set w : ℕ → ℝ := fun a => ∑ c ∈ range (KK T), (Qf T a c : ℝ) * X c with hw
  have hqw : ∀ a, a < KK T → w a + w (pv T a) = 2 * X a := fun a ha => qrelR T X a ha
  have sumw : ∑ a ∈ range (KK T), w a = ∑ a ∈ range (KK T), X a := by
    have h := sum_congr rfl (fun a ha => hqw a (mem_range.mp ha))
    rw [sum_add_distrib, sum_pv T w, ← mul_sum] at h; linarith
  have Xa : ∀ a : Fin (KK T), y (Fin.castAdd _ (Fin.castAdd (KK T) a)) = X a := by
    intro a; simp only [hX, VX, dif_pos a.isLt, hv]
  have Ua : ∀ a : Fin (KK T), y (Fin.castAdd _ (Fin.natAdd (KK T) a)) = U a := by
    intro a; simp only [hU, VU, dif_pos a.isLt, hv]
  have lastC : ∀ r : Fin (KK T * KK T + 1), ¬ r.val < KK T * KK T → r = lastRow T := by
    intro r hr; apply Fin.ext; simp only [lastRow]; have := r.isLt; omega
  have U1 : ∀ i, i < KK T → U i ≠ 0 →
      ∃ r : Fin (KK T * KK T + 1), r.val < KK T * KK T ∧ r.val % KK T = i ∧ S r = 0 := by
    intro i hi hUi
    by_contra hcon
    push_neg at hcon
    have := DL T b y hy (fun _ => 0) (fun a => if a = i then 1 else 0)
      (fun a _ => rfl)
      (fun a ha => by
        rw [Ua a] at ha
        try simp only
        rw [if_neg]; intro h; apply hUi; rw [← h]; exact ha)
      (fun r hr hs => by
        simp only [mul_zero, sum_const_zero, zero_sub, neg_eq_zero]
        rw [if_neg]; intro h; exact hcon r hr h hs)
      (fun r _ _ => by simp) i hi
    simp at this
  have hwint : ∀ a, a < KK T → w a ∈ Zs := by
    apply cycle_int T w (fun j => X j = 0)
      (fun i => U i = 0 ∧ ∃ r : Fin (KK T * KK T + 1), r.val < KK T * KK T ∧ r.val % KK T = i ∧ S r = 0)
      (S (lastRow T) = 0)
    · intro j hj hE; rw [hqw j hj]; rw [hE, mul_zero]
    · rintro i hi ⟨hUi, r, hr, hri, hSr⟩
      have := rowC r hr
      rw [hri, hUi, hSr] at this
      have : w i = b r := by simp only [hw]; linarith
      rw [this]; exact int_mem_Zs _
    · intro hl
      have := rowL (lastRow T) (by simp [lastRow])
      rw [hl, add_zero] at this
      rw [sumw, this]; exact int_mem_Zs _
    · intro δ hE hP hL
      have key := DL T b y hy (fun a => (δ a + δ (pv T a)) / 2)
        (fun a => if U a = 0 then 0 else δ a)
        (fun a ha => by
          rw [Xa a] at ha
          (try simp only); rw [hE a a.isLt ha, zero_div])
        (fun a ha => by
          rw [Ua a] at ha
          (try simp only); rw [if_pos ha])
        (fun r hr hs => by
          have hi : r.val % KK T < KK T := Nat.mod_lt _ hK
          try simp only
          rw [colQ T δ _ hi]
          by_cases hu : U (r.val % KK T) = 0
          · rw [if_pos hu, hP _ hi ⟨hu, r, hr, rfl, hs⟩]; ring
          · rw [if_neg hu]; ring)
        (fun r hr hs => by
          rw [lastC r hr] at hs
          have h1 := hL hs
          try simp only
          rw [← sum_div, sum_add_distrib, sum_pv T δ, h1]; ring)
      intro a ha
      rw [← colQ T δ a ha]
      apply sum_eq_zero; intro c hc
      rw [(key c (mem_range.mp hc)).1, mul_zero]
  have Uint : ∀ i, i < KK T → U i ∈ Zs := by
    intro i hi
    by_cases hUi : U i = 0
    · rw [hUi]; exact zero_mem _
    · obtain ⟨r, hr, hri, hSr⟩ := U1 i hi hUi
      have := rowC r hr
      rw [hri, hSr] at this
      have : U i = w i - b r := by simp only [hw]; linarith
      rw [this]; exact sub_mem (hwint i hi) (int_mem_Zs _)
  have half : ∀ t : ℝ, 2 * t ∈ Zs → ∃ n : ℤ, t = n / 2 := by
    intro t ht
    obtain ⟨n, hn⟩ := ht
    refine ⟨n, ?_⟩
    simp only [Int.coe_castAddHom] at hn
    rw [hn]; ring
  have dbl : ∀ t : ℝ, t ∈ Zs → 2 * t ∈ Zs := by
    intro t ht; rw [two_mul]; exact add_mem ht ht
  intro j
  apply half
  induction j using Fin.addCases with
  | left c =>
    induction c using Fin.addCases with
    | left a =>
      rw [Xa a, ← hqw a a.isLt]; exact add_mem (hwint a a.isLt) (hwint _ (pv_lt T a a.isLt))
    | right a => rw [Ua a]; exact dbl _ (Uint a a.isLt)
  | right r =>
    apply dbl
    show S r ∈ Zs
    by_cases hr : r.val < KK T * KK T
    · have hi : r.val % KK T < KK T := Nat.mod_lt _ hK
      have := rowC r hr
      have : S r = b r - w (r.val % KK T) + U (r.val % KK T) := by simp only [hw]; linarith
      rw [this]; exact add_mem (sub_mem (int_mem_Zs _) (hwint _ hi)) (Uint _ hi)
    · have := rowL r hr
      have : S r = b r - ∑ a ∈ range (KK T), w a := by rw [sumw]; linarith
      rw [this]
      exact sub_mem (int_mem_Zs _) (AddSubgroup.sum_mem _ (fun a ha => hwint a (mem_range.mp ha)))
end FourBlockIP.Prop12.Aux
theorem solution (T : ℕ) (hT : 1 ≤ T) :
    let K := 2 * T + 1
    let A : Matrix (Fin (K * K + 1)) (Fin (K + K)) ℤ := fun r c =>
      if r.val < K * K then
        (if c.val < K then
          (if c.val ≤ r.val % K then (-1) ^ (r.val % K - c.val)
            else (-1) ^ (r.val % K + K - c.val))
        else if c.val = K + r.val % K then -1 else 0)
      else (if c.val < K then 1 else 0)
    let P : (Fin (K * K + 1) → ℤ) → Set (Fin (K + K + (K * K + 1)) → ℝ) := fun b =>
      {y | (∀ j, 0 ≤ y j) ∧ ∀ r, (∑ c, (A r c : ℝ) * y (Fin.castAdd (K * K + 1) c)) +
        y (Fin.natAdd (K + K) r) = b r}
    ∀ b : Fin (K * K + 1) → ℤ, ∀ y ∈ Set.extremePoints ℝ (P b), ∀ j, ∃ n : ℤ, y j = n / 2  := by
  intro K A P b y hy
  exact FourBlockIP.Prop12.Aux.half_main T b y hy
