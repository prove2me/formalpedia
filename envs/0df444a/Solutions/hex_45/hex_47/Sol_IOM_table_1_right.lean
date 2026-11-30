-- Prove2me | solution 1 for IOM.table_1_right
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T15:24:19.213177+00:00
-- url     : https://prove2.me/submissions/8796c48e-66c4-498a-b9a7-3c85ba272a3e

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace IOM.Alpha

def dd (v r c y : ℕ) : ℕ := ((y + r + c) % 2 ^ v) ^^^ y

theorem dd_succ (v r c y : ℕ) :
    dd (v + 1) r c y = 2 * dd v (r / 2) ((y % 2 + r % 2 + c) / 2) (y / 2) + (r % 2 + c) % 2 := by
  unfold dd
  have h1 : (y + r + c) / 2 = y / 2 + r / 2 + (y % 2 + r % 2 + c) / 2 := by omega
  have h2 : (y + r + c) % 2 ^ (v + 1) / 2 = (y / 2 + r / 2 + (y % 2 + r % 2 + c) / 2) % 2 ^ v := by
    rw [pow_succ', Nat.mod_mul_right_div_self, h1]
  have h3 : (y + r + c) % 2 ^ (v + 1) % 2 = (y + r + c) % 2 := by
    rw [pow_succ']; exact Nat.mod_mul_right_mod _ _ _
  set A := (y + r + c) % 2 ^ (v + 1) with hA
  have e : A ^^^ y = 2 * ((A ^^^ y) / 2) + (A ^^^ y) % 2 := by omega
  have h4 : (A ^^^ y) % 2 = (r % 2 + c) % 2 := by rw [Nat.xor_mod_two_eq]; omega
  rw [e, Nat.xor_div_two, h4, h2]
  


def T (v r c : ℕ) : Finset ℕ := (Finset.range (2 ^ v)).image (dd v r c)

theorem T_succ (v r c : ℕ) :
    T (v + 1) r c = (T v (r / 2) ((0 + r % 2 + c) / 2) ∪ T v (r / 2) ((1 + r % 2 + c) / 2)).image
      (fun e => 2 * e + (r % 2 + c) % 2) := by
  ext x
  simp only [T, Finset.mem_image, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨dd v (r / 2) ((y % 2 + r % 2 + c) / 2) (y / 2), ?_, (dd_succ v r c y).symm⟩
    have hy2 : y / 2 < 2 ^ v := by rw [pow_succ] at hy; omega
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · left; exact ⟨y / 2, hy2, by rw [h]⟩
    · right; exact ⟨y / 2, hy2, by rw [h]⟩
  · rintro ⟨e, (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩), rfl⟩
    · refine ⟨2 * y + 0, by rw [pow_succ]; omega, ?_⟩
      rw [dd_succ]; congr 3 <;> omega
    · refine ⟨2 * y + 1, by rw [pow_succ]; omega, ?_⟩
      rw [dd_succ]; congr 3 <;> omega

theorem T_mod_two (v r c e : ℕ) (hv : 1 ≤ v) (he : e ∈ T v r c) : e % 2 = (r + c) % 2 := by
  simp only [T, Finset.mem_image] at he
  obtain ⟨y, -, rfl⟩ := he
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  unfold dd
  have h3 : (y + r + c) % (2 * 2 ^ w) % 2 = (y + r + c) % 2 := Nat.mod_mul_right_mod _ _ _
  rw [Nat.xor_mod_two_eq, pow_succ']
  omega

theorem T_zero (r c : ℕ) : T 0 r c = {0} := by
  ext x; simp [T, dd, Nat.mod_one]

theorem card_T_succ (v r c : ℕ) (hc : c ≤ 1) :
    (T (v + 1) r c).card =
      if r % 2 = c then (T v (r / 2) c).card
      else if v = 0 then 1 else (T v (r / 2) 0).card + (T v (r / 2) 1).card := by
  rw [T_succ, Finset.card_image_of_injective _ (by intro a b h; simp only at h; omega)]
  by_cases h : r % 2 = c
  · rw [if_pos h]
    have h0 : (0 + r % 2 + c) / 2 = c := by omega
    have h1 : (1 + r % 2 + c) / 2 = c := by omega
    rw [h0, h1, Finset.union_self]
  · rw [if_neg h]
    have h0 : (0 + r % 2 + c) / 2 = 0 := by omega
    have h1 : (1 + r % 2 + c) / 2 = 1 := by omega
    rw [h0, h1]
    by_cases hv : v = 0
    · subst hv; simp [T_zero]
    · rw [if_neg hv]
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]
      intro e h0 h1
      have a := T_mod_two v (r / 2) 0 e (by omega) h0
      have b := T_mod_two v (r / 2) 1 e (by omega) h1
      omega

def stepB (b : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := if b = 0 then (s.1, s.1 + s.2) else (s.1 + s.2, s.2)

def st : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | 1, _ => (1, 1)
  | v + 2, r => stepB (r % 2) (st (v + 1) (r / 2))

theorem card_T (v : ℕ) : ∀ r, (T v r 0).card = (st v r).1 ∧ (T v r 1).card = (st v r).2 := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro r
    match v, ih with
    | 0, _ => simp [T_zero, st]
    | 1, _ =>
      have a := card_T_succ 0 r 0 (by omega)
      have b := card_T_succ 0 r 1 (by omega)
      simp only [T_zero, st] at a b ⊢
      constructor <;> split_ifs at a b <;> simp_all
    | v + 2, ih =>
      have ih' := ih (v + 1) (by omega) (r / 2)
      have a : (T (v + 2) r 0).card = _ := card_T_succ (v + 1) r 0 (by omega)
      have b : (T (v + 2) r 1).card = _ := card_T_succ (v + 1) r 1 (by omega)
      simp only [st, stepB]
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h] at a b ⊢ <;> omega



open IOM

theorem str_succ (v a : ℕ) : str (v + 1) a = str v (a / 2) ++ [a.testBit 0] := by
  unfold str
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append]
  congr 1
  · apply List.ofFn_inj.mpr
    funext i
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Nat.testBit_div_two]
    congr 1
    omega
  · simp

theorem length_str (v a : ℕ) : (str v a).length = v := by simp [str]

theorem int_append_singleton (Y : Bits) (b : Bool) : int (Y ++ [b]) = 2 * int Y + b.toNat := by
  simp [int]

theorem int_nil : int [] = 0 := rfl

theorem int_str (v a : ℕ) (h : a < 2 ^ v) : int (str v a) = a := by
  induction v generalizing a with
  | zero => simp [str, int_nil] at *; omega
  | succ v ih =>
    rw [str_succ, int_append_singleton, ih (a / 2) (by rw [pow_succ] at h; omega)]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h' | h' <;> simp [h'] <;> omega

theorem str_int (Y : Bits) : str Y.length (int Y) = Y := by
  induction Y using List.reverseRecOn with
  | nil => simp [str]
  | append_singleton Y b ih =>
    rw [List.length_append, List.length_singleton, str_succ, int_append_singleton]
    have : (2 * int Y + b.toNat) / 2 = int Y := by cases b <;> simp <;> omega
    rw [this, ih]
    congr 1
    rw [Nat.testBit_zero]
    cases b <;> simp [Nat.add_mod]

theorem int_lt (Y : Bits) : int Y < 2 ^ Y.length := by
  induction Y using List.reverseRecOn with
  | nil => simp [int_nil]
  | append_singleton Y b ih =>
    rw [List.length_append, List.length_singleton, int_append_singleton, pow_succ]
    cases b <;> simp <;> omega

theorem str_inj {v a b : ℕ} (ha : a < 2 ^ v) (hb : b < 2 ^ v) (h : str v a = str v b) : a = b := by
  rw [← int_str v a ha, ← int_str v b hb, h]

theorem str_xor (v a b : ℕ) : xorBits (str v a) (str v b) = str v (a ^^^ b) := by
  induction v generalizing a b with
  | zero => simp [str, xorBits]
  | succ v ih =>
    rw [str_succ, str_succ, str_succ]
    unfold xorBits at *
    rw [List.zipWith_append (by simp [length_str]), ih, Nat.xor_div_two]
    simp only [Nat.testBit_xor]
    rfl

theorem carrySetCard_eq (v r : ℕ) : carrySetCard v r = (T v r 0).card := by
  unfold carrySetCard
  have : {D : Bits | ∃ Y : Bits, Y.length = v ∧ D = xorBits (str v ((int Y + r) % 2 ^ v)) Y} =
      str v '' (↑(T v r 0) : Set ℕ) := by
    ext D
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, T, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      refine ⟨_, ⟨int Y, hY ▸ int_lt Y, rfl⟩, ?_⟩
      have := str_int Y
      rw [hY] at this
      have h2 : str v (dd v r 0 (int Y)) =
          xorBits (str v ((int Y + r) % 2 ^ v)) (str v (int Y)) := by rw [str_xor]; simp [dd]
      rw [h2, this]
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨str v y, length_str v y, ?_⟩
      rw [int_str v y hy, str_xor]
      simp [dd]
  rw [this, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro a ha b hb h
  simp only [Finset.mem_coe, T, Finset.mem_image, Finset.mem_range] at ha hb
  obtain ⟨y, hy, rfl⟩ := ha
  obtain ⟨y', hy', rfl⟩ := hb
  exact str_inj (Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) hy)
    (Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) hy') h

theorem alpha_eq (r : ℕ) : alpha r = (st 32 r).1 := by
  unfold alpha
  rw [carrySetCard_eq]; exact (card_T 32 r).1



theorem st_succ2 (v r : ℕ) : st (v + 2) r = stepB (r % 2) (st (v + 1) (r / 2)) := rfl

theorem st_bound (n : ℕ) : ∀ r, 1 ≤ (st (n + 1) r).1 ∧ 1 ≤ (st (n + 1) r).2 ∧
    (st (n + 1) r).1 ≤ Nat.fib (n + 2) ∧ (st (n + 1) r).2 ≤ Nat.fib (n + 2) ∧
    (st (n + 1) r).1 + (st (n + 1) r).2 ≤ Nat.fib (n + 3) := by
  induction n with
  | zero => intro r; simp [st, Nat.fib_add_two]
  | succ n ih =>
    intro r
    have h := ih (r / 2)
    have e1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have e2 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    have e3 : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
    rw [st_succ2]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> simp only [stepB, hr] <;> simp <;> omega

theorem alpha_le (r : ℕ) : alpha r ≤ 3524578 := by
  rw [alpha_eq]
  have h := (st_bound 31 r).2.2.1
  have h' : Nat.fib 33 = 3524578 := by decide +kernel
  simpa [h'] using h

theorem stepB_zero (s : ℕ × ℕ) : stepB 0 s = (s.1, s.1 + s.2) := by simp [stepB]
theorem stepB_one (s : ℕ × ℕ) : stepB 1 s = (s.1 + s.2, s.2) := by simp [stepB]



/-! ## Table 1 (right): bounds over `r ≤ H` -/

def g : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, s => s
  | j + 1, r, s => stepB (r % 2) (g j (r / 2) s)

theorem st_eq_g (j r : ℕ) : st (j + 1) r = g j r (1, 1) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih => rw [st_succ2, ih]; rfl

def bitN (r j : ℕ) : ℕ := (r / 2 ^ j) % 2

theorem g_top (j : ℕ) : ∀ r s, g (j + 1) r s = g j r (stepB (bitN r j) s) := by
  induction j with
  | zero => intro r s; simp [g, bitN]
  | succ j ih =>
    intro r s
    show stepB (r % 2) (g (j + 1) (r / 2) s) = stepB (r % 2) (g j (r / 2) (stepB (bitN r (j + 1)) s))
    rw [ih]
    congr 3
    simp [bitN, Nat.div_div_eq_div_mul, pow_succ']

theorem g_mod (j : ℕ) : ∀ r s, g j r s = g j (r % 2 ^ j) s := by
  induction j with
  | zero => intro r s; rfl
  | succ j ih =>
    intro r s
    show stepB (r % 2) (g j (r / 2) s) = stepB (r % 2 ^ (j + 1) % 2) (g j (r % 2 ^ (j + 1) / 2) s)
    have h1 : r % 2 ^ (j + 1) % 2 = r % 2 := by
      rw [pow_succ']; exact Nat.mod_mul_right_mod _ _ _
    have h2 : r % 2 ^ (j + 1) / 2 = r / 2 % 2 ^ j := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    rw [h1, h2, ← ih]

def freeB (j : ℕ) (s : ℕ × ℕ) : ℕ := Nat.fib (j + 1) * max s.1 s.2 + Nat.fib j * min s.1 s.2

theorem g_free (j : ℕ) : ∀ r (s : ℕ × ℕ) (a b : ℕ), s.1 ≤ a → s.2 ≤ a → s.1 + s.2 ≤ a + b →
    (g j r s).1 ≤ Nat.fib (j + 1) * a + Nat.fib j * b ∧
    (g j r s).2 ≤ Nat.fib (j + 1) * a + Nat.fib j * b ∧
    (g j r s).1 + (g j r s).2 ≤ Nat.fib (j + 2) * a + Nat.fib (j + 1) * b := by
  induction j with
  | zero => intro r s a b h1 h2 h3; simp [g]; omega
  | succ j ih =>
    intro r s a b h1 h2 h3
    obtain ⟨i1, i2, i3⟩ := ih (r / 2) s a b h1 h2 h3
    have e1 : Nat.fib (j + 1 + 1) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
    have e2 : Nat.fib (j + 1 + 2) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
    have e3 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
    show (stepB (r % 2) (g j (r / 2) s)).1 ≤ _ ∧ (stepB (r % 2) (g j (r / 2) s)).2 ≤ _ ∧
      (stepB (r % 2) (g j (r / 2) s)).1 + (stepB (r % 2) (g j (r / 2) s)).2 ≤ _
    generalize g j (r / 2) s = X at i1 i2 i3
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h]
    · rw [stepB_zero]; dsimp only
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · rw [stepB_one]; dsimp only
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith

def cb : ℕ → ℕ → ℕ × ℕ → ℕ
  | 0, _, s => s.1
  | j + 1, H, s =>
    if bitN H j = 0 then cb j H (stepB 0 s)
    else max (freeB j (stepB 0 s)) (cb j (H % 2 ^ j) (stepB 1 s))

theorem cb_sound (j : ℕ) : ∀ H r s, r ≤ H → H < 2 ^ j → (g j r s).1 ≤ cb j H s := by
  induction j with
  | zero => intro H r s _ _; simp [g, cb]
  | succ j ih =>
    intro H r s hrH hH
    have hr : r < 2 ^ (j + 1) := lt_of_le_of_lt hrH hH
    rw [g_top]
    have pj : 0 < 2 ^ j := by positivity
    have hr2 : r / 2 ^ j < 2 := by
      rw [Nat.div_lt_iff_lt_mul pj]; rw [pow_succ] at hr; omega
    have hH2 : H / 2 ^ j < 2 := by
      rw [Nat.div_lt_iff_lt_mul pj]; rw [pow_succ] at hH; omega
    unfold cb
    by_cases hb : bitN H j = 0
    · rw [if_pos hb]
      have : H < 2 ^ j := by
        unfold bitN at hb
        by_contra hc; push Not at hc
        have := (Nat.le_div_iff_mul_le pj).2 (by omega : 1 * 2 ^ j ≤ H)
        omega
      have hbr : bitN r j = 0 := by
        unfold bitN
        have : r / 2 ^ j = 0 := Nat.div_eq_of_lt (lt_of_le_of_lt hrH this)
        simp [this]
      rw [hbr]; exact ih H r _ hrH this
    · rw [if_neg hb]
      have hbH : H / 2 ^ j = 1 := by
        unfold bitN at hb; generalize H / 2 ^ j = q at hb hH2; omega
      by_cases hbr : bitN r j = 0
      · rw [hbr]
        have hrj : r < 2 ^ j := by
          unfold bitN at hbr
          by_contra hc; push Not at hc
          have := (Nat.le_div_iff_mul_le pj).2 (by omega : 1 * 2 ^ j ≤ r)
          omega
        refine le_trans ?_ (le_max_left _ _)
        have s0 := stepB (0 : ℕ) s
        have := (g_free j r (stepB 0 s) (max (stepB 0 s).1 (stepB 0 s).2)
          (min (stepB 0 s).1 (stepB 0 s).2) (le_max_left _ _) (le_max_right _ _)
          (by omega)).1
        exact this
      · have hbr1 : r / 2 ^ j = 1 := by
          unfold bitN at hbr; generalize r / 2 ^ j = q at hbr hr2; omega
        have hbr' : bitN r j = 1 := by unfold bitN; rw [hbr1]
        rw [hbr', g_mod j r]
        refine le_trans ?_ (le_max_right _ _)
        apply ih (H % 2 ^ j) (r % 2 ^ j)
        · have h1 := Nat.div_add_mod r (2 ^ j)
          have h2 := Nat.div_add_mod H (2 ^ j)
          rw [hbr1] at h1; rw [hbH] at h2; omega
        · exact Nat.mod_lt _ pj

theorem alpha_le_cb (H : ℕ) (hH : H < 2 ^ 31) (r : ℕ) (hr : r ≤ H) : alpha r ≤ cb 31 H (1, 1) := by
  rw [alpha_eq, show (32 : ℕ) = 31 + 1 from rfl, st_eq_g]
  exact cb_sound 31 H r _ hr hH



theorem beta_le (H B : ℕ) (hH : H < 2 ^ 31) (hB : cb 31 H (1, 1) ≤ B) (rmax : ℕ) (h : rmax ≤ H) :
    beta rmax ≤ B := by
  unfold beta
  refine Finset.sup_le fun r hr => ?_
  exact le_trans (alpha_le_cb H hH r (by have := Finset.mem_range.1 hr; omega)) hB

theorem beta_le_max (rmax : ℕ) : beta rmax ≤ 3524578 :=
  Finset.sup_le fun r _ => alpha_le r

theorem table_1_right_dev :
    ∀ row ∈ ([(0x00000001, 0x00000002, 5), (0x00000003, 0x00000004, 6), (0x00000005, 0x0000000a, 7),
        (0x0000000b, 0x00000024, 8), (0x00000025, 0x00000054, 9), (0x00000055, 0x0000012a, 10),
        (0x0000012b, 0x00000454, 11), (0x00000455, 0x00000954, 12), (0x00000955, 0x000024aa, 13),
        (0x000024ab, 0x00005554, 14), (0x00005555, 0x00012aaa, 15), (0x00012aab, 0x00049554, 16),
        (0x00049555, 0x000aaaaa, 17), (0x000aaaab, 0x00255554, 18), (0x00255555, 0x00955554, 19),
        (0x00955555, 0x02555554, 20), (0x02555555, 0x0a555554, 21), (0x0a555555, 0xffffffff, 22)] :
        List (ℕ × ℕ × ℕ)),
      ∀ rmax, row.1 ≤ rmax → rmax ≤ row.2.1 → beta rmax ≤ 2 ^ row.2.2 := by
  intro row hrow rmax h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact beta_le 2 (2 ^ 5) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 4 (2 ^ 6) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 10 (2 ^ 7) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 36 (2 ^ 8) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 84 (2 ^ 9) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 298 (2 ^ 10) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 1108 (2 ^ 11) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 2388 (2 ^ 12) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 9386 (2 ^ 13) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 21844 (2 ^ 14) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 76458 (2 ^ 15) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 300372 (2 ^ 16) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 699050 (2 ^ 17) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 2446676 (2 ^ 18) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 9786708 (2 ^ 19) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 39146836 (2 ^ 20) (by norm_num) (by decide +kernel) rmax h2
  · exact beta_le 173364564 (2 ^ 21) (by norm_num) (by decide +kernel) rmax h2
  · exact le_trans (beta_le_max rmax) (by norm_num)

end IOM.Alpha

open IOM in
theorem solution :
    ∀ row ∈ ([(0x00000001, 0x00000002, 5), (0x00000003, 0x00000004, 6), (0x00000005, 0x0000000a, 7),
        (0x0000000b, 0x00000024, 8), (0x00000025, 0x00000054, 9), (0x00000055, 0x0000012a, 10),
        (0x0000012b, 0x00000454, 11), (0x00000455, 0x00000954, 12), (0x00000955, 0x000024aa, 13),
        (0x000024ab, 0x00005554, 14), (0x00005555, 0x00012aaa, 15), (0x00012aab, 0x00049554, 16),
        (0x00049555, 0x000aaaaa, 17), (0x000aaaab, 0x00255554, 18), (0x00255555, 0x00955554, 19),
        (0x00955555, 0x02555554, 20), (0x02555555, 0x0a555554, 21), (0x0a555555, 0xffffffff, 22)] :
        List (ℕ × ℕ × ℕ)),
      ∀ rmax, row.1 ≤ rmax → rmax ≤ row.2.1 → beta rmax ≤ 2 ^ row.2.2 :=
  IOM.Alpha.table_1_right_dev
