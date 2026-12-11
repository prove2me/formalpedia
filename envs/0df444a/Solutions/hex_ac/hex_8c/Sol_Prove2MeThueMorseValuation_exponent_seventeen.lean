-- Prove2me | solution 1 for Prove2MeThueMorseValuation.exponent_seventeen
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T15:44:10.620195+00:00
-- url     : https://prove2.me/submissions/8697aa0c-03db-41cb-a14d-416c910b8f71

import Mathlib
import Definitions.hex_9f.hex_50.Def_Prove2MeThueMorseValuation

open Prove2MeThueMorseValuation

def tmF : ℕ → ℕ → ℤ
  | 0, _ => 1
  | f+1, n => if n = 0 then 1 else (if n % 2 = 1 then -1 else 1) * tmF f (n/2)


def nDot : List Bool → List ℕ → ℕ → ℕ
  | s :: ss, y :: ys, acc => nDot ss ys (Nat.mod (if s then Nat.add acc y else Nat.add acc (Nat.sub 1048576 y)) 1048576)
  | _, _, acc => acc

def nConv (a : List Bool) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: bs, r => nDot a (x :: r) 0 :: nConv a bs (x :: r)

def tsB : List Bool := [true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,true,false,true,false,false,true,false,true,true,false,true,false,false,true,true]

def nRows : ℕ → List ℕ
  | 0 => 1 :: List.replicate 504 0
  | m+1 => nConv tsB (nRows m) []

def sgnZ (b : Bool) : ZMod 1048576 := if b then 1 else -1

lemma tmF_eq : ∀ f n, n < 2^f → tmF f n = thueSign n := by
  intro f
  induction f with
  | zero => intro n hn; interval_cases n; simp [tmF, thueSign]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [tmF, thueSign]
    · have hd : Nat.digits 2 n = n % 2 :: Nat.digits 2 (n/2) :=
        Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0)
      have h2 : n / 2 < 2^f := by rw [pow_succ] at hn; omega
      rw [tmF, if_neg h0, ih _ h2]
      simp only [thueSign, hd, List.sum_cons, pow_add]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]


lemma tm_nmod (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma nDot_eq : ∀ (l : List ℕ) (a : List Bool) (acc : ℕ), l.length ≤ a.length →
    (∀ y ∈ l, y ≤ 1048576) →
    ((nDot a l acc : ℕ) : ZMod 1048576) =
      (acc : ZMod 1048576) + ∑ j ∈ Finset.range l.length, sgnZ (a.getD j true) * ((l.getD j 0 : ℕ) : ZMod 1048576) := by
  intro l
  induction l with
  | nil => intro a acc _ _; cases a <;> simp [nDot]
  | cons y ys ih =>
    intro a acc hl hy
    cases a with
    | nil => simp at hl
    | cons s ss =>
      simp only [List.length_cons] at hl
      rw [nDot, ih ss _ (by omega) (fun z hz => hy z (List.mem_cons_of_mem _ hz)),
        List.length_cons, Finset.sum_range_succ']
      have hyM : y ≤ 1048576 := hy y List.mem_cons_self
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      cases s
      · simp only [Bool.false_eq_true, if_false, Nat.add_eq, Nat.sub_eq, tm_nmod, ZMod.natCast_mod,
          Nat.cast_add, Nat.cast_sub hyM, sgnZ]
        have h0 : ((1048576 : ℕ) : ZMod 1048576) = 0 := ZMod.natCast_self _
        rw [h0]; simp; ring
      · simp only [if_true, Nat.add_eq, tm_nmod, ZMod.natCast_mod, Nat.cast_add, sgnZ]
        ring

lemma nDot_le : ∀ (l : List ℕ) (a : List Bool) (acc : ℕ), acc ≤ 1048576 → nDot a l acc ≤ 1048576 := by
  intro l
  induction l with
  | nil => intro a acc h; cases a <;> simp [nDot, h]
  | cons y ys ih =>
    intro a acc h
    cases a with
    | nil => simp [nDot, h]
    | cons s ss =>
      rw [nDot]; apply ih
      exact le_of_lt (Nat.mod_lt _ (by norm_num))

lemma nConv_len (a : List Bool) : ∀ (bs r : List ℕ), (nConv a bs r).length = bs.length := by
  intro bs; induction bs with
  | nil => intro r; simp [nConv]
  | cons x bs ih => intro r; simp [nConv, ih]

lemma nConv_le (a : List Bool) : ∀ (bs r : List ℕ), ∀ y ∈ nConv a bs r, y ≤ 1048576 := by
  intro bs; induction bs with
  | nil => intro r y hy; simp [nConv] at hy
  | cons x bs ih =>
    intro r y hy
    rw [nConv, List.mem_cons] at hy
    rcases hy with h | h
    · rw [h]; exact nDot_le _ _ _ (by norm_num)
    · exact ih _ y h

lemma nConv_getD (a : List Bool) : ∀ (bs r : List ℕ) (n : ℕ), n < bs.length →
    (nConv a bs r).getD n 0 = nDot a ((bs.take (n+1)).reverse ++ r) 0 := by
  intro bs; induction bs with
  | nil => intro r n hn; simp at hn
  | cons x bs ih =>
    intro r n hn
    cases n with
    | zero => simp [nConv]
    | succ k =>
      simp only [List.length_cons] at hn
      rw [nConv, List.getD_cons_succ, ih _ _ (by omega)]
      simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]

lemma nRows_len : ∀ m, (nRows m).length = 505 := by
  intro m; induction m with
  | zero => rw [nRows]; simp only [List.length_cons, List.length_replicate]
  | succ m ih => rw [nRows, nConv_len, ih]

lemma nRows_le : ∀ m, ∀ y ∈ nRows m, y ≤ 1048576 := by
  intro m; cases m with
  | zero =>
    intro y hy; rw [nRows, List.mem_cons] at hy
    rcases hy with h | h
    · omega
    · rw [List.eq_of_mem_replicate h]; norm_num
  | succ m => intro y hy; rw [nRows] at hy; exact nConv_le _ _ _ y hy

lemma nRev (l : List ℕ) (n j : ℕ) (hn : n < l.length) (hj : j ≤ n) :
    ((l.take (n+1)).reverse).getD j 0 = l.getD (n-j) 0 := by
  have hlen : (l.take (n+1)).length = n+1 := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by omega), hlen, List.getElem?_take]
  rw [if_pos (by omega), show n + 1 - 1 - j = n - j by omega]

lemma tsB_len : tsB.length = 505 := by decide +kernel

set_option maxRecDepth 10000 in
lemma tsB_tmF : ∀ j < 505, (if tsB.getD j true then (1:ℤ) else -1) = tmF 10 j := by decide +kernel

lemma tsB_get (j : ℕ) (hj : j < 505) : sgnZ (tsB.getD j true) = ((thueSign j : ℤ) : ZMod 1048576) := by
  rw [← tmF_eq 10 j (by norm_num; omega), ← tsB_tmF j hj, sgnZ]
  split_ifs <;> simp

lemma nRows_eq : ∀ m n, n < 505 → ((nRows m).getD n 0 : ZMod 1048576) = ((coefficient m n : ℤ) : ZMod 1048576) := by
  intro m; induction m with
  | zero =>
    intro n hn
    cases n with
    | zero => rw [nRows, coefficient]; simp only [List.getD_cons_zero, ↓reduceIte, Nat.cast_one, Int.cast_one]
    | succ k =>
      rw [nRows, coefficient, List.getD_cons_succ, List.getD_eq_getElem?_getD,
        List.getElem?_replicate]
      split_ifs <;> simp_all
  | succ m ih =>
    intro n hn
    rw [nRows, nConv_getD _ _ _ _ (by rw [nRows_len]; exact hn), List.append_nil]
    have hlen : ((nRows m).take (n+1)).reverse.length = n+1 := by
      simp [nRows_len]; omega
    rw [nDot_eq _ _ _ (by rw [hlen, tsB_len]; omega)
      (fun y hy => nRows_le m y (List.mem_of_mem_take (List.mem_reverse.mp hy))), hlen, coefficient]
    push_cast
    rw [zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [tsB_get j (by omega), nRev _ _ _ (by rw [nRows_len]; exact hn) (by omega),
      ih _ (by omega)]


def nDot2 : List ℕ → List ℕ → ℕ → ℕ
  | x :: xs, y :: ys, acc => nDot2 xs ys (Nat.mod (Nat.add acc (Nat.mul x y)) 1048576)
  | _, _, acc => acc

def nMul (a : List ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: bs, r => nDot2 a (x :: r) 0 :: nMul a bs (x :: r)

def tsN : List ℕ := tsB.map (fun b => if b then 1 else 1048575)

def L2 : List ℕ := nMul tsN tsN []
def L4 : List ℕ := nMul L2 L2 []
def L8 : List ℕ := nMul L4 L4 []
def L16 : List ℕ := nMul L8 L8 []

lemma nDot2_eq : ∀ (l a : List ℕ) (acc : ℕ), l.length ≤ a.length →
    ((nDot2 a l acc : ℕ) : ZMod 1048576) =
      (acc : ZMod 1048576) + ∑ j ∈ Finset.range l.length, ((a.getD j 0 : ℕ) : ZMod 1048576) * ((l.getD j 0 : ℕ) : ZMod 1048576) := by
  intro l
  induction l with
  | nil => intro a acc _; cases a <;> simp [nDot2]
  | cons y ys ih =>
    intro a acc hl
    cases a with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons] at hl
      rw [nDot2, ih xs _ (by omega), List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq, Nat.mul_eq, tm_nmod,
        ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
      ring

lemma nMul_len (a : List ℕ) : ∀ (bs r : List ℕ), (nMul a bs r).length = bs.length := by
  intro bs; induction bs with
  | nil => intro r; simp [nMul]
  | cons x bs ih => intro r; simp [nMul, ih]

lemma nMul_getD (a : List ℕ) : ∀ (bs r : List ℕ) (n : ℕ), n < bs.length →
    (nMul a bs r).getD n 0 = nDot2 a ((bs.take (n+1)).reverse ++ r) 0 := by
  intro bs; induction bs with
  | nil => intro r n hn; simp at hn
  | cons x bs ih =>
    intro r n hn
    cases n with
    | zero => simp [nMul]
    | succ k =>
      simp only [List.length_cons] at hn
      rw [nMul, List.getD_cons_succ, ih _ _ (by omega)]
      simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]

noncomputable def Tps : PowerSeries (ZMod 1048576) := PowerSeries.mk (fun j => ((thueSign j : ℤ) : ZMod 1048576))

/-- a list represents a power series up to degree 504 -/
def TMRep (l : List ℕ) (A : PowerSeries (ZMod 1048576)) : Prop :=
  l.length = 505 ∧ ∀ n < 505, ((l.getD n 0 : ℕ) : ZMod 1048576) = PowerSeries.coeff n A

lemma rep_dot (a b : List ℕ) (A B : PowerSeries (ZMod 1048576)) (ha : TMRep a A) (hb : TMRep b B)
    (n : ℕ) (hn : n < 505) :
    ((nDot2 a ((b.take (n+1)).reverse) 0 : ℕ) : ZMod 1048576) = PowerSeries.coeff n (A * B) := by
  have hlen : (b.take (n+1)).reverse.length = n+1 := by simp [hb.1]; omega
  rw [nDot2_eq _ _ _ (by rw [hlen, ha.1]; omega), hlen, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Nat.cast_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [nRev _ _ _ (by rw [hb.1]; exact hn) (by omega), ha.2 j (by omega), hb.2 _ (by omega)]

lemma rep_mul (a b : List ℕ) (A B : PowerSeries (ZMod 1048576)) (ha : TMRep a A) (hb : TMRep b B) :
    TMRep (nMul a b []) (A * B) := by
  refine ⟨by rw [nMul_len, hb.1], fun n hn => ?_⟩
  rw [nMul_getD _ _ _ _ (by rw [hb.1]; exact hn), List.append_nil]
  exact rep_dot a b A B ha hb n hn

lemma rep_ts : TMRep tsN Tps := by
  refine ⟨by rw [tsN, List.length_map, tsB_len], fun n hn => ?_⟩
  rw [Tps, PowerSeries.coeff_mk, ← tsB_get n hn, tsN, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getD_eq_getElem?_getD]
  have : n < tsB.length := by rw [tsB_len]; exact hn
  rw [List.getElem?_eq_getElem this]
  simp only [Option.map_some, Option.getD_some, sgnZ]
  split_ifs
  · simp
  · rw [show ((1048575 : ℕ) : ZMod 1048576) = -1 from by decide]

lemma coef_ps : ∀ m n, ((coefficient m n : ℤ) : ZMod 1048576) = PowerSeries.coeff n (Tps ^ m) := by
  intro m; induction m with
  | zero =>
    intro n
    rw [coefficient, pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    intro n
    rw [coefficient, pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, Tps, PowerSeries.coeff_mk]

lemma rep16 : TMRep L16 (Tps ^ 16) := by
  have h2 : TMRep L2 (Tps^2) := by rw [pow_two]; exact rep_mul _ _ _ _ rep_ts rep_ts
  have h4 : TMRep L4 (Tps^4) := by rw [show 4 = 2 + 2 by rfl, pow_add]; exact rep_mul _ _ _ _ h2 h2
  have h8 : TMRep L8 (Tps^8) := by rw [show 8 = 4 + 4 by rfl, pow_add]; exact rep_mul _ _ _ _ h4 h4
  rw [show 16 = 8 + 8 by rfl, pow_add]; exact rep_mul _ _ _ _ h8 h8

set_option maxHeartbeats 0 in
lemma sq_val : nDot2 tsN ((L16.take 504).reverse) 0 = 786432 ∧
    nDot2 tsN ((L16.take 505).reverse) 0 = 524288 := by decide +kernel

lemma coef17 (n : ℕ) (hn : n < 505) :
    ((coefficient 17 n : ℤ) : ZMod 1048576) = ((nDot2 tsN ((L16.take (n+1)).reverse) 0 : ℕ) : ZMod 1048576) := by
  rw [coef_ps, rep_dot tsN L16 Tps (Tps^16) rep_ts rep16 n hn, pow_succ']

lemma tm_val_of (x : ℤ) (c k : ℕ) (hx : ((x : ℤ) : ZMod 1048576) = ((c : ℕ) : ZMod 1048576))
    (hk : k + 1 ≤ 20) (hc1 : 2^k ∣ c) (hc2 : ¬ 2^(k+1) ∣ c) : valuation x = k := by
  have hd : (1048576 : ℤ) ∣ x - c := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - c) 1048576).mp (by push_cast; rw [hx]; simp)
    exact_mod_cast this
  obtain ⟨t, ht⟩ := hd
  have hM : (2:ℤ)^(k+1) ∣ 1048576 := by
    have : (2:ℤ)^(k+1) ∣ 2^20 := pow_dvd_pow 2 hk
    simpa using this
  have hxe : x = c + 1048576 * t := by linarith
  have h1 : (2:ℤ)^k ∣ x := by
    rw [hxe]; refine dvd_add (by exact_mod_cast hc1) (dvd_mul_of_dvd_left ((pow_dvd_pow 2 (by omega)).trans hM) _)
  have h2 : ¬ (2:ℤ)^(k+1) ∣ x := by
    intro h; apply hc2
    have : (2:ℤ)^(k+1) ∣ (c:ℤ) := by
      have := dvd_sub h (dvd_mul_of_dvd_left hM t); rw [hxe] at this; simpa using this
    exact_mod_cast this
  have h1' : 2^k ∣ x.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h1; simpa [Int.natAbs_pow] using this
  have h2' : ¬ 2^(k+1) ∣ x.natAbs := by
    intro h; apply h2; rw [← Int.natAbs_dvd_natAbs]; simpa [Int.natAbs_pow] using h
  have hne : x.natAbs ≠ 0 := by intro h; rw [h] at h2'; exact h2' (dvd_zero _)
  have p2 : Nat.Prime 2 := Nat.prime_two
  rw [valuation]
  have a1 := (p2.pow_dvd_iff_le_factorization hne).mp h1'
  have a2 : ¬ (k+1 ≤ x.natAbs.factorization 2) := fun h => h2' ((p2.pow_dvd_iff_le_factorization hne).mpr h)
  omega

theorem solution : valuation (coefficient 17 503)=18 ∧ valuation (coefficient 17 504)=19 := by
  constructor
  · apply tm_val_of _ 786432 18 _ (by norm_num) (by norm_num) (by norm_num)
    rw [coef17 503 (by norm_num), sq_val.1]
  · apply tm_val_of _ 524288 19 _ (by norm_num) (by norm_num) (by norm_num)
    rw [coef17 504 (by norm_num), sq_val.2]
