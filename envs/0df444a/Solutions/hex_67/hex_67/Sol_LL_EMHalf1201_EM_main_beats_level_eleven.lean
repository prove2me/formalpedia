-- Prove2me | solution 1 for LL_EMHalf1201.EM_main_beats_level_eleven
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T13:21:07.806272+00:00
-- url     : https://prove2.me/submissions/2a9a8fd0-faaf-4eba-a8e6-6d7d07e59b26

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace EMHalfEngine

open Complex

/-! ### Section 1: Exact Integer Interval Arithmetic (`D = 2^20 = 1048576`) -/

def D : ℕ := 1048576

lemma D_pos_real : (0 : ℝ) < (D : ℝ) := by norm_num [D]

lemma D_ne_zero_real : (D : ℝ) ≠ 0 := ne_of_gt D_pos_real

structure Iv where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

structure Iv.Mem (I : Iv) (x : ℝ) : Prop where
  lo_le : (I.lo : ℝ) / (D : ℝ) ≤ x
  le_hi : x ≤ (I.hi : ℝ) / (D : ℝ)

def forceInt {α : Type*} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | Int.ofNat n => if n == 0 then k (Int.ofNat 0) else k (Int.ofNat n)
  | Int.negSucc n => if n == 0 then k (Int.negSucc 0) else k (Int.negSucc n)

lemma forceInt_eq {α : Type*} (x : ℤ) (k : ℤ → α) : forceInt x k = k x := by
  cases x with
  | ofNat n => by_cases h : n = 0 <;> simp [forceInt, h]
  | negSucc n => by_cases h : n = 0 <;> simp [forceInt, h]

def forceIv {α : Type*} (I : Iv) (k : Iv → α) : α :=
  match I with
  | ⟨a, b⟩ => forceInt a fun a' => forceInt b fun b' => k ⟨a', b'⟩

lemma forceIv_eq {α : Type*} (I : Iv) (k : Iv → α) : forceIv I k = k I := by
  cases I; simp [forceIv, forceInt_eq]

def intDivNat (x : ℤ) (d : ℕ) : ℤ :=
  match x with
  | Int.ofNat n => Int.ofNat (n / d)
  | Int.negSucc n => Int.negSucc (n / d)

lemma intDivNat_eq (x : ℤ) {d : ℕ} (hd : 0 < d) : intDivNat x d = x / (d : ℤ) := by
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    cases d with
    | zero => omega
    | succ k => rfl

lemma intDivNat_eq_of_pos {d : ℕ} (hd : 0 < d) (x : ℤ) : intDivNat x d = x / (d : ℤ) :=
  intDivNat_eq x hd

lemma intDivNat_D (x : ℤ) : intDivNat x D = x / (D : ℤ) :=
  intDivNat_eq x (by norm_num [D])

lemma intDivNat_two (x : ℤ) : intDivNat x 2 = x / 2 :=
  intDivNat_eq x (by norm_num)

def iLe (a b : ℤ) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

lemma iLe_eq (a b : ℤ) : iLe a b = decide (a ≤ b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change Nat.ble m n = decide (Int.ofNat m ≤ Int.ofNat n)
      by_cases h : m ≤ n
      · rw [Nat.ble_eq.mpr h]; simp; exact h
      · have hf : Nat.ble m n = false := by
          cases hb : Nat.ble m n; rfl; exact absurd (Nat.ble_eq.mp hb) h
        rw [hf]; simp; omega
    | negSucc n => simp [iLe]; omega
  | negSucc m =>
    cases b with
    | ofNat n => simp [iLe]; omega
    | negSucc n =>
      change Nat.ble n m = decide (Int.negSucc m ≤ Int.negSucc n)
      by_cases h : n ≤ m
      · rw [Nat.ble_eq.mpr h]
        have hi : Int.negSucc m ≤ Int.negSucc n := by omega
        simp [hi]
      · have hf : Nat.ble n m = false := by
          cases hb : Nat.ble n m; rfl; exact absurd (Nat.ble_eq.mp hb) h
        have hi : ¬ (Int.negSucc m ≤ Int.negSucc n) := by omega
        rw [hf]; simp [hi]

def iMin (a b : ℤ) : ℤ := if iLe a b then a else b
def iMax (a b : ℤ) : ℤ := if iLe a b then b else a

lemma iMin_eq_min (a b : ℤ) : iMin a b = min a b := by
  rw [iMin, iLe_eq]; by_cases h : a ≤ b
  · simp [h]
  · simp [h, min_eq_right (le_of_not_ge h)]

lemma iMax_eq_max (a b : ℤ) : iMax a b = max a b := by
  rw [iMax, iLe_eq]; by_cases h : a ≤ b
  · simp [h]
  · simp [h, max_eq_left (le_of_not_ge h)]

def Iv.pt (k : ℤ) : Iv := ⟨k, k⟩
def Iv.add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def Iv.sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo⟩
def Iv.neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩
def Iv.pad (I : Iv) (e : ℤ) : Iv := ⟨I.lo - e, I.hi + e⟩

def Iv.mul (I J : Iv) : Iv :=
  forceIv I fun ⟨a0, a1⟩ =>
  forceIv J fun ⟨b0, b1⟩ =>
  forceInt (a0 * b0) fun p1 =>
  forceInt (a0 * b1) fun p2 =>
  forceInt (a1 * b0) fun p3 =>
  forceInt (a1 * b1) fun p4 =>
  ⟨intDivNat (iMin (iMin p1 p2) (iMin p3 p4)) D, intDivNat (iMax (iMax p1 p2) (iMax p3 p4)) D + 1⟩

lemma Iv.mul_eq (I J : Iv) :
    I.mul J = ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) / (D : ℤ),
               max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) / (D : ℤ) + 1⟩ := by
  cases I; cases J
  simp only [Iv.mul, forceIv_eq, forceInt_eq, intDivNat_D, iMin_eq_min, iMax_eq_max]

def Iv.divNat (I : Iv) (n : ℕ) : Iv :=
  ⟨intDivNat I.lo n, intDivNat I.hi n + 1⟩

def Iv.absUb (I : Iv) : ℤ := iMax (-I.lo) I.hi

lemma int_ediv_bounds (k : ℤ) {n : ℕ} (hn : 0 < n) :
    ((k / (n : ℤ) : ℤ) : ℝ) * (n : ℝ) ≤ (k : ℝ) ∧
    (k : ℝ) ≤ ((k / (n : ℤ) + 1 : ℤ) : ℝ) * (n : ℝ) := by
  have h1 : (k / (n : ℤ)) * (n : ℤ) ≤ k := by
    have hmod : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
    have hdiv : (n : ℤ) * (k / (n : ℤ)) + k % (n : ℤ) = k := Int.mul_ediv_add_emod k (n : ℤ)
    linarith
  have h2 : k ≤ (k / (n : ℤ) + 1) * (n : ℤ) := by
    have hmod : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (by omega)
    have hdiv : (n : ℤ) * (k / (n : ℤ)) + k % (n : ℤ) = k := Int.mul_ediv_add_emod k (n : ℤ)
    linarith
  constructor <;> exact_mod_cast (by assumption)

lemma Iv.pt_mem (k : ℤ) : (Iv.pt k).Mem ((k : ℝ) / (D : ℝ)) := ⟨le_rfl, le_rfl⟩

lemma Iv.zero_mem : (Iv.pt 0).Mem 0 := ⟨by simp [Iv.pt], by simp [Iv.pt]⟩

lemma Iv.one_mem : (Iv.pt D).Mem 1 := by
  have h : (((D : ℤ) : ℝ) / (D : ℝ)) = 1 := by
    rw [Int.cast_natCast, div_self D_ne_zero_real]
  exact ⟨by simp only [Iv.pt, h, le_refl], by simp only [Iv.pt, h, le_refl]⟩

lemma Iv.half_mem : (Iv.pt (D / 2 : ℕ)).Mem (1 / 2 : ℝ) :=
  ⟨by norm_num [Iv.pt, D], by norm_num [Iv.pt, D]⟩

lemma Iv.Mem.add_mem {x y : ℝ} {I J : Iv} (hx : I.Mem x) (hy : J.Mem y) :
    (I.add J).Mem (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [Iv.add, Int.cast_add, add_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma Iv.Mem.sub_mem {x y : ℝ} {I J : Iv} (hx : I.Mem x) (hy : J.Mem y) :
    (I.sub J).Mem (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [Iv.sub, Int.cast_sub, sub_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma Iv.Mem.neg_mem {x : ℝ} {I : Iv} (hx : I.Mem x) : (I.neg).Mem (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [Iv.neg, Int.cast_neg, neg_div] <;> linarith [hx.1, hx.2]

lemma Iv.Mem.pad_mem {x y : ℝ} {I : Iv} {e : ℤ} (hx : I.Mem x)
    (hxy : |y - x| ≤ (e : ℝ) / (D : ℝ)) : (I.pad e).Mem y := by
  have hab := abs_le.mp hxy
  refine ⟨?_, ?_⟩ <;> simp only [Iv.pad, Int.cast_sub, Int.cast_add, sub_div, add_div] <;>
    linarith [hx.1, hx.2, hab.1, hab.2]

lemma mul_bounds_of_mem {a0 a1 b0 b1 x y : ℝ}
    (hx0 : a0 ≤ x) (hx1 : x ≤ a1) (hy0 : b0 ≤ y) (hy1 : y ≤ b1) :
    min (min (a0 * b0) (a0 * b1)) (min (a1 * b0) (a1 * b1)) ≤ x * y ∧
    x * y ≤ max (max (a0 * b0) (a0 * b1)) (max (a1 * b0) (a1 * b1)) := by
  constructor
  · rcases le_total 0 y with hy | hy
    · have h1 : a0 * y ≤ x * y := mul_le_mul_of_nonneg_right hx0 hy
      rcases le_total 0 a0 with ha | ha
      · have h2 : a0 * b0 ≤ a0 * y := mul_le_mul_of_nonneg_left hy0 ha
        exact le_trans (min_le_of_left_le (min_le_left _ _)) (le_trans h2 h1)
      · have h2 : a0 * b1 ≤ a0 * y := mul_le_mul_of_nonpos_left hy1 ha
        exact le_trans (min_le_of_left_le (min_le_right _ _)) (le_trans h2 h1)
    · have h1 : a1 * y ≤ x * y := mul_le_mul_of_nonpos_right hx1 hy
      rcases le_total 0 a1 with ha | ha
      · have h2 : a1 * b0 ≤ a1 * y := mul_le_mul_of_nonneg_left hy0 ha
        exact le_trans (min_le_of_right_le (min_le_left _ _)) (le_trans h2 h1)
      · have h2 : a1 * b1 ≤ a1 * y := mul_le_mul_of_nonpos_left hy1 ha
        exact le_trans (min_le_of_right_le (min_le_right _ _)) (le_trans h2 h1)
  · rcases le_total 0 y with hy | hy
    · have h1 : x * y ≤ a1 * y := mul_le_mul_of_nonneg_right hx1 hy
      rcases le_total 0 a1 with ha | ha
      · have h2 : a1 * y ≤ a1 * b1 := mul_le_mul_of_nonneg_left hy1 ha
        exact le_trans (le_trans h1 h2) (le_max_of_le_right (le_max_right _ _))
      · have h2 : a1 * y ≤ a1 * b0 := mul_le_mul_of_nonpos_left hy0 ha
        exact le_trans (le_trans h1 h2) (le_max_of_le_right (le_max_left _ _))
    · have h1 : x * y ≤ a0 * y := mul_le_mul_of_nonpos_right hx0 hy
      rcases le_total 0 a0 with ha | ha
      · have h2 : a0 * y ≤ a0 * b1 := mul_le_mul_of_nonneg_left hy1 ha
        exact le_trans (le_trans h1 h2) (le_max_of_le_left (le_max_right _ _))
      · have h2 : a0 * y ≤ a0 * b0 := mul_le_mul_of_nonpos_left hy0 ha
        exact le_trans (le_trans h1 h2) (le_max_of_le_left (le_max_left _ _))

lemma Iv.Mem.mul_mem {x y : ℝ} {I J : Iv} (hx : I.Mem x) (hy : J.Mem y) :
    (I.mul J).Mem (x * y) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  have hx' : (I.lo : ℝ) ≤ x * D ∧ x * D ≤ (I.hi : ℝ) :=
    ⟨(div_le_iff₀ hD).mp hx.1, (le_div_iff₀ hD).mp hx.2⟩
  have hy' : (J.lo : ℝ) ≤ y * D ∧ y * D ≤ (J.hi : ℝ) :=
    ⟨(div_le_iff₀ hD).mp hy.1, (le_div_iff₀ hD).mp hy.2⟩
  have hmb := mul_bounds_of_mem hx'.1 hx'.2 hy'.1 hy'.2
  set p1 := I.lo * J.lo
  set p2 := I.lo * J.hi
  set p3 := I.hi * J.lo
  set p4 := I.hi * J.hi
  set mn := min (min p1 p2) (min p3 p4)
  set mx := max (max p1 p2) (max p3 p4)
  have hmn : (mn : ℝ) ≤ (x * D) * (y * D) := by
    simpa only [mn, p1, p2, p3, p4, Int.cast_min, Int.cast_mul] using hmb.1
  have hmx : (x * D) * (y * D) ≤ (mx : ℝ) := by
    simpa only [mx, p1, p2, p3, p4, Int.cast_max, Int.cast_mul] using hmb.2
  have hdiv_mn := (int_ediv_bounds mn (by norm_num [D] : 0 < D)).1
  have hdiv_mx := (int_ediv_bounds mx (by norm_num [D] : 0 < D)).2
  rw [Iv.mul_eq]
  refine ⟨?_, ?_⟩
  · change ((mn / (D : ℤ) : ℤ) : ℝ) / (D : ℝ) ≤ x * y
    rw [div_le_iff₀ hD]
    have : ((mn / (D : ℤ) : ℤ) : ℝ) * (D : ℝ) ≤ (x * y) * ((D : ℝ) * (D : ℝ)) := by linarith
    nlinarith
  · change x * y ≤ ((mx / (D : ℤ) + 1 : ℤ) : ℝ) / (D : ℝ)
    rw [le_div_iff₀ hD]
    have : (x * y) * ((D : ℝ) * (D : ℝ)) ≤ ((mx / (D : ℤ) + 1 : ℤ) : ℝ) * (D : ℝ) := by linarith
    nlinarith

lemma Iv.Mem.divNat_mem {x : ℝ} {I : Iv} {n : ℕ} (hn : 0 < n) (hx : I.Mem x) :
    (I.divNat n).Mem (x / (n : ℝ)) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlo := (int_ediv_bounds I.lo hn).1
  have hhi := (int_ediv_bounds I.hi hn).2
  refine ⟨?_, ?_⟩
  · change ((intDivNat I.lo n : ℤ) : ℝ) / (D : ℝ) ≤ x / (n : ℝ)
    rw [intDivNat_eq I.lo hn, div_le_div_iff₀ hD hnR]
    have : (I.lo : ℝ) ≤ x * (D : ℝ) := (div_le_iff₀ hD).mp hx.1
    linarith
  · change x / (n : ℝ) ≤ ((intDivNat I.hi n + 1 : ℤ) : ℝ) / (D : ℝ)
    rw [intDivNat_eq I.hi hn, div_le_div_iff₀ hnR hD]
    have : x * (D : ℝ) ≤ (I.hi : ℝ) := (le_div_iff₀ hD).mp hx.2
    linarith

lemma Iv.Mem.abs_le_absUb {x : ℝ} {I : Iv} (hx : I.Mem x) :
    |x| ≤ (I.absUb : ℝ) / (D : ℝ) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  rw [abs_le]
  have habs : I.absUb = max (-I.lo) I.hi := iMax_eq_max (-I.lo) I.hi
  have h1 : (-I.lo : ℤ) ≤ I.absUb := habs ▸ le_max_left _ _
  have h2 : I.hi ≤ I.absUb := habs ▸ le_max_right _ _
  have h1R : -(I.lo : ℝ) ≤ (I.absUb : ℝ) := by exact_mod_cast h1
  have h2R : (I.hi : ℝ) ≤ (I.absUb : ℝ) := by exact_mod_cast h2
  constructor
  · have : -((I.absUb : ℝ) / (D : ℝ)) ≤ (I.lo : ℝ) / (D : ℝ) := by
      rw [← neg_div, div_le_div_iff_of_pos_right hD]; linarith
    linarith [hx.1]
  · have : (I.hi : ℝ) / (D : ℝ) ≤ (I.absUb : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_right h2R hD.le
    linarith [hx.2]

lemma Iv.mul_ub_nonneg {a b : ℝ} {ka kb : ℤ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ (ka : ℝ) / (D : ℝ)) (hb : b ≤ (kb : ℝ) / (D : ℝ)) :
    a * b ≤ (((Iv.pt ka).mul (Iv.pt kb)).hi : ℝ) / (D : ℝ) := by
  have h1 : a * b ≤ ((ka : ℝ) / (D : ℝ)) * ((kb : ℝ) / (D : ℝ)) :=
    mul_le_mul ha hb hb0 (le_trans ha0 ha)
  exact le_trans h1 ((Iv.pt_mem ka).mul_mem (Iv.pt_mem kb)).2

lemma Iv.divNat_ub_nonneg {a : ℝ} {k : ℤ} {n : ℕ} (hn : 0 < n)
    (ha : a ≤ (k : ℝ) / (D : ℝ)) :
    a / (n : ℝ) ≤ (((Iv.pt k).divNat n).hi : ℝ) / (D : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : a / (n : ℝ) ≤ ((k : ℝ) / (D : ℝ)) / (n : ℝ) :=
    div_le_div_of_nonneg_right ha hnR.le
  exact le_trans h1 ((Iv.pt_mem k).divNat_mem hn).2

lemma Iv.ofRat_mem (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (⟨(p * (D : ℤ)) / (q : ℤ), (p * (D : ℤ)) / (q : ℤ) + 1⟩ : Iv).Mem ((p : ℝ) / (q : ℝ)) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hb := int_ediv_bounds (p * (D : ℤ)) hq
  refine ⟨?_, ?_⟩
  · change (((p * (D : ℤ)) / (q : ℤ) : ℤ) : ℝ) / (D : ℝ) ≤ (p : ℝ) / (q : ℝ)
    rw [div_le_div_iff₀ hD hqR]
    simpa [Int.cast_mul] using hb.1
  · change (p : ℝ) / (q : ℝ) ≤ (((p * (D : ℤ)) / (q : ℤ) + 1 : ℤ) : ℝ) / (D : ℝ)
    rw [div_le_div_iff₀ hqR hD]
    simpa [Int.cast_mul] using hb.2

structure CIv where
  re : Iv
  im : Iv
deriving DecidableEq, Repr

structure CIv.Mem (Z : CIv) (z : ℂ) : Prop where
  re_mem : Z.re.Mem z.re
  im_mem : Z.im.Mem z.im

def CIv.zero : CIv := ⟨Iv.pt 0, Iv.pt 0⟩
def CIv.one : CIv := ⟨Iv.pt D, Iv.pt 0⟩
def CIv.ofIv (I : Iv) : CIv := ⟨I, Iv.pt 0⟩
def forceCIv {α : Type*} (Z : CIv) (k : CIv → α) : α :=
  match Z with
  | ⟨r, i⟩ => forceIv r fun r' => forceIv i fun i' => k ⟨r', i'⟩

lemma forceCIv_eq {α : Type*} (Z : CIv) (k : CIv → α) : forceCIv Z k = k Z := by
  cases Z; simp [forceCIv, forceIv_eq]

def CIv.add (Z W : CIv) : CIv := forceCIv Z fun ⟨zr, zi⟩ => forceCIv W fun ⟨wr, wi⟩ => ⟨zr.add wr, zi.add wi⟩
def CIv.sub (Z W : CIv) : CIv := forceCIv Z fun ⟨zr, zi⟩ => forceCIv W fun ⟨wr, wi⟩ => ⟨zr.sub wr, zi.sub wi⟩
def CIv.pad (Z : CIv) (e : ℤ) : CIv := ⟨Z.re.pad e, Z.im.pad e⟩

def CIv.mul (Z W : CIv) : CIv :=
  forceCIv Z fun ⟨zr, zi⟩ =>
  forceCIv W fun ⟨wr, wi⟩ =>
  forceIv (zr.mul wr) fun p1 =>
  forceIv (zi.mul wi) fun p2 =>
  forceIv (zr.mul wi) fun p3 =>
  forceIv (zi.mul wr) fun p4 =>
  ⟨p1.sub p2, p3.add p4⟩

lemma CIv.mul_eq (Z W : CIv) :
    Z.mul W = ⟨(Z.re.mul W.re).sub (Z.im.mul W.im), (Z.re.mul W.im).add (Z.im.mul W.re)⟩ := by
  cases Z; cases W; simp [CIv.mul, forceCIv_eq, forceIv_eq]
def CIv.divNat (Z : CIv) (n : ℕ) : CIv := ⟨Z.re.divNat n, Z.im.divNat n⟩
def CIv.scaleInt (k : ℤ) (Z : CIv) : CIv :=
  ⟨(Iv.pt (k * (D : ℤ))).mul Z.re, (Iv.pt (k * (D : ℤ))).mul Z.im⟩

lemma CIv.zero_mem : CIv.zero.Mem 0 := ⟨Iv.zero_mem, Iv.zero_mem⟩
lemma CIv.one_mem : CIv.one.Mem 1 := ⟨Iv.one_mem, Iv.zero_mem⟩
lemma CIv.ofIv_mem {x : ℝ} {I : Iv} (hx : I.Mem x) : (CIv.ofIv I).Mem (x : ℂ) :=
  ⟨by simpa [CIv.ofIv] using hx, by simpa [CIv.ofIv] using Iv.zero_mem⟩

lemma CIv.Mem.add_mem {z w : ℂ} {Z W : CIv} (hz : Z.Mem z) (hw : W.Mem w) :
    (Z.add W).Mem (z + w) := by
  cases Z; cases W; exact ⟨by simpa [CIv.add, forceCIv_eq] using hz.1.add_mem hw.1, by simpa [CIv.add, forceCIv_eq] using hz.2.add_mem hw.2⟩

lemma CIv.Mem.sub_mem {z w : ℂ} {Z W : CIv} (hz : Z.Mem z) (hw : W.Mem w) :
    (Z.sub W).Mem (z - w) := by
  cases Z; cases W; exact ⟨by simpa [CIv.sub, forceCIv_eq] using hz.1.sub_mem hw.1, by simpa [CIv.sub, forceCIv_eq] using hz.2.sub_mem hw.2⟩

lemma CIv.Mem.mul_mem {z w : ℂ} {Z W : CIv} (hz : Z.Mem z) (hw : W.Mem w) :
    (Z.mul W).Mem (z * w) := by
  rw [CIv.mul_eq]
  exact ⟨by simpa [Complex.mul_re] using (hz.1.mul_mem hw.1).sub_mem (hz.2.mul_mem hw.2),
         by simpa [Complex.mul_im] using (hz.1.mul_mem hw.2).add_mem (hz.2.mul_mem hw.1)⟩

lemma CIv.Mem.divNat_mem {z : ℂ} {Z : CIv} {n : ℕ} (hn : 0 < n) (hz : Z.Mem z) :
    (Z.divNat n).Mem (z / (n : ℂ)) := by
  have hr : (z / (n : ℂ)).re = z.re / (n : ℝ) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) from by norm_cast, Complex.div_ofReal_re]
  have hi : (z / (n : ℂ)).im = z.im / (n : ℝ) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) from by norm_cast, Complex.div_ofReal_im]
  exact ⟨hr ▸ hz.1.divNat_mem hn, hi ▸ hz.2.divNat_mem hn⟩

lemma CIv.Mem.scaleInt_mem {z : ℂ} {Z : CIv} (hz : Z.Mem z) (k : ℤ) :
    (Z.scaleInt k).Mem ((k : ℂ) * z) := by
  have hk : (Iv.pt (k * (D : ℤ))).Mem (k : ℝ) := by
    have hD : (D : ℝ) ≠ 0 := D_ne_zero_real
    have h1 : ((k * (D : ℤ) : ℤ) : ℝ) / (D : ℝ) = (k : ℝ) := by
      push_cast; field_simp [hD]
    rw [← h1]; exact Iv.pt_mem (k * (D : ℤ))
  refine ⟨?_, ?_⟩
  · have : ((k : ℂ) * z).re = (k : ℝ) * z.re := by simp
    rw [this]; exact hk.mul_mem hz.1
  · have : ((k : ℂ) * z).im = (k : ℝ) * z.im := by simp
    rw [this]; exact hk.mul_mem hz.2

lemma CIv.Mem.pad_mem {z w : ℂ} {Z : CIv} {e : ℤ} (hz : Z.Mem z)
    (hzw : ‖w - z‖ ≤ (e : ℝ) / (D : ℝ)) : (Z.pad e).Mem w := by
  refine ⟨hz.1.pad_mem ?_, hz.2.pad_mem ?_⟩
  · exact le_trans (by simpa using Complex.abs_re_le_norm (w - z)) hzw
  · exact le_trans (by simpa using Complex.abs_im_le_norm (w - z)) hzw

lemma CIv.Mem.norm_le_absUb {z : ℂ} {Z : CIv} (hz : Z.Mem z) :
    ‖z‖ ≤ ((Z.re.absUb + Z.im.absUb : ℤ) : ℝ) / (D : ℝ) := by
  have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have h2 := hz.1.abs_le_absUb
  have h3 := hz.2.abs_le_absUb
  push_cast
  rw [add_div]
  linarith

/-! ### Section 2: `realExpDiv8`, `cexpDiv8`, and Certified Log Tables -/

def realExpHorner (z : Iv) : Iv :=
  forceIv z fun z =>
  let one := Iv.pt D
  forceIv (one.add (one.mul (z.divNat 8))) fun a7 =>
  forceIv (one.add (a7.mul (z.divNat 7))) fun a6 =>
  forceIv (one.add (a6.mul (z.divNat 6))) fun a5 =>
  forceIv (one.add (a5.mul (z.divNat 5))) fun a4 =>
  forceIv (one.add (a4.mul (z.divNat 4))) fun a3 =>
  forceIv (one.add (a3.mul (z.divNat 3))) fun a2 =>
  forceIv (one.add (a2.mul (z.divNat 2))) fun a1 =>
  one.add (a1.mul (z.divNat 1))

def realExpDiv8 (y : Iv) : Iv :=
  forceIv ((realExpHorner (y.divNat 8)).pad 1) fun e1 =>
  forceIv (e1.mul e1) fun e2 =>
  forceIv (e2.mul e2) fun e4 =>
  e4.mul e4

lemma real_horner_eq_sum (z : ℝ) :
    1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1 * (z / 8)) * (z / 7)) * (z / 6)) *
      (z / 5)) * (z / 4)) * (z / 3)) * (z / 2)) * (z / 1) =
    ∑ m ∈ Finset.range 9, z ^ m / (m.factorial : ℝ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

lemma complex_horner_eq_sum (z : ℂ) :
    1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1 * (z / 8)) * (z / 7)) * (z / 6)) *
      (z / 5)) * (z / 4)) * (z / 3)) * (z / 2)) * (z / 1) =
    ∑ m ∈ Finset.range 9, z ^ m / (m.factorial : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

lemma realExpHorner_mem {z : ℝ} {Z : Iv} (hz : Z.Mem z) :
    (realExpHorner Z).Mem (∑ m ∈ Finset.range 9, z ^ m / (m.factorial : ℝ)) := by
  rw [← real_horner_eq_sum]
  unfold realExpHorner; simp only [forceIv_eq]
  have h1 := Iv.one_mem
  have d8 := hz.divNat_mem (by norm_num : 0 < 8)
  have d7 := hz.divNat_mem (by norm_num : 0 < 7)
  have d6 := hz.divNat_mem (by norm_num : 0 < 6)
  have d5 := hz.divNat_mem (by norm_num : 0 < 5)
  have d4 := hz.divNat_mem (by norm_num : 0 < 4)
  have d3 := hz.divNat_mem (by norm_num : 0 < 3)
  have d2 := hz.divNat_mem (by norm_num : 0 < 2)
  have d1 := hz.divNat_mem (by norm_num : 0 < 1)
  simpa using h1.add_mem ((h1.add_mem ((h1.add_mem ((h1.add_mem ((h1.add_mem
    ((h1.add_mem ((h1.add_mem ((h1.add_mem (h1.mul_mem d8)).mul_mem d7)).mul_mem d6)).mul_mem
      d5)).mul_mem d4)).mul_mem d3)).mul_mem d2)).mul_mem d1)

lemma realExpDiv8_mem {y : ℝ} {Y : Iv} (hy : Y.Mem y) (hy6 : |y| ≤ 6) :
    (realExpDiv8 Y).Mem (Real.exp y) := by
  set z : ℝ := y / 8
  have hz34 : |z| ≤ 3 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hz1 : |z| ≤ 1 := by linarith
  have hb := Real.exp_bound hz1 (n := 9) (by norm_num)
  have hrem : |Real.exp z - ∑ m ∈ Finset.range 9, z ^ m / (m.factorial : ℝ)| ≤ (1 : ℝ) / (D : ℝ) := by
    have hp : |z| ^ 9 ≤ (3 / 4 : ℝ) ^ 9 := pow_le_pow_left₀ (abs_nonneg z) hz34 9
    have hc : (0 : ℝ) ≤ ((9 : ℕ).succ : ℝ) / (((9 : ℕ).factorial : ℝ) * (9 : ℕ)) := by positivity
    have hnum : (3 / 4 : ℝ) ^ 9 * (((9 : ℕ).succ : ℝ) / (((9 : ℕ).factorial : ℝ) * (9 : ℕ))) ≤
        (1 : ℝ) / (D : ℝ) := by
      norm_num [D, Nat.factorial]
    exact le_trans hb (le_trans (mul_le_mul_of_nonneg_right hp hc) hnum)
  have he1 : ((realExpHorner (Y.divNat 8)).pad 1).Mem (Real.exp z) := by
    refine (realExpHorner_mem (by simpa [z] using hy.divNat_mem (by norm_num : 0 < 8))).pad_mem ?_
    simpa using hrem
  have he2 := he1.mul_mem he1
  have he4 := he2.mul_mem he2
  have he8 := he4.mul_mem he4
  have hpow : ((Real.exp z * Real.exp z) * (Real.exp z * Real.exp z)) *
      ((Real.exp z * Real.exp z) * (Real.exp z * Real.exp z)) = Real.exp y := by
    have : ((Real.exp z * Real.exp z) * (Real.exp z * Real.exp z)) *
        ((Real.exp z * Real.exp z) * (Real.exp z * Real.exp z)) = Real.exp z ^ 8 := by ring
    rw [this, ← Real.exp_nat_mul]
    congr 1; simp [z]; ring
  simpa only [realExpDiv8, forceIv_eq, hpow] using he8

def checkLogEntry (logIv : ℕ → Iv) (m : ℕ) : Bool :=
  if m == 1 then
    decide (logIv 1 = Iv.pt 0)
  else
    let I := logIv m
    decide (0 ≤ I.lo) && decide (I.lo ≤ I.hi) && decide (I.hi - I.lo ≤ 100) && decide (I.hi ≤ 4404019) &&
    decide ((realExpDiv8 (Iv.pt I.lo)).hi ≤ (m : ℤ) * (D : ℤ)) &&
    decide ((m : ℤ) * (D : ℤ) ≤ (realExpDiv8 (Iv.pt I.hi)).lo)

def checkLogTable (logIv : ℕ → Iv) (M : ℕ) : Bool :=
  ((List.range M).map (· + 1)).all (checkLogEntry logIv)

lemma log_mem_of_checkLogEntry {logIv : ℕ → Iv} {m : ℕ} (hm : 0 < m)
    (hc : checkLogEntry logIv m = true) :
    (logIv m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 42 / 10 ∧
    0 ≤ (logIv m).lo ∧ (logIv m).hi - (logIv m).lo ≤ 100 := by
  by_cases hm1 : m = 1
  · subst hm1
    simp only [checkLogEntry, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
    rw [hc]
    exact ⟨by simp [Real.log_one, Iv.zero_mem], by simp [Real.log_one]; norm_num,
      by simp [Iv.pt], by simp [Iv.pt]⟩
  · simp only [checkLogEntry, beq_iff_eq, hm1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨hlo0, hlo_hi⟩, hwidth⟩, hhi_ub⟩, hexp_lo⟩, hexp_hi⟩
    set I := logIv m
    have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hlo_abs : |(I.lo : ℝ) / (D : ℝ)| ≤ 6 := by
      rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hlo0) hD.le)]
      rw [div_le_iff₀ hD]
      have h1 : (I.lo : ℝ) ≤ 4404019 := by exact_mod_cast le_trans hlo_hi hhi_ub
      norm_num [D]; linarith
    have hhi_abs : |(I.hi : ℝ) / (D : ℝ)| ≤ 6 := by
      have hhi0 : (0 : ℤ) ≤ I.hi := le_trans hlo0 hlo_hi
      rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hhi0) hD.le)]
      rw [div_le_iff₀ hD]
      have h1 : (I.hi : ℝ) ≤ 4404019 := by exact_mod_cast hhi_ub
      norm_num [D]; linarith
    have he_lo := realExpDiv8_mem (Iv.pt_mem I.lo) hlo_abs
    have he_hi := realExpDiv8_mem (Iv.pt_mem I.hi) hhi_abs
    have h1 : Real.exp ((I.lo : ℝ) / (D : ℝ)) ≤ (m : ℝ) := by
      have hcast : ((realExpDiv8 (Iv.pt I.lo)).hi : ℝ) ≤ (m : ℝ) * (D : ℝ) := by exact_mod_cast hexp_lo
      have : ((realExpDiv8 (Iv.pt I.lo)).hi : ℝ) / (D : ℝ) ≤ (m : ℝ) := by
        rw [div_le_iff₀ hD]; exact hcast
      exact le_trans he_lo.2 this
    have h2 : (m : ℝ) ≤ Real.exp ((I.hi : ℝ) / (D : ℝ)) := by
      have hcast : (m : ℝ) * (D : ℝ) ≤ ((realExpDiv8 (Iv.pt I.hi)).lo : ℝ) := by exact_mod_cast hexp_hi
      have : (m : ℝ) ≤ ((realExpDiv8 (Iv.pt I.hi)).lo : ℝ) / (D : ℝ) := by
        rw [le_div_iff₀ hD]; exact hcast
      exact le_trans this he_hi.1
    have hlog_lo : (I.lo : ℝ) / (D : ℝ) ≤ Real.log (m : ℝ) := (Real.le_log_iff_exp_le hmR).mpr h1
    have hlog_hi : Real.log (m : ℝ) ≤ (I.hi : ℝ) / (D : ℝ) := (Real.log_le_iff_le_exp hmR).mpr h2
    have hlog_42 : Real.log (m : ℝ) ≤ 42 / 10 := by
      have : (I.hi : ℝ) / (D : ℝ) ≤ 42 / 10 := by
        rw [div_le_iff₀ hD]
        have h1' : (I.hi : ℝ) ≤ 4404019 := by exact_mod_cast hhi_ub
        norm_num [D]; linarith
      exact le_trans hlog_hi this
    exact ⟨⟨hlog_lo, hlog_hi⟩, hlog_42, hlo0, hwidth⟩

lemma log_mem_of_checkLogTable {logIv : ℕ → Iv} {M m : ℕ}
    (hT : checkLogTable logIv M = true) (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    (logIv m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 42 / 10 ∧
    0 ≤ (logIv m).lo ∧ (logIv m).hi - (logIv m).lo ≤ 100 := by
  apply log_mem_of_checkLogEntry (by omega)
  have hmem : m ∈ (List.range M).map (· + 1) := by
    rw [List.mem_map]
    refine ⟨m - 1, List.mem_range.mpr (by omega), by omega⟩
  exact List.all_eq_true.mp hT m hmem

/-! ### Section 3: Universal Euler-Maclaurin Reduction, Pole Removal, and Taylor Bound -/

def coprimeList (q : ℕ) : List ℕ :=
  ((List.range q).map (· + 1)).filter (fun a => Nat.gcd a q == 1)

def coprimeFinset (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)

lemma coprimeList_nodup (q : ℕ) : (coprimeList q).Nodup := by
  unfold coprimeList
  refine List.Nodup.filter _ ?_
  exact List.Nodup.map (fun _ _ h => Nat.succ.inj h) List.nodup_range

lemma coprimeList_toFinset (q : ℕ) : (coprimeList q).toFinset = coprimeFinset q := by
  ext a
  simp only [List.mem_toFinset, coprimeList, List.mem_filter, List.mem_map, List.mem_range,
    beq_iff_eq, coprimeFinset, Finset.mem_filter, Finset.mem_Icc, Nat.coprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hg⟩; exact ⟨⟨by omega, by omega⟩, hg⟩
  · rintro ⟨⟨h1, h2⟩, hg⟩; exact ⟨⟨a - 1, by omega, by omega⟩, hg⟩

lemma sum_coprimeFinset_eq_list {α : Type*} [AddCommMonoid α] (q : ℕ) (f : ℕ → α) :
    ∑ a ∈ coprimeFinset q, f a = ((coprimeList q).map f).sum := by
  rw [← coprimeList_toFinset q, List.sum_toFinset _ (coprimeList_nodup q)]

lemma chi_eq_zero_of_not_coprime {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ℕ} (ha : ¬ Nat.Coprime a q) : χ (a : ZMod q) = 0 := by
  apply MulChar.map_nonunit
  rwa [ZMod.isUnit_iff_coprime]

lemma norm_chi_eq_one_of_coprime {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ℕ} (ha : Nat.Coprime a q) : ‖χ (a : ZMod q)‖ = 1 := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  obtain ⟨u, hu'⟩ := hu
  rw [← hu']
  set n := Fintype.card (ZMod q)ˣ
  have hn : 0 < n := Fintype.card_pos
  have hpow : (χ (u : ZMod q)) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnp : ‖χ (u : ZMod q)‖ ^ n = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnn : 0 ≤ ‖χ (u : ZMod q)‖ := norm_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖χ (u : ZMod q)‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt hnn (by omega)
    rw [hnp, one_pow] at this; exact lt_irrefl 1 this
  · have : 1 ^ n < ‖χ (u : ZMod q)‖ ^ n := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
    rw [hnp, one_pow] at this; exact lt_irrefl 1 this

lemma sum_chi_Icc_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq3 : 3 ≤ q) :
    ∑ a ∈ Finset.Icc 1 q, χ (a : ZMod q) = 0 := by
  have hne1 : χ ≠ 1 := by
    intro h1
    have hc : χ.conductor = 1 := h1 ▸ DirichletCharacter.conductor_one
    rw [DirichletCharacter.isPrimitive_def] at hχ
    omega
  have hz : ∑ x : ZMod q, χ x = 0 := MulChar.sum_eq_zero_of_ne_one hne1
  rw [← hz]
  have h1 : ∑ a ∈ Finset.Icc 1 q, χ (a : ZMod q) = ∑ a ∈ Finset.range q, χ (a : ZMod q) := by
    have hIcc : Finset.Icc 1 q = insert q (Finset.Ico 1 q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hRng : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, hRng, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp
  rw [h1]
  refine Finset.sum_bij (fun a _ => (a : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    have ha' : a < q := Finset.mem_range.mp ha
    have hb' : b < q := Finset.mem_range.mp hb
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

lemma cpow_pos_mul_div_eq_exp {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (s : ℂ) :
    (q : ℂ) ^ (-s) * ((m : ℂ) / (q : ℂ)) ^ (-s) = Complex.exp (-s * (Real.log (m : ℝ) : ℂ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hqR
  have hdivR : (0 : ℝ) < (m : ℝ) / (q : ℝ) := div_pos hmR hqR
  have hdivC : ((m : ℂ) / (q : ℂ)) ≠ 0 := div_ne_zero (by exact_mod_cast ne_of_gt hmR) hqC
  rw [Complex.cpow_def_of_ne_zero hqC, Complex.cpow_def_of_ne_zero hdivC, ← Complex.exp_add]
  have hlogq : Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) := by
    exact (Complex.ofReal_log hqR.le).symm
  have hlogd : Complex.log ((m : ℂ) / (q : ℂ)) = (Real.log ((m : ℝ) / (q : ℝ)) : ℂ) := by
    have : ((m : ℂ) / (q : ℂ)) = (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact (Complex.ofReal_log hdivR.le).symm
  rw [hlogq, hlogd, Real.log_div (ne_of_gt hmR) (ne_of_gt hqR)]
  congr 1; push_cast; ring

noncomputable def La (q a : ℕ) : ℝ :=
  Real.log ((3 * q + a : ℕ) : ℝ) - Real.log ((3 * q : ℕ) : ℝ)

lemma La_pos_and_le {q a : ℕ} (hq : 0 < q) (ha1 : 1 ≤ a) (haq : a ≤ q) :
    0 < La q a ∧ La q a ≤ 29 / 100 := by
  have h3q : (0 : ℝ) < ((3 * q : ℕ) : ℝ) := by positivity
  have h3qa : (0 : ℝ) < ((3 * q + a : ℕ) : ℝ) := by positivity
  have hdiv : La q a = Real.log (((3 * q + a : ℕ) : ℝ) / ((3 * q : ℕ) : ℝ)) := by
    rw [La, Real.log_div (ne_of_gt h3qa) (ne_of_gt h3q)]
  constructor
  · rw [hdiv]
    apply Real.log_pos
    rw [one_lt_div h3q]
    have : (3 * q : ℕ) < 3 * q + a := by omega
    exact_mod_cast this
  · rw [hdiv]
    have hle43 : ((3 * q + a : ℕ) : ℝ) / ((3 * q : ℕ) : ℝ) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ h3q (by norm_num : (0 : ℝ) < 3)]
      have : (3 * q + a) * 3 ≤ 4 * (3 * q) := by omega
      exact_mod_cast this
    have hexp : (4 / 3 : ℝ) ≤ Real.exp (29 / 100) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 29 / 100) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum ⊢
      linarith
    have hpos : (0 : ℝ) < ((3 * q + a : ℕ) : ℝ) / ((3 * q : ℕ) : ℝ) := div_pos h3qa h3q
    exact (Real.log_le_iff_le_exp hpos).mpr (le_trans hle43 hexp)

lemma pole_term_rewrite {q a : ℕ} (hq : 0 < q) (ha : 0 < a) {s : ℂ} (hs1 : s ≠ 1) :
    (q : ℂ) ^ (-s) * (((3 : ℂ) + (a : ℂ) / (q : ℂ)) ^ (1 - s) - (3 : ℂ) ^ (1 - s)) / (s - 1) =
    (-3 : ℂ) * Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ)) *
      ((Complex.exp ((1 - s) * (La q a : ℂ)) - 1) / (1 - s)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h3qR : (0 : ℝ) < ((3 * q : ℕ) : ℝ) := by positivity
  have h3qaR : (0 : ℝ) < ((3 * q + a : ℕ) : ℝ) := by positivity
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hqR
  have h3C : (3 : ℂ) ≠ 0 := by norm_num
  have hfrac : (3 : ℂ) + (a : ℂ) / (q : ℂ) = (((3 * q + a : ℕ) : ℝ) / (q : ℝ) : ℝ) := by
    push_cast; field_simp [hqC]
  have hfracPos : (0 : ℝ) < ((3 * q + a : ℕ) : ℝ) / (q : ℝ) := div_pos h3qaR hqR
  have hfracC : (3 : ℂ) + (a : ℂ) / (q : ℂ) ≠ 0 := by
    rw [hfrac]; exact_mod_cast ne_of_gt hfracPos
  have hlogq : Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) := by
    exact (Complex.ofReal_log hqR.le).symm
  have hlog3 : Complex.log (3 : ℂ) = (Real.log 3 : ℂ) := by
    exact (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 3)).symm
  have hlogf : Complex.log ((3 : ℂ) + (a : ℂ) / (q : ℂ)) =
      (Real.log (((3 * q + a : ℕ) : ℝ) / (q : ℝ)) : ℂ) := by
    rw [hfrac]; exact (Complex.ofReal_log hfracPos.le).symm
  have hlog3q : Real.log ((3 * q : ℕ) : ℝ) = Real.log 3 + Real.log (q : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (ne_of_gt hqR)]
  have hexp3 : Complex.exp (Real.log 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3), Complex.ofReal_ofNat]
  have hterm1 : (q : ℂ) ^ (-s) * ((3 : ℂ) + (a : ℂ) / (q : ℂ)) ^ (1 - s) =
      (3 : ℂ) * Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ)) *
        Complex.exp ((1 - s) * (La q a : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hqC, Complex.cpow_def_of_ne_zero hfracC, hlogq, hlogf,
      Real.log_div (ne_of_gt h3qaR) (ne_of_gt hqR), ← hexp3, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; simp only [La, hlog3q]; push_cast; ring
  have hterm2 : (q : ℂ) ^ (-s) * (3 : ℂ) ^ (1 - s) =
      (3 : ℂ) * Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hqC, Complex.cpow_def_of_ne_zero h3C, hlogq, hlog3,
      ← hexp3, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; simp only [hlog3q]; push_cast; ring
  have h1s : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1' : (s - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hs1
  rw [mul_sub, hterm1, hterm2]
  field_simp [h1s, hs1']
  ring

noncomputable def Ak (q : ℕ) (χ : DirichletCharacter ℂ q) (k : ℕ) : ℂ :=
  ∑ a ∈ coprimeFinset q, χ (a : ZMod q) * ((La q a : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ))

noncomputable def Gfun (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (∑ a ∈ coprimeFinset q, χ (a : ZMod q) * (
    (∑ n ∈ Finset.range 3, Complex.exp (-s * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ))) +
    ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * ((3 * q + a : ℕ) : ℂ))) *
      Complex.exp (-s * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ)))) +
  (-3 : ℂ) * Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ)) *
    (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k)

noncomputable def Gpfun (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (∑ a ∈ coprimeFinset q, χ (a : ZMod q) * (
    (∑ n ∈ Finset.range 3, (-(Real.log ((q * n + a : ℕ) : ℝ) : ℂ)) *
      Complex.exp (-s * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ))) +
    ((q : ℂ) / (12 * ((3 * q + a : ℕ) : ℂ)) -
      (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ) *
        ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * ((3 * q + a : ℕ) : ℂ)))) *
      Complex.exp (-s * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ)))) +
  (-3 : ℂ) * Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ)) * (
    (-(Real.log ((3 * q : ℕ) : ℝ) : ℂ)) * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) +
    (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k))

noncomputable def Gppfun (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (∑ a ∈ coprimeFinset q, χ (a : ZMod q) * (
    (∑ n ∈ Finset.range 3, ((Real.log ((q * n + a : ℕ) : ℝ) : ℂ) ^ 2) *
      Complex.exp (-s * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ))) +
    (((Real.log ((3 * q + a : ℕ) : ℝ) : ℂ) ^ 2) *
        ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * ((3 * q + a : ℕ) : ℂ))) -
      2 * ((q : ℂ) / (12 * ((3 * q + a : ℕ) : ℂ))) * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ)) *
      Complex.exp (-s * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ)))) +
  (-3 : ℂ) * Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ)) * (
    ((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 2) * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) -
    2 * (Real.log ((3 * q : ℕ) : ℝ) : ℂ) *
      (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) +
    (∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k))

lemma hasDerivAt_cexp_neg_mul (c s : ℂ) :
    HasDerivAt (fun z : ℂ => Complex.exp (-z * c)) (-c * Complex.exp (-s * c)) s := by
  have h1 : HasDerivAt (fun z : ℂ => -z * c) (-1 * c) s :=
    (hasDerivAt_id' s).neg.mul_const c
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp

lemma hasDerivAt_one_sub (s : ℂ) : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) s := by
  have h := (hasDerivAt_const s (1 : ℂ)).fun_sub (hasDerivAt_id' s)
  simpa only [zero_sub] using h

lemma hasDerivAt_poly1sub {A : ℕ → ℂ} (s : ℂ) :
    HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.range 5, A k * (1 - z) ^ k)
      (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * A (k + 1) * (1 - s) ^ k) s := by
  have hterm : ∀ k ∈ Finset.range 5, HasDerivAt (fun z : ℂ => A k * (1 - z) ^ k)
      (A k * ((k : ℂ) * (1 - s) ^ (k - 1) * (-1))) s := fun k _ =>
    ((hasDerivAt_one_sub s).pow k).const_mul (A k)
  have hsum := HasDerivAt.fun_sum hterm
  have heq : ∑ k ∈ Finset.range 5, A k * ((k : ℂ) * (1 - s) ^ (k - 1) * (-1)) =
      ∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * A (k + 1) * (1 - s) ^ k := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; ring
  exact heq ▸ hsum

lemma hasDerivAt_poly1sub_deriv {A : ℕ → ℂ} (s : ℂ) :
    HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * A (k + 1) * (1 - z) ^ k)
      (∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * A (k + 2) * (1 - s) ^ k) s := by
  have hterm : ∀ k ∈ Finset.range 4,
      HasDerivAt (fun z : ℂ => (-(((k + 1 : ℕ) : ℂ))) * A (k + 1) * (1 - z) ^ k)
        ((-(((k + 1 : ℕ) : ℂ))) * A (k + 1) * ((k : ℂ) * (1 - s) ^ (k - 1) * (-1))) s := fun k _ =>
    ((hasDerivAt_one_sub s).pow k).const_mul _
  have hsum := HasDerivAt.fun_sum hterm
  have heq : ∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * A (k + 1) * ((k : ℂ) * (1 - s) ^ (k - 1) * (-1)) =
      ∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * A (k + 2) * (1 - s) ^ k := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; ring
  exact heq ▸ hsum

lemma hasDerivAt_Gfun (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    HasDerivAt (Gfun q χ) (Gpfun q χ s) s := by
  unfold Gfun Gpfun
  apply HasDerivAt.fun_add
  · apply HasDerivAt.fun_sum
    intro a _
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_add
    · apply HasDerivAt.fun_sum
      intro n _
      exact hasDerivAt_cexp_neg_mul _ s
    · set c : ℂ := (q : ℂ) / (12 * ((3 * q + a : ℕ) : ℂ))
      set L : ℂ := (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ)
      have hlin : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) + (q : ℂ) * z / (12 * ((3 * q + a : ℕ) : ℂ))) c s := by
        have hfn : (fun z : ℂ => (1 / 2 : ℂ) + (q : ℂ) * z / (12 * ((3 * q + a : ℕ) : ℂ))) =
            (fun z : ℂ => (1 / 2 : ℂ) + c * z) := by
          funext z; simp [c]; ring
        rw [hfn]
        have h1 := (hasDerivAt_const s (1 / 2 : ℂ)).fun_add ((hasDerivAt_id' s).const_mul c)
        simpa only [zero_add, mul_one] using h1
      have hexp := hasDerivAt_cexp_neg_mul L s
      have hm := hlin.fun_mul hexp
      have heq : c * Complex.exp (-s * L) + ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * ((3 * q + a : ℕ) : ℂ))) * (-L * Complex.exp (-s * L)) =
          (c - L * ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * ((3 * q + a : ℕ) : ℂ)))) * Complex.exp (-s * L) := by ring
      exact heq ▸ hm
  · set L3 : ℂ := (Real.log ((3 * q : ℕ) : ℝ) : ℂ)
    have h1 : HasDerivAt (fun z : ℂ => (-3 : ℂ) * Complex.exp (-z * L3))
        ((-3 : ℂ) * (-L3 * Complex.exp (-s * L3))) s :=
      (hasDerivAt_cexp_neg_mul L3 s).const_mul (-3 : ℂ)
    have h2 := hasDerivAt_poly1sub (A := Ak q χ) s
    have hm := h1.fun_mul h2
    have heq : ((-3 : ℂ) * (-L3 * Complex.exp (-s * L3))) * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) +
        ((-3 : ℂ) * Complex.exp (-s * L3)) * (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) =
        (-3 : ℂ) * Complex.exp (-s * L3) *
          (-L3 * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) +
           ∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) := by ring
    exact heq ▸ hm

lemma hasDerivAt_Gpfun (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    HasDerivAt (Gpfun q χ) (Gppfun q χ s) s := by
  unfold Gpfun Gppfun
  apply HasDerivAt.fun_add
  · apply HasDerivAt.fun_sum
    intro a _
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_add
    · apply HasDerivAt.fun_sum
      intro n _
      set L : ℂ := (Real.log ((q * n + a : ℕ) : ℝ) : ℂ)
      have hm := (hasDerivAt_cexp_neg_mul L s).const_mul (-L)
      have heq : -L * (-L * Complex.exp (-s * L)) = L ^ 2 * Complex.exp (-s * L) := by ring
      exact heq ▸ hm
    · set c : ℂ := (q : ℂ) / (12 * ((3 * q + a : ℕ) : ℂ))
      set L : ℂ := (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ)
      have hlin : HasDerivAt
          (fun z : ℂ => c - L * ((1 / 2 : ℂ) + (q : ℂ) * z / (12 * ((3 * q + a : ℕ) : ℂ))))
          (-L * c) s := by
        have hfn : (fun z : ℂ => c - L * ((1 / 2 : ℂ) + (q : ℂ) * z / (12 * ((3 * q + a : ℕ) : ℂ)))) =
            (fun z : ℂ => (c - L * (1 / 2 : ℂ)) + (-L * c) * z) := by
          funext z; simp [c]; ring
        rw [hfn]
        have h1 := (hasDerivAt_const s (c - L * (1 / 2 : ℂ))).fun_add ((hasDerivAt_id' s).const_mul (-L * c))
        simpa only [zero_add, mul_one] using h1
      have hexp := hasDerivAt_cexp_neg_mul L s
      have hm := hlin.fun_mul hexp
      have heq : (-L * c) * Complex.exp (-s * L) +
          (c - L * ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * ((3 * q + a : ℕ) : ℂ)))) * (-L * Complex.exp (-s * L)) =
          (L ^ 2 * ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * ((3 * q + a : ℕ) : ℂ))) - 2 * c * L) * Complex.exp (-s * L) := by ring
      exact heq ▸ hm
  · set L3 : ℂ := (Real.log ((3 * q : ℕ) : ℝ) : ℂ)
    have h1 : HasDerivAt (fun z : ℂ => (-3 : ℂ) * Complex.exp (-z * L3))
        ((-3 : ℂ) * (-L3 * Complex.exp (-s * L3))) s :=
      (hasDerivAt_cexp_neg_mul L3 s).const_mul (-3 : ℂ)
    have h2a := (hasDerivAt_poly1sub (A := Ak q χ) s).const_mul (-L3)
    have h2b := hasDerivAt_poly1sub_deriv (A := Ak q χ) s
    have hm := h1.fun_mul (h2a.fun_add h2b)
    have heq : ((-3 : ℂ) * (-L3 * Complex.exp (-s * L3))) *
          (-L3 * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) +
           ∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) +
        ((-3 : ℂ) * Complex.exp (-s * L3)) *
          (-L3 * (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) +
           ∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k) =
        (-3 : ℂ) * Complex.exp (-s * L3) *
          (L3 ^ 2 * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) -
           2 * L3 * (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) +
           ∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k) := by ring
    exact heq ▸ hm

lemma em_main_sub_Gfun_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq3 : 3 ≤ q) (hq16 : q ≤ 16)
    {s : ℂ} (hs1 : 1 / 2 ≤ s.re) (hs2 : s.re < 1) (ht1 : 0 < s.im) (ht2 : s.im ≤ 1) :
    ‖((q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)) - Gfun q χ s‖ ≤ (25 : ℝ) / (D : ℝ) := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hqR
  have hs_ne1 : s ≠ 1 := by
    intro h; rw [h] at ht1; simp at ht1
  have h1s_ne : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  -- Rewrite original sum minus 0 (using ∑ χ(a) = 0)
  have hzero : (q : ℂ) ^ (-s) * ((3 : ℂ) ^ (1 - s) / (s - 1)) * ∑ a ∈ Finset.Icc 1 q, χ a = 0 := by
    rw [sum_chi_Icc_eq_zero χ hχ hq3, mul_zero]
  have hrewrite :
      (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12) =
      Gfun q χ s +
        (-3 : ℂ) * Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ)) *
          ∑ a ∈ coprimeFinset q, χ (a : ZMod q) *
            ((Complex.exp ((1 - s) * (La q a : ℂ)) - 1) / (1 - s) -
              ∑ k ∈ Finset.range 5, (La q a : ℂ) ^ (k + 1) * (1 - s) ^ k / ((k + 1).factorial : ℂ)) := by
    have hsub0 : (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12) =
        (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12) -
        (q : ℂ) ^ (-s) * ((3 : ℂ) ^ (1 - s) / (s - 1)) * ∑ a ∈ Finset.Icc 1 q, χ a := by
      rw [hzero, sub_zero]
    rw [hsub0]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hfilt : ∀ f : ℕ → ℂ, (∀ a, ¬ Nat.Coprime a q → f a = 0) →
        ∑ a ∈ Finset.Icc 1 q, f a = ∑ a ∈ coprimeFinset q, f a := by
      intro f hf
      unfold coprimeFinset
      exact (Finset.sum_filter_of_ne (fun a _ hne => by_contra fun hnc => hne (hf a hnc))).symm
    rw [hfilt _ (fun a hnc => by simp [chi_eq_zero_of_not_coprime χ hnc])]
    -- Expand each term for a ∈ coprimeFinset q
    have hterm : ∀ a ∈ coprimeFinset q,
        (q : ℂ) ^ (-s) * (χ a *
          ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
            ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
            s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)) -
        (q : ℂ) ^ (-s) * ((3 : ℂ) ^ (1 - s) / (s - 1)) * χ a =
        χ a * ((∑ n ∈ Finset.range 3, Complex.exp (-s * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ))) +
          ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * ((3 * q + a : ℕ) : ℂ))) *
            Complex.exp (-s * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ))) +
        (-3 : ℂ) * Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ)) *
          (χ a * ((Complex.exp ((1 - s) * (La q a : ℂ)) - 1) / (1 - s))) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hapos : 0 < a := by omega
      have hn_eq : (q : ℂ) ^ (-s) * ∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s) =
          ∑ n ∈ Finset.range 3, Complex.exp (-s * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hm : 0 < q * n + a := by omega
        have hfrac : (n : ℂ) + (a : ℂ) / (q : ℂ) = ((q * n + a : ℕ) : ℂ) / (q : ℂ) := by
          push_cast; field_simp [hqC]
        rw [hfrac, cpow_pos_mul_div_eq_exp hqpos hm s]
      have h3qa_pos : 0 < 3 * q + a := by omega
      have h3frac : (3 : ℂ) + (a : ℂ) / (q : ℂ) = ((3 * q + a : ℕ) : ℂ) / (q : ℂ) := by
        push_cast; field_simp [hqC]
      have h3s : (q : ℂ) ^ (-s) * ((3 : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s) =
          Complex.exp (-s * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ)) := by
        rw [h3frac, cpow_pos_mul_div_eq_exp hqpos h3qa_pos s]
      have h3s1 : (q : ℂ) ^ (-s) * ((3 : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s - 1) =
          ((q : ℂ) / ((3 * q + a : ℕ) : ℂ)) *
            Complex.exp (-s * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ)) := by
        have hbase_ne : ((3 : ℂ) + (a : ℂ) / (q : ℂ)) ≠ 0 := by
          rw [h3frac]
          exact div_ne_zero (by exact_mod_cast (by omega : (3 * q + a : ℕ) ≠ 0)) hqC
        rw [sub_eq_add_neg, Complex.cpow_add _ _ hbase_ne, Complex.cpow_neg_one]
        have hinv : ((3 : ℂ) + (a : ℂ) / (q : ℂ))⁻¹ = (q : ℂ) / ((3 * q + a : ℕ) : ℂ) := by
          rw [h3frac, inv_div]
        rw [hinv]
        calc (q : ℂ) ^ (-s) * (((3 : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s) * ((q : ℂ) / ((3 * q + a : ℕ) : ℂ)))
            = ((q : ℂ) / ((3 * q + a : ℕ) : ℂ)) * ((q : ℂ) ^ (-s) * ((3 : ℂ) + (a : ℂ) / (q : ℂ)) ^ (-s)) := by ring
          _ = ((q : ℂ) / ((3 * q + a : ℕ) : ℂ)) * Complex.exp (-s * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ)) := by rw [h3s]
      have hpole := pole_term_rewrite hqpos hapos hs_ne1
      have hcalc : (q : ℂ) ^ (-s) * (χ a *
          ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
            ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
            s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)) -
          (q : ℂ) ^ (-s) * ((3 : ℂ) ^ (1 - s) / (s - 1)) * χ a =
          χ a * ((q : ℂ) ^ (-s) * ∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          χ a * ((1 / 2 : ℂ) * ((q : ℂ) ^ (-s) * ((3 : ℂ) + (a : ℂ) / q) ^ (-s))) +
          χ a * ((s / 12) * ((q : ℂ) ^ (-s) * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1))) +
          χ a * ((q : ℂ) ^ (-s) * (((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) - (3 : ℂ) ^ (1 - s)) / (s - 1)) := by
        ring
      rw [hcalc, hn_eq, h3s, h3s1, hpole]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold Gfun Ak
    have hswap : ∑ k ∈ Finset.range 5,
        (∑ a ∈ coprimeFinset q, χ a * ((La q a : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ))) * (1 - s) ^ k =
        ∑ a ∈ coprimeFinset q, χ a *
          ∑ k ∈ Finset.range 5, (La q a : ℂ) ^ (k + 1) * (1 - s) ^ k / ((k + 1).factorial : ℂ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hswap]
    have hsub_sum : ∑ a ∈ coprimeFinset q, χ a * ((Complex.exp ((1 - s) * (La q a : ℂ)) - 1) / (1 - s)) =
        (∑ a ∈ coprimeFinset q, χ a *
          ∑ k ∈ Finset.range 5, (La q a : ℂ) ^ (k + 1) * (1 - s) ^ k / ((k + 1).factorial : ℂ)) +
        ∑ a ∈ coprimeFinset q, χ a *
          ((Complex.exp ((1 - s) * (La q a : ℂ)) - 1) / (1 - s) -
            ∑ k ∈ Finset.range 5, (La q a : ℂ) ^ (k + 1) * (1 - s) ^ k / ((k + 1).factorial : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsub_sum]
    ring
  rw [hrewrite, add_sub_cancel_left]
  -- Now bound norm of remainder
  have h1s_norm : ‖1 - s‖ ≤ 112 / 100 := by
    have hsq : ‖1 - s‖ ^ 2 ≤ (112 / 100 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, zero_sub]
      nlinarith
    nlinarith [norm_nonneg (1 - s)]
  have hterm_b : ∀ a ∈ coprimeFinset q,
      ‖χ (a : ZMod q) * ((Complex.exp ((1 - s) * (La q a : ℂ)) - 1) / (1 - s) -
        ∑ k ∈ Finset.range 5, (La q a : ℂ) ^ (k + 1) * (1 - s) ^ k / ((k + 1).factorial : ℂ))‖ ≤
      (175 : ℝ) / 100000000 := by
    intro a ha
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hcop := (Finset.mem_filter.mp ha).2
    have hLa := La_pos_and_le hqpos haI.1 haI.2
    rw [norm_mul, norm_chi_eq_one_of_coprime χ hcop, one_mul]
    set w : ℂ := (1 - s) * (La q a : ℂ)
    have hdiff : (Complex.exp w - 1) / (1 - s) -
        ∑ k ∈ Finset.range 5, (La q a : ℂ) ^ (k + 1) * (1 - s) ^ k / ((k + 1).factorial : ℂ) =
        (Complex.exp w - ∑ k ∈ Finset.range 6, w ^ k / (k.factorial : ℂ)) / (1 - s) := by
      have hsum6 : ∑ k ∈ Finset.range 6, w ^ k / (k.factorial : ℂ) =
          1 + (1 - s) * ∑ k ∈ Finset.range 5, (La q a : ℂ) ^ (k + 1) * (1 - s) ^ k / ((k + 1).factorial : ℂ) := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm (1 : ℂ)]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [w, mul_pow, pow_succ]
        ring
      rw [hsum6]
      field_simp [h1s_ne]
      ring
    rw [hdiff, norm_div]
    have hw_norm : ‖w‖ = ‖1 - s‖ * La q a := by
      simp [w, Real.norm_of_nonneg hLa.1.le]
    have hw1 : ‖w‖ ≤ 1 := by
      rw [hw_norm]; nlinarith [norm_nonneg (1 - s)]
    have hb := Complex.exp_bound hw1 (n := 6) (by norm_num)
    have h1s_pos : 0 < ‖1 - s‖ := norm_pos_iff.mpr h1s_ne
    rw [div_le_iff₀ h1s_pos]
    have hbound1 : ‖Complex.exp w - ∑ k ∈ Finset.range 6, w ^ k / (k.factorial : ℂ)‖ ≤
        (‖1 - s‖ ^ 5 * (La q a) ^ 6 * ((6 : ℕ).succ : ℝ) * (((6 : ℕ).factorial : ℝ) * (6 : ℕ))⁻¹) * ‖1 - s‖ := by
      calc ‖Complex.exp w - ∑ k ∈ Finset.range 6, w ^ k / (k.factorial : ℂ)‖
          ≤ ‖w‖ ^ 6 * (((6 : ℕ).succ : ℝ) * (((6 : ℕ).factorial : ℝ) * (6 : ℕ))⁻¹) := hb
        _ = (‖1 - s‖ ^ 5 * (La q a) ^ 6 * ((6 : ℕ).succ : ℝ) * (((6 : ℕ).factorial : ℝ) * (6 : ℕ))⁻¹) * ‖1 - s‖ := by
          rw [hw_norm]; ring
    have hbound2 : ‖1 - s‖ ^ 5 * (La q a) ^ 6 * ((6 : ℕ).succ : ℝ) * (((6 : ℕ).factorial : ℝ) * (6 : ℕ))⁻¹ ≤
        (175 : ℝ) / 100000000 := by
      have hp1 : ‖1 - s‖ ^ 5 ≤ (112 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ (norm_nonneg _) h1s_norm 5
      have hp2 : (La q a) ^ 6 ≤ (29 / 100 : ℝ) ^ 6 := pow_le_pow_left₀ hLa.1.le hLa.2 6
      have hprod : ‖1 - s‖ ^ 5 * (La q a) ^ 6 ≤ (112 / 100 : ℝ) ^ 5 * (29 / 100 : ℝ) ^ 6 :=
        mul_le_mul hp1 hp2 (pow_nonneg hLa.1.le 6) (by positivity)
      have hc : (0 : ℝ) ≤ ((6 : ℕ).succ : ℝ) * (((6 : ℕ).factorial : ℝ) * (6 : ℕ))⁻¹ := by positivity
      have hnum : ((112 / 100 : ℝ) ^ 5 * (29 / 100 : ℝ) ^ 6) *
          (((6 : ℕ).succ : ℝ) * (((6 : ℕ).factorial : ℝ) * (6 : ℕ))⁻¹) ≤ (175 : ℝ) / 100000000 := by
        norm_num [Nat.factorial]
      calc ‖1 - s‖ ^ 5 * (La q a) ^ 6 * ((6 : ℕ).succ : ℝ) * (((6 : ℕ).factorial : ℝ) * (6 : ℕ))⁻¹
          = (‖1 - s‖ ^ 5 * (La q a) ^ 6) * (((6 : ℕ).succ : ℝ) * (((6 : ℕ).factorial : ℝ) * (6 : ℕ))⁻¹) := by ring
        _ ≤ ((112 / 100 : ℝ) ^ 5 * (29 / 100 : ℝ) ^ 6) *
            (((6 : ℕ).succ : ℝ) * (((6 : ℕ).factorial : ℝ) * (6 : ℕ))⁻¹) := mul_le_mul_of_nonneg_right hprod hc
        _ ≤ (175 : ℝ) / 100000000 := hnum
    exact le_trans hbound1 (mul_le_mul_of_nonneg_right hbound2 h1s_pos.le)
  have hsum_b : ‖∑ a ∈ coprimeFinset q, χ (a : ZMod q) *
      ((Complex.exp ((1 - s) * (La q a : ℂ)) - 1) / (1 - s) -
        ∑ k ∈ Finset.range 5, (La q a : ℂ) ^ (k + 1) * (1 - s) ^ k / ((k + 1).factorial : ℂ))‖ ≤
      (q : ℝ) * ((175 : ℝ) / 100000000) := by
    calc ‖∑ a ∈ coprimeFinset q, _‖
        ≤ ∑ a ∈ coprimeFinset q, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ coprimeFinset q, ((175 : ℝ) / 100000000) := Finset.sum_le_sum hterm_b
      _ = ((coprimeFinset q).card : ℝ) * ((175 : ℝ) / 100000000) := by simp
      _ ≤ (q : ℝ) * ((175 : ℝ) / 100000000) := by
        have hcard : (coprimeFinset q).card ≤ q := by
          calc (coprimeFinset q).card ≤ (Finset.Icc 1 q).card := Finset.card_filter_le _ _
            _ = q := by simp
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
  have hexp3q : ‖Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ))‖ ≤ 1 / Real.sqrt ((3 * q : ℕ) : ℝ) := by
    rw [Complex.norm_exp]
    have hre : (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ)).re = -s.re * Real.log ((3 * q : ℕ) : ℝ) := by simp
    rw [hre]
    have hlognn : 0 ≤ Real.log ((3 * q : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * q))
    have h1 : -s.re * Real.log ((3 * q : ℕ) : ℝ) ≤ -(1 / 2 : ℝ) * Real.log ((3 * q : ℕ) : ℝ) := by
      nlinarith
    have h2 : Real.exp (-(1 / 2 : ℝ) * Real.log ((3 * q : ℕ) : ℝ)) = 1 / Real.sqrt ((3 * q : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((3 * q : ℕ) : ℝ) := by positivity
      rw [one_div (Real.sqrt _), Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos]
      congr 1; ring
    exact h2 ▸ Real.exp_le_exp.mpr h1
  have hsqrt_le : 3 * (1 / Real.sqrt ((3 * q : ℕ) : ℝ)) * (q : ℝ) ≤ 7 := by
    have h3q : (0 : ℝ) < ((3 * q : ℕ) : ℝ) := by positivity
    have hspos : 0 < Real.sqrt ((3 * q : ℕ) : ℝ) := Real.sqrt_pos.mpr h3q
    have hprod : 3 * (1 / Real.sqrt ((3 * q : ℕ) : ℝ)) * (q : ℝ) = Real.sqrt ((3 * q : ℕ) : ℝ) := by
      field_simp [ne_of_gt hspos]
      rw [Real.sq_sqrt h3q.le]; push_cast; ring
    rw [hprod]
    have h49 : ((3 * q : ℕ) : ℝ) ≤ 7 ^ 2 := by
      have : 3 * q ≤ 49 := by omega
      have hcast : ((3 * q : ℕ) : ℝ) ≤ 49 := by exact_mod_cast this
      linarith
    exact le_trans (Real.sqrt_le_sqrt h49) (by rw [Real.sqrt_sq (by norm_num)])
  rw [norm_mul, norm_mul]
  have hn3 : ‖(-3 : ℂ)‖ = 3 := by norm_num
  rw [hn3]
  have h1 : 3 * ‖Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ))‖ ≤
      3 * (1 / Real.sqrt ((3 * q : ℕ) : ℝ)) := by linarith
  have h2 := mul_le_mul h1 hsum_b (norm_nonneg _) (by positivity)
  have hprod_le : 3 * ‖Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ))‖ *
      ‖∑ a ∈ coprimeFinset q, χ (a : ZMod q) *
        ((Complex.exp ((1 - s) * (La q a : ℂ)) - 1) / (1 - s) -
          ∑ k ∈ Finset.range 5, (La q a : ℂ) ^ (k + 1) * (1 - s) ^ k / ((k + 1).factorial : ℂ))‖ ≤
      7 * ((175 : ℝ) / 100000000) := by
    have h3 : (3 * (1 / Real.sqrt ((3 * q : ℕ) : ℝ)) * (q : ℝ)) * ((175 : ℝ) / 100000000) ≤
        7 * ((175 : ℝ) / 100000000) := mul_le_mul_of_nonneg_right hsqrt_le (by norm_num)
    linarith
  have hnum : 7 * ((175 : ℝ) / 100000000) ≤ (25 : ℝ) / (D : ℝ) := by norm_num [D]
  exact le_trans hprod_le hnum

/-! ### Section 4: Computable First-Order Centered-Form Engine & Quadtree Soundness -/

def sumCIv (l : List CIv) : CIv :=
  l.foldl (fun acc x => forceCIv (acc.add x) id) CIv.zero

lemma sumCIv_mem_aux {α : Type*} (l : List α) (f : α → ℂ) (F : α → CIv)
    (hf : ∀ a ∈ l, (F a).Mem (f a)) (acc : ℂ) (accIv : CIv) (hacc : accIv.Mem acc) :
    ((l.map F).foldl (fun acc x => forceCIv (acc.add x) id) accIv).Mem (acc + (l.map f).sum) := by
  induction l generalizing acc accIv with
  | nil => simpa using hacc
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    have ha := hf a List.mem_cons_self
    have hacc' : (forceCIv (accIv.add (F a)) id).Mem (acc + f a) := by
      simpa only [forceCIv_eq, id_eq] using hacc.add_mem ha
    have ht := ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) (acc + f a)
      (forceCIv (accIv.add (F a)) id) hacc'
    simpa [add_assoc] using ht

lemma sumCIv_mem {α : Type*} (l : List α) (f : α → ℂ) (F : α → CIv)
    (hf : ∀ a ∈ l, (F a).Mem (f a)) :
    (sumCIv (l.map F)).Mem ((l.map f).sum) := by
  simpa [sumCIv] using sumCIv_mem_aux l f F hf 0 CIv.zero CIv.zero_mem

def sumInt (l : List ℤ) : ℤ := l.foldl (fun acc x => forceInt (acc + x) id) 0

lemma sumInt_le_aux {α : Type*} (l : List α) (f : α → ℝ) (F : α → ℤ)
    (hf : ∀ a ∈ l, f a ≤ (F a : ℝ) / (D : ℝ)) (acc : ℝ) (accI : ℤ)
    (hacc : acc ≤ (accI : ℝ) / (D : ℝ)) :
    acc + (l.map f).sum ≤ (((l.map F).foldl (fun acc x => forceInt (acc + x) id) accI : ℤ) : ℝ) / (D : ℝ) := by
  induction l generalizing acc accI with
  | nil => simpa using hacc
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    have ha := hf a List.mem_cons_self
    have hacc' : acc + f a ≤ ((forceInt (accI + F a) id : ℤ) : ℝ) / (D : ℝ) := by
      rw [forceInt_eq]; simp only [id_eq, Int.cast_add, add_div]; linarith
    have ht := ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) (acc + f a) (forceInt (accI + F a) id) hacc'
    simpa [add_assoc] using ht

lemma sumInt_le {α : Type*} (l : List α) (f : α → ℝ) (F : α → ℤ)
    (hf : ∀ a ∈ l, f a ≤ (F a : ℝ) / (D : ℝ)) :
    (l.map f).sum ≤ ((sumInt (l.map F) : ℤ) : ℝ) / (D : ℝ) := by
  simpa [sumInt] using sumInt_le_aux l f F hf 0 0 (by simp)

def ivPow (I : Iv) : ℕ → Iv
  | 0 => Iv.pt D
  | k + 1 => (ivPow I k).mul I

lemma ivPow_mem {x : ℝ} {I : Iv} (hx : I.Mem x) (k : ℕ) : (ivPow I k).Mem (x ^ k) := by
  induction k with
  | zero => simpa [ivPow] using Iv.one_mem
  | succ k ih => simpa [ivPow, pow_succ] using ih.mul_mem hx

def computeAk (q : ℕ) (chiIv : ℕ → CIv) (logIv : ℕ → Iv) (k : ℕ) : CIv :=
  let L3q := logIv (3 * q)
  let fact := (k + 1).factorial
  sumCIv ((coprimeList q).map fun a =>
    let LaIv := (logIv (3 * q + a)).sub L3q
    (chiIv a).mul (CIv.ofIv ((ivPow LaIv (k + 1)).divNat fact)))

lemma computeAk_mem {q : ℕ} (χ : DirichletCharacter ℂ q) {chiIv : ℕ → CIv} {logIv : ℕ → Iv}
    (hq : 0 < q)
    (hchi : ∀ a ∈ coprimeList q, (chiIv a).Mem (χ (a : ZMod q)))
    (hlog : ∀ m, 1 ≤ m → m ≤ 4 * q → (logIv m).Mem (Real.log (m : ℝ)))
    (k : ℕ) : (computeAk q chiIv logIv k).Mem (Ak q χ k) := by
  unfold Ak computeAk
  rw [sum_coprimeFinset_eq_list]
  apply sumCIv_mem
  intro a ha
  have haI : 1 ≤ a ∧ a ≤ q := by
    have := List.mem_filter.mp ha
    rcases List.mem_map.mp this.1 with ⟨j, hj, rfl⟩
    have := List.mem_range.mp hj
    omega
  have hL3 := hlog (3 * q) (by omega) (by omega)
  have hL3a := hlog (3 * q + a) (by omega) (by omega)
  have hLa : ((logIv (3 * q + a)).sub (logIv (3 * q))).Mem (La q a) := hL3a.sub_mem hL3
  have hpow : (ivPow ((logIv (3 * q + a)).sub (logIv (3 * q))) (k + 1)).Mem ((La q a) ^ (k + 1)) :=
    ivPow_mem hLa (k + 1)
  have hdiv := hpow.divNat_mem (Nat.factorial_pos (k + 1))
  have hc : (((La q a) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) =
      (La q a : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ) := by push_cast; rfl
  exact (hchi a ha).mul_mem (hc ▸ CIv.ofIv_mem hdiv)


/-! ### Fast Nat-Backed Signed Arithmetic (`SN`) for `cexpSN` + `{2,3,5,7}` Factoring -/

structure SN where
  neg : Bool
  mag : ℕ
deriving DecidableEq

def SN.toInt (x : SN) : ℤ := if x.neg then -(x.mag : ℤ) else (x.mag : ℤ)
noncomputable def SN.toReal (x : SN) : ℝ := (x.toInt : ℝ) / (D : ℝ)
noncomputable def snToC (p : SN × SN) : ℂ := ⟨p.1.toReal, p.2.toReal⟩

def forceSN {α : Type*} (x : SN) (k : SN → α) : α :=
  match x with
  | ⟨false, m⟩ => if Nat.beq m 0 then k ⟨false, 0⟩ else k ⟨false, m⟩
  | ⟨true, m⟩ => if Nat.beq m 0 then k ⟨true, 0⟩ else k ⟨true, m⟩

lemma forceSN_eq {α : Type*} (x : SN) (k : SN → α) : forceSN x k = k x := by
  rcases x with ⟨b, m⟩
  cases b <;> by_cases h : m = 0 <;> simp [forceSN, h]

def snAdd (a b : SN) : SN :=
  match a, b with
  | ⟨na, ma⟩, ⟨nb, mb⟩ =>
    if na == nb then ⟨na, ma + mb⟩
    else if Nat.ble mb ma then ⟨na, ma - mb⟩
    else ⟨nb, mb - ma⟩

def snSub (a b : SN) : SN := snAdd a ⟨!b.neg, b.mag⟩
def snMulDiv (a b : SN) (d : ℕ) : SN := ⟨xor a.neg b.neg, (a.mag * b.mag) / d⟩
def snDiv (a : SN) (d : ℕ) : SN := ⟨a.neg, a.mag / d⟩

lemma snAdd_toInt (a b : SN) : (snAdd a b).toInt = a.toInt + b.toInt := by
  rcases a with ⟨na, ma⟩; rcases b with ⟨nb, mb⟩
  cases na <;> cases nb <;> simp only [snAdd, SN.toInt, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  · push_cast; ring
  · by_cases h : mb ≤ ma
    · have hb : Nat.ble mb ma = true := Nat.ble_eq.mpr h
      simp [hb]; omega
    · have hb : Nat.ble mb ma = false := by
        cases h' : Nat.ble mb ma; rfl; exact absurd (Nat.ble_eq.mp h') h
      simp [hb]; omega
  · by_cases h : mb ≤ ma
    · have hb : Nat.ble mb ma = true := Nat.ble_eq.mpr h
      simp [hb]; omega
    · have hb : Nat.ble mb ma = false := by
        cases h' : Nat.ble mb ma; rfl; exact absurd (Nat.ble_eq.mp h') h
      simp [hb]; omega
  · push_cast; ring

lemma snAdd_toReal (a b : SN) : (snAdd a b).toReal = a.toReal + b.toReal := by
  simp only [SN.toReal, snAdd_toInt, Int.cast_add, add_div]

lemma snSub_toReal (a b : SN) : (snSub a b).toReal = a.toReal - b.toReal := by
  rw [snSub, snAdd_toReal]
  rcases b with ⟨nb, mb⟩
  cases nb <;> simp [SN.toReal, SN.toInt, sub_eq_add_neg, neg_div]

lemma nat_div_err (m d : ℕ) (hd : 0 < d) :
    |((m / d : ℕ) : ℝ) - (m : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : (m / d) * d ≤ m := Nat.div_mul_le_self m d
  have h2 : m < (m / d + 1) * d := by
    have := Nat.div_add_mod m d
    have := Nat.mod_lt m hd
    nlinarith
  have h1R : ((m / d : ℕ) : ℝ) * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
  have h2R : (m : ℝ) ≤ (((m / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h2.le
  rw [abs_le]
  constructor
  · have : (m : ℝ) / (d : ℝ) ≤ ((m / d : ℕ) : ℝ) + 1 := (div_le_iff₀ hdR).mpr h2R
    linarith
  · have : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / (d : ℝ) := (le_div_iff₀ hdR).mpr h1R
    linarith

lemma snDiv_err (a : SN) {d : ℕ} (hd : 0 < d) :
    |(snDiv a d).toReal - a.toReal / (d : ℝ)| ≤ (1 : ℝ) / (D : ℝ) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  have h := nat_div_err a.mag d hd
  rcases a with ⟨na, ma⟩
  cases na <;> simp only [snDiv, SN.toReal, SN.toInt, Bool.false_eq_true, ↓reduceIte,
    Int.cast_natCast, Int.cast_neg]
  · have heq : ((ma / d : ℕ) : ℝ) / (D : ℝ) - (ma : ℝ) / (D : ℝ) / (d : ℝ) =
        (((ma / d : ℕ) : ℝ) - (ma : ℝ) / (d : ℝ)) / (D : ℝ) := by ring
    rw [heq, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right h hD.le
  · have heq : -((ma / d : ℕ) : ℝ) / (D : ℝ) - -(ma : ℝ) / (D : ℝ) / (d : ℝ) =
        -((((ma / d : ℕ) : ℝ) - (ma : ℝ) / (d : ℝ)) / (D : ℝ)) := by ring
    rw [heq, abs_neg, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right h hD.le

lemma snMulDiv_err (a b : SN) :
    |(snMulDiv a b D).toReal - a.toReal * b.toReal| ≤ (1 : ℝ) / (D : ℝ) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  have h := nat_div_err (a.mag * b.mag) D (by norm_num [D])
  rcases a with ⟨na, ma⟩; rcases b with ⟨nb, mb⟩
  have hcast : ((ma * mb : ℕ) : ℝ) = (ma : ℝ) * (mb : ℝ) := by push_cast; rfl
  cases na <;> cases nb <;> simp only [snMulDiv, SN.toReal, SN.toInt, Bool.xor_false,
    Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Int.cast_natCast, Int.cast_neg]
  · have heq : (((ma * mb) / D : ℕ) : ℝ) / (D : ℝ) - ((ma : ℝ) / (D : ℝ)) * ((mb : ℝ) / (D : ℝ)) =
        ((((ma * mb) / D : ℕ) : ℝ) - ((ma * mb : ℕ) : ℝ) / (D : ℝ)) / (D : ℝ) := by
      rw [hcast]; ring
    rw [heq, abs_div, abs_of_pos hD]; exact div_le_div_of_nonneg_right h hD.le
  · have heq : -(((ma * mb) / D : ℕ) : ℝ) / (D : ℝ) - ((ma : ℝ) / (D : ℝ)) * (-(mb : ℝ) / (D : ℝ)) =
        -((((ma * mb) / D : ℕ) : ℝ) - ((ma * mb : ℕ) : ℝ) / (D : ℝ)) / (D : ℝ) := by
      rw [hcast]; ring
    rw [heq, neg_div, abs_neg, abs_div, abs_of_pos hD]; exact div_le_div_of_nonneg_right h hD.le
  · have heq : -(((ma * mb) / D : ℕ) : ℝ) / (D : ℝ) - (-(ma : ℝ) / (D : ℝ)) * ((mb : ℝ) / (D : ℝ)) =
        -((((ma * mb) / D : ℕ) : ℝ) - ((ma * mb : ℕ) : ℝ) / (D : ℝ)) / (D : ℝ) := by
      rw [hcast]; ring
    rw [heq, neg_div, abs_neg, abs_div, abs_of_pos hD]; exact div_le_div_of_nonneg_right h hD.le
  · have heq : (((ma * mb) / D : ℕ) : ℝ) / (D : ℝ) - (-(ma : ℝ) / (D : ℝ)) * (-(mb : ℝ) / (D : ℝ)) =
        ((((ma * mb) / D : ℕ) : ℝ) - ((ma * mb : ℕ) : ℝ) / (D : ℝ)) / (D : ℝ) := by
      rw [hcast]; ring
    rw [heq, abs_div, abs_of_pos hD]; exact div_le_div_of_nonneg_right h hD.le

def cmulSN (a b c d : SN) : SN × SN :=
  (snSub (snMulDiv a c D) (snMulDiv b d D), snAdd (snMulDiv a d D) (snMulDiv b c D))

lemma cmulSN_err (a b c d : SN) :
    ‖snToC (cmulSN a b c d) - snToC (a, b) * snToC (c, d)‖ ≤ (4 : ℝ) / (D : ℝ) := by
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  have h1 := snMulDiv_err a c
  have h2 := snMulDiv_err b d
  have h3 := snMulDiv_err a d
  have h4 := snMulDiv_err b c
  have hre : (snToC (cmulSN a b c d) - snToC (a, b) * snToC (c, d)).re =
      ((snMulDiv a c D).toReal - a.toReal * c.toReal) -
      ((snMulDiv b d D).toReal - b.toReal * d.toReal) := by
    simp only [sub_re, snToC, cmulSN, snSub_toReal, Complex.mul_re]; ring
  have him : (snToC (cmulSN a b c d) - snToC (a, b) * snToC (c, d)).im =
      ((snMulDiv a d D).toReal - a.toReal * d.toReal) +
      ((snMulDiv b c D).toReal - b.toReal * c.toReal) := by
    simp only [sub_im, snToC, cmulSN, snAdd_toReal, Complex.mul_im]; ring
  rw [hre, him]
  have t1 := abs_sub ((snMulDiv a c D).toReal - a.toReal * c.toReal)
    ((snMulDiv b d D).toReal - b.toReal * d.toReal)
  have t2 := abs_add_le ((snMulDiv a d D).toReal - a.toReal * d.toReal)
    ((snMulDiv b c D).toReal - b.toReal * c.toReal)
  have h4eq : (4 : ℝ) / (D : ℝ) = 1 / (D : ℝ) + 1 / (D : ℝ) + 1 / (D : ℝ) + 1 / (D : ℝ) := by ring
  linarith

def hornerStepSN (zx zy : SN) (k : ℕ) (p : SN × SN) : SN × SN :=
  match p with
  | (px, py) =>
    forceSN px fun px => forceSN py fun py =>
    forceSN (snDiv zx k) fun tkx =>
    forceSN (snDiv zy k) fun tky =>
    match cmulSN px py tkx tky with
    | (rx, ry) => forceSN (snAdd ⟨false, D⟩ rx) fun nx => forceSN ry fun ny => (nx, ny)

def cexpSN (wx wy : SN) : SN × SN :=
  forceSN (snDiv wx 8) fun zx =>
  forceSN (snDiv wy 8) fun zy =>
  match hornerStepSN zx zy 1 (hornerStepSN zx zy 2 (hornerStepSN zx zy 3
    (hornerStepSN zx zy 4 (hornerStepSN zx zy 5 (hornerStepSN zx zy 6
    (hornerStepSN zx zy 7 (hornerStepSN zx zy 8 (⟨false, D⟩, ⟨false, 0⟩)))))))) with
  | (e1x, e1y) =>
    forceSN e1x fun e1x => forceSN e1y fun e1y =>
    match cmulSN e1x e1y e1x e1y with
    | (e2x, e2y) =>
      forceSN e2x fun e2x => forceSN e2y fun e2y =>
      match cmulSN e2x e2y e2x e2y with
      | (e4x, e4y) =>
        forceSN e4x fun e4x => forceSN e4y fun e4y =>
        cmulSN e4x e4y e4x e4y

lemma hornerStepSN_err {z p p' : ℂ} {zx zy : SN} {q : SN × SN} {k : ℕ}
    {ep pb ez : ℝ} (hk : 0 < k) (hz34 : ‖z‖ ≤ 3 / 4)
    (hz_err : ‖snToC (zx, zy) - z‖ ≤ ez / (D : ℝ))
    (hp_err : ‖snToC q - p‖ ≤ ep / (D : ℝ))
    (hpb : ‖p‖ ≤ pb) (hep_nn : 0 ≤ ep) (_hez_nn : 0 ≤ ez) (hpb_nn : 0 ≤ pb)
    (hp' : p' = 1 + p * (z / (k : ℂ))) :
    ‖snToC (hornerStepSN zx zy k q) - p'‖ ≤
      (4 + (pb + ep / (D : ℝ)) * (2 + ez / (k : ℝ)) + ep * ((3 / 4 : ℝ) / (k : ℝ))) / (D : ℝ) := by
  rcases q with ⟨ax, ay⟩
  have hstep_eq : hornerStepSN zx zy k (ax, ay) =
      (snAdd ⟨false, D⟩ (cmulSN ax ay (snDiv zx k) (snDiv zy k)).1,
       (cmulSN ax ay (snDiv zx k) (snDiv zy k)).2) := by
    simp only [hornerStepSN, forceSN_eq]
  rw [hstep_eq]
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set tk := snToC (snDiv zx k, snDiv zy k)
  have htk_err : ‖tk - z / (k : ℂ)‖ ≤ (2 + ez / (k : ℝ)) / (D : ℝ) := by
    have h1 : ‖tk - snToC (zx, zy) / (k : ℂ)‖ ≤ (2 : ℝ) / (D : ℝ) := by
      refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
      have hx := snDiv_err zx hk
      have hy := snDiv_err zy hk
      have hr : (tk - snToC (zx, zy) / (k : ℂ)).re = (snDiv zx k).toReal - zx.toReal / (k : ℝ) := by
        simp only [sub_re, tk, snToC, show (k : ℂ) = ((k : ℝ) : ℂ) from by norm_cast, Complex.div_ofReal_re]
      have hi : (tk - snToC (zx, zy) / (k : ℂ)).im = (snDiv zy k).toReal - zy.toReal / (k : ℝ) := by
        simp only [sub_im, tk, snToC, show (k : ℂ) = ((k : ℝ) : ℂ) from by norm_cast, Complex.div_ofReal_im]
      rw [hr, hi]
      have h2eq : (2 : ℝ) / (D : ℝ) = 1 / (D : ℝ) + 1 / (D : ℝ) := by ring
      linarith
    have h2 : ‖snToC (zx, zy) / (k : ℂ) - z / (k : ℂ)‖ ≤ (ez / (k : ℝ)) / (D : ℝ) := by
      rw [← sub_div, norm_div, Complex.norm_natCast]
      have := div_le_div_of_nonneg_right hz_err hkR.le
      calc ‖snToC (zx, zy) - z‖ / (k : ℝ) ≤ (ez / (D : ℝ)) / (k : ℝ) := this
        _ = (ez / (k : ℝ)) / (D : ℝ) := by ring
    have htri := norm_add_le (tk - snToC (zx, zy) / (k : ℂ)) (snToC (zx, zy) / (k : ℂ) - z / (k : ℂ))
    have hsum : tk - snToC (zx, zy) / (k : ℂ) + (snToC (zx, zy) / (k : ℂ) - z / (k : ℂ)) = tk - z / (k : ℂ) := by ring
    rw [hsum] at htri
    rw [add_div]; linarith
  have h1eq : snToC (snAdd ⟨false, D⟩ (cmulSN ax ay (snDiv zx k) (snDiv zy k)).1,
      (cmulSN ax ay (snDiv zx k) (snDiv zy k)).2) =
      1 + snToC (cmulSN ax ay (snDiv zx k) (snDiv zy k)) := by
    apply Complex.ext
    · simp only [snToC, add_re, one_re]
      rw [snAdd_toReal]
      have h1r : (⟨false, D⟩ : SN).toReal = 1 := by
        simp only [SN.toReal, SN.toInt, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, div_self D_ne_zero_real]
      rw [h1r]
    · simp only [snToC, add_im, one_im, zero_add]
  rw [h1eq, hp']
  have hsub : 1 + snToC (cmulSN ax ay (snDiv zx k) (snDiv zy k)) - (1 + p * (z / (k : ℂ))) =
      (snToC (cmulSN ax ay (snDiv zx k) (snDiv zy k)) - snToC (ax, ay) * tk) +
      (snToC (ax, ay) * (tk - z / (k : ℂ))) +
      ((snToC (ax, ay) - p) * (z / (k : ℂ))) := by ring
  rw [hsub]
  have hcm := cmulSN_err ax ay (snDiv zx k) (snDiv zy k)
  have ha_norm : ‖snToC (ax, ay)‖ ≤ pb + ep / (D : ℝ) := by
    have := norm_sub_norm_le (snToC (ax, ay)) p
    linarith
  have hm1 : ‖snToC (ax, ay) * (tk - z / (k : ℂ))‖ ≤
      ((pb + ep / (D : ℝ)) * (2 + ez / (k : ℝ))) / (D : ℝ) := by
    rw [norm_mul]
    have hprod := mul_le_mul ha_norm htk_err (norm_nonneg _) (by positivity)
    calc ‖snToC (ax, ay)‖ * ‖tk - z / (k : ℂ)‖ ≤ (pb + ep / (D : ℝ)) * ((2 + ez / (k : ℝ)) / (D : ℝ)) := hprod
      _ = ((pb + ep / (D : ℝ)) * (2 + ez / (k : ℝ))) / (D : ℝ) := by ring
  have hm2 : ‖(snToC (ax, ay) - p) * (z / (k : ℂ))‖ ≤
      (ep * ((3 / 4 : ℝ) / (k : ℝ))) / (D : ℝ) := by
    rw [norm_mul, norm_div, Complex.norm_natCast]
    have hzk : ‖z‖ / (k : ℝ) ≤ (3 / 4 : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right hz34 hkR.le
    have hprod := mul_le_mul hp_err hzk (by positivity) (by positivity)
    calc ‖snToC (ax, ay) - p‖ * (‖z‖ / (k : ℝ)) ≤ (ep / (D : ℝ)) * ((3 / 4 : ℝ) / (k : ℝ)) := hprod
      _ = (ep * ((3 / 4 : ℝ) / (k : ℝ))) / (D : ℝ) := by ring
  have htri1 := norm_add_le
    ((snToC (cmulSN ax ay (snDiv zx k) (snDiv zy k)) - snToC (ax, ay) * tk) +
      snToC (ax, ay) * (tk - z / (k : ℂ)))
    ((snToC (ax, ay) - p) * (z / (k : ℂ)))
  have htri2 := norm_add_le
    (snToC (cmulSN ax ay (snDiv zx k) (snDiv zy k)) - snToC (ax, ay) * tk)
    (snToC (ax, ay) * (tk - z / (k : ℂ)))
  simp only [add_div]; linarith

lemma sqStepSN_err {p : SN × SN} {y : ℂ} {e : ℝ}
    (hy : ‖y‖ ≤ 1) (he : ‖snToC p - y‖ ≤ e / (D : ℝ)) (he_nn : 0 ≤ e) :
    ‖snToC (cmulSN p.1 p.2 p.1 p.2) - y * y‖ ≤ (4 + (2 + e / (D : ℝ)) * e) / (D : ℝ) := by
  rcases p with ⟨a, b⟩
  have hcm := cmulSN_err a b a b
  have hsub : snToC (cmulSN a b a b) - y * y =
      (snToC (cmulSN a b a b) - snToC (a, b) * snToC (a, b)) +
      (snToC (a, b) - y) * (snToC (a, b) + y) := by ring
  rw [hsub]
  have hsum_n : ‖snToC (a, b) + y‖ ≤ 2 + e / (D : ℝ) := by
    have : snToC (a, b) + y = (snToC (a, b) - y) + (y + y) := by ring
    rw [this]
    have t1 := norm_add_le (snToC (a, b) - y) (y + y)
    have t2 := norm_add_le y y
    linarith
  have hm : ‖(snToC (a, b) - y) * (snToC (a, b) + y)‖ ≤ ((2 + e / (D : ℝ)) * e) / (D : ℝ) := by
    rw [norm_mul]
    have hp := mul_le_mul he hsum_n (norm_nonneg _) (by positivity)
    calc ‖snToC (a, b) - y‖ * ‖snToC (a, b) + y‖ ≤ (e / (D : ℝ)) * (2 + e / (D : ℝ)) := hp
      _ = ((2 + e / (D : ℝ)) * e) / (D : ℝ) := by ring
  have htri := norm_add_le (snToC (cmulSN a b a b) - snToC (a, b) * snToC (a, b))
    ((snToC (a, b) - y) * (snToC (a, b) + y))
  rw [add_div]; linarith

lemma cexpSN_err {w : ℂ} {wx wy : SN} (hwre : w.re ≤ 0) (hw6 : ‖w‖ ≤ 6)
    (hx : |wx.toReal - w.re| ≤ (51 : ℝ) / (D : ℝ))
    (hy : |wy.toReal - w.im| ≤ (51 : ℝ) / (D : ℝ)) :
    ‖snToC (cexpSN wx wy) - Complex.exp w‖ ≤ (450 : ℝ) / (D : ℝ) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  set z : ℂ := w / 8
  have hz34 : ‖z‖ ≤ 3 / 4 := by
    have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
    rw [norm_div, h8]; linarith
  set zx := snDiv wx 8
  set zy := snDiv wy 8
  have hz_err : ‖snToC (zx, zy) - z‖ ≤ (16 : ℝ) / (D : ℝ) := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 := snDiv_err wx (by norm_num : 0 < 8)
    have h2 := snDiv_err wy (by norm_num : 0 < 8)
    have hre : (snToC (zx, zy) - z).re = (zx.toReal - wx.toReal / 8) + (wx.toReal - w.re) / 8 := by
      have : z.re = w.re / 8 := by
        simp only [z, show (8 : ℂ) = ((8 : ℝ) : ℂ) from by norm_num, Complex.div_ofReal_re]
      simp only [sub_re, snToC, this]; ring
    have him : (snToC (zx, zy) - z).im = (zy.toReal - wy.toReal / 8) + (wy.toReal - w.im) / 8 := by
      have : z.im = w.im / 8 := by
        simp only [z, show (8 : ℂ) = ((8 : ℝ) : ℂ) from by norm_num, Complex.div_ofReal_im]
      simp only [sub_im, snToC, this]; ring
    rw [hre, him]
    have t1 := abs_add_le (zx.toReal - wx.toReal / 8) ((wx.toReal - w.re) / 8)
    have t2 := abs_add_le (zy.toReal - wy.toReal / 8) ((wy.toReal - w.im) / 8)
    have hx8 : |(wx.toReal - w.re) / 8| ≤ ((51 : ℝ) / 8) / (D : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have := div_le_div_of_nonneg_right hx (by norm_num : (0 : ℝ) ≤ 8)
      have heq : (51 : ℝ) / (D : ℝ) / 8 = ((51 : ℝ) / 8) / (D : ℝ) := by ring
      linarith
    have hy8 : |(wy.toReal - w.im) / 8| ≤ ((51 : ℝ) / 8) / (D : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have := div_le_div_of_nonneg_right hy (by norm_num : (0 : ℝ) ≤ 8)
      have heq : (51 : ℝ) / (D : ℝ) / 8 = ((51 : ℝ) / 8) / (D : ℝ) := by ring
      linarith
    have h16 : (16 : ℝ) / (D : ℝ) = (1 : ℝ) / (D : ℝ) + ((51 : ℝ) / 8) / (D : ℝ) +
        (1 : ℝ) / (D : ℝ) + ((51 : ℝ) / 8) / (D : ℝ) + (5 / 4 : ℝ) / (D : ℝ) := by ring
    have hpos : (0 : ℝ) ≤ (5 / 4 : ℝ) / (D : ℝ) := by positivity
    linarith
  -- Step-by-step exact Horner bounds
  have step_p : ∀ {p : ℂ} {pb : ℝ} {k : ℕ}, 0 < k → ‖p‖ ≤ pb →
      ‖1 + p * (z / (k : ℂ))‖ ≤ 1 + pb * ((3 / 4 : ℝ) / (k : ℝ)) := by
    intro p pb k hk hpb
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_one, norm_mul, norm_div, Complex.norm_natCast]
    have hzk : ‖z‖ / (k : ℝ) ≤ (3 / 4 : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right hz34 (by positivity)
    have hprod := mul_le_mul hpb hzk (by positivity) (le_trans (norm_nonneg p) hpb)
    linarith
  set p9 : ℂ := 1
  set p8 : ℂ := 1 + p9 * (z / 8)
  set p7 : ℂ := 1 + p8 * (z / 7)
  set p6 : ℂ := 1 + p7 * (z / 6)
  set p5 : ℂ := 1 + p6 * (z / 5)
  set p4 : ℂ := 1 + p5 * (z / 4)
  set p3 : ℂ := 1 + p4 * (z / 3)
  set p2 : ℂ := 1 + p3 * (z / 2)
  set p1 : ℂ := 1 + p2 * (z / 1)
  have hp9 : ‖p9‖ ≤ 1 := by simp [p9]
  have hp8 : ‖p8‖ ≤ 11 / 10 := le_trans (step_p (by norm_num : 0 < 8) hp9) (by norm_num)
  have hp7 : ‖p7‖ ≤ 113 / 100 := le_trans (step_p (by norm_num : 0 < 7) hp8) (by norm_num)
  have hp6 : ‖p6‖ ≤ 115 / 100 := le_trans (step_p (by norm_num : 0 < 6) hp7) (by norm_num)
  have hp5 : ‖p5‖ ≤ 118 / 100 := le_trans (step_p (by norm_num : 0 < 5) hp6) (by norm_num)
  have hp4 : ‖p4‖ ≤ 123 / 100 := le_trans (step_p (by norm_num : 0 < 4) hp5) (by norm_num)
  have hp3 : ‖p3‖ ≤ 132 / 100 := le_trans (step_p (by norm_num : 0 < 3) hp4) (by norm_num)
  have hp2 : ‖p2‖ ≤ 150 / 100 := le_trans (step_p (by norm_num : 0 < 2) hp3) (by norm_num)
  set q9 : SN × SN := (⟨false, D⟩, ⟨false, 0⟩)
  set q8 := hornerStepSN zx zy 8 q9
  set q7 := hornerStepSN zx zy 7 q8
  set q6 := hornerStepSN zx zy 6 q7
  set q5 := hornerStepSN zx zy 5 q6
  set q4 := hornerStepSN zx zy 4 q5
  set q3 := hornerStepSN zx zy 3 q4
  set q2 := hornerStepSN zx zy 2 q3
  set q1 := hornerStepSN zx zy 1 q2
  have hq9 : ‖snToC q9 - p9‖ ≤ (0 : ℝ) / (D : ℝ) := by
    have : snToC q9 = p9 := by
      apply Complex.ext <;> simp [q9, p9, snToC, SN.toReal, SN.toInt, div_self D_ne_zero_real]
    simp [this]
  have hq8 : ‖snToC q8 - p8‖ ≤ (9 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 8) hz34 hz_err hq9 hp9 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq7 : ‖snToC q7 - p7‖ ≤ (10 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 7) hz34 hz_err hq8 hp8 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq6 : ‖snToC q6 - p6‖ ≤ (11 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 6) hz34 hz_err hq7 hp7 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq5 : ‖snToC q5 - p5‖ ≤ (12 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 5) hz34 hz_err hq6 hp6 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq4 : ‖snToC q4 - p4‖ ≤ (14 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 4) hz34 hz_err hq5 hp5 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq3 : ‖snToC q3 - p3‖ ≤ (17 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 3) hz34 hz_err hq4 hp4 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq2 : ‖snToC q2 - p2‖ ≤ (24 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 2) hz34 hz_err hq3 hp3 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq1 : ‖snToC q1 - p1‖ ≤ (50 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 1) hz34 hz_err hq2 hp2 (by norm_num) (by norm_num) (by norm_num) (by simp [p1]))
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  -- Compare p1 to Complex.exp z
  have hp1_sum : p1 = ∑ m ∈ Finset.range 9, z ^ m / (m.factorial : ℂ) := by
    simpa [p1, p2, p3, p4, p5, p6, p7, p8, p9] using complex_horner_eq_sum z
  have hrem : ‖Complex.exp z - p1‖ ≤ (1 : ℝ) / (D : ℝ) := by
    rw [hp1_sum]
    have hb := Complex.exp_bound (by linarith : ‖z‖ ≤ 1) (n := 9) (by norm_num)
    have hp : ‖z‖ ^ 9 ≤ (3 / 4 : ℝ) ^ 9 := pow_le_pow_left₀ (norm_nonneg z) hz34 9
    have hc : (0 : ℝ) ≤ ((9 : ℕ).succ : ℝ) * (((9 : ℕ).factorial : ℝ) * (9 : ℕ))⁻¹ := by positivity
    have hnum : (3 / 4 : ℝ) ^ 9 * (((9 : ℕ).succ : ℝ) * (((9 : ℕ).factorial : ℝ) * (9 : ℕ))⁻¹) ≤
        (1 : ℝ) / (D : ℝ) := by norm_num [D, Nat.factorial]
    exact le_trans hb (le_trans (mul_le_mul_of_nonneg_right hp hc) hnum)
  have he1 : ‖snToC q1 - Complex.exp z‖ ≤ (51 : ℝ) / (D : ℝ) := by
    have hsub : snToC q1 - Complex.exp z = (snToC q1 - p1) - (Complex.exp z - p1) := by ring
    rw [hsub]
    have htri := norm_sub_le (snToC q1 - p1) (Complex.exp z - p1)
    have h51 : (51 : ℝ) / (D : ℝ) = 50 / (D : ℝ) + 1 / (D : ℝ) := by ring
    linarith
  have hnz1 : ‖Complex.exp z‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have : z.re ≤ 0 := by
      have : z.re = w.re / 8 := by
        simp only [z, show (8 : ℂ) = ((8 : ℝ) : ℂ) from by norm_num, Complex.div_ofReal_re]
      linarith
    exact Real.exp_le_one_iff.mpr this
  have hnz2 : ‖Complex.exp z * Complex.exp z‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg (Complex.exp z)]
  have hnz4 : ‖(Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)‖ ≤ 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg (Complex.exp z * Complex.exp z)]
  set e2 := cmulSN q1.1 q1.2 q1.1 q1.2
  set e4 := cmulSN e2.1 e2.2 e2.1 e2.2
  set e8 := cmulSN e4.1 e4.2 e4.1 e4.2
  have he2 : ‖snToC e2 - Complex.exp z * Complex.exp z‖ ≤ (107 : ℝ) / (D : ℝ) :=
    le_trans (sqStepSN_err hnz1 he1 (by norm_num)) (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have he4 : ‖snToC e4 - (Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)‖ ≤ (219 : ℝ) / (D : ℝ) :=
    le_trans (sqStepSN_err hnz2 he2 (by norm_num)) (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have he8 : ‖snToC e8 - ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) *
      ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z))‖ ≤ (450 : ℝ) / (D : ℝ) :=
    le_trans (sqStepSN_err hnz4 he4 (by norm_num)) (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hpow : ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) *
      ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) = Complex.exp w := by
    have : ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) *
        ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) = Complex.exp z ^ 8 := by ring
    rw [this, ← Complex.exp_nat_mul]; congr 1; simp [z]; ring
  have hcexp_eq : cexpSN wx wy = e8 := by
    simp only [cexpSN, forceSN_eq, zx, zy, q1, q2, q3, q4, q5, q6, q7, q8, q9, e2, e4, e8]
  rw [hcexp_eq, ← hpow]
  exact he8

def mNegSCivRaw (logIv : ℕ → Iv) (sm tm : ℤ) (m : ℕ) : CIv :=
  if m == 1 then CIv.one
  else
    let I := logIv m
    forceInt (intDivNat (I.lo + I.hi) 2) fun lmidI =>
    let lmid : ℕ := lmidI.toNat
    forceSN ⟨true, (sm.toNat * lmid) / D⟩ fun wx =>
    forceSN ⟨true, (tm.toNat * lmid) / D⟩ fun wy =>
    match cexpSN wx wy with
    | (ex, ey) =>
      forceSN ex fun ex => forceSN ey fun ey =>
      ⟨⟨ex.toInt - 450, ex.toInt + 450⟩, ⟨ey.toInt - 450, ey.toInt + 450⟩⟩

lemma mNegSCivRaw_mem {logIv : ℕ → Iv} {sm tm : ℤ} {m : ℕ}
    (hsm1 : (D : ℤ) / 2 ≤ sm) (hsm2 : sm ≤ (D : ℤ))
    (htm1 : 0 ≤ tm) (htm2 : tm ≤ (D : ℤ))
    (hlog : (logIv m).Mem (Real.log (m : ℝ)))
    (hlog42 : Real.log (m : ℝ) ≤ 42 / 10)
    (hlo0 : 0 ≤ (logIv m).lo)
    (hw100 : (logIv m).hi - (logIv m).lo ≤ 100)
    (hm : 1 ≤ m) :
    (mNegSCivRaw logIv sm tm m).Mem
      (Complex.exp (-(⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩ : ℂ) * (Real.log (m : ℝ) : ℂ))) := by
  by_cases hm1 : m = 1
  · subst hm1
    simp only [mNegSCivRaw, beq_self_eq_true, ↓reduceIte, Nat.cast_one, Real.log_one,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    exact CIv.one_mem
  · simp only [mNegSCivRaw, beq_iff_eq, hm1, ↓reduceIte, forceInt_eq, forceSN_eq,
      intDivNat_two]
    have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
    set s0 : ℂ := ⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩
    set I := logIv m
    have hsm0 : 0 ≤ sm := by omega
    have hlo_hi : I.lo ≤ I.hi := by
      have : (I.lo : ℝ) / (D : ℝ) ≤ (I.hi : ℝ) / (D : ℝ) := le_trans hlog.1 hlog.2
      have : (I.lo : ℝ) ≤ (I.hi : ℝ) := (div_le_div_iff_of_pos_right hD).mp this
      exact_mod_cast this
    set lmid : ℕ := ((I.lo + I.hi) / 2).toNat
    have hlmid_cast : (lmid : ℤ) = (I.lo + I.hi) / 2 := Int.toNat_of_nonneg (by omega)
    have hlm_err : |((lmid : ℝ) / (D : ℝ)) - Real.log (m : ℝ)| ≤ (50 : ℝ) / (D : ℝ) := by
      have h1 : I.lo ≤ (lmid : ℤ) ∧ (lmid : ℤ) ≤ I.hi := by omega
      have h2 : (lmid : ℤ) - I.lo ≤ 50 ∧ I.hi - (lmid : ℤ) ≤ 50 := by omega
      have h2a : ((lmid : ℝ) - (I.lo : ℝ)) / (D : ℝ) ≤ (50 : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2.1) hD.le
      have h2b : ((I.hi : ℝ) - (lmid : ℝ)) / (D : ℝ) ≤ (50 : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2.2) hD.le
      rw [sub_div] at h2a h2b
      rw [abs_le]
      constructor <;> linarith [hlog.1, hlog.2]
    have hsm_cast : ((sm.toNat : ℕ) : ℝ) = (sm : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsm0
    have htm_cast : ((tm.toNat : ℕ) : ℝ) = (tm : ℝ) := by exact_mod_cast Int.toNat_of_nonneg htm1
    set wx : SN := ⟨true, (sm.toNat * lmid) / D⟩
    set wy : SN := ⟨true, (tm.toNat * lmid) / D⟩
    set w : ℂ := -s0 * (Real.log (m : ℝ) : ℂ)
    have hlognn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hwre : w.re ≤ 0 := by
      have : w.re = -(((sm : ℝ) / (D : ℝ)) * Real.log (m : ℝ)) := by
        simp only [w, s0, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, neg_mul]
      rw [this]
      have : (0 : ℝ) ≤ (sm : ℝ) / (D : ℝ) := div_nonneg (by exact_mod_cast hsm0) hD.le
      nlinarith
    have hw6 : ‖w‖ ≤ 6 := by
      rw [norm_mul, norm_neg, Complex.norm_of_nonneg hlognn]
      have hsre : 0 ≤ s0.re ∧ s0.re ≤ 1 :=
        ⟨div_nonneg (by exact_mod_cast hsm0) hD.le, (div_le_one hD).mpr (by exact_mod_cast hsm2)⟩
      have hsim : 0 ≤ s0.im ∧ s0.im ≤ 1 :=
        ⟨div_nonneg (by exact_mod_cast htm1) hD.le, (div_le_one hD).mpr (by exact_mod_cast htm2)⟩
      have hs_sq : ‖s0‖ ^ 2 ≤ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      have hsq : (‖s0‖ * Real.log (m : ℝ)) ^ 2 ≤ 6 ^ 2 := by
        have h1 : ‖s0‖ ^ 2 * (Real.log (m : ℝ)) ^ 2 ≤ 2 * (42 / 10 : ℝ) ^ 2 :=
          mul_le_mul hs_sq (pow_le_pow_left₀ hlognn hlog42 2) (by positivity) (by norm_num)
        nlinarith
      nlinarith [mul_nonneg (norm_nonneg s0) hlognn]
    have hwx_err : |wx.toReal - w.re| ≤ (51 : ℝ) / (D : ℝ) := by
      have hw_r : w.re = -(((sm : ℝ) / (D : ℝ)) * Real.log (m : ℝ)) := by
        simp only [w, s0, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, neg_mul]
      have hdiv := nat_div_err (sm.toNat * lmid) D (by norm_num [D])
      have h1 : |wx.toReal - -(((sm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ)))| ≤ (1 : ℝ) / (D : ℝ) := by
        have heq : wx.toReal - -(((sm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) =
            -((((sm.toNat * lmid) / D : ℕ) : ℝ) - ((sm.toNat * lmid : ℕ) : ℝ) / (D : ℝ)) / (D : ℝ) := by
          simp only [wx, SN.toReal, SN.toInt, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
            Nat.cast_mul, hsm_cast]
          ring
        rw [heq, neg_div, abs_neg, abs_div, abs_of_pos hD]
        exact div_le_div_of_nonneg_right hdiv hD.le
      have h2 : |-(((sm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) - w.re| ≤ (50 : ℝ) / (D : ℝ) := by
        rw [hw_r]
        have heq : -(((sm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) - -(((sm : ℝ) / (D : ℝ)) * Real.log (m : ℝ)) =
            -((sm : ℝ) / (D : ℝ)) * (((lmid : ℝ) / (D : ℝ)) - Real.log (m : ℝ)) := by ring
        rw [heq, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by exact_mod_cast hsm0) hD.le)]
        have hle1 : (sm : ℝ) / (D : ℝ) ≤ 1 := (div_le_one hD).mpr (by exact_mod_cast hsm2)
        nlinarith [abs_nonneg (((lmid : ℝ) / (D : ℝ)) - Real.log (m : ℝ))]
      have htri := abs_add_le (wx.toReal - -(((sm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))))
        (-(((sm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) - w.re)
      have hsum : wx.toReal - -(((sm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) +
          (-(((sm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) - w.re) = wx.toReal - w.re := by ring
      rw [hsum] at htri
      have h51 : (51 : ℝ) / (D : ℝ) = 1 / (D : ℝ) + 50 / (D : ℝ) := by ring
      linarith
    have hwy_err : |wy.toReal - w.im| ≤ (51 : ℝ) / (D : ℝ) := by
      have hw_i : w.im = -(((tm : ℝ) / (D : ℝ)) * Real.log (m : ℝ)) := by
        simp only [w, s0, Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_add, neg_mul]
      have hdiv := nat_div_err (tm.toNat * lmid) D (by norm_num [D])
      have h1 : |wy.toReal - -(((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ)))| ≤ (1 : ℝ) / (D : ℝ) := by
        have heq : wy.toReal - -(((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) =
            -((((tm.toNat * lmid) / D : ℕ) : ℝ) - ((tm.toNat * lmid : ℕ) : ℝ) / (D : ℝ)) / (D : ℝ) := by
          simp only [wy, SN.toReal, SN.toInt, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
            Nat.cast_mul, htm_cast]
          ring
        rw [heq, neg_div, abs_neg, abs_div, abs_of_pos hD]
        exact div_le_div_of_nonneg_right hdiv hD.le
      have h2 : |-(((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) - w.im| ≤ (50 : ℝ) / (D : ℝ) := by
        rw [hw_i]
        have heq : -(((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) - -(((tm : ℝ) / (D : ℝ)) * Real.log (m : ℝ)) =
            -((tm : ℝ) / (D : ℝ)) * (((lmid : ℝ) / (D : ℝ)) - Real.log (m : ℝ)) := by ring
        rw [heq, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by exact_mod_cast htm1) hD.le)]
        have hle1 : (tm : ℝ) / (D : ℝ) ≤ 1 := (div_le_one hD).mpr (by exact_mod_cast htm2)
        nlinarith [abs_nonneg (((lmid : ℝ) / (D : ℝ)) - Real.log (m : ℝ))]
      have htri := abs_add_le (wy.toReal - -(((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))))
        (-(((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) - w.im)
      have hsum : wy.toReal - -(((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) +
          (-(((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) - w.im) = wy.toReal - w.im := by ring
      rw [hsum] at htri
      have h51 : (51 : ℝ) / (D : ℝ) = 1 / (D : ℝ) + 50 / (D : ℝ) := by ring
      linarith
    have herr := cexpSN_err hwre hw6 hwx_err hwy_err
    have hre_e : |(Complex.exp w).re - (cexpSN wx wy).1.toReal| ≤ (450 : ℝ) / (D : ℝ) := by
      have h1 : |(snToC (cexpSN wx wy) - Complex.exp w).re| ≤ (450 : ℝ) / (D : ℝ) :=
        le_trans (Complex.abs_re_le_norm _) herr
      simpa only [sub_re, snToC, abs_sub_comm] using h1
    have him_e : |(Complex.exp w).im - (cexpSN wx wy).2.toReal| ≤ (450 : ℝ) / (D : ℝ) := by
      have h1 : |(snToC (cexpSN wx wy) - Complex.exp w).im| ≤ (450 : ℝ) / (D : ℝ) :=
        le_trans (Complex.abs_im_le_norm _) herr
      simpa only [sub_im, snToC, abs_sub_comm] using h1
    have hre_ab := abs_le.mp hre_e
    have him_ab := abs_le.mp him_e
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [SN.toReal, Int.cast_sub, Int.cast_add, Int.cast_ofNat, sub_div, add_div] at hre_ab him_ab ⊢ <;>
      linarith

lemma exp_neg_log_mul_factor {s0 : ℂ} {p m : ℕ} (hp : 0 < p) (hm : 1 ≤ m) (hd : m % p = 0) :
    Complex.exp (-s0 * (Real.log (m : ℝ) : ℂ)) =
    Complex.exp (-s0 * (Real.log (p : ℝ) : ℂ)) * Complex.exp (-s0 * (Real.log ((m / p : ℕ) : ℝ) : ℂ)) := by
  have hm_eq : m = p * (m / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm
  have hqpos : 0 < m / p := by
    by_contra h0
    have hz : m / p = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hm_eq; exact absurd hm_eq (by omega)
  have hpR : (p : ℝ) ≠ 0 := by positivity
  have hqR : ((m / p : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← Complex.exp_add]
  congr 1
  have hlog : Real.log (m : ℝ) = Real.log (p : ℝ) + Real.log ((m / p : ℕ) : ℝ) := by
    conv_lhs => rw [hm_eq, Nat.cast_mul]
    exact Real.log_mul hpR hqR
  rw [hlog]; push_cast; ring

def computeLhsUb (q : ℕ) (logIv : ℕ → Iv) : ℤ :=
  let s0 : ℤ := (D / 2 : ℕ)
  let sumUb := sumInt ((coprimeList q).map fun a =>
    let m := 3 * q + a
    let r := realExpDiv8 ((Iv.pt s0).mul (logIv m)).neg
    intDivNat r.hi m + 1)
  (3163 * (q : ℤ) * sumUb) / 18000 + 2

lemma computeLhsUb_sound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {logIv : ℕ → Iv} (hq : 0 < q)
    (hlog : ∀ m, 1 ≤ m → m ≤ 4 * q → (logIv m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 42 / 10)
    {s : ℂ} (hs1 : 1 / 2 ≤ s.re) (hs2 : s.re < 1) (ht1 : 0 < s.im) (ht2 : s.im ≤ 1) :
    ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) ≤
    (computeLhsUb q logIv : ℝ) / (D : ℝ) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hnorm_prod : ‖s‖ * ‖s + 1‖ ≤ 3163 / 1000 := by
    have h1 : ‖s‖ ^ 2 ≤ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    have h2 : ‖s + 1‖ ^ 2 ≤ 5 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, add_zero]
      nlinarith
    have hsq : (‖s‖ * ‖s + 1‖) ^ 2 ≤ (3163 / 1000 : ℝ) ^ 2 := by
      have : ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 ≤ 2 * 5 := mul_le_mul h1 h2 (by positivity) (by norm_num)
      nlinarith
    nlinarith [mul_nonneg (norm_nonneg s) (norm_nonneg (s + 1))]
  have hsum_eq : (q : ℝ) ^ (-s.re) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) =
      (q : ℝ) * ∑ a ∈ coprimeFinset q, Real.exp (-s.re * Real.log ((3 * q + a : ℕ) : ℝ)) / ((3 * q + a : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have hfilt : ∑ a ∈ Finset.Icc 1 q, (q : ℝ) ^ (-s.re) * (‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) =
        ∑ a ∈ coprimeFinset q, (q : ℝ) ^ (-s.re) * (‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) := by
      unfold coprimeFinset
      exact (Finset.sum_filter_of_ne fun a _ hne => by_contra fun hnc =>
        hne (by simp [chi_eq_zero_of_not_coprime χ hnc])).symm
    rw [hfilt]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hcop := (Finset.mem_filter.mp ha).2
    rw [norm_chi_eq_one_of_coprime χ hcop, one_mul]
    set m := 3 * q + a
    have hmR : (0 : ℝ) < (m : ℝ) := by positivity
    have hfrac : (3 : ℝ) + (a : ℝ) / (q : ℝ) = (m : ℝ) / (q : ℝ) := by
      simp only [m]; push_cast; field_simp [ne_of_gt hqR]
    rw [hfrac, Real.rpow_def_of_pos hqR, Real.rpow_def_of_pos (div_pos hmR hqR),
      Real.log_div (ne_of_gt hmR) (ne_of_gt hqR), ← Real.exp_add]
    have hexp_eq : Real.log (q : ℝ) * (-s.re) + (Real.log (m : ℝ) - Real.log (q : ℝ)) * (-s.re - 1) =
        Real.log (q : ℝ) + (-s.re * Real.log (m : ℝ)) - Real.log (m : ℝ) := by ring
    rw [hexp_eq, Real.exp_sub, Real.exp_add, Real.exp_log hqR, Real.exp_log hmR, mul_div_assoc]
  have hsum_le : ∑ a ∈ coprimeFinset q,
      Real.exp (-s.re * Real.log ((3 * q + a : ℕ) : ℝ)) / ((3 * q + a : ℕ) : ℝ) ≤
      (sumInt ((coprimeList q).map fun a =>
        let m := 3 * q + a
        intDivNat (realExpDiv8 ((Iv.pt (D / 2 : ℕ)).mul (logIv m)).neg).hi m + 1) : ℝ) / (D : ℝ) := by
    rw [sum_coprimeFinset_eq_list]
    apply sumInt_le
    intro a ha
    have haI : 1 ≤ a ∧ a ≤ q := by
      have := List.mem_filter.mp ha
      rcases List.mem_map.mp this.1 with ⟨j, hj, rfl⟩
      have := List.mem_range.mp hj; omega
    set m := 3 * q + a
    have hm1 : 1 ≤ m := by omega
    have hm4 : m ≤ 4 * q := by omega
    have hln := Real.log_nonneg (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
    have habs : |-(1 / 2 : ℝ) * Real.log (m : ℝ)| ≤ 6 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hln]
      linarith [(hlog m hm1 hm4).2]
    have hrm := realExpDiv8_mem (by simpa [neg_mul] using (Iv.half_mem.mul_mem (hlog m hm1 hm4).1).neg_mem) habs
    have h1 : Real.exp (-s.re * Real.log (m : ℝ)) ≤
        ((realExpDiv8 ((Iv.pt (D / 2 : ℕ)).mul (logIv m)).neg).hi : ℝ) / (D : ℝ) :=
      le_trans (Real.exp_le_exp.mpr (by nlinarith)) hrm.2
    exact Iv.divNat_ub_nonneg (by omega : 0 < m) h1
  set sumUb := sumInt ((coprimeList q).map fun a =>
    let m := 3 * q + a
    intDivNat (realExpDiv8 ((Iv.pt (D / 2 : ℕ)).mul (logIv m)).neg).hi m + 1)
  have hsum_nn : 0 ≤ ∑ a ∈ coprimeFinset q,
      Real.exp (-s.re * Real.log ((3 * q + a : ℕ) : ℝ)) / ((3 * q + a : ℕ) : ℝ) :=
    Finset.sum_nonneg fun a _ => by positivity
  have h1 : ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) =
      (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * ((q : ℝ) *
        ∑ a ∈ coprimeFinset q, Real.exp (-s.re * Real.log ((3 * q + a : ℕ) : ℝ)) / ((3 * q + a : ℕ) : ℝ)) := by
    rw [mul_assoc (‖s‖ * ‖s + 1‖ / 12), hsum_eq]
    have hsp : (s.re + 1 : ℝ) ≠ 0 := by linarith
    field_simp [hsp]
  rw [h1]
  have hfac : ‖s‖ * ‖s + 1‖ / (12 * (s.re + 1)) ≤ 3163 / 18000 := by
    have hden : (18 : ℝ) ≤ 12 * (s.re + 1) := by linarith
    calc ‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))
        ≤ (3163 / 1000) / (12 * (s.re + 1)) := div_le_div_of_nonneg_right hnorm_prod (by linarith)
      _ ≤ (3163 / 1000) / 18 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
      _ = 3163 / 18000 := by norm_num
  have hprod : (‖s‖ * ‖s + 1‖ / (12 * (s.re + 1))) * ((q : ℝ) *
      ∑ a ∈ coprimeFinset q, Real.exp (-s.re * Real.log ((3 * q + a : ℕ) : ℝ)) / ((3 * q + a : ℕ) : ℝ)) ≤
      (3163 / 18000 : ℝ) * ((q : ℝ) * ((sumUb : ℝ) / (D : ℝ))) :=
    mul_le_mul hfac (mul_le_mul_of_nonneg_left hsum_le hqR.le) (by positivity) (by norm_num)
  refine le_trans hprod ?_
  unfold computeLhsUb
  have hdiv := (int_ediv_bounds (3163 * (q : ℤ) * sumUb) (by norm_num : 0 < 18000)).2
  have hdivR : (3163 * (q : ℝ) * (sumUb : ℝ)) / 18000 ≤
      (((3163 * (q : ℤ) * sumUb) / 18000 + 2 : ℤ) : ℝ) := by
    have h1' : 3163 * (q : ℝ) * (sumUb : ℝ) ≤
        (((3163 * (q : ℤ) * sumUb) / 18000 + 1 : ℤ) : ℝ) * 18000 := by
      simpa [Int.cast_mul, Int.cast_ofNat] using hdiv
    have h2' : (((3163 * (q : ℤ) * sumUb) / 18000 + 1 : ℤ) : ℝ) ≤
        (((3163 * (q : ℤ) * sumUb) / 18000 + 2 : ℤ) : ℝ) := by push_cast; linarith
    linarith
  calc (3163 / 18000 : ℝ) * ((q : ℝ) * ((sumUb : ℝ) / (D : ℝ)))
      = ((3163 * (q : ℝ) * (sumUb : ℝ)) / 18000) / (D : ℝ) := by ring
    _ ≤ (((3163 * (q : ℤ) * sumUb) / 18000 + 2 : ℤ) : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_right hdivR hD.le

inductive Cert where
  | leaf (ux uy : ℤ)
  | splitRe (c1 c2 : Cert)
  | splitIm (c1 c2 : Cert)
deriving DecidableEq, Repr

lemma CIv.negOne_mem : (⟨Iv.pt (-(D : ℤ)), Iv.pt 0⟩ : CIv).Mem (-1 : ℂ) := by
  refine ⟨?_, by simpa using Iv.zero_mem⟩
  have hre : ((-1 : ℂ)).re = ((-(D : ℤ) : ℤ) : ℝ) / (D : ℝ) := by
    simp only [neg_re, one_re, Int.cast_neg, Int.cast_natCast, neg_div, div_self D_ne_zero_real]
  simpa [hre] using Iv.pt_mem (-(D : ℤ))

lemma zeta5_bounds {z : ℂ} (hz : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0) (hn : ‖z‖ = 1) :
    (4 * z.re + 1) ^ 2 = 5 ∧ z.re ^ 2 + z.im ^ 2 = 1 := by
  have hnsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hn
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simpa [sq] using this
  have hconj : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  set c := starRingEnd ℂ z
  have h4 : z ^ 4 * c ^ 2 = z ^ 2 := by
    calc z ^ 4 * c ^ 2 = z ^ 2 * (z * c) ^ 2 := by ring
      _ = z ^ 2 := by rw [hconj]; ring
  have h3 : z ^ 3 * c ^ 2 = z := by
    calc z ^ 3 * c ^ 2 = z * (z * c) ^ 2 := by ring
      _ = z := by rw [hconj]; ring
  have h2 : z ^ 2 * c ^ 2 = 1 := by
    calc z ^ 2 * c ^ 2 = (z * c) ^ 2 := by ring
      _ = 1 := by rw [hconj]; ring
  have h1c : z * c ^ 2 = c := by
    calc z * c ^ 2 = (z * c) * c := by ring
      _ = c := by rw [hconj]; ring
  have hquad : (z + c) ^ 2 + (z + c) - 1 = 0 := by
    have hm := congrArg (· * c ^ 2) hz
    simp only [zero_mul, add_mul, one_mul] at hm
    rw [h4, h3, h2, h1c] at hm
    linear_combination hm + 2 * hconj
  have hsum : z + c = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [c, two_mul]
  rw [hsum] at hquad
  have hr := congrArg Complex.re hquad
  simp only [sub_re, add_re, sq, mul_re, ofReal_re, ofReal_im, one_re, zero_re, mul_zero,
    sub_zero] at hr
  exact ⟨by linarith, hnsq⟩

/-! ### Section 4B: 2nd-Order Taylor Centered-Form Engine (`G, G', G'', G'''`, `powFact7`, shared `M3Main`/`lhsUb`) -/

noncomputable def Gpppfun (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (∑ a ∈ coprimeFinset q, χ (a : ZMod q) * (
    (∑ n ∈ Finset.range 3, (-((Real.log ((q * n + a : ℕ) : ℝ) : ℂ) ^ 3)) *
      Complex.exp (-s * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ))) +
    (3 * ((q : ℂ) / (12 * ((3 * q + a : ℕ) : ℂ))) * ((Real.log ((3 * q + a : ℕ) : ℝ) : ℂ) ^ 2) -
      ((Real.log ((3 * q + a : ℕ) : ℝ) : ℂ) ^ 3) *
        ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * ((3 * q + a : ℕ) : ℂ)))) *
      Complex.exp (-s * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ)))) +
  (-3 : ℂ) * Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ)) * (
    (-((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 3)) * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) +
    3 * ((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 2) *
      (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) -
    3 * (Real.log ((3 * q : ℕ) : ℝ) : ℂ) *
      (∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k) +
    (∑ k ∈ Finset.range 2, (-(((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ)) * Ak q χ (k + 3) * (1 - s) ^ k))

lemma hasDerivAt_poly1sub_deriv2 {A : ℕ → ℂ} (s : ℂ) :
    HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * A (k + 2) * (1 - z) ^ k)
      (∑ k ∈ Finset.range 2, (-(((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ)) * A (k + 3) * (1 - s) ^ k) s := by
  have hterm : ∀ k ∈ Finset.range 3,
      HasDerivAt (fun z : ℂ => (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * A (k + 2) * (1 - z) ^ k)
        ((((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * A (k + 2) * ((k : ℂ) * (1 - s) ^ (k - 1) * (-1))) s := fun k _ =>
    ((hasDerivAt_one_sub s).pow k).const_mul _
  have hsum := HasDerivAt.fun_sum hterm
  have heq : ∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * A (k + 2) * ((k : ℂ) * (1 - s) ^ (k - 1) * (-1)) =
      ∑ k ∈ Finset.range 2, (-(((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ)) * A (k + 3) * (1 - s) ^ k := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; ring
  exact heq ▸ hsum

lemma hasDerivAt_Gppfun (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    HasDerivAt (Gppfun q χ) (Gpppfun q χ s) s := by
  unfold Gppfun Gpppfun
  apply HasDerivAt.fun_add
  · apply HasDerivAt.fun_sum
    intro a _
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_add
    · apply HasDerivAt.fun_sum
      intro n _
      set L : ℂ := (Real.log ((q * n + a : ℕ) : ℝ) : ℂ)
      have hm := (hasDerivAt_cexp_neg_mul L s).const_mul (L ^ 2)
      have heq : L ^ 2 * (-L * Complex.exp (-s * L)) = -(L ^ 3) * Complex.exp (-s * L) := by ring
      exact heq ▸ hm
    · set c : ℂ := (q : ℂ) / (12 * ((3 * q + a : ℕ) : ℂ))
      set L : ℂ := (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ)
      have hlin : HasDerivAt
          (fun z : ℂ => L ^ 2 * ((1 / 2 : ℂ) + (q : ℂ) * z / (12 * ((3 * q + a : ℕ) : ℂ))) - 2 * c * L)
          (L ^ 2 * c) s := by
        have hfn : (fun z : ℂ => L ^ 2 * ((1 / 2 : ℂ) + (q : ℂ) * z / (12 * ((3 * q + a : ℕ) : ℂ))) - 2 * c * L) =
            (fun z : ℂ => (L ^ 2 * (1 / 2 : ℂ) - 2 * c * L) + (L ^ 2 * c) * z) := by
          funext z; simp [c]; ring
        rw [hfn]
        have h1 := (hasDerivAt_const s (L ^ 2 * (1 / 2 : ℂ) - 2 * c * L)).fun_add ((hasDerivAt_id' s).const_mul (L ^ 2 * c))
        simpa only [zero_add, mul_one] using h1
      have hexp := hasDerivAt_cexp_neg_mul L s
      have hm := hlin.fun_mul hexp
      have heq : (L ^ 2 * c) * Complex.exp (-s * L) +
          (L ^ 2 * ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * ((3 * q + a : ℕ) : ℂ))) - 2 * c * L) * (-L * Complex.exp (-s * L)) =
          (3 * c * L ^ 2 - L ^ 3 * ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * ((3 * q + a : ℕ) : ℂ)))) * Complex.exp (-s * L) := by
        ring
      exact heq ▸ hm
  · set L3 : ℂ := (Real.log ((3 * q : ℕ) : ℝ) : ℂ)
    have h1 : HasDerivAt (fun z : ℂ => (-3 : ℂ) * Complex.exp (-z * L3))
        ((-3 : ℂ) * (-L3 * Complex.exp (-s * L3))) s :=
      (hasDerivAt_cexp_neg_mul L3 s).const_mul (-3 : ℂ)
    have h2a := (hasDerivAt_poly1sub (A := Ak q χ) s).const_mul (L3 ^ 2)
    have h2b := (hasDerivAt_poly1sub_deriv (A := Ak q χ) s).const_mul (2 * L3)
    have h2c := hasDerivAt_poly1sub_deriv2 (A := Ak q χ) s
    have hm := h1.fun_mul ((h2a.fun_sub h2b).fun_add h2c)
    have heq : ((-3 : ℂ) * (-L3 * Complex.exp (-s * L3))) *
          (L3 ^ 2 * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) -
           2 * L3 * (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) +
           ∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k) +
        ((-3 : ℂ) * Complex.exp (-s * L3)) *
          (L3 ^ 2 * (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) -
           2 * L3 * (∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k) +
           ∑ k ∈ Finset.range 2, (-(((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ)) * Ak q χ (k + 3) * (1 - s) ^ k) =
        (-3 : ℂ) * Complex.exp (-s * L3) *
          (-(L3 ^ 3) * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) +
           3 * L3 ^ 2 * (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) -
           3 * L3 * (∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k) +
           ∑ k ∈ Finset.range 2, (-(((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ)) * Ak q χ (k + 3) * (1 - s) ^ k) := by
      ring
    exact heq ▸ hm

lemma taylor2_bound {G G' G'' G''' : ℂ → ℂ} {s₀ s : ℂ} {M₃ : ℝ}
    (hG : ∀ z, HasDerivAt G (G' z) z)
    (hG' : ∀ z, HasDerivAt G' (G'' z) z)
    (hG'' : ∀ z, HasDerivAt G'' (G''' z) z)
    (hcont1 : Continuous G')
    (hcont2 : Continuous G'')
    (hb : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ‖G''' (s₀ + (τ : ℂ) * (s - s₀))‖ ≤ M₃) :
    ‖G s - G s₀ - G' s₀ * (s - s₀) - G'' s₀ * (s - s₀) ^ 2 / 2‖ ≤ M₃ * ‖s - s₀‖ ^ 3 / 6 := by
  set Δ : ℂ := s - s₀
  set γ : ℝ → ℂ := fun τ => s₀ + (τ : ℂ) * Δ
  have hγ : ∀ τ : ℝ, HasDerivAt γ Δ τ := by
    intro τ
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
    have h2 := (hasDerivAt_const τ s₀).fun_add (h1.mul_const Δ)
    simpa only [γ, zero_add, one_mul] using h2
  have hγ_cont : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hstep1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖G'' (γ τ) - G'' s₀‖ ≤ M₃ * ‖Δ‖ * τ := by
    intro τ hτ
    have hφ : ∀ t : ℝ, HasDerivAt (fun u : ℝ => G'' (γ u)) (G''' (γ t) * Δ) t := fun t => by
      have hc := (hG'' (γ t)).scomp t (hγ t)
      simpa only [Function.comp_def, smul_eq_mul, mul_comm] using hc
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => G'' (γ t)) (f' := fun t : ℝ => G''' (γ t) * Δ)
      (s := Set.Icc (0 : ℝ) τ) (C := M₃ * ‖Δ‖)
      (fun t _ => (hφ t).hasDerivWithinAt)
      (fun t ht => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb t ht.1 (le_trans ht.2 hτ.2)) (norm_nonneg Δ))
      (convex_Icc 0 τ) ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩
    have hγ0 : γ 0 = s₀ := by simp [γ]
    rw [hγ0, sub_zero, Real.norm_of_nonneg hτ.1] at hle
    exact hle
  set φ₁ : ℝ → ℂ := fun τ => G' (γ τ) - G' s₀ - (τ : ℂ) * (G'' s₀ * Δ)
  have hφ₁ : ∀ τ : ℝ, HasDerivAt φ₁ ((G'' (γ τ) - G'' s₀) * Δ) τ := by
    intro τ
    have h1 : HasDerivAt (fun t : ℝ => G' (γ t)) (G'' (γ τ) * Δ) τ := by
      have hc := (hG' (γ τ)).scomp τ (hγ τ)
      simpa only [Function.comp_def, smul_eq_mul, mul_comm] using hc
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * (G'' s₀ * Δ)) (G'' s₀ * Δ) τ := by
      have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
      have h2' := hc.mul_const (G'' s₀ * Δ); rw [one_mul] at h2'; exact h2'
    have h3 := (h1.fun_sub (hasDerivAt_const τ (G' s₀))).fun_sub h2
    have heq : G'' (γ τ) * Δ - 0 - G'' s₀ * Δ = (G'' (γ τ) - G'' s₀) * Δ := by ring
    exact heq ▸ h3
  have hstep2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖φ₁ τ‖ ≤ M₃ * ‖Δ‖ ^ 2 * τ ^ 2 / 2 := by
    intro τ hτ
    have hint : IntervalIntegrable (fun u : ℝ => (G'' (γ u) - G'' s₀) * Δ) MeasureTheory.volume 0 τ :=
      (((hcont2.comp hγ_cont).sub continuous_const).mul continuous_const).intervalIntegrable 0 τ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hφ₁ u) hint
    have hφ0 : φ₁ 0 = 0 := by simp [φ₁, γ]
    rw [hφ0, sub_zero] at hftc
    rw [← hftc]
    have hnb : ∀ u ∈ Set.Ioc (0 : ℝ) τ, ‖(G'' (γ u) - G'' s₀) * Δ‖ ≤ (M₃ * ‖Δ‖ ^ 2) * u := by
      intro u hu
      rw [norm_mul]
      have h1 := hstep1 u ⟨hu.1.le, le_trans hu.2 hτ.2⟩
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg Δ)
      calc ‖G'' (γ u) - G'' s₀‖ * ‖Δ‖ ≤ M₃ * ‖Δ‖ * u * ‖Δ‖ := h2
        _ = M₃ * ‖Δ‖ ^ 2 * u := by ring
    have hbi : IntervalIntegrable (fun u : ℝ => M₃ * ‖Δ‖ ^ 2 * u) MeasureTheory.volume 0 τ :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 τ
    have hle := intervalIntegral.norm_integral_le_of_norm_le hτ.1 (Filter.Eventually.of_forall hnb) hbi
    have hval : ∫ u in (0 : ℝ)..τ, M₃ * ‖Δ‖ ^ 2 * u = M₃ * ‖Δ‖ ^ 2 * τ ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    linarith
  set ψ : ℝ → ℂ := fun τ => G (γ τ) - G s₀ - (τ : ℂ) * (G' s₀ * Δ) - ((τ : ℂ) ^ 2 / 2) * (G'' s₀ * Δ ^ 2)
  have hψ : ∀ τ : ℝ, HasDerivAt ψ (φ₁ τ * Δ) τ := by
    intro τ
    have h1 : HasDerivAt (fun t : ℝ => G (γ t)) (G' (γ τ) * Δ) τ := by
      have hc := (hG (γ τ)).scomp τ (hγ τ)
      simpa only [Function.comp_def, smul_eq_mul, mul_comm] using hc
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * (G' s₀ * Δ)) (G' s₀ * Δ) τ := by
      have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
      have h2' := hc.mul_const (G' s₀ * Δ); rw [one_mul] at h2'; exact h2'
    have h3 : HasDerivAt (fun t : ℝ => ((t : ℂ) ^ 2 / 2) * (G'' s₀ * Δ ^ 2)) ((τ : ℂ) * (G'' s₀ * Δ ^ 2)) τ := by
      have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
      have hp := ((hc.pow 2).div_const (2 : ℂ)).mul_const (G'' s₀ * Δ ^ 2)
      have heq : (↑2 * (τ : ℂ) ^ (2 - 1) * 1 / 2) * (G'' s₀ * Δ ^ 2) = (τ : ℂ) * (G'' s₀ * Δ ^ 2) := by
        norm_num
      exact heq ▸ hp
    have hall := ((h1.fun_sub (hasDerivAt_const τ (G s₀))).fun_sub h2).fun_sub h3
    have heq : G' (γ τ) * Δ - 0 - G' s₀ * Δ - (τ : ℂ) * (G'' s₀ * Δ ^ 2) = φ₁ τ * Δ := by
      simp only [φ₁]; ring
    exact heq ▸ hall
  have hφ₁_cont : Continuous φ₁ :=
    ((hcont1.comp hγ_cont).sub continuous_const).sub (Complex.continuous_ofReal.mul continuous_const)
  have hint : IntervalIntegrable (fun τ : ℝ => φ₁ τ * Δ) MeasureTheory.volume 0 1 :=
    (hφ₁_cont.mul continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hψ τ) hint
  have hψ0 : ψ 0 = 0 := by simp [ψ, γ]
  have hψ1 : ψ 1 = G s - G s₀ - G' s₀ * Δ - G'' s₀ * Δ ^ 2 / 2 := by
    simp only [ψ, γ, Δ, Complex.ofReal_one, one_mul, one_pow, add_sub_cancel]; ring
  rw [hψ1, hψ0, sub_zero] at hftc
  rw [← hftc]
  have hnb : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ‖φ₁ τ * Δ‖ ≤ (M₃ * ‖Δ‖ ^ 3 / 2) * τ ^ 2 := by
    intro τ hτ
    rw [norm_mul]
    have h1 := hstep2 τ ⟨hτ.1.le, hτ.2⟩
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg Δ)
    calc ‖φ₁ τ‖ * ‖Δ‖ ≤ M₃ * ‖Δ‖ ^ 2 * τ ^ 2 / 2 * ‖Δ‖ := h2
      _ = (M₃ * ‖Δ‖ ^ 3 / 2) * τ ^ 2 := by ring
  have hbi : IntervalIntegrable (fun τ : ℝ => (M₃ * ‖Δ‖ ^ 3 / 2) * τ ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Filter.Eventually.of_forall hnb) hbi
  have hval : ∫ τ in (0 : ℝ)..1, (M₃ * ‖Δ‖ ^ 3 / 2) * τ ^ 2 = M₃ * ‖Δ‖ ^ 3 / 6 := by
    rw [intervalIntegral.integral_const_mul, integral_pow 2]; norm_num; ring
  linarith

def powFact7 (logIv : ℕ → Iv) (sm tm : ℤ) (p2 p3 p5 p7 p13 p17 p19 : CIv) : ℕ → ℕ → CIv
  | 0, m => mNegSCivRaw logIv sm tm m
  | fuel + 1, m =>
    if m == 1 then CIv.one
    else if m == 2 then p2
    else if m == 3 then p3
    else if m == 5 then p5
    else if m == 7 then p7
    else if m == 13 then p13
    else if m == 17 then p17
    else if m == 19 then p19
    else if m % 2 == 0 then p2.mul (powFact7 logIv sm tm p2 p3 p5 p7 p13 p17 p19 fuel (m / 2))
    else if m % 3 == 0 then p3.mul (powFact7 logIv sm tm p2 p3 p5 p7 p13 p17 p19 fuel (m / 3))
    else if m % 5 == 0 then p5.mul (powFact7 logIv sm tm p2 p3 p5 p7 p13 p17 p19 fuel (m / 5))
    else if m % 7 == 0 then p7.mul (powFact7 logIv sm tm p2 p3 p5 p7 p13 p17 p19 fuel (m / 7))
    else mNegSCivRaw logIv sm tm m

lemma powFact7_mem {q : ℕ} {logIv : ℕ → Iv} {sm tm : ℤ} {p2 p3 p5 p7 p13 p17 p19 : CIv}
    (hsm1 : (D : ℤ) / 2 ≤ sm) (hsm2 : sm ≤ (D : ℤ))
    (htm1 : 0 ≤ tm) (htm2 : tm ≤ (D : ℤ))
    (hlog : ∀ m, 1 ≤ m → m ≤ 4 * q →
      (logIv m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 42 / 10 ∧
      0 ≤ (logIv m).lo ∧ (logIv m).hi - (logIv m).lo ≤ 100)
    (hp2 : p2.Mem (Complex.exp (-(⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩ : ℂ) * (Real.log (2 : ℝ) : ℂ))))
    (hp3 : p3.Mem (Complex.exp (-(⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩ : ℂ) * (Real.log (3 : ℝ) : ℂ))))
    (hp5 : p5.Mem (Complex.exp (-(⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩ : ℂ) * (Real.log (5 : ℝ) : ℂ))))
    (hp7 : p7.Mem (Complex.exp (-(⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩ : ℂ) * (Real.log (7 : ℝ) : ℂ))))
    (hp13 : p13.Mem (Complex.exp (-(⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩ : ℂ) * (Real.log (13 : ℝ) : ℂ))))
    (hp17 : p17.Mem (Complex.exp (-(⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩ : ℂ) * (Real.log (17 : ℝ) : ℂ))))
    (hp19 : p19.Mem (Complex.exp (-(⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩ : ℂ) * (Real.log (19 : ℝ) : ℂ)))) :
    ∀ fuel m, 1 ≤ m → m ≤ 4 * q →
      (powFact7 logIv sm tm p2 p3 p5 p7 p13 p17 p19 fuel m).Mem
        (Complex.exp (-(⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩ : ℂ) * (Real.log (m : ℝ) : ℂ))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hm1 hm4
    have hl := hlog m hm1 hm4
    exact mNegSCivRaw_mem hsm1 hsm2 htm1 htm2 hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 hm1
  | succ fuel ih =>
    intro m hm1 hm4
    unfold powFact7
    by_cases h1 : m = 1
    · subst h1; simp [CIv.one_mem]
    by_cases h2 : m = 2
    · subst h2; simpa using hp2
    by_cases h3 : m = 3
    · subst h3; simpa using hp3
    by_cases h5 : m = 5
    · subst h5; simpa using hp5
    by_cases h7 : m = 7
    · subst h7; simpa using hp7
    by_cases h13 : m = 13
    · subst h13; simpa using hp13
    by_cases h17 : m = 17
    · subst h17; simpa using hp17
    by_cases h19 : m = 19
    · subst h19; simpa using hp19
    simp only [beq_iff_eq, h1, h2, h3, h5, h7, h13, h17, h19, ↓reduceIte]
    by_cases hd2 : m % 2 = 0
    · simp only [hd2, ↓reduceIte]
      rw [exp_neg_log_mul_factor (by norm_num : 0 < 2) hm1 hd2]
      exact hp2.mul_mem (ih (m / 2) (by omega) (by omega))
    simp only [hd2, ↓reduceIte]
    by_cases hd3 : m % 3 = 0
    · simp only [hd3, ↓reduceIte]
      rw [exp_neg_log_mul_factor (by norm_num : 0 < 3) hm1 hd3]
      exact hp3.mul_mem (ih (m / 3) (by omega) (by omega))
    simp only [hd3, ↓reduceIte]
    by_cases hd5 : m % 5 = 0
    · simp only [hd5, ↓reduceIte]
      rw [exp_neg_log_mul_factor (by norm_num : 0 < 5) hm1 hd5]
      exact hp5.mul_mem (ih (m / 5) (by omega) (by omega))
    simp only [hd5, ↓reduceIte]
    by_cases hd7 : m % 7 = 0
    · simp only [hd7, ↓reduceIte]
      rw [exp_neg_log_mul_factor (by norm_num : 0 < 7) hm1 hd7]
      exact hp7.mul_mem (ih (m / 7) (by omega) (by omega))
    simp only [hd7, ↓reduceIte]
    have hl := hlog m hm1 hm4
    exact mNegSCivRaw_mem hsm1 hsm2 htm1 htm2 hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 hm1

def sumCIvTriple (l : List (CIv × CIv × CIv)) : CIv × CIv × CIv :=
  l.foldl (fun acc x =>
    match acc, x with
    | (a1, a2, a3), (x1, x2, x3) =>
      forceCIv (a1.add x1) fun g =>
      forceCIv (a2.add x2) fun gp =>
      forceCIv (a3.add x3) fun gpp => (g, gp, gpp)) (CIv.zero, CIv.zero, CIv.zero)

lemma sumCIvTriple_mem_aux {α : Type*} (l : List α) (f1 f2 f3 : α → ℂ) (F : α → CIv × CIv × CIv)
    (hf : ∀ a ∈ l, (F a).1.Mem (f1 a) ∧ (F a).2.1.Mem (f2 a) ∧ (F a).2.2.Mem (f3 a))
    (a1 a2 a3 : ℂ) (acc : CIv × CIv × CIv) (hacc : acc.1.Mem a1 ∧ acc.2.1.Mem a2 ∧ acc.2.2.Mem a3) :
    let res := (l.map F).foldl (fun acc x =>
      match acc, x with
      | (u1, u2, u3), (x1, x2, x3) =>
        forceCIv (u1.add x1) fun g =>
        forceCIv (u2.add x2) fun gp =>
        forceCIv (u3.add x3) fun gpp => (g, gp, gpp)) acc
    res.1.Mem (a1 + (l.map f1).sum) ∧ res.2.1.Mem (a2 + (l.map f2).sum) ∧ res.2.2.Mem (a3 + (l.map f3).sum) := by
  induction l generalizing a1 a2 a3 acc with
  | nil => simpa using hacc
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    have ha := hf a List.mem_cons_self
    have hacc' : (forceCIv (acc.1.add (F a).1) fun g =>
        forceCIv (acc.2.1.add (F a).2.1) fun gp =>
        forceCIv (acc.2.2.add (F a).2.2) fun gpp => (g, gp, gpp)).1.Mem (a1 + f1 a) ∧
        (forceCIv (acc.1.add (F a).1) fun g =>
        forceCIv (acc.2.1.add (F a).2.1) fun gp =>
        forceCIv (acc.2.2.add (F a).2.2) fun gpp => (g, gp, gpp)).2.1.Mem (a2 + f2 a) ∧
        (forceCIv (acc.1.add (F a).1) fun g =>
        forceCIv (acc.2.1.add (F a).2.1) fun gp =>
        forceCIv (acc.2.2.add (F a).2.2) fun gpp => (g, gp, gpp)).2.2.Mem (a3 + f3 a) := by
      simp only [forceCIv_eq]
      exact ⟨hacc.1.add_mem ha.1, hacc.2.1.add_mem ha.2.1, hacc.2.2.add_mem ha.2.2⟩
    have ht := ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) (a1 + f1 a) (a2 + f2 a) (a3 + f3 a) _ hacc'
    simpa [add_assoc] using ht

lemma sumCIvTriple_mem {α : Type*} (l : List α) (f1 f2 f3 : α → ℂ) (F : α → CIv × CIv × CIv)
    (hf : ∀ a ∈ l, (F a).1.Mem (f1 a) ∧ (F a).2.1.Mem (f2 a) ∧ (F a).2.2.Mem (f3 a)) :
    (sumCIvTriple (l.map F)).1.Mem ((l.map f1).sum) ∧
    (sumCIvTriple (l.map F)).2.1.Mem ((l.map f2).sum) ∧
    (sumCIvTriple (l.map F)).2.2.Mem ((l.map f3).sum) := by
  simpa [sumCIvTriple] using sumCIvTriple_mem_aux l f1 f2 f3 F hf 0 0 0
    (CIv.zero, CIv.zero, CIv.zero) ⟨CIv.zero_mem, CIv.zero_mem, CIv.zero_mem⟩

def civScaleIv (I : Iv) (Z : CIv) : CIv :=
  forceIv I fun I => forceCIv Z fun ⟨zr, zi⟩ => ⟨I.mul zr, I.mul zi⟩

lemma civScaleIv_mem {x : ℝ} {z : ℂ} {I : Iv} {Z : CIv} (hx : I.Mem x) (hz : Z.Mem z) :
    (civScaleIv I Z).Mem ((x : ℂ) * z) := by
  cases Z; simp only [civScaleIv, forceIv_eq, forceCIv_eq]
  exact ⟨by simpa [Complex.re_ofReal_mul] using hx.mul_mem hz.1,
         by simpa [Complex.im_ofReal_mul] using hx.mul_mem hz.2⟩

lemma civScaleIv_neg_mem {x : ℝ} {z : ℂ} {I : Iv} {Z : CIv} (hx : I.Mem x) (hz : Z.Mem z) :
    (civScaleIv I.neg Z).Mem (-(x : ℂ) * z) := by
  simpa only [Complex.ofReal_neg, neg_mul] using civScaleIv_mem hx.neg_mem hz

lemma civScaleIv_sq_mem {x : ℝ} {z : ℂ} {I : Iv} {Z : CIv} (hx : I.Mem x) (hz : Z.Mem z) :
    (civScaleIv (I.mul I) Z).Mem ((x : ℂ) ^ 2 * z) := by
  have hsq : (I.mul I).Mem (x ^ 2) := by rw [sq]; exact hx.mul_mem hx
  simpa only [Complex.ofReal_pow] using civScaleIv_mem hsq hz

lemma civScaleIv_two_mem {x : ℝ} {z : ℂ} {I : Iv} {Z : CIv} (hx : I.Mem x) (hz : Z.Mem z) :
    (civScaleIv ((Iv.pt (2 * (D : ℤ))).mul I) Z).Mem (2 * (x : ℂ) * z) := by
  have h2 : ((Iv.pt (2 * (D : ℤ))).mul I).Mem (2 * x) := by
    have hD : (D : ℝ) ≠ 0 := D_ne_zero_real
    have htwo : (Iv.pt (2 * (D : ℤ))).Mem (2 : ℝ) := by
      have h : ((2 * (D : ℤ) : ℤ) : ℝ) / (D : ℝ) = 2 := by push_cast; field_simp [hD]
      rw [← h]; exact Iv.pt_mem _
    exact htwo.mul_mem hx
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using civScaleIv_mem h2 hz

def evalGGpGpp (q : ℕ) (chiIv : ℕ → CIv) (logIv : ℕ → Iv) (A : Fin 5 → CIv)
    (sm tm : ℤ) : CIv × CIv × CIv :=
  forceCIv (mNegSCivRaw logIv sm tm 2) fun p2 =>
  forceCIv (mNegSCivRaw logIv sm tm 3) fun p3 =>
  forceCIv (mNegSCivRaw logIv sm tm 5) fun p5 =>
  forceCIv (mNegSCivRaw logIv sm tm 7) fun p7 =>
  forceCIv (mNegSCivRaw logIv sm tm 13) fun p13 =>
  forceCIv (mNegSCivRaw logIv sm tm 17) fun p17 =>
  forceCIv (mNegSCivRaw logIv sm tm 19) fun p19 =>
  let powM (m : ℕ) : CIv := powFact7 logIv sm tm p2 p3 p5 p7 p13 p17 p19 7 m
  match sumCIvTriple ((coprimeList q).map fun a =>
    let c := chiIv a
    forceCIv (powM a) fun t0 =>
    forceCIv (powM (q + a)) fun t1 =>
    forceCIv (powM (2 * q + a)) fun t2 =>
    let m := 3 * q + a
    forceCIv (powM m) fun ms =>
    let l0 := logIv a
    let l1 := logIv (q + a)
    let l2 := logIv (2 * q + a)
    let lm := logIv m
    forceIv ⟨intDivNat ((q : ℤ) * (D : ℤ)) (12 * m),
             intDivNat ((q : ℤ) * (D : ℤ)) (12 * m) + 1⟩ fun q12m =>
    forceCIv ⟨(Iv.pt (D / 2 : ℕ)).add (q12m.mul (Iv.pt sm)), q12m.mul (Iv.pt tm)⟩ fun coeff =>
    forceCIv ((CIv.ofIv q12m).sub (civScaleIv lm coeff)) fun dcoeff =>
    forceCIv ((civScaleIv (lm.mul lm) coeff).sub (CIv.ofIv (((Iv.pt (2 * (D : ℤ))).mul q12m).mul lm))) fun ddcoeff =>
    forceCIv (c.mul (((t0.add t1).add t2).add (coeff.mul ms))) fun gTerm =>
    forceCIv (c.mul ((((civScaleIv l0.neg t0).add
      (civScaleIv l1.neg t1)).add
      (civScaleIv l2.neg t2)).add (dcoeff.mul ms))) fun gpTerm =>
    forceCIv (c.mul ((((civScaleIv (l0.mul l0) t0).add
      (civScaleIv (l1.mul l1) t1)).add
      (civScaleIv (l2.mul l2) t2)).add (ddcoeff.mul ms))) fun gppTerm =>
    (gTerm, gpTerm, gppTerm)) with
  | (G_main, Gp_main, Gpp_main) =>
    let L3q := logIv (3 * q)
    forceCIv (powM (3 * q)) fun ms3q =>
    let u : CIv := ⟨Iv.pt ((D : ℤ) - sm), Iv.pt (-tm)⟩
    forceCIv ((A 0).add (u.mul ((A 1).add (u.mul ((A 2).add (u.mul ((A 3).add (u.mul (A 4))))))))) fun P =>
    forceCIv (((A 1).scaleInt (-1)).add (u.mul (((A 2).scaleInt (-2)).add
      (u.mul (((A 3).scaleInt (-3)).add (u.mul ((A 4).scaleInt (-4)))))))) fun Pp =>
    forceCIv (((A 2).scaleInt 2).add (u.mul (((A 3).scaleInt 6).add (u.mul ((A 4).scaleInt 12))))) fun Ppp =>
    forceCIv (ms3q.scaleInt (-3)) fun neg3 =>
    (G_main.add (neg3.mul P),
     Gp_main.add (neg3.mul ((civScaleIv L3q.neg P).add Pp)),
     Gpp_main.add (neg3.mul (((civScaleIv (L3q.mul L3q) P).sub
       (civScaleIv ((Iv.pt (2 * (D : ℤ))).mul L3q) Pp)).add Ppp)))

lemma iv_two_mem : (Iv.pt (2 * (D : ℤ))).Mem (2 : ℝ) := by
  have hD : (D : ℝ) ≠ 0 := D_ne_zero_real
  have h : ((2 * (D : ℤ) : ℤ) : ℝ) / (D : ℝ) = 2 := by push_cast; field_simp [hD]
  rw [← h]; exact Iv.pt_mem _

lemma evalGGpGpp_mem {q : ℕ} (χ : DirichletCharacter ℂ q) {chiIv : ℕ → CIv} {logIv : ℕ → Iv}
    {A : Fin 5 → CIv} {sm tm : ℤ}
    (hq5 : 5 ≤ q)
    (hsm1 : (D : ℤ) / 2 ≤ sm) (hsm2 : sm ≤ (D : ℤ))
    (htm1 : 0 ≤ tm) (htm2 : tm ≤ (D : ℤ))
    (hchi : ∀ a ∈ coprimeList q, (chiIv a).Mem (χ (a : ZMod q)))
    (hlog : ∀ m, 1 ≤ m → m ≤ 4 * q →
      (logIv m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 42 / 10 ∧
      0 ≤ (logIv m).lo ∧ (logIv m).hi - (logIv m).lo ≤ 100)
    (hA : ∀ k : Fin 5, (A k).Mem (Ak q χ k.val)) :
    let s0 : ℂ := ⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩
    (evalGGpGpp q chiIv logIv A sm tm).1.Mem (Gfun q χ s0) ∧
    (evalGGpGpp q chiIv logIv A sm tm).2.1.Mem (Gpfun q χ s0) ∧
    (evalGGpGpp q chiIv logIv A sm tm).2.2.Mem (Gppfun q χ s0) := by
  set s0 : ℂ := ⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩
  have hraw : ∀ m, 1 ≤ m → m ≤ 4 * q →
      (mNegSCivRaw logIv sm tm m).Mem (Complex.exp (-s0 * (Real.log (m : ℝ) : ℂ))) := fun m h1 h2 =>
    let hl := hlog m h1 h2
    mNegSCivRaw_mem hsm1 hsm2 htm1 htm2 hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 h1
  have hms : ∀ m, 1 ≤ m → m ≤ 4 * q →
      (powFact7 logIv sm tm (mNegSCivRaw logIv sm tm 2) (mNegSCivRaw logIv sm tm 3)
        (mNegSCivRaw logIv sm tm 5) (mNegSCivRaw logIv sm tm 7)
        (mNegSCivRaw logIv sm tm 13) (mNegSCivRaw logIv sm tm 17)
        (mNegSCivRaw logIv sm tm 19) 7 m).Mem
        (Complex.exp (-s0 * (Real.log (m : ℝ) : ℂ))) := fun m h1 h2 =>
    powFact7_mem hsm1 hsm2 htm1 htm2 hlog
      (hraw 2 (by omega) (by omega)) (hraw 3 (by omega) (by omega))
      (hraw 5 (by omega) (by omega)) (hraw 7 (by omega) (by omega))
      (hraw 13 (by omega) (by omega)) (hraw 17 (by omega) (by omega))
      (hraw 19 (by omega) (by omega)) 7 m h1 h2
  have hu : (⟨Iv.pt ((D : ℤ) - sm), Iv.pt (-tm)⟩ : CIv).Mem (1 - s0) := by
    refine ⟨?_, ?_⟩
    · have : (1 - s0).re = (((D : ℤ) - sm : ℤ) : ℝ) / (D : ℝ) := by
        simp only [Complex.sub_re, Complex.one_re, s0, Int.cast_sub, Int.cast_natCast, sub_div, div_self D_ne_zero_real]
      rw [this]; exact Iv.pt_mem _
    · have : (1 - s0).im = ((-tm : ℤ) : ℝ) / (D : ℝ) := by simp [s0]; ring
      rw [this]; exact Iv.pt_mem _
  have hP : ((A 0).add ((⟨Iv.pt ((D : ℤ) - sm), Iv.pt (-tm)⟩ : CIv).mul
      ((A 1).add ((⟨Iv.pt ((D : ℤ) - sm), Iv.pt (-tm)⟩ : CIv).mul
      ((A 2).add ((⟨Iv.pt ((D : ℤ) - sm), Iv.pt (-tm)⟩ : CIv).mul
      ((A 3).add ((⟨Iv.pt ((D : ℤ) - sm), Iv.pt (-tm)⟩ : CIv).mul (A 4))))))))).Mem
      (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s0) ^ k) := by
    have heq : ∑ k ∈ Finset.range 5, Ak q χ k * (1 - s0) ^ k =
        Ak q χ 0 + (1 - s0) * (Ak q χ 1 + (1 - s0) * (Ak q χ 2 + (1 - s0) * (Ak q χ 3 + (1 - s0) * Ak q χ 4))) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
    rw [heq]
    exact (hA 0).add_mem (hu.mul_mem ((hA 1).add_mem (hu.mul_mem
      ((hA 2).add_mem (hu.mul_mem ((hA 3).add_mem (hu.mul_mem (hA 4))))))))
  have hPp : (((A 1).scaleInt (-1)).add ((⟨Iv.pt ((D : ℤ) - sm), Iv.pt (-tm)⟩ : CIv).mul
      (((A 2).scaleInt (-2)).add ((⟨Iv.pt ((D : ℤ) - sm), Iv.pt (-tm)⟩ : CIv).mul
      (((A 3).scaleInt (-3)).add ((⟨Iv.pt ((D : ℤ) - sm), Iv.pt (-tm)⟩ : CIv).mul
      ((A 4).scaleInt (-4)))))))).Mem
      (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s0) ^ k) := by
    have heq : ∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s0) ^ k =
        ((-1 : ℤ) : ℂ) * Ak q χ 1 + (1 - s0) * (((-2 : ℤ) : ℂ) * Ak q χ 2 +
          (1 - s0) * (((-3 : ℤ) : ℂ) * Ak q χ 3 + (1 - s0) * (((-4 : ℤ) : ℂ) * Ak q χ 4))) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
    rw [heq]
    exact ((hA 1).scaleInt_mem (-1)).add_mem (hu.mul_mem
      (((hA 2).scaleInt_mem (-2)).add_mem (hu.mul_mem
      (((hA 3).scaleInt_mem (-3)).add_mem (hu.mul_mem ((hA 4).scaleInt_mem (-4)))))))
  have hPpp : (((A 2).scaleInt 2).add ((⟨Iv.pt ((D : ℤ) - sm), Iv.pt (-tm)⟩ : CIv).mul
      (((A 3).scaleInt 6).add ((⟨Iv.pt ((D : ℤ) - sm), Iv.pt (-tm)⟩ : CIv).mul ((A 4).scaleInt 12))))).Mem
      (∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s0) ^ k) := by
    have heq : ∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s0) ^ k =
        ((2 : ℤ) : ℂ) * Ak q χ 2 + (1 - s0) * (((6 : ℤ) : ℂ) * Ak q χ 3 + (1 - s0) * (((12 : ℤ) : ℂ) * Ak q χ 4)) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
    rw [heq]
    exact ((hA 2).scaleInt_mem 2).add_mem (hu.mul_mem (((hA 3).scaleInt_mem 6).add_mem (hu.mul_mem ((hA 4).scaleInt_mem 12))))
  have hneg3 := (hms (3 * q) (by omega) (by omega)).scaleInt_mem (-3)
  have hL3 := (hlog (3 * q) (by omega) (by omega)).1
  have htrp := sumCIvTriple_mem (coprimeList q)
    (fun a => χ (a : ZMod q) * (
      (∑ n ∈ Finset.range 3, Complex.exp (-s0 * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ))) +
      ((1 / 2 : ℂ) + (q : ℂ) * s0 / (12 * ((3 * q + a : ℕ) : ℂ))) *
        Complex.exp (-s0 * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ))))
    (fun a => χ (a : ZMod q) * (
      (∑ n ∈ Finset.range 3, (-(Real.log ((q * n + a : ℕ) : ℝ) : ℂ)) *
        Complex.exp (-s0 * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ))) +
      ((q : ℂ) / (12 * ((3 * q + a : ℕ) : ℂ)) -
        (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ) *
          ((1 / 2 : ℂ) + (q : ℂ) * s0 / (12 * ((3 * q + a : ℕ) : ℂ)))) *
        Complex.exp (-s0 * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ))))
    (fun a => χ (a : ZMod q) * (
      (∑ n ∈ Finset.range 3, ((Real.log ((q * n + a : ℕ) : ℝ) : ℂ) ^ 2) *
        Complex.exp (-s0 * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ))) +
      (((Real.log ((3 * q + a : ℕ) : ℝ) : ℂ) ^ 2) *
          ((1 / 2 : ℂ) + (q : ℂ) * s0 / (12 * ((3 * q + a : ℕ) : ℂ))) -
        2 * ((q : ℂ) / (12 * ((3 * q + a : ℕ) : ℂ))) * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ)) *
        Complex.exp (-s0 * (Real.log ((3 * q + a : ℕ) : ℝ) : ℂ))))
    (fun a =>
      let powM := powFact7 logIv sm tm (mNegSCivRaw logIv sm tm 2) (mNegSCivRaw logIv sm tm 3)
        (mNegSCivRaw logIv sm tm 5) (mNegSCivRaw logIv sm tm 7)
        (mNegSCivRaw logIv sm tm 13) (mNegSCivRaw logIv sm tm 17)
        (mNegSCivRaw logIv sm tm 19) 7
      let c := chiIv a
      forceCIv (powM a) fun t0 =>
      forceCIv (powM (q + a)) fun t1 =>
      forceCIv (powM (2 * q + a)) fun t2 =>
      let m := 3 * q + a
      forceCIv (powM m) fun ms =>
      let l0 := logIv a
      let l1 := logIv (q + a)
      let l2 := logIv (2 * q + a)
      let lm := logIv m
      forceIv ⟨intDivNat ((q : ℤ) * (D : ℤ)) (12 * m),
               intDivNat ((q : ℤ) * (D : ℤ)) (12 * m) + 1⟩ fun q12m =>
      forceCIv ⟨(Iv.pt (D / 2 : ℕ)).add (q12m.mul (Iv.pt sm)), q12m.mul (Iv.pt tm)⟩ fun coeff =>
      forceCIv ((CIv.ofIv q12m).sub (civScaleIv lm coeff)) fun dcoeff =>
      forceCIv ((civScaleIv (lm.mul lm) coeff).sub (CIv.ofIv (((Iv.pt (2 * (D : ℤ))).mul q12m).mul lm))) fun ddcoeff =>
      forceCIv (c.mul (((t0.add t1).add t2).add (coeff.mul ms))) fun gTerm =>
      forceCIv (c.mul ((((civScaleIv l0.neg t0).add
        (civScaleIv l1.neg t1)).add
        (civScaleIv l2.neg t2)).add (dcoeff.mul ms))) fun gpTerm =>
      forceCIv (c.mul ((((civScaleIv (l0.mul l0) t0).add
        (civScaleIv (l1.mul l1) t1)).add
        (civScaleIv (l2.mul l2) t2)).add (ddcoeff.mul ms))) fun gppTerm =>
      (gTerm, gpTerm, gppTerm))
    (by
      intro a ha
      simp only [forceCIv_eq, forceIv_eq]
      have haI : 1 ≤ a ∧ a ≤ q := by
        have := List.mem_filter.mp ha
        rcases List.mem_map.mp this.1 with ⟨j, hj, rfl⟩
        have := List.mem_range.mp hj; omega
      set m := 3 * q + a
      have hmpos : 0 < 12 * m := by omega
      simp only [intDivNat_eq_of_pos hmpos]
      have hq12m : (⟨((q : ℤ) * (D : ℤ)) / ((12 * m : ℕ) : ℤ),
                     ((q : ℤ) * (D : ℤ)) / ((12 * m : ℕ) : ℤ) + 1⟩ : Iv).Mem
          ((q : ℝ) / ((12 * m : ℕ) : ℝ)) := by
        simpa using Iv.ofRat_mem (q : ℤ) hmpos
      have hcoeff : (⟨(Iv.pt (D / 2 : ℕ)).add ((⟨((q : ℤ) * (D : ℤ)) / ((12 * m : ℕ) : ℤ),
          ((q : ℤ) * (D : ℤ)) / ((12 * m : ℕ) : ℤ) + 1⟩ : Iv).mul (Iv.pt sm)),
          (⟨((q : ℤ) * (D : ℤ)) / ((12 * m : ℕ) : ℤ),
          ((q : ℤ) * (D : ℤ)) / ((12 * m : ℕ) : ℤ) + 1⟩ : Iv).mul (Iv.pt tm)⟩ : CIv).Mem
          ((1 / 2 : ℂ) + (q : ℂ) * s0 / (12 * (m : ℂ))) := by
        have hce : (1 / 2 : ℂ) + (q : ℂ) * s0 / (12 * (m : ℂ)) =
            (1 / 2 : ℂ) + (((q : ℝ) / ((12 * m : ℕ) : ℝ) : ℝ) : ℂ) * s0 := by push_cast; ring
        refine ⟨?_, ?_⟩
        · have hre : ((1 / 2 : ℂ) + (q : ℂ) * s0 / (12 * (m : ℂ))).re =
              (1 / 2 : ℝ) + ((q : ℝ) / ((12 * m : ℕ) : ℝ)) * ((sm : ℝ) / (D : ℝ)) := by
            rw [hce]; simp only [Complex.add_re, Complex.re_ofReal_mul]
            have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
            rw [hhalf]
          rw [hre]; exact Iv.half_mem.add_mem (hq12m.mul_mem (Iv.pt_mem sm))
        · have him : ((1 / 2 : ℂ) + (q : ℂ) * s0 / (12 * (m : ℂ))).im =
              ((q : ℝ) / ((12 * m : ℕ) : ℝ)) * ((tm : ℝ) / (D : ℝ)) := by
            rw [hce]; simp only [Complex.add_im, Complex.im_ofReal_mul]
            have hhalf : ((1 / 2 : ℂ)).im = 0 := by norm_num
            rw [hhalf, zero_add]
          rw [him]; exact hq12m.mul_mem (Iv.pt_mem tm)
      have h0 := hms a (by omega) (by omega)
      have h1 := hms (q + a) (by omega) (by omega)
      have h2 := hms (2 * q + a) (by omega) (by omega)
      have h3 := hms m (by omega) (by omega)
      have hl0r := (hlog a (by omega) (by omega)).1
      have hl1r := (hlog (q + a) (by omega) (by omega)).1
      have hl2r := (hlog (2 * q + a) (by omega) (by omega)).1
      have hlmr := (hlog m (by omega) (by omega)).1
      refine ⟨?_, ?_, ?_⟩
      · have hr3 : ∑ n ∈ Finset.range 3, Complex.exp (-s0 * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ)) =
            (Complex.exp (-s0 * (Real.log (a : ℝ) : ℂ)) +
              Complex.exp (-s0 * (Real.log ((q + a : ℕ) : ℝ) : ℂ))) +
            Complex.exp (-s0 * (Real.log ((2 * q + a : ℕ) : ℝ) : ℂ)) := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_zero, zero_add, mul_one, mul_comm q 2]
        rw [hr3]
        exact (hchi a ha).mul_mem (((h0.add_mem h1).add_mem h2).add_mem (hcoeff.mul_mem h3))
      · have hq12mC : (CIv.ofIv ⟨((q : ℤ) * (D : ℤ)) / ((12 * m : ℕ) : ℤ),
            ((q : ℤ) * (D : ℤ)) / ((12 * m : ℕ) : ℤ) + 1⟩).Mem ((q : ℂ) / (12 * (m : ℂ))) := by
          have : (((q : ℝ) / ((12 * m : ℕ) : ℝ) : ℝ) : ℂ) = (q : ℂ) / (12 * (m : ℂ)) := by push_cast; ring
          exact this ▸ CIv.ofIv_mem hq12m
        have hr3 : ∑ n ∈ Finset.range 3, (-(Real.log ((q * n + a : ℕ) : ℝ) : ℂ)) *
            Complex.exp (-s0 * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ)) =
            ((-(Real.log (a : ℝ) : ℂ)) * Complex.exp (-s0 * (Real.log (a : ℝ) : ℂ)) +
             (-(Real.log ((q + a : ℕ) : ℝ) : ℂ)) * Complex.exp (-s0 * (Real.log ((q + a : ℕ) : ℝ) : ℂ))) +
             (-(Real.log ((2 * q + a : ℕ) : ℝ) : ℂ)) * Complex.exp (-s0 * (Real.log ((2 * q + a : ℕ) : ℝ) : ℂ)) := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_zero, zero_add, mul_one, mul_comm q 2]
        rw [hr3]
        exact (hchi a ha).mul_mem
          ((((civScaleIv_neg_mem hl0r h0).add_mem
             (civScaleIv_neg_mem hl1r h1)).add_mem
             (civScaleIv_neg_mem hl2r h2)).add_mem
            ((hq12mC.sub_mem (civScaleIv_mem hlmr hcoeff)).mul_mem h3))
      · have h2qm : (CIv.ofIv (((Iv.pt (2 * (D : ℤ))).mul ⟨((q : ℤ) * (D : ℤ)) / ((12 * m : ℕ) : ℤ),
            ((q : ℤ) * (D : ℤ)) / ((12 * m : ℕ) : ℤ) + 1⟩).mul (logIv m))).Mem
            (2 * ((q : ℂ) / (12 * (m : ℂ))) * (Real.log (m : ℝ) : ℂ)) := by
          have : (((2 * ((q : ℝ) / ((12 * m : ℕ) : ℝ)) * Real.log (m : ℝ) : ℝ) : ℂ)) =
              2 * ((q : ℂ) / (12 * (m : ℂ))) * (Real.log (m : ℝ) : ℂ) := by push_cast; ring
          exact this ▸ CIv.ofIv_mem ((iv_two_mem.mul_mem hq12m).mul_mem hlmr)
        have hr3 : ∑ n ∈ Finset.range 3, ((Real.log ((q * n + a : ℕ) : ℝ) : ℂ) ^ 2) *
            Complex.exp (-s0 * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ)) =
            (((Real.log (a : ℝ) : ℂ) ^ 2) * Complex.exp (-s0 * (Real.log (a : ℝ) : ℂ)) +
             ((Real.log ((q + a : ℕ) : ℝ) : ℂ) ^ 2) * Complex.exp (-s0 * (Real.log ((q + a : ℕ) : ℝ) : ℂ))) +
             ((Real.log ((2 * q + a : ℕ) : ℝ) : ℂ) ^ 2) * Complex.exp (-s0 * (Real.log ((2 * q + a : ℕ) : ℝ) : ℂ)) := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_zero, zero_add, mul_one, mul_comm q 2]
        rw [hr3]
        exact (hchi a ha).mul_mem
          ((((civScaleIv_sq_mem hl0r h0).add_mem
             (civScaleIv_sq_mem hl1r h1)).add_mem
             (civScaleIv_sq_mem hl2r h2)).add_mem
            (((civScaleIv_sq_mem hlmr hcoeff).sub_mem h2qm).mul_mem h3)))
  unfold evalGGpGpp Gfun Gpfun Gppfun
  simp only [forceCIv_eq, forceIv_eq] at htrp
  simp only [forceCIv_eq, forceIv_eq, sum_coprimeFinset_eq_list]
  exact ⟨htrp.1.add_mem (by simpa using hneg3.mul_mem hP),
         htrp.2.1.add_mem (by simpa using hneg3.mul_mem ((civScaleIv_neg_mem hL3 hP).add_mem hPp)),
         htrp.2.2.add_mem (by simpa using hneg3.mul_mem (((civScaleIv_sq_mem hL3 hP).sub_mem
           (civScaleIv_two_mem hL3 hPp)).add_mem hPpp))⟩

def computeM3Main (q : ℕ) (logIv : ℕ → Iv) : ℤ :=
  let s0 : ℤ := (D / 2 : ℕ)
  sumInt ((coprimeList q).map fun a =>
    let l0 := logIv a
    let r0 := realExpDiv8 ((Iv.pt s0).mul l0).neg
    let t0 := (((l0.mul l0).mul l0).mul r0).hi
    let l1 := logIv (q + a)
    let r1 := realExpDiv8 ((Iv.pt s0).mul l1).neg
    let t1 := (((l1.mul l1).mul l1).mul r1).hi
    let l2 := logIv (2 * q + a)
    let r2 := realExpDiv8 ((Iv.pt s0).mul l2).neg
    let t2 := (((l2.mul l2).mul l2).mul r2).hi
    let m := 3 * q + a
    let l3 := logIv m
    let r3 := realExpDiv8 ((Iv.pt s0).mul l3).neg
    let q12m : ℤ := intDivNat ((q : ℤ) * (D : ℤ)) (12 * m) + 1
    let c1 : Iv := Iv.pt ((D / 2 : ℕ) + intDivNat (3 * q12m) 2 + 1)
    let c2 : Iv := Iv.pt (3 * q12m)
    let l3_2 := l3.mul l3
    let t3 := (((c1.mul (l3_2.mul l3)).add (c2.mul l3_2)).mul r3).hi
    t0 + t1 + t2 + t3)

def computeM3Pole (q : ℕ) (logIv : ℕ → Iv) (A : Fin 5 → CIv) : ℤ :=
  let s0 : ℤ := (D / 2 : ℕ)
  let L3q := logIv (3 * q)
  let r3q := realExpDiv8 ((Iv.pt s0).mul L3q).neg
  let a0 := (A 0).re.absUb + (A 0).im.absUb
  let a1 := (A 1).re.absUb + (A 1).im.absUb
  let a2 := (A 2).re.absUb + (A 2).im.absUb
  let a3 := (A 3).re.absUb + (A 3).im.absUb
  let a4 := (A 4).re.absUb + (A 4).im.absUb
  let u1 : ℤ := 1174406
  let u2 := ((Iv.pt u1).mul (Iv.pt u1)).hi
  let u3 := ((Iv.pt u2).mul (Iv.pt u1)).hi
  let u4 := ((Iv.pt u3).mul (Iv.pt u1)).hi
  let P_ub := a0 + ((Iv.pt a1).mul (Iv.pt u1)).hi + ((Iv.pt a2).mul (Iv.pt u2)).hi +
    ((Iv.pt a3).mul (Iv.pt u3)).hi + ((Iv.pt a4).mul (Iv.pt u4)).hi
  let Pp_ub := a1 + 2 * ((Iv.pt a2).mul (Iv.pt u1)).hi + 3 * ((Iv.pt a3).mul (Iv.pt u2)).hi +
    4 * ((Iv.pt a4).mul (Iv.pt u3)).hi
  let Ppp_ub := 2 * a2 + 6 * ((Iv.pt a3).mul (Iv.pt u1)).hi + 12 * ((Iv.pt a4).mul (Iv.pt u2)).hi
  let Pppp_ub := 6 * a3 + 24 * ((Iv.pt a4).mul (Iv.pt u1)).hi
  let L2 := L3q.mul L3q
  let L3 := L2.mul L3q
  let pole_inner := (L3.mul (Iv.pt P_ub)).hi + 3 * (L2.mul (Iv.pt Pp_ub)).hi +
    3 * (L3q.mul (Iv.pt Ppp_ub)).hi + Pppp_ub
  3 * (r3q.mul (Iv.pt pole_inner)).hi

lemma computeM3_sound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {logIv : ℕ → Iv} {A : Fin 5 → CIv} (hq : 0 < q)
    (hlog : ∀ m, 1 ≤ m → m ≤ 4 * q → (logIv m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 42 / 10)
    (hA : ∀ k : Fin 5, (A k).Mem (Ak q χ k.val))
    {s : ℂ} (hs1 : 1 / 2 ≤ s.re) (hs2 : s.re ≤ 1) (ht1 : 0 ≤ s.im) (ht2 : s.im ≤ 1) :
    ‖Gpppfun q χ s‖ ≤ ((computeM3Main q logIv + computeM3Pole q logIv A : ℤ) : ℝ) / (D : ℝ) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  have hs_norm : ‖s‖ ≤ 3 / 2 := by
    have hsq : ‖s‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg s]
  have h1s_norm : ‖1 - s‖ ≤ (1174406 : ℝ) / (D : ℝ) := by
    have hsq : ‖1 - s‖ ^ 2 ≤ ((1174406 : ℝ) / (D : ℝ)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      have hnum : (1 / 4 : ℝ) + 1 ≤ ((1174406 : ℝ) / (D : ℝ)) ^ 2 := by norm_num [D]
      nlinarith
    have hpos : (0 : ℝ) ≤ (1174406 : ℝ) / (D : ℝ) := by positivity
    nlinarith [norm_nonneg (1 - s)]
  have hexp_b : ∀ m, 1 ≤ m → m ≤ 4 * q →
      ‖Complex.exp (-s * (Real.log (m : ℝ) : ℂ))‖ ≤ Real.exp (-(1 / 2 : ℝ) * Real.log (m : ℝ)) ∧
      (realExpDiv8 ((Iv.pt (D / 2 : ℕ)).mul (logIv m)).neg).Mem (Real.exp (-(1 / 2 : ℝ) * Real.log (m : ℝ))) := by
    intro m hm1 hm4
    have hln := Real.log_nonneg (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
    have habs : |-(1 / 2 : ℝ) * Real.log (m : ℝ)| ≤ 6 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hln]
      linarith [(hlog m hm1 hm4).2]
    constructor
    · rw [Complex.norm_exp]
      have hre : (-s * (Real.log (m : ℝ) : ℂ)).re = -s.re * Real.log (m : ℝ) := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
      rw [hre]; exact Real.exp_le_exp.mpr (by nlinarith)
    · exact realExpDiv8_mem (by simpa [neg_mul] using (Iv.half_mem.mul_mem (hlog m hm1 hm4).1).neg_mem) habs
  have hlog3_term : ∀ m, 1 ≤ m → m ≤ 4 * q →
      ‖(-((Real.log (m : ℝ) : ℂ) ^ 3)) * Complex.exp (-s * (Real.log (m : ℝ) : ℂ))‖ ≤
        (((((logIv m).mul (logIv m)).mul (logIv m)).mul (realExpDiv8 ((Iv.pt (D / 2 : ℕ)).mul (logIv m)).neg)).hi : ℝ) / (D : ℝ) := by
    intro m hm1 hm4
    have hln := Real.log_nonneg (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
    have hlm := (hlog m hm1 hm4).1
    have hem := hexp_b m hm1 hm4
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_of_nonneg hln]
    have hprod : Real.log (m : ℝ) ^ 3 * ‖Complex.exp (-s * (Real.log (m : ℝ) : ℂ))‖ ≤
        (Real.log (m : ℝ) * Real.log (m : ℝ) * Real.log (m : ℝ)) * Real.exp (-(1 / 2 : ℝ) * Real.log (m : ℝ)) := by
      have : Real.log (m : ℝ) ^ 3 = Real.log (m : ℝ) * Real.log (m : ℝ) * Real.log (m : ℝ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hem.1 (by positivity)
    exact le_trans hprod (((hlm.mul_mem hlm).mul_mem hlm).mul_mem hem.2).2
  unfold Gpppfun
  refine le_trans (norm_add_le _ _) ?_
  simp only [Int.cast_add, add_div]
  apply add_le_add
  · -- Main sum bounded by computeM3Main / D
    unfold computeM3Main
    refine le_trans (norm_sum_le _ _) ?_
    rw [sum_coprimeFinset_eq_list]
    apply sumInt_le
    intro a ha
    have haI : 1 ≤ a ∧ a ≤ q := by
      have := List.mem_filter.mp ha
      rcases List.mem_map.mp this.1 with ⟨j, hj, rfl⟩
      have := List.mem_range.mp hj; omega
    have hcop : Nat.Coprime a q := by
      have := (List.mem_filter.mp ha).2
      simpa [Nat.Coprime] using this
    rw [norm_mul, norm_chi_eq_one_of_coprime χ hcop, one_mul]
    refine le_trans (norm_add_le _ _) ?_
    have hr3 : ∑ n ∈ Finset.range 3, (-((Real.log ((q * n + a : ℕ) : ℝ) : ℂ) ^ 3)) *
        Complex.exp (-s * (Real.log ((q * n + a : ℕ) : ℝ) : ℂ)) =
        (-((Real.log (a : ℝ) : ℂ) ^ 3)) * Complex.exp (-s * (Real.log (a : ℝ) : ℂ)) +
        (-((Real.log ((q + a : ℕ) : ℝ) : ℂ) ^ 3)) * Complex.exp (-s * (Real.log ((q + a : ℕ) : ℝ) : ℂ)) +
        (-((Real.log ((2 * q + a : ℕ) : ℝ) : ℂ) ^ 3)) * Complex.exp (-s * (Real.log ((2 * q + a : ℕ) : ℝ) : ℂ)) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_zero, zero_add, mul_one, mul_comm q 2]
    rw [hr3]
    have h0 := hlog3_term a (by omega) (by omega)
    have h1 := hlog3_term (q + a) (by omega) (by omega)
    have h2 := hlog3_term (2 * q + a) (by omega) (by omega)
    set m := 3 * q + a
    have hm1 : 1 ≤ m := by omega
    have hm4 : m ≤ 4 * q := by omega
    have hmpos : 0 < 12 * m := by omega
    have hlm := (hlog m hm1 hm4).1
    have hln := Real.log_nonneg (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
    have hem := hexp_b m hm1 hm4
    set q12m : ℤ := intDivNat ((q : ℤ) * (D : ℤ)) (12 * m) + 1
    have hq12m_ub : (q : ℝ) / ((12 * m : ℕ) : ℝ) ≤ (q12m : ℝ) / (D : ℝ) := by
      have hmR := (Iv.ofRat_mem (q : ℤ) hmpos).2
      simpa only [q12m, intDivNat_eq_of_pos hmpos, Int.cast_natCast] using hmR
    have hq12m_nn : 0 ≤ (q : ℝ) / ((12 * m : ℕ) : ℝ) := by positivity
    set c1 : Iv := Iv.pt ((D / 2 : ℕ) + intDivNat (3 * q12m) 2 + 1)
    set c2 : Iv := Iv.pt (3 * q12m)
    have hc1_ub : (1 / 2 : ℝ) + (q : ℝ) / ((12 * m : ℕ) : ℝ) * (3 / 2 : ℝ) ≤ (c1.hi : ℝ) / (D : ℝ) := by
      have hdiv := (int_ediv_bounds (3 * q12m) (by norm_num : 0 < 2)).2
      have hdivR : (3 * (q12m : ℝ)) / 2 ≤ ((intDivNat (3 * q12m) 2 + 1 : ℤ) : ℝ) := by
        rw [intDivNat_two]
        have : (3 * (q12m : ℝ)) ≤ (((3 * q12m) / 2 + 1 : ℤ) : ℝ) * 2 := by
          simpa [Int.cast_mul, Int.cast_ofNat] using hdiv
        linarith
      have hhalf : (((D / 2 : ℕ) : ℤ) : ℝ) / (D : ℝ) = 1 / 2 := by norm_num [D]
      have hsum : (c1.hi : ℝ) / (D : ℝ) =
          (((D / 2 : ℕ) : ℤ) : ℝ) / (D : ℝ) + ((intDivNat (3 * q12m) 2 + 1 : ℤ) : ℝ) / (D : ℝ) := by
        simp only [c1, Iv.pt, Int.cast_add, add_div]; ring
      rw [hsum, hhalf]
      have h32 : (q : ℝ) / ((12 * m : ℕ) : ℝ) * (3 / 2 : ℝ) ≤ ((3 * (q12m : ℝ)) / 2) / (D : ℝ) := by
        have : ((3 * (q12m : ℝ)) / 2) / (D : ℝ) = ((q12m : ℝ) / (D : ℝ)) * (3 / 2 : ℝ) := by ring
        rw [this]; linarith
      have h32' : ((3 * (q12m : ℝ)) / 2) / (D : ℝ) ≤ ((intDivNat (3 * q12m) 2 + 1 : ℤ) : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_right hdivR hD.le
      linarith
    have hc2_ub : 3 * ((q : ℝ) / ((12 * m : ℕ) : ℝ)) ≤ (c2.hi : ℝ) / (D : ℝ) := by
      have : (c2.hi : ℝ) / (D : ℝ) = 3 * ((q12m : ℝ) / (D : ℝ)) := by simp only [c2, Iv.pt, Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
      rw [this]; linarith
    have hcoeff_b : ‖(1 / 2 : ℂ) + (q : ℂ) * s / (12 * (m : ℂ))‖ ≤ (c1.hi : ℝ) / (D : ℝ) := by
      have hce : (q : ℂ) * s / (12 * (m : ℂ)) = (((q : ℝ) / ((12 * m : ℕ) : ℝ) : ℝ) : ℂ) * s := by push_cast; ring
      rw [hce]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, Complex.norm_of_nonneg hq12m_nn]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      have := mul_le_mul_of_nonneg_left hs_norm hq12m_nn
      linarith
    have h3term : ‖(3 * ((q : ℂ) / (12 * (m : ℂ))) * ((Real.log (m : ℝ) : ℂ) ^ 2) -
        ((Real.log (m : ℝ) : ℂ) ^ 3) * ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * (m : ℂ)))) *
        Complex.exp (-s * (Real.log (m : ℝ) : ℂ))‖ ≤
        ((((c1.mul (((logIv m).mul (logIv m)).mul (logIv m))).add (c2.mul ((logIv m).mul (logIv m)))).mul
          (realExpDiv8 ((Iv.pt (D / 2 : ℕ)).mul (logIv m)).neg)).hi : ℝ) / (D : ℝ) := by
      rw [norm_mul]
      have hfront : ‖3 * ((q : ℂ) / (12 * (m : ℂ))) * ((Real.log (m : ℝ) : ℂ) ^ 2) -
          ((Real.log (m : ℝ) : ℂ) ^ 3) * ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * (m : ℂ)))‖ ≤
          ((c1.mul (((logIv m).mul (logIv m)).mul (logIv m))).add (c2.mul ((logIv m).mul (logIv m)))).hi / (D : ℝ) := by
        refine le_trans (norm_sub_le _ _) ?_
        have ha1 : ‖3 * ((q : ℂ) / (12 * (m : ℂ))) * ((Real.log (m : ℝ) : ℂ) ^ 2)‖ ≤
            ((c2.mul ((logIv m).mul (logIv m))).hi : ℝ) / (D : ℝ) := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hln]
          have h3q : ‖(3 : ℂ)‖ * ‖(q : ℂ) / (12 * (m : ℂ))‖ = 3 * ((q : ℝ) / ((12 * m : ℕ) : ℝ)) := by
            have heq : (q : ℂ) / (12 * (m : ℂ)) = (((q : ℝ) / ((12 * m : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
            rw [heq, Complex.norm_of_nonneg hq12m_nn]; norm_num
          rw [h3q]
          have hm1' : 3 * ((q : ℝ) / ((12 * m : ℕ) : ℝ)) * Real.log (m : ℝ) ^ 2 ≤
              ((c2.hi : ℝ) / (D : ℝ)) * (Real.log (m : ℝ) * Real.log (m : ℝ)) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hc2_ub (by positivity)
          exact le_trans hm1' ((Iv.pt_mem (3 * q12m)).mul_mem (hlm.mul_mem hlm)).2
        have ha2 : ‖((Real.log (m : ℝ) : ℂ) ^ 3) * ((1 / 2 : ℂ) + (q : ℂ) * s / (12 * (m : ℂ)))‖ ≤
            ((c1.mul (((logIv m).mul (logIv m)).mul (logIv m))).hi : ℝ) / (D : ℝ) := by
          rw [norm_mul, norm_pow, Complex.norm_of_nonneg hln]
          have hm1' : Real.log (m : ℝ) ^ 3 * ‖(1 / 2 : ℂ) + (q : ℂ) * s / (12 * (m : ℂ))‖ ≤
              ((c1.hi : ℝ) / (D : ℝ)) * (Real.log (m : ℝ) * Real.log (m : ℝ) * Real.log (m : ℝ)) := by
            have : Real.log (m : ℝ) ^ 3 = Real.log (m : ℝ) * Real.log (m : ℝ) * Real.log (m : ℝ) := by ring
            rw [this, mul_comm]
            exact mul_le_mul_of_nonneg_right hcoeff_b (by positivity)
          exact le_trans hm1' ((Iv.pt_mem _).mul_mem ((hlm.mul_mem hlm).mul_mem hlm)).2
        simp only [Iv.add, Int.cast_add, add_div]; linarith
      set F := (c1.mul (((logIv m).mul (logIv m)).mul (logIv m))).add (c2.mul ((logIv m).mul (logIv m)))
      have hF_nn : 0 ≤ (F.hi : ℝ) / (D : ℝ) := le_trans (norm_nonneg _) hfront
      have hprod := mul_le_mul hfront hem.1 (norm_nonneg _) hF_nn
      have hF_mem : (Iv.pt F.hi).Mem ((F.hi : ℝ) / (D : ℝ)) := Iv.pt_mem F.hi
      have hF_le : (F.hi : ℝ) / (D : ℝ) * Real.exp (-(1 / 2 : ℝ) * Real.log (m : ℝ)) ≤
          ((F.mul (realExpDiv8 ((Iv.pt (D / 2 : ℕ)).mul (logIv m)).neg)).hi : ℝ) / (D : ℝ) := by
        have hF_lo_hi : (F.lo : ℝ) / (D : ℝ) ≤ (F.hi : ℝ) / (D : ℝ) := by
          have h0m : (Iv.pt ((D / 2 : ℕ) + intDivNat (3 * q12m) 2 + 1)).Mem (((D / 2 : ℕ) + intDivNat (3 * q12m) 2 + 1 : ℤ) / (D : ℝ)) := Iv.pt_mem _
          have h1m := (h0m.mul_mem ((hlm.mul_mem hlm).mul_mem hlm)).add_mem ((Iv.pt_mem (3 * q12m)).mul_mem (hlm.mul_mem hlm))
          exact le_trans h1m.1 h1m.2
        have hF_mem' : F.Mem ((F.hi : ℝ) / (D : ℝ)) := ⟨hF_lo_hi, le_rfl⟩
        exact (hF_mem'.mul_mem hem.2).2
      exact le_trans hprod hF_le
    have htri := norm_add_le
      ((-((Real.log (a : ℝ) : ℂ) ^ 3)) * Complex.exp (-s * (Real.log (a : ℝ) : ℂ)) +
       (-((Real.log ((q + a : ℕ) : ℝ) : ℂ) ^ 3)) * Complex.exp (-s * (Real.log ((q + a : ℕ) : ℝ) : ℂ)))
      ((-((Real.log ((2 * q + a : ℕ) : ℝ) : ℂ) ^ 3)) * Complex.exp (-s * (Real.log ((2 * q + a : ℕ) : ℝ) : ℂ)))
    have htri2 := norm_add_le
      ((-((Real.log (a : ℝ) : ℂ) ^ 3)) * Complex.exp (-s * (Real.log (a : ℝ) : ℂ)))
      ((-((Real.log ((q + a : ℕ) : ℝ) : ℂ) ^ 3)) * Complex.exp (-s * (Real.log ((q + a : ℕ) : ℝ) : ℂ)))
    simp only [Int.cast_add, add_div]; linarith
  · -- Pole term bounded by computeM3Pole / D
    unfold computeM3Pole
    set L3q := logIv (3 * q)
    set r3q := realExpDiv8 ((Iv.pt (D / 2 : ℕ)).mul L3q).neg
    have h3q1 : 1 ≤ 3 * q := by omega
    have h3q4 : 3 * q ≤ 4 * q := by omega
    have hL3q_mem := (hlog (3 * q) h3q1 h3q4).1
    have hL3q_nn : 0 ≤ Real.log ((3 * q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast h3q1)
    have hr3q := hexp_b (3 * q) h3q1 h3q4
    have ha_b : ∀ k : Fin 5, ‖Ak q χ k.val‖ ≤ (((A k).re.absUb + (A k).im.absUb : ℤ) : ℝ) / (D : ℝ) :=
      fun k => (hA k).norm_le_absUb
    set a0 := (A 0).re.absUb + (A 0).im.absUb
    set a1 := (A 1).re.absUb + (A 1).im.absUb
    set a2 := (A 2).re.absUb + (A 2).im.absUb
    set a3 := (A 3).re.absUb + (A 3).im.absUb
    set a4 := (A 4).re.absUb + (A 4).im.absUb
    have ha0 : ‖Ak q χ 0‖ ≤ (a0 : ℝ) / (D : ℝ) := ha_b 0
    have ha1 : ‖Ak q χ 1‖ ≤ (a1 : ℝ) / (D : ℝ) := ha_b 1
    have ha2 : ‖Ak q χ 2‖ ≤ (a2 : ℝ) / (D : ℝ) := ha_b 2
    have ha3 : ‖Ak q χ 3‖ ≤ (a3 : ℝ) / (D : ℝ) := ha_b 3
    have ha4 : ‖Ak q χ 4‖ ≤ (a4 : ℝ) / (D : ℝ) := ha_b 4
    set u1 : ℤ := 1174406
    set u2 := ((Iv.pt u1).mul (Iv.pt u1)).hi
    set u3 := ((Iv.pt u2).mul (Iv.pt u1)).hi
    set u4 := ((Iv.pt u3).mul (Iv.pt u1)).hi
    have hu1_b : ‖1 - s‖ ≤ (u1 : ℝ) / (D : ℝ) := h1s_norm
    have hu2_b : ‖1 - s‖ ^ 2 ≤ (u2 : ℝ) / (D : ℝ) := by rw [sq]; exact Iv.mul_ub_nonneg (norm_nonneg _) (norm_nonneg _) hu1_b hu1_b
    have hu3_b : ‖1 - s‖ ^ 3 ≤ (u3 : ℝ) / (D : ℝ) := by
      have : ‖1 - s‖ ^ 3 = ‖1 - s‖ ^ 2 * ‖1 - s‖ := by ring
      rw [this]; exact Iv.mul_ub_nonneg (sq_nonneg _) (norm_nonneg _) hu2_b hu1_b
    have hu4_b : ‖1 - s‖ ^ 4 ≤ (u4 : ℝ) / (D : ℝ) := by
      have : ‖1 - s‖ ^ 4 = ‖1 - s‖ ^ 3 * ‖1 - s‖ := by ring
      rw [this]; exact Iv.mul_ub_nonneg (pow_nonneg (norm_nonneg _) 3) (norm_nonneg _) hu3_b hu1_b
    have hP_b : ‖∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k‖ ≤
        ((a0 + ((Iv.pt a1).mul (Iv.pt u1)).hi + ((Iv.pt a2).mul (Iv.pt u2)).hi +
          ((Iv.pt a3).mul (Iv.pt u3)).hi + ((Iv.pt a4).mul (Iv.pt u4)).hi : ℤ) : ℝ) / (D : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, norm_mul, norm_pow, pow_zero, mul_one, pow_one]
      have t1 := Iv.mul_ub_nonneg (norm_nonneg _) (norm_nonneg _) ha1 hu1_b
      have t2 := Iv.mul_ub_nonneg (norm_nonneg _) (sq_nonneg _) ha2 hu2_b
      have t3 := Iv.mul_ub_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) 3) ha3 hu3_b
      have t4 := Iv.mul_ub_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) 4) ha4 hu4_b
      simp only [Int.cast_add, add_div]; linarith
    have hPp_b : ‖∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k‖ ≤
        ((a1 + 2 * ((Iv.pt a2).mul (Iv.pt u1)).hi + 3 * ((Iv.pt a3).mul (Iv.pt u2)).hi +
          4 * ((Iv.pt a4).mul (Iv.pt u3)).hi : ℤ) : ℝ) / (D : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, norm_mul, norm_neg, norm_pow, pow_zero, mul_one, pow_one, Nat.reduceAdd]
      have n1 : ‖((1 : ℕ) : ℂ)‖ = 1 := by norm_num
      have n2 : ‖((2 : ℕ) : ℂ)‖ = 2 := by norm_num
      have n3 : ‖((3 : ℕ) : ℂ)‖ = 3 := by norm_num
      have n4 : ‖((4 : ℕ) : ℂ)‖ = 4 := by norm_num
      rw [n1, n2, n3, n4, one_mul]
      have t2 := Iv.mul_ub_nonneg (norm_nonneg _) (norm_nonneg _) ha2 hu1_b
      have t3 := Iv.mul_ub_nonneg (norm_nonneg _) (sq_nonneg _) ha3 hu2_b
      have t4 := Iv.mul_ub_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) 3) ha4 hu3_b
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, add_div, mul_div_assoc]; linarith
    have hPpp_b : ‖∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k‖ ≤
        ((2 * a2 + 6 * ((Iv.pt a3).mul (Iv.pt u1)).hi + 12 * ((Iv.pt a4).mul (Iv.pt u2)).hi : ℤ) : ℝ) / (D : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, norm_mul, norm_pow, pow_zero, mul_one, pow_one, Nat.reduceAdd, Nat.reduceMul]
      have n2 : ‖((2 : ℕ) : ℂ)‖ = 2 := by norm_num
      have n3 : ‖((6 : ℕ) : ℂ)‖ = 6 := by norm_num
      have n4 : ‖((12 : ℕ) : ℂ)‖ = 12 := by norm_num
      rw [n2, n3, n4]
      have t3 := Iv.mul_ub_nonneg (norm_nonneg _) (norm_nonneg _) ha3 hu1_b
      have t4 := Iv.mul_ub_nonneg (norm_nonneg _) (sq_nonneg _) ha4 hu2_b
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, add_div, mul_div_assoc]; linarith
    have hPppp_b : ‖∑ k ∈ Finset.range 2, (-(((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ)) * Ak q χ (k + 3) * (1 - s) ^ k‖ ≤
        ((6 * a3 + 24 * ((Iv.pt a4).mul (Iv.pt u1)).hi : ℤ) : ℝ) / (D : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, norm_mul, norm_neg, norm_pow, pow_zero, mul_one, pow_one, Nat.reduceAdd, Nat.reduceMul]
      have n3 : ‖((6 : ℕ) : ℂ)‖ = 6 := by norm_num
      have n4 : ‖((24 : ℕ) : ℂ)‖ = 24 := by norm_num
      rw [n3, n4]
      have t4 := Iv.mul_ub_nonneg (norm_nonneg _) (norm_nonneg _) ha4 hu1_b
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, add_div, mul_div_assoc]; linarith
    set P_ub := a0 + ((Iv.pt a1).mul (Iv.pt u1)).hi + ((Iv.pt a2).mul (Iv.pt u2)).hi +
      ((Iv.pt a3).mul (Iv.pt u3)).hi + ((Iv.pt a4).mul (Iv.pt u4)).hi
    set Pp_ub := a1 + 2 * ((Iv.pt a2).mul (Iv.pt u1)).hi + 3 * ((Iv.pt a3).mul (Iv.pt u2)).hi +
      4 * ((Iv.pt a4).mul (Iv.pt u3)).hi
    set Ppp_ub := 2 * a2 + 6 * ((Iv.pt a3).mul (Iv.pt u1)).hi + 12 * ((Iv.pt a4).mul (Iv.pt u2)).hi
    set Pppp_ub := 6 * a3 + 24 * ((Iv.pt a4).mul (Iv.pt u1)).hi
    set L2 := L3q.mul L3q
    set L3 := L2.mul L3q
    have hL2_mem : L2.Mem (Real.log ((3 * q : ℕ) : ℝ) ^ 2) := by rw [sq]; exact hL3q_mem.mul_mem hL3q_mem
    have hL3_mem : L3.Mem (Real.log ((3 * q : ℕ) : ℝ) ^ 3) := by
      have : Real.log ((3 * q : ℕ) : ℝ) ^ 3 = Real.log ((3 * q : ℕ) : ℝ) ^ 2 * Real.log ((3 * q : ℕ) : ℝ) := by ring
      rw [this]; exact hL2_mem.mul_mem hL3q_mem
    have hinner : ‖(-((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 3)) * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) +
        3 * ((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 2) *
          (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) -
        3 * (Real.log ((3 * q : ℕ) : ℝ) : ℂ) *
          (∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k) +
        (∑ k ∈ Finset.range 2, (-(((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ)) * Ak q χ (k + 3) * (1 - s) ^ k)‖ ≤
        (((L3.mul (Iv.pt P_ub)).hi + 3 * (L2.mul (Iv.pt Pp_ub)).hi +
          3 * (L3q.mul (Iv.pt Ppp_ub)).hi + Pppp_ub : ℤ) : ℝ) / (D : ℝ) := by
      have htA := norm_add_le
        ((-((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 3)) * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) +
          3 * ((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 2) *
            (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) -
          3 * (Real.log ((3 * q : ℕ) : ℝ) : ℂ) *
            (∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k))
        (∑ k ∈ Finset.range 2, (-(((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ)) * Ak q χ (k + 3) * (1 - s) ^ k)
      have htB := norm_sub_le
        ((-((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 3)) * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) +
          3 * ((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 2) *
            (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k))
        (3 * (Real.log ((3 * q : ℕ) : ℝ) : ℂ) *
          (∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k))
      have htC := norm_add_le
        ((-((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 3)) * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k))
        (3 * ((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 2) *
          (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k))
      have h1' : ‖(-((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 3)) * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k)‖ ≤
          ((L3.mul (Iv.pt P_ub)).hi : ℝ) / (D : ℝ) := by
        rw [norm_mul, norm_neg, norm_pow, Complex.norm_of_nonneg hL3q_nn]
        have hm := mul_le_mul_of_nonneg_left hP_b (pow_nonneg hL3q_nn 3)
        exact le_trans hm (hL3_mem.mul_mem (Iv.pt_mem P_ub)).2
      have h2' : ‖3 * ((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 2) *
          (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k)‖ ≤
          3 * (((L2.mul (Iv.pt Pp_ub)).hi : ℝ) / (D : ℝ)) := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hL3q_nn]
        have h3n : ‖(3 : ℂ)‖ = 3 := by norm_num
        rw [h3n, mul_assoc]
        have hm := mul_le_mul_of_nonneg_left hPp_b (sq_nonneg (Real.log ((3 * q : ℕ) : ℝ)))
        have hle := le_trans hm (hL2_mem.mul_mem (Iv.pt_mem Pp_ub)).2
        linarith
      have h3' : ‖3 * (Real.log ((3 * q : ℕ) : ℝ) : ℂ) *
          (∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k)‖ ≤
          3 * (((L3q.mul (Iv.pt Ppp_ub)).hi : ℝ) / (D : ℝ)) := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg hL3q_nn]
        have h3n : ‖(3 : ℂ)‖ = 3 := by norm_num
        rw [h3n, mul_assoc]
        have hm := mul_le_mul_of_nonneg_left hPpp_b hL3q_nn
        have hle := le_trans hm (hL3q_mem.mul_mem (Iv.pt_mem Ppp_ub)).2
        linarith
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, add_div, mul_div_assoc]; linarith
    set pole_inner := (L3.mul (Iv.pt P_ub)).hi + 3 * (L2.mul (Iv.pt Pp_ub)).hi +
      3 * (L3q.mul (Iv.pt Ppp_ub)).hi + Pppp_ub
    rw [norm_mul, norm_mul]
    have hn3 : ‖(-3 : ℂ)‖ = 3 := by norm_num
    rw [hn3, mul_assoc]
    have hprod_b : ‖Complex.exp (-s * (Real.log ((3 * q : ℕ) : ℝ) : ℂ))‖ *
        ‖(-((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 3)) * (∑ k ∈ Finset.range 5, Ak q χ k * (1 - s) ^ k) +
          3 * ((Real.log ((3 * q : ℕ) : ℝ) : ℂ) ^ 2) *
            (∑ k ∈ Finset.range 4, (-(((k + 1 : ℕ) : ℂ))) * Ak q χ (k + 1) * (1 - s) ^ k) -
          3 * (Real.log ((3 * q : ℕ) : ℝ) : ℂ) *
            (∑ k ∈ Finset.range 3, (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ) * Ak q χ (k + 2) * (1 - s) ^ k) +
          (∑ k ∈ Finset.range 2, (-(((k + 3 : ℕ) * (k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℂ)) * Ak q χ (k + 3) * (1 - s) ^ k)‖ ≤
        ((r3q.mul (Iv.pt pole_inner)).hi : ℝ) / (D : ℝ) := by
      have h1 := mul_le_mul hr3q.1 hinner (norm_nonneg _) (le_trans (norm_nonneg _) hr3q.1)
      exact le_trans h1 (hr3q.2.mul_mem (Iv.pt_mem pole_inner)).2
    have hmul3 : 3 * (((r3q.mul (Iv.pt pole_inner)).hi : ℝ) / (D : ℝ)) =
        ((3 * (r3q.mul (Iv.pt pole_inner)).hi : ℤ) : ℝ) / (D : ℝ) := by push_cast; ring
    linarith

def checkLeaf2 (q : ℕ) (chiIv : ℕ → CIv) (logIv : ℕ → Iv) (A : Fin 5 → CIv)
    (M3 lhsUb s0 s1 t0 t1 ux uy : ℤ) : Bool :=
  forceInt (intDivNat (s0 + s1) 2) fun sm =>
  forceInt (intDivNat (t0 + t1) 2) fun tm =>
  forceInt (intDivNat (s1 - s0) 2) fun hs =>
  forceInt (intDivNat (t1 - t0) 2) fun ht =>
  decide (2 * sm = s0 + s1) && decide (2 * tm = t0 + t1) &&
  decide (0 ≤ hs) && decide (0 ≤ ht) &&
  decide (ux * ux + uy * uy ≤ (D : ℤ) * (D : ℤ)) &&
  match evalGGpGpp q chiIv logIv A sm tm with
  | (G, Gp, Gpp) =>
  forceCIv G fun G =>
  forceCIv Gp fun Gp =>
  forceCIv Gpp fun Gpp =>
  forceIv (((Iv.pt ux).mul G.re).add ((Iv.pt uy).mul G.im)) fun pG =>
  forceIv (((Iv.pt ux).mul Gp.re).add ((Iv.pt uy).mul Gp.im)) fun pGp_re =>
  forceIv (((Iv.pt ux).mul Gp.im).sub ((Iv.pt uy).mul Gp.re)) fun pGp_im =>
  forceIv (((Iv.pt ux).mul Gpp.re).add ((Iv.pt uy).mul Gpp.im)) fun pGpp_re =>
  forceIv (((Iv.pt ux).mul Gpp.im).sub ((Iv.pt uy).mul Gpp.re)) fun pGpp_im =>
  let lin := ((Iv.pt pGp_re.absUb).mul (Iv.pt hs)).hi + ((Iv.pt pGp_im.absUb).mul (Iv.pt ht)).hi
  forceInt ((Iv.pt hs).mul (Iv.pt hs)).hi fun hs2 =>
  forceInt ((Iv.pt ht).mul (Iv.pt ht)).hi fun ht2 =>
  let hmax2 := iMax hs2 ht2
  let hsht := ((Iv.pt hs).mul (Iv.pt ht)).hi
  let q2 := (((Iv.pt pGpp_re.absUb).mul (Iv.pt hmax2)).divNat 2).hi + ((Iv.pt pGpp_im.absUb).mul (Iv.pt hsht)).hi
  let r2 := hs2 + ht2
  let r3 := ((Iv.pt r2).mul (Iv.pt (hs + ht))).hi
  let rem3 := (((Iv.pt M3).mul (Iv.pt r3)).divNat 6).hi
  decide (lhsUb < pG.lo - lin - q2 - rem3 - 25)

def Cert.check2 (q : ℕ) (chiIv : ℕ → CIv) (logIv : ℕ → Iv) (A : Fin 5 → CIv)
    (M3 lhsUb s0 s1 t0 t1 : ℤ) : Cert → Bool
  | .leaf ux uy => checkLeaf2 q chiIv logIv A M3 lhsUb s0 s1 t0 t1 ux uy
  | .splitRe c1 c2 =>
    forceInt (intDivNat (s0 + s1) 2) fun sm =>
    decide (2 * sm = s0 + s1) &&
    c1.check2 q chiIv logIv A M3 lhsUb s0 sm t0 t1 &&
    c2.check2 q chiIv logIv A M3 lhsUb sm s1 t0 t1
  | .splitIm c1 c2 =>
    forceInt (intDivNat (t0 + t1) 2) fun tm =>
    decide (2 * tm = t0 + t1) &&
    c1.check2 q chiIv logIv A M3 lhsUb s0 s1 t0 tm &&
    c2.check2 q chiIv logIv A M3 lhsUb s0 s1 tm t1

lemma checkLeaf2_sound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {chiIv : ℕ → CIv} {logIv : ℕ → Iv} {A : Fin 5 → CIv}
    {M3 lhsUb s0 s1 t0 t1 ux uy : ℤ}
    (hq5 : 5 ≤ q)
    (hchi : ∀ a ∈ coprimeList q, (chiIv a).Mem (χ (a : ZMod q)))
    (hlog : ∀ m, 1 ≤ m → m ≤ 4 * q →
      (logIv m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 42 / 10 ∧
      0 ≤ (logIv m).lo ∧ (logIv m).hi - (logIv m).lo ≤ 100)
    (hA : ∀ k : Fin 5, (A k).Mem (Ak q χ k.val))
    (hM3 : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 → 0 ≤ z.im → z.im ≤ 1 →
      ‖Gpppfun q χ z‖ ≤ (M3 : ℝ) / (D : ℝ))
    (hM3_nn : 0 ≤ (M3 : ℝ) / (D : ℝ))
    (hs0_lo : (D : ℤ) / 2 ≤ s0) (hs1_hi : s1 ≤ (D : ℤ))
    (ht0_lo : 0 ≤ t0) (ht1_hi : t1 ≤ (D : ℤ))
    (hchk : checkLeaf2 q chiIv logIv A M3 lhsUb s0 s1 t0 t1 ux uy = true)
    {s : ℂ}
    (hs_lo : (s0 : ℝ) / (D : ℝ) ≤ s.re) (hs_hi : s.re ≤ (s1 : ℝ) / (D : ℝ))
    (ht_lo : (t0 : ℝ) / (D : ℝ) ≤ s.im) (ht_hi : s.im ≤ (t1 : ℝ) / (D : ℝ)) :
    (lhsUb : ℝ) / (D : ℝ) + (25 : ℝ) / (D : ℝ) < ‖Gfun q χ s‖ := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  unfold checkLeaf2 at hchk
  simp only [forceCIv_eq, forceInt_eq, forceIv_eq, intDivNat_two,
    Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hsm_eq, htm_eq⟩, hhs0⟩, hht0⟩, hu_le⟩, hstrict⟩
  set sm := (s0 + s1) / 2
  set tm := (t0 + t1) / 2
  set hs := (s1 - s0) / 2
  set ht := (t1 - t0) / 2
  have hhs_eq : 2 * hs = s1 - s0 := by omega
  have hht_eq : 2 * ht = t1 - t0 := by omega
  have hsm_range : (D : ℤ) / 2 ≤ sm ∧ sm ≤ (D : ℤ) := by omega
  have htm_range : 0 ≤ tm ∧ tm ≤ (D : ℤ) := by omega
  set s_mid : ℂ := ⟨(sm : ℝ) / (D : ℝ), (tm : ℝ) / (D : ℝ)⟩
  have hGGp := evalGGpGpp_mem χ hq5 hsm_range.1 hsm_range.2 htm_range.1 htm_range.2 hchi hlog hA
  set G := (evalGGpGpp q chiIv logIv A sm tm).1
  set Gp := (evalGGpGpp q chiIv logIv A sm tm).2.1
  set Gpp := (evalGGpGpp q chiIv logIv A sm tm).2.2
  have hG : G.Mem (Gfun q χ s_mid) := hGGp.1
  have hGp : Gp.Mem (Gpfun q χ s_mid) := hGGp.2.1
  have hGpp : Gpp.Mem (Gppfun q χ s_mid) := hGGp.2.2
  have hds : |s.re - s_mid.re| ≤ (hs : ℝ) / (D : ℝ) := by
    have h1 : (sm : ℝ) - (hs : ℝ) = (s0 : ℝ) := by
      have hz : (sm - hs : ℤ) = s0 := by omega
      exact_mod_cast hz
    have h2 : (sm : ℝ) + (hs : ℝ) = (s1 : ℝ) := by
      have hz : (sm + hs : ℤ) = s1 := by omega
      exact_mod_cast hz
    have h1d : (sm : ℝ) / (D : ℝ) - (hs : ℝ) / (D : ℝ) = (s0 : ℝ) / (D : ℝ) := by rw [← sub_div, h1]
    have h2d : (sm : ℝ) / (D : ℝ) + (hs : ℝ) / (D : ℝ) = (s1 : ℝ) / (D : ℝ) := by rw [← add_div, h2]
    rw [abs_le]; constructor
    · change -((hs : ℝ) / (D : ℝ)) ≤ s.re - (sm : ℝ) / (D : ℝ); linarith
    · change s.re - (sm : ℝ) / (D : ℝ) ≤ (hs : ℝ) / (D : ℝ); linarith
  have hdt : |s.im - s_mid.im| ≤ (ht : ℝ) / (D : ℝ) := by
    have h1 : (tm : ℝ) - (ht : ℝ) = (t0 : ℝ) := by
      have hz : (tm - ht : ℤ) = t0 := by omega
      exact_mod_cast hz
    have h2 : (tm : ℝ) + (ht : ℝ) = (t1 : ℝ) := by
      have hz : (tm + ht : ℤ) = t1 := by omega
      exact_mod_cast hz
    have h1d : (tm : ℝ) / (D : ℝ) - (ht : ℝ) / (D : ℝ) = (t0 : ℝ) / (D : ℝ) := by rw [← sub_div, h1]
    have h2d : (tm : ℝ) / (D : ℝ) + (ht : ℝ) / (D : ℝ) = (t1 : ℝ) / (D : ℝ) := by rw [← add_div, h2]
    rw [abs_le]; constructor
    · change -((ht : ℝ) / (D : ℝ)) ≤ s.im - (tm : ℝ) / (D : ℝ); linarith
    · change s.im - (tm : ℝ) / (D : ℝ) ≤ (ht : ℝ) / (D : ℝ); linarith
  have hs_box : 1 / 2 ≤ s.re ∧ s.re ≤ 1 ∧ 0 ≤ s.im ∧ s.im ≤ 1 := by
    have hs0R : (1 / 2 : ℝ) ≤ (s0 : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hD]; have : (((D : ℤ) / 2 : ℤ) : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast hs0_lo
      norm_num [D] at this ⊢; linarith
    have hs1R : (s1 : ℝ) / (D : ℝ) ≤ 1 := by rw [div_le_one hD]; exact_mod_cast hs1_hi
    have ht0R : 0 ≤ (t0 : ℝ) / (D : ℝ) := div_nonneg (by exact_mod_cast ht0_lo) hD.le
    have ht1R : (t1 : ℝ) / (D : ℝ) ≤ 1 := by rw [div_le_one hD]; exact_mod_cast ht1_hi
    exact ⟨le_trans hs0R hs_lo, le_trans hs_hi hs1R, le_trans ht0R ht_lo, le_trans ht_hi ht1R⟩
  have hmid_box : 1 / 2 ≤ s_mid.re ∧ s_mid.re ≤ 1 ∧ 0 ≤ s_mid.im ∧ s_mid.im ≤ 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 1 / 2 ≤ (sm : ℝ) / (D : ℝ); rw [le_div_iff₀ hD]
      have : (((D : ℤ) / 2 : ℤ) : ℝ) ≤ (sm : ℝ) := by exact_mod_cast hsm_range.1
      norm_num [D] at this ⊢; linarith
    · change (sm : ℝ) / (D : ℝ) ≤ 1; rw [div_le_one hD]; exact_mod_cast hsm_range.2
    · change 0 ≤ (tm : ℝ) / (D : ℝ); exact div_nonneg (by exact_mod_cast htm_range.1) hD.le
    · change (tm : ℝ) / (D : ℝ) ≤ 1; rw [div_le_one hD]; exact_mod_cast htm_range.2
  have hcont1 : Continuous (Gpfun q χ) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_Gpfun q χ z).continuousAt
  have hcont2 : Continuous (Gppfun q χ) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_Gppfun q χ z).continuousAt
  have htay : ‖Gfun q χ s - Gfun q χ s_mid - Gpfun q χ s_mid * (s - s_mid) - Gppfun q χ s_mid * (s - s_mid) ^ 2 / 2‖ ≤
      ((M3 : ℝ) / (D : ℝ)) * ‖s - s_mid‖ ^ 3 / 6 := by
    apply taylor2_bound (hasDerivAt_Gfun q χ) (hasDerivAt_Gpfun q χ) (hasDerivAt_Gppfun q χ) hcont1 hcont2
    intro τ hτ0 hτ1
    apply hM3
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]; nlinarith
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]; nlinarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]; nlinarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]; nlinarith
  set u : ℂ := ⟨(ux : ℝ) / (D : ℝ), (uy : ℝ) / (D : ℝ)⟩
  have hu_norm : ‖u‖ ≤ 1 := by
    have hsq : ‖u‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hcast : (ux : ℝ) * (ux : ℝ) + (uy : ℝ) * (uy : ℝ) ≤ (D : ℝ) * (D : ℝ) := by exact_mod_cast hu_le
      have : ((ux : ℝ) / (D : ℝ)) * ((ux : ℝ) / (D : ℝ)) + ((uy : ℝ) / (D : ℝ)) * ((uy : ℝ) / (D : ℝ)) =
          ((ux : ℝ) * (ux : ℝ) + (uy : ℝ) * (uy : ℝ)) / ((D : ℝ) * (D : ℝ)) := by ring
      change ((ux : ℝ) / (D : ℝ)) * ((ux : ℝ) / (D : ℝ)) + ((uy : ℝ) / (D : ℝ)) * ((uy : ℝ) / (D : ℝ)) ≤ 1
      rw [this, div_le_one (mul_pos hD hD)]; exact hcast
    nlinarith [norm_nonneg u]
  set R : ℂ := Gfun q χ s - Gfun q χ s_mid - Gpfun q χ s_mid * (s - s_mid) - Gppfun q χ s_mid * (s - s_mid) ^ 2 / 2
  have hG_decomp : Gfun q χ s = Gfun q χ s_mid + Gpfun q χ s_mid * (s - s_mid) + Gppfun q χ s_mid * (s - s_mid) ^ 2 / 2 + R := by
    simp [R]
  have hproj_le_norm : (starRingEnd ℂ u * Gfun q χ s).re ≤ ‖Gfun q χ s‖ := by
    have h1 := Complex.re_le_norm (starRingEnd ℂ u * Gfun q χ s)
    rw [norm_mul, Complex.norm_conj] at h1
    exact le_trans h1 (mul_le_of_le_one_left (norm_nonneg _) hu_norm)
  have hR_proj : |(starRingEnd ℂ u * R).re| ≤ ‖R‖ := by
    have h1 := Complex.abs_re_le_norm (starRingEnd ℂ u * R)
    rw [norm_mul, Complex.norm_conj] at h1
    exact le_trans h1 (mul_le_of_le_one_left (norm_nonneg _) hu_norm)
  set pG := ((Iv.pt ux).mul G.re).add ((Iv.pt uy).mul G.im)
  set pGp_re := ((Iv.pt ux).mul Gp.re).add ((Iv.pt uy).mul Gp.im)
  set pGp_im := ((Iv.pt ux).mul Gp.im).sub ((Iv.pt uy).mul Gp.re)
  set pGpp_re := ((Iv.pt ux).mul Gpp.re).add ((Iv.pt uy).mul Gpp.im)
  set pGpp_im := ((Iv.pt ux).mul Gpp.im).sub ((Iv.pt uy).mul Gpp.re)
  have hpG : pG.Mem (starRingEnd ℂ u * Gfun q χ s_mid).re := by
    have : (starRingEnd ℂ u * Gfun q χ s_mid).re =
        ((ux : ℝ) / (D : ℝ)) * (Gfun q χ s_mid).re + ((uy : ℝ) / (D : ℝ)) * (Gfun q χ s_mid).im := by simp [u, Complex.mul_re]
    rw [this]; exact ((Iv.pt_mem ux).mul_mem hG.1).add_mem ((Iv.pt_mem uy).mul_mem hG.2)
  have hpGp_re : pGp_re.Mem (starRingEnd ℂ u * Gpfun q χ s_mid).re := by
    have : (starRingEnd ℂ u * Gpfun q χ s_mid).re =
        ((ux : ℝ) / (D : ℝ)) * (Gpfun q χ s_mid).re + ((uy : ℝ) / (D : ℝ)) * (Gpfun q χ s_mid).im := by simp [u, Complex.mul_re]
    rw [this]; exact ((Iv.pt_mem ux).mul_mem hGp.1).add_mem ((Iv.pt_mem uy).mul_mem hGp.2)
  have hpGp_im : pGp_im.Mem (starRingEnd ℂ u * Gpfun q χ s_mid).im := by
    have : (starRingEnd ℂ u * Gpfun q χ s_mid).im =
        ((ux : ℝ) / (D : ℝ)) * (Gpfun q χ s_mid).im - ((uy : ℝ) / (D : ℝ)) * (Gpfun q χ s_mid).re := by simp [u, Complex.mul_im]; ring
    rw [this]; exact ((Iv.pt_mem ux).mul_mem hGp.2).sub_mem ((Iv.pt_mem uy).mul_mem hGp.1)
  have hpGpp_re : pGpp_re.Mem (starRingEnd ℂ u * Gppfun q χ s_mid).re := by
    have : (starRingEnd ℂ u * Gppfun q χ s_mid).re =
        ((ux : ℝ) / (D : ℝ)) * (Gppfun q χ s_mid).re + ((uy : ℝ) / (D : ℝ)) * (Gppfun q χ s_mid).im := by simp [u, Complex.mul_re]
    rw [this]; exact ((Iv.pt_mem ux).mul_mem hGpp.1).add_mem ((Iv.pt_mem uy).mul_mem hGpp.2)
  have hpGpp_im : pGpp_im.Mem (starRingEnd ℂ u * Gppfun q χ s_mid).im := by
    have : (starRingEnd ℂ u * Gppfun q χ s_mid).im =
        ((ux : ℝ) / (D : ℝ)) * (Gppfun q χ s_mid).im - ((uy : ℝ) / (D : ℝ)) * (Gppfun q χ s_mid).re := by simp [u, Complex.mul_im]; ring
    rw [this]; exact ((Iv.pt_mem ux).mul_mem hGpp.2).sub_mem ((Iv.pt_mem uy).mul_mem hGpp.1)
  set lin := ((Iv.pt pGp_re.absUb).mul (Iv.pt hs)).hi + ((Iv.pt pGp_im.absUb).mul (Iv.pt ht)).hi
  set hs2 := ((Iv.pt hs).mul (Iv.pt hs)).hi
  set ht2 := ((Iv.pt ht).mul (Iv.pt ht)).hi
  set hmax2 := iMax hs2 ht2
  set hsht := ((Iv.pt hs).mul (Iv.pt ht)).hi
  set q2 := (((Iv.pt pGpp_re.absUb).mul (Iv.pt hmax2)).divNat 2).hi + ((Iv.pt pGpp_im.absUb).mul (Iv.pt hsht)).hi
  set r2 := hs2 + ht2
  set r3 := ((Iv.pt r2).mul (Iv.pt (hs + ht))).hi
  set rem3 := (((Iv.pt M3).mul (Iv.pt r3)).divNat 6).hi
  have hlin_b : |(starRingEnd ℂ u * (Gpfun q χ s_mid * (s - s_mid))).re| ≤ (lin : ℝ) / (D : ℝ) := by
    have hre : (starRingEnd ℂ u * (Gpfun q χ s_mid * (s - s_mid))).re =
        (starRingEnd ℂ u * Gpfun q χ s_mid).re * (s.re - s_mid.re) -
        (starRingEnd ℂ u * Gpfun q χ s_mid).im * (s.im - s_mid.im) := by
      rw [← mul_assoc]; simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im]
    rw [hre]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_mul]
    have h1 := Iv.mul_ub_nonneg (abs_nonneg _) (abs_nonneg _) hpGp_re.abs_le_absUb hds
    have h2 := Iv.mul_ub_nonneg (abs_nonneg _) (abs_nonneg _) hpGp_im.abs_le_absUb hdt
    simp only [lin, Int.cast_add, add_div]; linarith
  have hhs2_b : (s.re - s_mid.re) ^ 2 ≤ (hs2 : ℝ) / (D : ℝ) := by
    have : (s.re - s_mid.re) ^ 2 = |s.re - s_mid.re| * |s.re - s_mid.re| := by rw [sq, abs_mul_abs_self]
    rw [this]; exact Iv.mul_ub_nonneg (abs_nonneg _) (abs_nonneg _) hds hds
  have hht2_b : (s.im - s_mid.im) ^ 2 ≤ (ht2 : ℝ) / (D : ℝ) := by
    have : (s.im - s_mid.im) ^ 2 = |s.im - s_mid.im| * |s.im - s_mid.im| := by rw [sq, abs_mul_abs_self]
    rw [this]; exact Iv.mul_ub_nonneg (abs_nonneg _) (abs_nonneg _) hdt hdt
  have hmax2_b : |(s.re - s_mid.re) ^ 2 - (s.im - s_mid.im) ^ 2| ≤ (hmax2 : ℝ) / (D : ℝ) := by
    have hm1 : (hs2 : ℝ) / (D : ℝ) ≤ (hmax2 : ℝ) / (D : ℝ) := by
      apply div_le_div_of_nonneg_right _ hD.le
      have : hs2 ≤ hmax2 := by rw [show hmax2 = max hs2 ht2 from iMax_eq_max hs2 ht2]; exact le_max_left _ _
      exact_mod_cast this
    have hm2 : (ht2 : ℝ) / (D : ℝ) ≤ (hmax2 : ℝ) / (D : ℝ) := by
      apply div_le_div_of_nonneg_right _ hD.le
      have : ht2 ≤ hmax2 := by rw [show hmax2 = max hs2 ht2 from iMax_eq_max hs2 ht2]; exact le_max_right _ _
      exact_mod_cast this
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (s.re - s_mid.re), sq_nonneg (s.im - s_mid.im)]
  have hhsht_b : |s.re - s_mid.re| * |s.im - s_mid.im| ≤ (hsht : ℝ) / (D : ℝ) :=
    Iv.mul_ub_nonneg (abs_nonneg _) (abs_nonneg _) hds hdt
  have hq2_b : |(starRingEnd ℂ u * (Gppfun q χ s_mid * (s - s_mid) ^ 2 / 2)).re| ≤ (q2 : ℝ) / (D : ℝ) := by
    have hre : (starRingEnd ℂ u * (Gppfun q χ s_mid * (s - s_mid) ^ 2 / 2)).re =
        ((starRingEnd ℂ u * Gppfun q χ s_mid).re * ((s.re - s_mid.re) ^ 2 - (s.im - s_mid.im) ^ 2)) / 2 -
        (starRingEnd ℂ u * Gppfun q χ s_mid).im * ((s.re - s_mid.re) * (s.im - s_mid.im)) := by
      have heq : starRingEnd ℂ u * (Gppfun q χ s_mid * (s - s_mid) ^ 2 / 2) =
          (starRingEnd ℂ u * Gppfun q χ s_mid) * ((s - s_mid) ^ 2) / ((2 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.div_ofReal_re]
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [hre]
    refine le_trans (abs_sub _ _) ?_
    have ha : |((starRingEnd ℂ u * Gppfun q χ s_mid).re * ((s.re - s_mid.re) ^ 2 - (s.im - s_mid.im) ^ 2)) / 2| ≤
        ((((Iv.pt pGpp_re.absUb).mul (Iv.pt hmax2)).divNat 2).hi : ℝ) / (D : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      exact Iv.divNat_ub_nonneg (by norm_num : 0 < 2)
        (Iv.mul_ub_nonneg (abs_nonneg _) (abs_nonneg _) hpGpp_re.abs_le_absUb hmax2_b)
    have hb : |(starRingEnd ℂ u * Gppfun q χ s_mid).im * ((s.re - s_mid.re) * (s.im - s_mid.im))| ≤
        (((Iv.pt pGpp_im.absUb).mul (Iv.pt hsht)).hi : ℝ) / (D : ℝ) := by
      rw [abs_mul, abs_mul]
      exact Iv.mul_ub_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hpGpp_im.abs_le_absUb hhsht_b
    simp only [q2, Int.cast_add, add_div]; linarith
  have hr2_b : ‖s - s_mid‖ ^ 2 ≤ (r2 : ℝ) / (D : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    have h1 : (s.re - s_mid.re) * (s.re - s_mid.re) ≤ (hs2 : ℝ) / (D : ℝ) := by simpa [sq] using hhs2_b
    have h2 : (s.im - s_mid.im) * (s.im - s_mid.im) ≤ (ht2 : ℝ) / (D : ℝ) := by simpa [sq] using hht2_b
    simp only [r2, Int.cast_add, add_div]; linarith
  have hr1_b : ‖s - s_mid‖ ≤ ((hs + ht : ℤ) : ℝ) / (D : ℝ) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (s - s_mid)
    simp only [Complex.sub_re, Complex.sub_im, Int.cast_add, add_div] at h1 ⊢
    linarith
  have hr3_b : ‖s - s_mid‖ ^ 3 ≤ (r3 : ℝ) / (D : ℝ) := by
    have : ‖s - s_mid‖ ^ 3 = ‖s - s_mid‖ ^ 2 * ‖s - s_mid‖ := by ring
    rw [this]; exact Iv.mul_ub_nonneg (sq_nonneg _) (norm_nonneg _) hr2_b hr1_b
  have hrem3_b : ((M3 : ℝ) / (D : ℝ)) * ‖s - s_mid‖ ^ 3 / 6 ≤ (rem3 : ℝ) / (D : ℝ) := by
    have hprod := Iv.mul_ub_nonneg hM3_nn (pow_nonneg (norm_nonneg _) 3) le_rfl hr3_b
    exact Iv.divNat_ub_nonneg (by norm_num : 0 < 6) hprod
  have hproj_split : (starRingEnd ℂ u * Gfun q χ s).re =
      (starRingEnd ℂ u * Gfun q χ s_mid).re +
      (starRingEnd ℂ u * (Gpfun q χ s_mid * (s - s_mid))).re +
      (starRingEnd ℂ u * (Gppfun q χ s_mid * (s - s_mid) ^ 2 / 2)).re +
      (starRingEnd ℂ u * R).re := by
    rw [hG_decomp]; simp [mul_add]
  have hlin_lo : -((lin : ℝ) / (D : ℝ)) ≤ (starRingEnd ℂ u * (Gpfun q χ s_mid * (s - s_mid))).re := (abs_le.mp hlin_b).1
  have hq2_lo : -((q2 : ℝ) / (D : ℝ)) ≤ (starRingEnd ℂ u * (Gppfun q χ s_mid * (s - s_mid) ^ 2 / 2)).re := (abs_le.mp hq2_b).1
  have hR_lo : -((rem3 : ℝ) / (D : ℝ)) ≤ (starRingEnd ℂ u * R).re := by
    have h1 := (abs_le.mp hR_proj).1
    linarith [htay, hrem3_b]
  have hstrictR : (lhsUb : ℝ) / (D : ℝ) <
      ((pG.lo : ℝ) / (D : ℝ)) - ((lin : ℝ) / (D : ℝ)) - ((q2 : ℝ) / (D : ℝ)) -
      ((rem3 : ℝ) / (D : ℝ)) - ((25 : ℝ) / (D : ℝ)) := by
    have hcast : (lhsUb : ℝ) < (pG.lo : ℝ) - (lin : ℝ) - (q2 : ℝ) - (rem3 : ℝ) - 25 := by exact_mod_cast hstrict
    have hd := div_lt_div_of_pos_right hcast hD
    simpa [sub_div] using hd
  linarith [hpG.1, hproj_le_norm, hproj_split]

lemma Cert.check2_sound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {chiIv : ℕ → CIv} {logIv : ℕ → Iv} {A : Fin 5 → CIv}
    {M3 lhsUb : ℤ}
    (hq5 : 5 ≤ q)
    (hchi : ∀ a ∈ coprimeList q, (chiIv a).Mem (χ (a : ZMod q)))
    (hlog : ∀ m, 1 ≤ m → m ≤ 4 * q →
      (logIv m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 42 / 10 ∧
      0 ≤ (logIv m).lo ∧ (logIv m).hi - (logIv m).lo ≤ 100)
    (hA : ∀ k : Fin 5, (A k).Mem (Ak q χ k.val))
    (hM3 : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 → 0 ≤ z.im → z.im ≤ 1 →
      ‖Gpppfun q χ z‖ ≤ (M3 : ℝ) / (D : ℝ))
    (hM3_nn : 0 ≤ (M3 : ℝ) / (D : ℝ)) :
    ∀ (c : Cert) (s0 s1 t0 t1 : ℤ),
      (D : ℤ) / 2 ≤ s0 → s0 ≤ s1 → s1 ≤ (D : ℤ) → 0 ≤ t0 → t0 ≤ t1 → t1 ≤ (D : ℤ) →
      c.check2 q chiIv logIv A M3 lhsUb s0 s1 t0 t1 = true →
      ∀ s : ℂ, (s0 : ℝ) / (D : ℝ) ≤ s.re → s.re ≤ (s1 : ℝ) / (D : ℝ) →
        (t0 : ℝ) / (D : ℝ) ≤ s.im → s.im ≤ (t1 : ℝ) / (D : ℝ) →
        (lhsUb : ℝ) / (D : ℝ) + (25 : ℝ) / (D : ℝ) < ‖Gfun q χ s‖ := by
  intro c
  induction c with
  | leaf ux uy =>
    intro s0 s1 t0 t1 hs0 _ hs1 ht0 _ ht1 hchk s hs_l hs_u ht_l ht_u
    exact checkLeaf2_sound χ hq5 hchi hlog hA hM3 hM3_nn hs0 hs1 ht0 ht1 hchk hs_l hs_u ht_l ht_u
  | splitRe c1 c2 ih1 ih2 =>
    intro s0 s1 t0 t1 hs0 hs01 hs1 ht0 ht01 ht1 hchk s hs_l hs_u ht_l ht_u
    simp only [Cert.check2, forceInt_eq, intDivNat_two, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hsm_eq, hc1⟩, hc2⟩
    set sm := (s0 + s1) / 2
    have hsm_lo : s0 ≤ sm := by omega
    have hsm_hi : sm ≤ s1 := by omega
    have hsm1 : (D : ℤ) / 2 ≤ sm := by omega
    have hsm2 : sm ≤ (D : ℤ) := by omega
    rcases le_total s.re ((sm : ℝ) / (D : ℝ)) with hle | hge
    · exact ih1 s0 sm t0 t1 hs0 hsm_lo hsm2 ht0 ht01 ht1 hc1 s hs_l hle ht_l ht_u
    · exact ih2 sm s1 t0 t1 hsm1 hsm_hi hs1 ht0 ht01 ht1 hc2 s hge hs_u ht_l ht_u
  | splitIm c1 c2 ih1 ih2 =>
    intro s0 s1 t0 t1 hs0 hs01 hs1 ht0 ht01 ht1 hchk s hs_l hs_u ht_l ht_u
    simp only [Cert.check2, forceInt_eq, intDivNat_two, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨htm_eq, hc1⟩, hc2⟩
    set tm := (t0 + t1) / 2
    have htm_lo : t0 ≤ tm := by omega
    have htm_hi : tm ≤ t1 := by omega
    have htm1 : 0 ≤ tm := by omega
    have htm2 : tm ≤ (D : ℤ) := by omega
    rcases le_total s.im ((tm : ℝ) / (D : ℝ)) with hle | hge
    · exact ih1 s0 s1 t0 tm hs0 hs01 hs1 ht0 htm_lo htm2 hc1 s hs_l hs_u ht_l hle
    · exact ih2 s0 s1 tm t1 hs0 hs01 hs1 htm1 htm_hi ht1 hc2 s hs_l hs_u hge ht_u

def verifyCert2 (q : ℕ) (chiIv : ℕ → CIv) (logIv : ℕ → Iv) (m3Main lhsUb : ℤ) (c : Cert) : Bool :=
  forceCIv (computeAk q chiIv logIv 0) fun a0 =>
  forceCIv (computeAk q chiIv logIv 1) fun a1 =>
  forceCIv (computeAk q chiIv logIv 2) fun a2 =>
  forceCIv (computeAk q chiIv logIv 3) fun a3 =>
  forceCIv (computeAk q chiIv logIv 4) fun a4 =>
  let A : Fin 5 → CIv := fun k => match k.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4
  forceInt (m3Main + computeM3Pole q logIv A) fun M3 =>
  decide (0 ≤ M3) &&
  c.check2 q chiIv logIv A M3 lhsUb (D / 2 : ℕ) (D : ℤ) 0 (D : ℤ)

theorem em_beats_of_cert2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq5 : 5 ≤ q) (hq16 : q ≤ 16)
    (chiIv : ℕ → CIv) (logIv : ℕ → Iv) (m3Main lhsUb : ℤ) (c : Cert)
    (hlogT : checkLogTable logIv (4 * q) = true)
    (hm3_eq : computeM3Main q logIv = m3Main)
    (hlhs_eq : computeLhsUb q logIv = lhsUb)
    (hchi : ∀ a ∈ coprimeList q, (chiIv a).Mem (χ (a : ZMod q)))
    (hcert : verifyCert2 q chiIv logIv m3Main lhsUb c = true) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  intro s hs1 hs2 ht1 ht2
  have hq3 : 3 ≤ q := by omega
  have hqpos : 0 < q := by omega
  have hlog : ∀ m, 1 ≤ m → m ≤ 4 * q →
      (logIv m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 42 / 10 ∧
      0 ≤ (logIv m).lo ∧ (logIv m).hi - (logIv m).lo ≤ 100 :=
    fun m h1 h2 => log_mem_of_checkLogTable hlogT h1 h2
  have hlog2 : ∀ m, 1 ≤ m → m ≤ 4 * q → (logIv m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 42 / 10 :=
    fun m h1 h2 => ⟨(hlog m h1 h2).1, (hlog m h1 h2).2.1⟩
  set A : Fin 5 → CIv := fun k => match k.val with
    | 0 => computeAk q chiIv logIv 0
    | 1 => computeAk q chiIv logIv 1
    | 2 => computeAk q chiIv logIv 2
    | 3 => computeAk q chiIv logIv 3
    | _ => computeAk q chiIv logIv 4
  have hA : ∀ k : Fin 5, (A k).Mem (Ak q χ k.val) := fun k => by
    fin_cases k <;> exact computeAk_mem χ hqpos hchi (fun m h1 h2 => (hlog m h1 h2).1) _
  unfold verifyCert2 at hcert
  simp only [forceCIv_eq, forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hM3_0, hchk⟩
  have hM3_nn : 0 ≤ ((m3Main + computeM3Pole q logIv A : ℤ) : ℝ) / (D : ℝ) :=
    div_nonneg (by exact_mod_cast hM3_0) D_pos_real.le
  have hG_lb : (lhsUb : ℝ) / (D : ℝ) + (25 : ℝ) / (D : ℝ) < ‖Gfun q χ s‖ := by
    apply Cert.check2_sound χ hq5 hchi hlog hA
      (fun z hz1 hz2 hw1 hw2 => by
        rw [← hm3_eq]; exact computeM3_sound χ hqpos hlog2 hA hz1 hz2 hw1 hw2)
      hM3_nn c (D / 2 : ℕ) (D : ℤ) 0 (D : ℤ)
      (by norm_num [D]) (by norm_num [D]) le_rfl le_rfl (by norm_num [D]) le_rfl hchk s
    · norm_num [D]; linarith
    · norm_num [D]; linarith
    · norm_num [D]; linarith
    · norm_num [D]; linarith
  have hdiff := em_main_sub_Gfun_norm_le χ hχ hq3 hq16 hs1 hs2 ht1 ht2
  have hlhs : ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
      (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) ≤
      (lhsUb : ℝ) / (D : ℝ) := by
    rw [← hlhs_eq]; exact computeLhsUb_sound χ hqpos hlog2 hs1 hs2 ht1 ht2
  have htri2 := norm_sub_norm_le
    (Gfun q χ s)
    ((q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12))
  rw [norm_sub_rev] at htri2
  linarith

/-! ### Section 5: Conductor `q = 11` Log Table, Shared Bounds, Character Classification, and 2nd-Order Certificates -/

def logIv11 : ℕ → Iv
  | 1 => Iv.pt 0
  | 2 => ⟨726791, 726832⟩
  | 3 => ⟨1151951, 1151992⟩
  | 4 => ⟨1453607, 1453656⟩
  | 5 => ⟨1687591, 1687632⟩
  | 6 => ⟨1878775, 1878808⟩
  | 7 => ⟨2040407, 2040448⟩
  | 8 => ⟨2180423, 2180464⟩
  | 9 => ⟨2303935, 2303968⟩
  | 10 => ⟨2414407, 2414448⟩
  | 11 => ⟨2514351, 2514392⟩
  | 12 => ⟨2605591, 2605632⟩
  | 13 => ⟨2689519, 2689560⟩
  | 14 => ⟨2767223, 2767272⟩
  | 15 => ⟨2839575, 2839616⟩
  | 16 => ⟨2907247, 2907288⟩
  | 17 => ⟨2970815, 2970848⟩
  | 18 => ⟨3030751, 3030784⟩
  | 19 => ⟨3087439, 3087480⟩
  | 20 => ⟨3141231, 3141264⟩
  | 21 => ⟨3192391, 3192424⟩
  | 22 => ⟨3241167, 3241208⟩
  | 23 => ⟨3287775, 3287824⟩
  | 24 => ⟨3332407, 3332448⟩
  | 25 => ⟨3375207, 3375256⟩
  | 26 => ⟨3416335, 3416376⟩
  | 27 => ⟨3455911, 3455952⟩
  | 28 => ⟨3494047, 3494088⟩
  | 29 => ⟨3530847, 3530880⟩
  | 30 => ⟨3566391, 3566432⟩
  | 31 => ⟨3600775, 3600816⟩
  | 32 => ⟨3634063, 3634104⟩
  | 33 => ⟨3666327, 3666368⟩
  | 34 => ⟨3697631, 3697672⟩
  | 35 => ⟨3728031, 3728064⟩
  | 36 => ⟨3757567, 3757608⟩
  | 37 => ⟨3786303, 3786336⟩
  | 38 => ⟨3814263, 3814304⟩
  | 39 => ⟨3841503, 3841536⟩
  | 40 => ⟨3868047, 3868080⟩
  | 41 => ⟨3893943, 3893976⟩
  | 42 => ⟨3919207, 3919248⟩
  | 43 => ⟨3943887, 3943920⟩
  | 44 => ⟨3967983, 3968032⟩
  | _ => Iv.pt 0

lemma checkLogTable11 : checkLogTable logIv11 44 = true := by decide +kernel

def m3Main11 : ℤ := 195409553
def lhsUb11 : ℤ := 85759
lemma checkM3Main11 : computeM3Main 11 logIv11 = m3Main11 := by decide +kernel
lemma checkLhs11 : computeLhsUb 11 logIv11 = lhsUb11 := by decide +kernel

def chiIv11_e5 : ℕ → CIv
  | 1 => CIv.one
  | 2 => ⟨Iv.pt (-(D : ℤ)), Iv.pt 0⟩
  | 3 => CIv.one
  | 4 => CIv.one
  | 5 => CIv.one
  | 6 => ⟨Iv.pt (-(D : ℤ)), Iv.pt 0⟩
  | 7 => ⟨Iv.pt (-(D : ℤ)), Iv.pt 0⟩
  | 8 => ⟨Iv.pt (-(D : ℤ)), Iv.pt 0⟩
  | 9 => CIv.one
  | 10 => ⟨Iv.pt (-(D : ℤ)), Iv.pt 0⟩
  | _ => CIv.zero

def cert11_e5 : Cert :=
  Cert.splitIm (Cert.splitIm (Cert.splitRe (Cert.leaf (1048498) (-12399)) (Cert.leaf (1048502) (-12083))) (Cert.splitRe (Cert.leaf (1047768) (-41031)) (Cert.leaf (1047876) (-38179)))) (Cert.splitIm (Cert.splitRe (Cert.leaf (1045499) (-80211)) (Cert.leaf (1046280) (-69283))) (Cert.splitRe (Cert.leaf (1039992) (-133858)) (Cert.leaf (1043140) (-106589))))

lemma verifyCert11_e5 : verifyCert2 11 chiIv11_e5 logIv11 m3Main11 lhsUb11 cert11_e5 = true := by decide +kernel

def chiIv11_e1 : ℕ → CIv
  | 1 => CIv.one
  | 2 => ⟨⟨848315, 848316⟩, ⟨616337, 616339⟩⟩
  | 3 => ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
  | 4 => ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
  | 5 => ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
  | 6 => ⟨⟨848315, 848316⟩, ⟨-616339, -616337⟩⟩
  | 7 => ⟨⟨-324028, -324027⟩, ⟨-997256, -997254⟩⟩
  | 8 => ⟨⟨-324028, -324027⟩, ⟨997254, 997256⟩⟩
  | 9 => ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩
  | 10 => ⟨Iv.pt (-(D : ℤ)), Iv.pt 0⟩
  | _ => CIv.zero

def cert11_e1 : Cert :=
  Cert.splitIm (Cert.splitIm (Cert.leaf (1041327) (123047)) (Cert.leaf (1045102) (85224))) (Cert.splitIm (Cert.leaf (1047881) (38047)) (Cert.leaf (1048330) (-22508)))

lemma verifyCert11_e1 : verifyCert2 11 chiIv11_e1 logIv11 m3Main11 lhsUb11 cert11_e1 = true := by decide +kernel

def chiIv11_e9 : ℕ → CIv
  | 1 => CIv.one
  | 2 => ⟨⟨848315, 848316⟩, ⟨-616339, -616337⟩⟩
  | 3 => ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
  | 4 => ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
  | 5 => ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩
  | 6 => ⟨⟨848315, 848316⟩, ⟨616337, 616339⟩⟩
  | 7 => ⟨⟨-324028, -324027⟩, ⟨997254, 997256⟩⟩
  | 8 => ⟨⟨-324028, -324027⟩, ⟨-997256, -997254⟩⟩
  | 9 => ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
  | 10 => ⟨Iv.pt (-(D : ℤ)), Iv.pt 0⟩
  | _ => CIv.zero

def cert11_e9 : Cert :=
  Cert.splitIm (Cert.splitIm (Cert.leaf (1036706) (-157299)) (Cert.leaf (1030390) (-194417))) (Cert.splitIm (Cert.leaf (1020763) (-239886)) (Cert.leaf (1005552) (-297266)))

lemma verifyCert11_e9 : verifyCert2 11 chiIv11_e9 logIv11 m3Main11 lhsUb11 cert11_e9 = true := by decide +kernel

def chiIv11_e2 : ℕ → CIv
  | 1 => CIv.one
  | 2 => ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
  | 3 => ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩
  | 4 => ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
  | 5 => ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
  | 6 => ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
  | 7 => ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
  | 8 => ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩
  | 9 => ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
  | 10 => CIv.one
  | _ => CIv.zero

def cert11_e2 : Cert :=
  Cert.splitIm (Cert.splitIm (Cert.splitRe (Cert.leaf (946407) (451459)) (Cert.leaf (980513) (371613))) (Cert.splitRe (Cert.leaf (828980) (642102)) (Cert.leaf (920864) (501509)))) (Cert.splitIm (Cert.splitRe (Cert.leaf (751641) (731121)) (Cert.leaf (874435) (578675))) (Cert.splitRe (Cert.leaf (731257) (751508)) (Cert.leaf (855766) (605943))))

lemma verifyCert11_e2 : verifyCert2 11 chiIv11_e2 logIv11 m3Main11 lhsUb11 cert11_e2 = true := by decide +kernel

def chiIv11_e8 : ℕ → CIv
  | 1 => CIv.one
  | 2 => ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
  | 3 => ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
  | 4 => ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩
  | 5 => ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
  | 6 => ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
  | 7 => ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩
  | 8 => ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
  | 9 => ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
  | 10 => CIv.one
  | _ => CIv.zero

def cert11_e8 : Cert :=
  Cert.splitIm (Cert.splitIm (Cert.splitRe (Cert.leaf (1031986) (-185760)) (Cert.leaf (1026905) (-212056))) (Cert.splitRe (Cert.leaf (1047880) (38064)) (Cert.leaf (1046302) (-68957)))) (Cert.splitIm (Cert.splitRe (Cert.leaf (1036827) (156500)) (Cert.leaf (1048295) (24080))) (Cert.splitRe (Cert.leaf (1031844) (186547)) (Cert.leaf (1046743) (61903))))

lemma verifyCert11_e8 : verifyCert2 11 chiIv11_e8 logIv11 m3Main11 lhsUb11 cert11_e8 = true := by decide +kernel

def chiIv11_e3 : ℕ → CIv
  | 1 => CIv.one
  | 2 => ⟨⟨-324028, -324027⟩, ⟨997254, 997256⟩⟩
  | 3 => ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
  | 4 => ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩
  | 5 => ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
  | 6 => ⟨⟨-324028, -324027⟩, ⟨-997256, -997254⟩⟩
  | 7 => ⟨⟨848315, 848316⟩, ⟨616337, 616339⟩⟩
  | 8 => ⟨⟨848315, 848316⟩, ⟨-616339, -616337⟩⟩
  | 9 => ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
  | 10 => ⟨Iv.pt (-(D : ℤ)), Iv.pt 0⟩
  | _ => CIv.zero

def cert11_e3 : Cert :=
  Cert.splitIm (Cert.splitIm (Cert.splitRe (Cert.leaf (537222) (900497)) (Cert.leaf (684005) (794757))) (Cert.splitRe (Cert.leaf (556689) (888594)) (Cert.leaf (691804) (787978)))) (Cert.splitIm (Cert.splitRe (Cert.leaf (588858) (867611)) (Cert.leaf (713348) (768529))) (Cert.leaf (695252) (784937)))

lemma verifyCert11_e3 : verifyCert2 11 chiIv11_e3 logIv11 m3Main11 lhsUb11 cert11_e3 = true := by decide +kernel

def chiIv11_e7 : ℕ → CIv
  | 1 => CIv.one
  | 2 => ⟨⟨-324028, -324027⟩, ⟨-997256, -997254⟩⟩
  | 3 => ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩
  | 4 => ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
  | 5 => ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
  | 6 => ⟨⟨-324028, -324027⟩, ⟨997254, 997256⟩⟩
  | 7 => ⟨⟨848315, 848316⟩, ⟨-616339, -616337⟩⟩
  | 8 => ⟨⟨848315, 848316⟩, ⟨616337, 616339⟩⟩
  | 9 => ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
  | 10 => ⟨Iv.pt (-(D : ℤ)), Iv.pt 0⟩
  | _ => CIv.zero

def cert11_e7 : Cert :=
  Cert.splitIm (Cert.splitIm (Cert.splitRe (Cert.leaf (526886) (-906583)) (Cert.leaf (691460) (-788280))) (Cert.splitRe (Cert.leaf (523612) (-908478)) (Cert.leaf (719076) (-763172)))) (Cert.splitIm (Cert.splitRe (Cert.splitIm (Cert.leaf (528898) (-905411)) (Cert.leaf (541445) (-897964))) (Cert.splitIm (Cert.leaf (760495) (-721906)) (Cert.leaf (803203) (-674067)))) (Cert.splitRe (Cert.splitIm (Cert.splitRe (Cert.leaf (454827) (-944793)) (Cert.leaf (669094) (-807351))) (Cert.splitRe (Cert.leaf (479308) (-932612)) (Cert.leaf (754162) (-728520)))) (Cert.splitIm (Cert.leaf (861794) (-597338)) (Cert.splitRe (Cert.leaf (896034) (-544632)) (Cert.leaf (963521) (-413677))))))

lemma verifyCert11_e7 : verifyCert2 11 chiIv11_e7 logIv11 m3Main11 lhsUb11 cert11_e7 = true := by decide +kernel

def chiIv11_e4 : ℕ → CIv
  | 1 => CIv.one
  | 2 => ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
  | 3 => ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
  | 4 => ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
  | 5 => ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩
  | 6 => ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩
  | 7 => ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
  | 8 => ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
  | 9 => ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
  | 10 => CIv.one
  | _ => CIv.zero

def cert11_e4 : Cert :=
  Cert.splitIm (Cert.splitIm (Cert.splitRe (Cert.leaf (889459) (555307)) (Cert.leaf (940969) (462686))) (Cert.splitRe (Cert.leaf (750187) (732613)) (Cert.leaf (866738) (590141)))) (Cert.splitIm (Cert.splitRe (Cert.leaf (662167) (813042)) (Cert.leaf (810483) (665296))) (Cert.splitRe (Cert.leaf (638680) (831619)) (Cert.leaf (786896) (693035))))

lemma verifyCert11_e4 : verifyCert2 11 chiIv11_e4 logIv11 m3Main11 lhsUb11 cert11_e4 = true := by decide +kernel

def chiIv11_e6 : ℕ → CIv
  | 1 => CIv.one
  | 2 => ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩
  | 3 => ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
  | 4 => ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
  | 5 => ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
  | 6 => ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
  | 7 => ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
  | 8 => ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
  | 9 => ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩
  | 10 => CIv.one
  | _ => CIv.zero

def cert11_e6 : Cert :=
  Cert.splitIm (Cert.splitIm (Cert.splitRe (Cert.leaf (1005006) (-299108)) (Cert.leaf (1003888) (-302838))) (Cert.splitRe (Cert.leaf (1045817) (-75958)) (Cert.leaf (1037055) (-154979)))) (Cert.splitIm (Cert.splitRe (Cert.leaf (1047552) (46226)) (Cert.leaf (1047228) (-53063))) (Cert.splitRe (Cert.leaf (1045434) (81060)) (Cert.leaf (1048568) (-2563))))

lemma verifyCert11_e6 : verifyCert2 11 chiIv11_e6 logIv11 m3Main11 lhsUb11 cert11_e6 = true := by decide +kernel

def civ_c1_s1 : CIv := ⟨⟨324027, 324028⟩, ⟨997254, 997256⟩⟩
def civ_c1_ns1 : CIv := ⟨⟨324027, 324028⟩, ⟨-997256, -997254⟩⟩
def civ_nc1_s1 : CIv := ⟨⟨-324028, -324027⟩, ⟨997254, 997256⟩⟩
def civ_nc1_ns1 : CIv := ⟨⟨-324028, -324027⟩, ⟨-997256, -997254⟩⟩
def civ_c2_s2 : CIv := ⟨⟨848315, 848316⟩, ⟨616337, 616339⟩⟩
def civ_c2_ns2 : CIv := ⟨⟨848315, 848316⟩, ⟨-616339, -616337⟩⟩
def civ_nc2_s2 : CIv := ⟨⟨-848316, -848315⟩, ⟨616337, 616339⟩⟩
def civ_nc2_ns2 : CIv := ⟨⟨-848316, -848315⟩, ⟨-616339, -616337⟩⟩

lemma neg_civ_c1_s1 {z : ℂ} (h : civ_c1_s1.Mem z) : civ_nc1_ns1.Mem (-z) := by
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [civ_nc1_ns1, Complex.neg_re, Complex.neg_im] <;>
    norm_num [civ_c1_s1, D] at * <;> linarith

lemma neg_civ_c1_ns1 {z : ℂ} (h : civ_c1_ns1.Mem z) : civ_nc1_s1.Mem (-z) := by
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [civ_nc1_s1, Complex.neg_re, Complex.neg_im] <;>
    norm_num [civ_c1_ns1, D] at * <;> linarith

lemma neg_civ_nc2_s2 {z : ℂ} (h : civ_nc2_s2.Mem z) : civ_c2_ns2.Mem (-z) := by
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [civ_c2_ns2, Complex.neg_re, Complex.neg_im] <;>
    norm_num [civ_nc2_s2, D] at * <;> linarith

lemma neg_civ_nc2_ns2 {z : ℂ} (h : civ_nc2_ns2.Mem z) : civ_c2_s2.Mem (-z) := by
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [civ_c2_s2, Complex.neg_re, Complex.neg_im] <;>
    norm_num [civ_nc2_ns2, D] at * <;> linarith

lemma conj_civ_c1_s1 {z : ℂ} (h : civ_c1_s1.Mem z) : civ_c1_ns1.Mem (starRingEnd ℂ z) := by
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [civ_c1_ns1, Complex.conj_re, Complex.conj_im] <;>
    norm_num [civ_c1_s1, D] at * <;> linarith

lemma conj_civ_c1_ns1 {z : ℂ} (h : civ_c1_ns1.Mem z) : civ_c1_s1.Mem (starRingEnd ℂ z) := by
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [civ_c1_s1, Complex.conj_re, Complex.conj_im] <;>
    norm_num [civ_c1_ns1, D] at * <;> linarith

lemma conj_civ_nc2_s2 {z : ℂ} (h : civ_nc2_s2.Mem z) : civ_nc2_ns2.Mem (starRingEnd ℂ z) := by
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [civ_nc2_ns2, Complex.conj_re, Complex.conj_im] <;>
    norm_num [civ_nc2_s2, D] at * <;> linarith

lemma conj_civ_nc2_ns2 {z : ℂ} (h : civ_nc2_ns2.Mem z) : civ_nc2_s2.Mem (starRingEnd ℂ z) := by
  rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [civ_nc2_s2, Complex.conj_re, Complex.conj_im] <;>
    norm_num [civ_nc2_ns2, D] at * <;> linarith

lemma zeta5_mem_cases {w : ℂ} (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (hn : ‖w‖ = 1) :
    civ_c1_s1.Mem w ∨ civ_c1_ns1.Mem w ∨ civ_nc2_s2.Mem w ∨ civ_nc2_ns2.Mem w := by
  obtain ⟨hre5, hnsq⟩ := zeta5_bounds hw hn
  have hD : (D : ℝ) = 1048576 := by norm_num [D]
  have hc1_lo : (4 * ((324027 : ℝ) / 1048576) + 1) ^ 2 ≤ 5 := by norm_num
  have hc1_hi : (5 : ℝ) ≤ (4 * ((324028 : ℝ) / 1048576) + 1) ^ 2 := by norm_num
  have hc2_lo : (4 * (-(848315 : ℝ) / 1048576) + 1) ^ 2 ≤ 5 := by norm_num
  have hc2_hi : (5 : ℝ) ≤ (4 * (-(848316 : ℝ) / 1048576) + 1) ^ 2 := by norm_num
  have hs1_lo : ((997254 : ℝ) / 1048576) ^ 2 ≤ 1 - ((324028 : ℝ) / 1048576) ^ 2 := by norm_num
  have hs1_hi : 1 - ((324027 : ℝ) / 1048576) ^ 2 ≤ ((997256 : ℝ) / 1048576) ^ 2 := by norm_num
  have hs2_lo : ((616337 : ℝ) / 1048576) ^ 2 ≤ 1 - ((848316 : ℝ) / 1048576) ^ 2 := by norm_num
  have hs2_hi : 1 - ((848315 : ℝ) / 1048576) ^ 2 ≤ ((616339 : ℝ) / 1048576) ^ 2 := by norm_num
  rcases le_total 0 (4 * w.re + 1) with hpos | hneg
  · have hr1 : (324027 : ℝ) / 1048576 ≤ w.re := by nlinarith
    have hr2 : w.re ≤ (324028 : ℝ) / 1048576 := by nlinarith
    have hy2_lo : ((997254 : ℝ) / 1048576) ^ 2 ≤ w.im ^ 2 := by nlinarith
    have hy2_hi : w.im ^ 2 ≤ ((997256 : ℝ) / 1048576) ^ 2 := by nlinarith
    rcases le_total 0 w.im with hip | hin
    · left
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [civ_c1_s1, hD] <;> norm_num <;> nlinarith
    · right; left
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [civ_c1_ns1, hD] <;> norm_num <;> nlinarith
  · have hr1 : (-(848316 : ℝ)) / 1048576 ≤ w.re := by nlinarith
    have hr2 : w.re ≤ (-(848315 : ℝ)) / 1048576 := by nlinarith
    have hy2_lo : ((616337 : ℝ) / 1048576) ^ 2 ≤ w.im ^ 2 := by nlinarith
    have hy2_hi : w.im ^ 2 ≤ ((616339 : ℝ) / 1048576) ^ 2 := by nlinarith
    rcases le_total 0 w.im with hip | hin
    · right; right; left
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [civ_nc2_s2, hD] <;> norm_num <;> nlinarith
    · right; right; right
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [civ_nc2_ns2, hD] <;> norm_num <;> nlinarith

lemma zeta5_powers_cases {w : ℂ} (hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0) (hn : ‖w‖ = 1) :
    (civ_c1_s1.Mem w ∧ civ_nc2_s2.Mem (w ^ 2) ∧ civ_nc2_ns2.Mem (w ^ 3) ∧ civ_c1_ns1.Mem (w ^ 4)) ∨
    (civ_c1_ns1.Mem w ∧ civ_nc2_ns2.Mem (w ^ 2) ∧ civ_nc2_s2.Mem (w ^ 3) ∧ civ_c1_s1.Mem (w ^ 4)) ∨
    (civ_nc2_s2.Mem w ∧ civ_c1_ns1.Mem (w ^ 2) ∧ civ_c1_s1.Mem (w ^ 3) ∧ civ_nc2_ns2.Mem (w ^ 4)) ∨
    (civ_nc2_ns2.Mem w ∧ civ_c1_s1.Mem (w ^ 2) ∧ civ_c1_ns1.Mem (w ^ 3) ∧ civ_nc2_s2.Mem (w ^ 4)) := by
  have hw5 : w ^ 5 = 1 := by linear_combination (w - 1) * hw
  have hconj : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hw4 : w ^ 4 = starRingEnd ℂ w := by
    calc w ^ 4 = w ^ 4 * (w * starRingEnd ℂ w) := by rw [hconj, mul_one]
      _ = w ^ 5 * starRingEnd ℂ w := by ring
      _ = starRingEnd ℂ w := by rw [hw5, one_mul]
  have hw3 : w ^ 3 = starRingEnd ℂ (w ^ 2) := by
    rw [map_pow]
    calc w ^ 3 = w ^ 3 * (w * starRingEnd ℂ w) ^ 2 := by rw [hconj]; ring
      _ = w ^ 5 * (starRingEnd ℂ w) ^ 2 := by ring
      _ = (starRingEnd ℂ w) ^ 2 := by rw [hw5, one_mul]
  have hw2_eq : (w ^ 2) ^ 4 + (w ^ 2) ^ 3 + (w ^ 2) ^ 2 + (w ^ 2) + 1 = 0 := by
    linear_combination (w ^ 4 - w ^ 3 + w ^ 2 - w + 1) * hw
  have hw2_norm : ‖w ^ 2‖ = 1 := by rw [norm_pow, hn]; norm_num
  have hsq_re : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by simp [sq, Complex.mul_re]
  have hsq_im : (w ^ 2).im = 2 * w.re * w.im := by simp [sq, Complex.mul_im]; ring
  have hmem2 := zeta5_mem_cases hw2_eq hw2_norm
  rcases zeta5_mem_cases hw hn with hm | hm | hm | hm
  · left
    have h2 : civ_nc2_s2.Mem (w ^ 2) := by
      rcases hm with ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩
      norm_num [civ_c1_s1, D] at r1 r2 i1 i2
      have hre_neg : (w ^ 2).re < 0 := by rw [hsq_re]; nlinarith
      have him_pos : 0 < (w ^ 2).im := by rw [hsq_im]; nlinarith
      rcases hmem2 with h | h | h | h
      · exfalso; rcases h with ⟨⟨a, _⟩, _⟩; norm_num [civ_c1_s1, D] at a; linarith
      · exfalso; rcases h with ⟨⟨a, _⟩, _⟩; norm_num [civ_c1_ns1, D] at a; linarith
      · exact h
      · exfalso; rcases h with ⟨_, ⟨_, b⟩⟩; norm_num [civ_nc2_ns2, D] at b; linarith
    exact ⟨hm, h2, hw3 ▸ conj_civ_nc2_s2 h2, hw4 ▸ conj_civ_c1_s1 hm⟩
  · right; left
    have h2 : civ_nc2_ns2.Mem (w ^ 2) := by
      rcases hm with ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩
      norm_num [civ_c1_ns1, D] at r1 r2 i1 i2
      have hre_neg : (w ^ 2).re < 0 := by rw [hsq_re]; nlinarith
      have him_neg : (w ^ 2).im < 0 := by rw [hsq_im]; nlinarith
      rcases hmem2 with h | h | h | h
      · exfalso; rcases h with ⟨⟨a, _⟩, _⟩; norm_num [civ_c1_s1, D] at a; linarith
      · exfalso; rcases h with ⟨⟨a, _⟩, _⟩; norm_num [civ_c1_ns1, D] at a; linarith
      · exfalso; rcases h with ⟨_, ⟨a, _⟩⟩; norm_num [civ_nc2_s2, D] at a; linarith
      · exact h
    exact ⟨hm, h2, hw3 ▸ conj_civ_nc2_ns2 h2, hw4 ▸ conj_civ_c1_ns1 hm⟩
  · right; right; left
    have h2 : civ_c1_ns1.Mem (w ^ 2) := by
      rcases hm with ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩
      norm_num [civ_nc2_s2, D] at r1 r2 i1 i2
      have hre_pos : 0 < (w ^ 2).re := by rw [hsq_re]; nlinarith
      have him_neg : (w ^ 2).im < 0 := by rw [hsq_im]; nlinarith
      rcases hmem2 with h | h | h | h
      · exfalso; rcases h with ⟨_, ⟨a, _⟩⟩; norm_num [civ_c1_s1, D] at a; linarith
      · exact h
      · exfalso; rcases h with ⟨⟨_, b⟩, _⟩; norm_num [civ_nc2_s2, D] at b; linarith
      · exfalso; rcases h with ⟨⟨_, b⟩, _⟩; norm_num [civ_nc2_ns2, D] at b; linarith
    exact ⟨hm, h2, hw3 ▸ conj_civ_c1_ns1 h2, hw4 ▸ conj_civ_nc2_s2 hm⟩
  · right; right; right
    have h2 : civ_c1_s1.Mem (w ^ 2) := by
      rcases hm with ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩
      norm_num [civ_nc2_ns2, D] at r1 r2 i1 i2
      have hre_pos : 0 < (w ^ 2).re := by rw [hsq_re]; nlinarith
      have him_pos : 0 < (w ^ 2).im := by rw [hsq_im]; nlinarith
      rcases hmem2 with h | h | h | h
      · exact h
      · exfalso; rcases h with ⟨_, ⟨_, b⟩⟩; norm_num [civ_c1_ns1, D] at b; linarith
      · exfalso; rcases h with ⟨⟨_, b⟩, _⟩; norm_num [civ_nc2_s2, D] at b; linarith
      · exfalso; rcases h with ⟨⟨_, b⟩, _⟩; norm_num [civ_nc2_ns2, D] at b; linarith
    exact ⟨hm, h2, hw3 ▸ conj_civ_c1_s1 h2, hw4 ▸ conj_civ_nc2_ns2 hm⟩

lemma chi11_cases (χ : DirichletCharacter ℂ 11) (hχ : χ.IsPrimitive) :
    ‖χ (2 : ZMod 11)‖ = 1 ∧
    (χ (2 : ZMod 11) = -1 ∨
     (χ (2 : ZMod 11)) ^ 4 + (χ (2 : ZMod 11)) ^ 3 + (χ (2 : ZMod 11)) ^ 2 + χ (2 : ZMod 11) + 1 = 0 ∨
     (χ (2 : ZMod 11)) ^ 4 - (χ (2 : ZMod 11)) ^ 3 + (χ (2 : ZMod 11)) ^ 2 - χ (2 : ZMod 11) + 1 = 0) := by
  have h10 : (χ (2 : ZMod 11)) ^ 10 = 1 := by
    rw [← map_pow, show ((2 : ZMod 11) ^ 10) = 1 by decide, map_one]
  have hnorm : ‖χ (2 : ZMod 11)‖ = 1 := by
    have hnp : ‖χ (2 : ZMod 11)‖ ^ 10 = 1 := by rw [← norm_pow, h10, norm_one]
    have hnn : 0 ≤ ‖χ (2 : ZMod 11)‖ := norm_nonneg _
    rcases lt_trichotomy ‖χ (2 : ZMod 11)‖ 1 with hlt | heq | hgt
    · exact absurd hnp (ne_of_lt (pow_lt_one₀ hnn hlt (by norm_num)))
    · exact heq
    · exact absurd hnp (ne_of_gt (one_lt_pow₀ hgt (by norm_num)))
  have hfac : (χ (2 : ZMod 11) - 1) * (χ (2 : ZMod 11) + 1) *
      ((χ (2 : ZMod 11)) ^ 4 + (χ (2 : ZMod 11)) ^ 3 + (χ (2 : ZMod 11)) ^ 2 + χ (2 : ZMod 11) + 1) *
      ((χ (2 : ZMod 11)) ^ 4 - (χ (2 : ZMod 11)) ^ 3 + (χ (2 : ZMod 11)) ^ 2 - χ (2 : ZMod 11) + 1) = 0 := by
    linear_combination h10
  have hne1 : χ (2 : ZMod 11) ≠ 1 := by
    intro h2
    have h1 : χ = 1 := by
      ext u
      have hgen : ∀ x : (ZMod 11)ˣ, (x : ZMod 11) = 1 ∨ (x : ZMod 11) = 2 ∨
          (x : ZMod 11) = 2 ^ 2 ∨ (x : ZMod 11) = 2 ^ 3 ∨ (x : ZMod 11) = 2 ^ 4 ∨
          (x : ZMod 11) = 2 ^ 5 ∨ (x : ZMod 11) = 2 ^ 6 ∨ (x : ZMod 11) = 2 ^ 7 ∨
          (x : ZMod 11) = 2 ^ 8 ∨ (x : ZMod 11) = 2 ^ 9 := by decide
      change χ (u : ZMod 11) = (1 : DirichletCharacter ℂ 11) (u : ZMod 11)
      rw [MulChar.one_apply u.isUnit]
      rcases hgen u with h | h | h | h | h | h | h | h | h | h <;> simp [h, map_pow, h2]
    have hc : χ.conductor = 1 := h1 ▸ DirichletCharacter.conductor_one
    rw [DirichletCharacter.isPrimitive_def] at hχ
    omega
  refine ⟨hnorm, ?_⟩
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hne1
      · left; exact eq_neg_of_add_eq_zero_left h2
    · right; left; exact h3
  · right; right; exact h4

end EMHalfEngine

open Complex in
theorem solution {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 11) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  subst hq
  obtain ⟨hnorm, h2 | hw | hz⟩ := EMHalfEngine.chi11_cases χ hχ
  · apply EMHalfEngine.em_beats_of_cert2 χ hχ (by omega) (by omega)
      EMHalfEngine.chiIv11_e5 EMHalfEngine.logIv11 EMHalfEngine.m3Main11 EMHalfEngine.lhsUb11 EMHalfEngine.cert11_e5
      EMHalfEngine.checkLogTable11 EMHalfEngine.checkM3Main11 EMHalfEngine.checkLhs11 _ EMHalfEngine.verifyCert11_e5
    intro a ha
    have hmem : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
      have : a ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
        have heq : EMHalfEngine.coprimeList 11 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
        rwa [heq] at ha
      simpa using this
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ((1 : ℕ) : ZMod 11) = 1 by decide, map_one]; exact EMHalfEngine.CIv.one_mem
    · rw [show ((2 : ℕ) : ZMod 11) = 2 ^ 1 by decide, map_pow, h2]; norm_num; exact EMHalfEngine.CIv.negOne_mem
    · rw [show ((3 : ℕ) : ZMod 11) = 2 ^ 8 by decide, map_pow, h2]; norm_num; exact EMHalfEngine.CIv.one_mem
    · rw [show ((4 : ℕ) : ZMod 11) = 2 ^ 2 by decide, map_pow, h2]; norm_num; exact EMHalfEngine.CIv.one_mem
    · rw [show ((5 : ℕ) : ZMod 11) = 2 ^ 4 by decide, map_pow, h2]; norm_num; exact EMHalfEngine.CIv.one_mem
    · rw [show ((6 : ℕ) : ZMod 11) = 2 ^ 9 by decide, map_pow, h2]; norm_num; exact EMHalfEngine.CIv.negOne_mem
    · rw [show ((7 : ℕ) : ZMod 11) = 2 ^ 7 by decide, map_pow, h2]; norm_num; exact EMHalfEngine.CIv.negOne_mem
    · rw [show ((8 : ℕ) : ZMod 11) = 2 ^ 3 by decide, map_pow, h2]; norm_num; exact EMHalfEngine.CIv.negOne_mem
    · rw [show ((9 : ℕ) : ZMod 11) = 2 ^ 6 by decide, map_pow, h2]; norm_num; exact EMHalfEngine.CIv.one_mem
    · rw [show ((10 : ℕ) : ZMod 11) = 2 ^ 5 by decide, map_pow, h2]; norm_num; exact EMHalfEngine.CIv.negOne_mem
  · set w := χ (2 : ZMod 11)
    have hw5 : w ^ 5 = 1 := by linear_combination (w - 1) * hw
    rcases EMHalfEngine.zeta5_powers_cases hw hnorm with ⟨hm1, hm2, hm3, hm4⟩ | ⟨hm1, hm2, hm3, hm4⟩ | ⟨hm1, hm2, hm3, hm4⟩ | ⟨hm1, hm2, hm3, hm4⟩
    · apply EMHalfEngine.em_beats_of_cert2 χ hχ (by omega) (by omega)
        EMHalfEngine.chiIv11_e2 EMHalfEngine.logIv11 EMHalfEngine.m3Main11 EMHalfEngine.lhsUb11 EMHalfEngine.cert11_e2
        EMHalfEngine.checkLogTable11 EMHalfEngine.checkM3Main11 EMHalfEngine.checkLhs11 _ EMHalfEngine.verifyCert11_e2
      intro a ha
      have hmem : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
        have : a ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
          have heq : EMHalfEngine.coprimeList 11 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
          rwa [heq] at ha
        simpa using this
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ((1 : ℕ) : ZMod 11) = 1 by decide, map_one]; exact EMHalfEngine.CIv.one_mem
      · rw [show ((2 : ℕ) : ZMod 11) = 2 by decide]; exact hm1
      · rw [show ((3 : ℕ) : ZMod 11) = 2 ^ 8 by decide, map_pow, show w ^ 8 = w ^ 5 * w ^ 3 by ring, hw5, one_mul]; exact hm3
      · rw [show ((4 : ℕ) : ZMod 11) = 2 ^ 2 by decide, map_pow]; exact hm2
      · rw [show ((5 : ℕ) : ZMod 11) = 2 ^ 4 by decide, map_pow]; exact hm4
      · rw [show ((6 : ℕ) : ZMod 11) = 2 ^ 9 by decide, map_pow, show w ^ 9 = w ^ 5 * w ^ 4 by ring, hw5, one_mul]; exact hm4
      · rw [show ((7 : ℕ) : ZMod 11) = 2 ^ 7 by decide, map_pow, show w ^ 7 = w ^ 5 * w ^ 2 by ring, hw5, one_mul]; exact hm2
      · rw [show ((8 : ℕ) : ZMod 11) = 2 ^ 3 by decide, map_pow]; exact hm3
      · rw [show ((9 : ℕ) : ZMod 11) = 2 ^ 6 by decide, map_pow, show w ^ 6 = w ^ 5 * w by ring, hw5, one_mul]; exact hm1
      · rw [show ((10 : ℕ) : ZMod 11) = 2 ^ 5 by decide, map_pow, hw5]; exact EMHalfEngine.CIv.one_mem
    · apply EMHalfEngine.em_beats_of_cert2 χ hχ (by omega) (by omega)
        EMHalfEngine.chiIv11_e8 EMHalfEngine.logIv11 EMHalfEngine.m3Main11 EMHalfEngine.lhsUb11 EMHalfEngine.cert11_e8
        EMHalfEngine.checkLogTable11 EMHalfEngine.checkM3Main11 EMHalfEngine.checkLhs11 _ EMHalfEngine.verifyCert11_e8
      intro a ha
      have hmem : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
        have : a ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
          have heq : EMHalfEngine.coprimeList 11 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
          rwa [heq] at ha
        simpa using this
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ((1 : ℕ) : ZMod 11) = 1 by decide, map_one]; exact EMHalfEngine.CIv.one_mem
      · rw [show ((2 : ℕ) : ZMod 11) = 2 by decide]; exact hm1
      · rw [show ((3 : ℕ) : ZMod 11) = 2 ^ 8 by decide, map_pow, show w ^ 8 = w ^ 5 * w ^ 3 by ring, hw5, one_mul]; exact hm3
      · rw [show ((4 : ℕ) : ZMod 11) = 2 ^ 2 by decide, map_pow]; exact hm2
      · rw [show ((5 : ℕ) : ZMod 11) = 2 ^ 4 by decide, map_pow]; exact hm4
      · rw [show ((6 : ℕ) : ZMod 11) = 2 ^ 9 by decide, map_pow, show w ^ 9 = w ^ 5 * w ^ 4 by ring, hw5, one_mul]; exact hm4
      · rw [show ((7 : ℕ) : ZMod 11) = 2 ^ 7 by decide, map_pow, show w ^ 7 = w ^ 5 * w ^ 2 by ring, hw5, one_mul]; exact hm2
      · rw [show ((8 : ℕ) : ZMod 11) = 2 ^ 3 by decide, map_pow]; exact hm3
      · rw [show ((9 : ℕ) : ZMod 11) = 2 ^ 6 by decide, map_pow, show w ^ 6 = w ^ 5 * w by ring, hw5, one_mul]; exact hm1
      · rw [show ((10 : ℕ) : ZMod 11) = 2 ^ 5 by decide, map_pow, hw5]; exact EMHalfEngine.CIv.one_mem
    · apply EMHalfEngine.em_beats_of_cert2 χ hχ (by omega) (by omega)
        EMHalfEngine.chiIv11_e4 EMHalfEngine.logIv11 EMHalfEngine.m3Main11 EMHalfEngine.lhsUb11 EMHalfEngine.cert11_e4
        EMHalfEngine.checkLogTable11 EMHalfEngine.checkM3Main11 EMHalfEngine.checkLhs11 _ EMHalfEngine.verifyCert11_e4
      intro a ha
      have hmem : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
        have : a ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
          have heq : EMHalfEngine.coprimeList 11 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
          rwa [heq] at ha
        simpa using this
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ((1 : ℕ) : ZMod 11) = 1 by decide, map_one]; exact EMHalfEngine.CIv.one_mem
      · rw [show ((2 : ℕ) : ZMod 11) = 2 by decide]; exact hm1
      · rw [show ((3 : ℕ) : ZMod 11) = 2 ^ 8 by decide, map_pow, show w ^ 8 = w ^ 5 * w ^ 3 by ring, hw5, one_mul]; exact hm3
      · rw [show ((4 : ℕ) : ZMod 11) = 2 ^ 2 by decide, map_pow]; exact hm2
      · rw [show ((5 : ℕ) : ZMod 11) = 2 ^ 4 by decide, map_pow]; exact hm4
      · rw [show ((6 : ℕ) : ZMod 11) = 2 ^ 9 by decide, map_pow, show w ^ 9 = w ^ 5 * w ^ 4 by ring, hw5, one_mul]; exact hm4
      · rw [show ((7 : ℕ) : ZMod 11) = 2 ^ 7 by decide, map_pow, show w ^ 7 = w ^ 5 * w ^ 2 by ring, hw5, one_mul]; exact hm2
      · rw [show ((8 : ℕ) : ZMod 11) = 2 ^ 3 by decide, map_pow]; exact hm3
      · rw [show ((9 : ℕ) : ZMod 11) = 2 ^ 6 by decide, map_pow, show w ^ 6 = w ^ 5 * w by ring, hw5, one_mul]; exact hm1
      · rw [show ((10 : ℕ) : ZMod 11) = 2 ^ 5 by decide, map_pow, hw5]; exact EMHalfEngine.CIv.one_mem
    · apply EMHalfEngine.em_beats_of_cert2 χ hχ (by omega) (by omega)
        EMHalfEngine.chiIv11_e6 EMHalfEngine.logIv11 EMHalfEngine.m3Main11 EMHalfEngine.lhsUb11 EMHalfEngine.cert11_e6
        EMHalfEngine.checkLogTable11 EMHalfEngine.checkM3Main11 EMHalfEngine.checkLhs11 _ EMHalfEngine.verifyCert11_e6
      intro a ha
      have hmem : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
        have : a ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
          have heq : EMHalfEngine.coprimeList 11 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
          rwa [heq] at ha
        simpa using this
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ((1 : ℕ) : ZMod 11) = 1 by decide, map_one]; exact EMHalfEngine.CIv.one_mem
      · rw [show ((2 : ℕ) : ZMod 11) = 2 by decide]; exact hm1
      · rw [show ((3 : ℕ) : ZMod 11) = 2 ^ 8 by decide, map_pow, show w ^ 8 = w ^ 5 * w ^ 3 by ring, hw5, one_mul]; exact hm3
      · rw [show ((4 : ℕ) : ZMod 11) = 2 ^ 2 by decide, map_pow]; exact hm2
      · rw [show ((5 : ℕ) : ZMod 11) = 2 ^ 4 by decide, map_pow]; exact hm4
      · rw [show ((6 : ℕ) : ZMod 11) = 2 ^ 9 by decide, map_pow, show w ^ 9 = w ^ 5 * w ^ 4 by ring, hw5, one_mul]; exact hm4
      · rw [show ((7 : ℕ) : ZMod 11) = 2 ^ 7 by decide, map_pow, show w ^ 7 = w ^ 5 * w ^ 2 by ring, hw5, one_mul]; exact hm2
      · rw [show ((8 : ℕ) : ZMod 11) = 2 ^ 3 by decide, map_pow]; exact hm3
      · rw [show ((9 : ℕ) : ZMod 11) = 2 ^ 6 by decide, map_pow, show w ^ 6 = w ^ 5 * w by ring, hw5, one_mul]; exact hm1
      · rw [show ((10 : ℕ) : ZMod 11) = 2 ^ 5 by decide, map_pow, hw5]; exact EMHalfEngine.CIv.one_mem
  · set z := χ (2 : ZMod 11)
    set w := -z
    have hw : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0 := by dsimp [w]; linear_combination hz
    have hwnorm : ‖w‖ = 1 := by simp [w, hnorm]
    have hw5 : w ^ 5 = 1 := by linear_combination (w - 1) * hw
    rcases EMHalfEngine.zeta5_powers_cases hw hwnorm with ⟨hm1, hm2, hm3, hm4⟩ | ⟨hm1, hm2, hm3, hm4⟩ | ⟨hm1, hm2, hm3, hm4⟩ | ⟨hm1, hm2, hm3, hm4⟩
    · apply EMHalfEngine.em_beats_of_cert2 χ hχ (by omega) (by omega)
        EMHalfEngine.chiIv11_e7 EMHalfEngine.logIv11 EMHalfEngine.m3Main11 EMHalfEngine.lhsUb11 EMHalfEngine.cert11_e7
        EMHalfEngine.checkLogTable11 EMHalfEngine.checkM3Main11 EMHalfEngine.checkLhs11 _ EMHalfEngine.verifyCert11_e7
      intro a ha
      have hmem : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
        have : a ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
          have heq : EMHalfEngine.coprimeList 11 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
          rwa [heq] at ha
        simpa using this
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ((1 : ℕ) : ZMod 11) = 1 by decide, map_one]; exact EMHalfEngine.CIv.one_mem
      · rw [show ((2 : ℕ) : ZMod 11) = 2 ^ 1 by decide, map_pow, show z ^ 1 = -(w) by dsimp [w]; ring]; exact EMHalfEngine.neg_civ_c1_s1 hm1
      · rw [show ((3 : ℕ) : ZMod 11) = 2 ^ 8 by decide, map_pow, show z ^ 8 = w ^ 5 * w ^ 3 by dsimp [w]; ring, hw5, one_mul]; exact hm3
      · rw [show ((4 : ℕ) : ZMod 11) = 2 ^ 2 by decide, map_pow, show z ^ 2 = w ^ 2 by dsimp [w]; ring]; exact hm2
      · rw [show ((5 : ℕ) : ZMod 11) = 2 ^ 4 by decide, map_pow, show z ^ 4 = w ^ 4 by dsimp [w]; ring]; exact hm4
      · rw [show ((6 : ℕ) : ZMod 11) = 2 ^ 9 by decide, map_pow, show z ^ 9 = -(w ^ 5 * w ^ 4) by dsimp [w]; ring, hw5, one_mul]; exact EMHalfEngine.neg_civ_c1_ns1 hm4
      · rw [show ((7 : ℕ) : ZMod 11) = 2 ^ 7 by decide, map_pow, show z ^ 7 = -(w ^ 5 * w ^ 2) by dsimp [w]; ring, hw5, one_mul]; exact EMHalfEngine.neg_civ_nc2_s2 hm2
      · rw [show ((8 : ℕ) : ZMod 11) = 2 ^ 3 by decide, map_pow, show z ^ 3 = -(w ^ 3) by dsimp [w]; ring]; exact EMHalfEngine.neg_civ_nc2_ns2 hm3
      · rw [show ((9 : ℕ) : ZMod 11) = 2 ^ 6 by decide, map_pow, show z ^ 6 = w ^ 5 * w by dsimp [w]; ring, hw5, one_mul]; exact hm1
      · rw [show ((10 : ℕ) : ZMod 11) = 2 ^ 5 by decide, map_pow, show z ^ 5 = -(w ^ 5) by dsimp [w]; ring, hw5]; exact EMHalfEngine.CIv.negOne_mem
    · apply EMHalfEngine.em_beats_of_cert2 χ hχ (by omega) (by omega)
        EMHalfEngine.chiIv11_e3 EMHalfEngine.logIv11 EMHalfEngine.m3Main11 EMHalfEngine.lhsUb11 EMHalfEngine.cert11_e3
        EMHalfEngine.checkLogTable11 EMHalfEngine.checkM3Main11 EMHalfEngine.checkLhs11 _ EMHalfEngine.verifyCert11_e3
      intro a ha
      have hmem : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
        have : a ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
          have heq : EMHalfEngine.coprimeList 11 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
          rwa [heq] at ha
        simpa using this
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ((1 : ℕ) : ZMod 11) = 1 by decide, map_one]; exact EMHalfEngine.CIv.one_mem
      · rw [show ((2 : ℕ) : ZMod 11) = 2 ^ 1 by decide, map_pow, show z ^ 1 = -(w) by dsimp [w]; ring]; exact EMHalfEngine.neg_civ_c1_ns1 hm1
      · rw [show ((3 : ℕ) : ZMod 11) = 2 ^ 8 by decide, map_pow, show z ^ 8 = w ^ 5 * w ^ 3 by dsimp [w]; ring, hw5, one_mul]; exact hm3
      · rw [show ((4 : ℕ) : ZMod 11) = 2 ^ 2 by decide, map_pow, show z ^ 2 = w ^ 2 by dsimp [w]; ring]; exact hm2
      · rw [show ((5 : ℕ) : ZMod 11) = 2 ^ 4 by decide, map_pow, show z ^ 4 = w ^ 4 by dsimp [w]; ring]; exact hm4
      · rw [show ((6 : ℕ) : ZMod 11) = 2 ^ 9 by decide, map_pow, show z ^ 9 = -(w ^ 5 * w ^ 4) by dsimp [w]; ring, hw5, one_mul]; exact EMHalfEngine.neg_civ_c1_s1 hm4
      · rw [show ((7 : ℕ) : ZMod 11) = 2 ^ 7 by decide, map_pow, show z ^ 7 = -(w ^ 5 * w ^ 2) by dsimp [w]; ring, hw5, one_mul]; exact EMHalfEngine.neg_civ_nc2_ns2 hm2
      · rw [show ((8 : ℕ) : ZMod 11) = 2 ^ 3 by decide, map_pow, show z ^ 3 = -(w ^ 3) by dsimp [w]; ring]; exact EMHalfEngine.neg_civ_nc2_s2 hm3
      · rw [show ((9 : ℕ) : ZMod 11) = 2 ^ 6 by decide, map_pow, show z ^ 6 = w ^ 5 * w by dsimp [w]; ring, hw5, one_mul]; exact hm1
      · rw [show ((10 : ℕ) : ZMod 11) = 2 ^ 5 by decide, map_pow, show z ^ 5 = -(w ^ 5) by dsimp [w]; ring, hw5]; exact EMHalfEngine.CIv.negOne_mem
    · apply EMHalfEngine.em_beats_of_cert2 χ hχ (by omega) (by omega)
        EMHalfEngine.chiIv11_e9 EMHalfEngine.logIv11 EMHalfEngine.m3Main11 EMHalfEngine.lhsUb11 EMHalfEngine.cert11_e9
        EMHalfEngine.checkLogTable11 EMHalfEngine.checkM3Main11 EMHalfEngine.checkLhs11 _ EMHalfEngine.verifyCert11_e9
      intro a ha
      have hmem : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
        have : a ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
          have heq : EMHalfEngine.coprimeList 11 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
          rwa [heq] at ha
        simpa using this
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ((1 : ℕ) : ZMod 11) = 1 by decide, map_one]; exact EMHalfEngine.CIv.one_mem
      · rw [show ((2 : ℕ) : ZMod 11) = 2 ^ 1 by decide, map_pow, show z ^ 1 = -(w) by dsimp [w]; ring]; exact EMHalfEngine.neg_civ_nc2_s2 hm1
      · rw [show ((3 : ℕ) : ZMod 11) = 2 ^ 8 by decide, map_pow, show z ^ 8 = w ^ 5 * w ^ 3 by dsimp [w]; ring, hw5, one_mul]; exact hm3
      · rw [show ((4 : ℕ) : ZMod 11) = 2 ^ 2 by decide, map_pow, show z ^ 2 = w ^ 2 by dsimp [w]; ring]; exact hm2
      · rw [show ((5 : ℕ) : ZMod 11) = 2 ^ 4 by decide, map_pow, show z ^ 4 = w ^ 4 by dsimp [w]; ring]; exact hm4
      · rw [show ((6 : ℕ) : ZMod 11) = 2 ^ 9 by decide, map_pow, show z ^ 9 = -(w ^ 5 * w ^ 4) by dsimp [w]; ring, hw5, one_mul]; exact EMHalfEngine.neg_civ_nc2_ns2 hm4
      · rw [show ((7 : ℕ) : ZMod 11) = 2 ^ 7 by decide, map_pow, show z ^ 7 = -(w ^ 5 * w ^ 2) by dsimp [w]; ring, hw5, one_mul]; exact EMHalfEngine.neg_civ_c1_ns1 hm2
      · rw [show ((8 : ℕ) : ZMod 11) = 2 ^ 3 by decide, map_pow, show z ^ 3 = -(w ^ 3) by dsimp [w]; ring]; exact EMHalfEngine.neg_civ_c1_s1 hm3
      · rw [show ((9 : ℕ) : ZMod 11) = 2 ^ 6 by decide, map_pow, show z ^ 6 = w ^ 5 * w by dsimp [w]; ring, hw5, one_mul]; exact hm1
      · rw [show ((10 : ℕ) : ZMod 11) = 2 ^ 5 by decide, map_pow, show z ^ 5 = -(w ^ 5) by dsimp [w]; ring, hw5]; exact EMHalfEngine.CIv.negOne_mem
    · apply EMHalfEngine.em_beats_of_cert2 χ hχ (by omega) (by omega)
        EMHalfEngine.chiIv11_e1 EMHalfEngine.logIv11 EMHalfEngine.m3Main11 EMHalfEngine.lhsUb11 EMHalfEngine.cert11_e1
        EMHalfEngine.checkLogTable11 EMHalfEngine.checkM3Main11 EMHalfEngine.checkLhs11 _ EMHalfEngine.verifyCert11_e1
      intro a ha
      have hmem : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
        have : a ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
          have heq : EMHalfEngine.coprimeList 11 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
          rwa [heq] at ha
        simpa using this
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ((1 : ℕ) : ZMod 11) = 1 by decide, map_one]; exact EMHalfEngine.CIv.one_mem
      · rw [show ((2 : ℕ) : ZMod 11) = 2 ^ 1 by decide, map_pow, show z ^ 1 = -(w) by dsimp [w]; ring]; exact EMHalfEngine.neg_civ_nc2_ns2 hm1
      · rw [show ((3 : ℕ) : ZMod 11) = 2 ^ 8 by decide, map_pow, show z ^ 8 = w ^ 5 * w ^ 3 by dsimp [w]; ring, hw5, one_mul]; exact hm3
      · rw [show ((4 : ℕ) : ZMod 11) = 2 ^ 2 by decide, map_pow, show z ^ 2 = w ^ 2 by dsimp [w]; ring]; exact hm2
      · rw [show ((5 : ℕ) : ZMod 11) = 2 ^ 4 by decide, map_pow, show z ^ 4 = w ^ 4 by dsimp [w]; ring]; exact hm4
      · rw [show ((6 : ℕ) : ZMod 11) = 2 ^ 9 by decide, map_pow, show z ^ 9 = -(w ^ 5 * w ^ 4) by dsimp [w]; ring, hw5, one_mul]; exact EMHalfEngine.neg_civ_nc2_s2 hm4
      · rw [show ((7 : ℕ) : ZMod 11) = 2 ^ 7 by decide, map_pow, show z ^ 7 = -(w ^ 5 * w ^ 2) by dsimp [w]; ring, hw5, one_mul]; exact EMHalfEngine.neg_civ_c1_s1 hm2
      · rw [show ((8 : ℕ) : ZMod 11) = 2 ^ 3 by decide, map_pow, show z ^ 3 = -(w ^ 3) by dsimp [w]; ring]; exact EMHalfEngine.neg_civ_c1_ns1 hm3
      · rw [show ((9 : ℕ) : ZMod 11) = 2 ^ 6 by decide, map_pow, show z ^ 6 = w ^ 5 * w by dsimp [w]; ring, hw5, one_mul]; exact hm1
      · rw [show ((10 : ℕ) : ZMod 11) = 2 ^ 5 by decide, map_pow, show z ^ 5 = -(w ^ 5) by dsimp [w]; ring, hw5]; exact EMHalfEngine.CIv.negOne_mem
