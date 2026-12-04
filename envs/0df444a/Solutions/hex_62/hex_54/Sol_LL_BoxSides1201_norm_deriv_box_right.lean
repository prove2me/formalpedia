-- Prove2me | solution 1 for LL_BoxSides1201.norm_deriv_box_right
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T14:25:42.070616+00:00
-- url     : https://prove2.me/submissions/0218cd31-e2c2-4f93-9229-11499d533f98

import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace BoxRightEngine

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
    decide (0 ≤ I.lo) && decide (I.lo ≤ I.hi) && decide (I.hi - I.lo ≤ 70) && decide (I.hi ≤ 4404019) &&
    decide ((realExpDiv8 (Iv.pt I.lo)).hi ≤ (m : ℤ) * (D : ℤ)) &&
    decide ((m : ℤ) * (D : ℤ) ≤ (realExpDiv8 (Iv.pt I.hi)).lo)

def checkLogTable (logIv : ℕ → Iv) (M : ℕ) : Bool :=
  ((List.range M).map (· + 1)).all (checkLogEntry logIv)

lemma log_mem_of_checkLogEntry {logIv : ℕ → Iv} {m : ℕ} (hm : 0 < m)
    (hc : checkLogEntry logIv m = true) :
    (logIv m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 42 / 10 ∧
    0 ≤ (logIv m).lo ∧ (logIv m).hi - (logIv m).lo ≤ 70 := by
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
    0 ≤ (logIv m).lo ∧ (logIv m).hi - (logIv m).lo ≤ 70 := by
  apply log_mem_of_checkLogEntry (by omega)
  have hmem : m ∈ (List.range M).map (· + 1) := by
    rw [List.mem_map]
    refine ⟨m - 1, List.mem_range.mpr (by omega), by omega⟩
  exact List.all_eq_true.mp hT m hmem

/-! ### Section 3: Universal Euler-Maclaurin Reduction, Pole Removal, and Taylor Bound -/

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

/-! ### Section 2: `cexpSN16` (16-way argument reduction, error ≤ 750/D) & `civScaleIv` -/

def civScaleIv (I : Iv) (Z : CIv) : CIv :=
  forceIv I fun I => forceCIv Z fun ⟨zr, zi⟩ => ⟨I.mul zr, I.mul zi⟩

lemma civScaleIv_mem {x : ℝ} {z : ℂ} {I : Iv} {Z : CIv} (hx : I.Mem x) (hz : Z.Mem z) :
    (civScaleIv I Z).Mem ((x : ℂ) * z) := by
  cases Z; simp only [civScaleIv, forceIv_eq, forceCIv_eq]
  exact ⟨by simpa [Complex.re_ofReal_mul] using hx.mul_mem hz.1,
         by simpa [Complex.im_ofReal_mul] using hx.mul_mem hz.2⟩

def cexpSN16 (wx wy : SN) : SN × SN :=
  forceSN (snDiv wx 16) fun zx =>
  forceSN (snDiv wy 16) fun zy =>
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
        match cmulSN e4x e4y e4x e4y with
        | (e8x, e8y) =>
          forceSN e8x fun e8x => forceSN e8y fun e8y =>
          cmulSN e8x e8y e8x e8y

lemma cexpSN16_err {w : ℂ} {wx wy : SN} (hwre : w.re ≤ 0) (hw12 : ‖w‖ ≤ 12)
    (hx : |wx.toReal - w.re| ≤ (65 : ℝ) / (D : ℝ))
    (hy : |wy.toReal - w.im| ≤ (75 : ℝ) / (D : ℝ)) :
    ‖snToC (cexpSN16 wx wy) - Complex.exp w‖ ≤ (750 : ℝ) / (D : ℝ) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  set z : ℂ := w / 16
  have hz34 : ‖z‖ ≤ 3 / 4 := by
    have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
    rw [norm_div, h16]; linarith
  set zx := snDiv wx 16
  set zy := snDiv wy 16
  have hz_err : ‖snToC (zx, zy) - z‖ ≤ (11 : ℝ) / (D : ℝ) := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 := snDiv_err wx (by norm_num : 0 < 16)
    have h2 := snDiv_err wy (by norm_num : 0 < 16)
    have hre : (snToC (zx, zy) - z).re = (zx.toReal - wx.toReal / 16) + (wx.toReal - w.re) / 16 := by
      have : z.re = w.re / 16 := by
        simp only [z, show (16 : ℂ) = ((16 : ℝ) : ℂ) from by norm_num, Complex.div_ofReal_re]
      simp only [sub_re, snToC, this]; ring
    have him : (snToC (zx, zy) - z).im = (zy.toReal - wy.toReal / 16) + (wy.toReal - w.im) / 16 := by
      have : z.im = w.im / 16 := by
        simp only [z, show (16 : ℂ) = ((16 : ℝ) : ℂ) from by norm_num, Complex.div_ofReal_im]
      simp only [sub_im, snToC, this]; ring
    rw [hre, him]
    have t1 := abs_add_le (zx.toReal - wx.toReal / 16) ((wx.toReal - w.re) / 16)
    have t2 := abs_add_le (zy.toReal - wy.toReal / 16) ((wy.toReal - w.im) / 16)
    have hx16 : |(wx.toReal - w.re) / 16| ≤ ((65 : ℝ) / 16) / (D : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      have := div_le_div_of_nonneg_right hx (by norm_num : (0 : ℝ) ≤ 16)
      have heq : (65 : ℝ) / (D : ℝ) / 16 = ((65 : ℝ) / 16) / (D : ℝ) := by ring
      linarith
    have hy16 : |(wy.toReal - w.im) / 16| ≤ ((75 : ℝ) / 16) / (D : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      have := div_le_div_of_nonneg_right hy (by norm_num : (0 : ℝ) ≤ 16)
      have heq : (75 : ℝ) / (D : ℝ) / 16 = ((75 : ℝ) / 16) / (D : ℝ) := by ring
      linarith
    have h11 : (11 : ℝ) / (D : ℝ) = (1 : ℝ) / (D : ℝ) + ((65 : ℝ) / 16) / (D : ℝ) +
        (1 : ℝ) / (D : ℝ) + ((75 : ℝ) / 16) / (D : ℝ) + (1 / 4 : ℝ) / (D : ℝ) := by ring
    have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) / (D : ℝ) := by positivity
    linarith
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
  have hq8 : ‖snToC q8 - p8‖ ≤ (8 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 8) hz34 hz_err hq9 hp9 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq7 : ‖snToC q7 - p7‖ ≤ (9 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 7) hz34 hz_err hq8 hp8 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq6 : ‖snToC q6 - p6‖ ≤ (10 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 6) hz34 hz_err hq7 hp7 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq5 : ‖snToC q5 - p5‖ ≤ (11 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 5) hz34 hz_err hq6 hp6 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq4 : ‖snToC q4 - p4‖ ≤ (12 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 4) hz34 hz_err hq5 hp5 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq3 : ‖snToC q3 - p3‖ ≤ (15 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 3) hz34 hz_err hq4 hp4 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq2 : ‖snToC q2 - p2‖ ≤ (20 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 2) hz34 hz_err hq3 hp3 (by norm_num) (by norm_num) (by norm_num) rfl)
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hq1 : ‖snToC q1 - p1‖ ≤ (40 : ℝ) / (D : ℝ) :=
    le_trans (hornerStepSN_err (by norm_num : 0 < 1) hz34 hz_err hq2 hp2 (by norm_num) (by norm_num) (by norm_num) (by simp [p1]))
      (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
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
  have he1 : ‖snToC q1 - Complex.exp z‖ ≤ (41 : ℝ) / (D : ℝ) := by
    have hsub : snToC q1 - Complex.exp z = (snToC q1 - p1) - (Complex.exp z - p1) := by ring
    rw [hsub]
    have htri := norm_sub_le (snToC q1 - p1) (Complex.exp z - p1)
    have h41 : (41 : ℝ) / (D : ℝ) = 40 / (D : ℝ) + 1 / (D : ℝ) := by ring
    linarith
  have hnz1 : ‖Complex.exp z‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have : z.re ≤ 0 := by
      have : z.re = w.re / 16 := by
        simp only [z, show (16 : ℂ) = ((16 : ℝ) : ℂ) from by norm_num, Complex.div_ofReal_re]
      linarith
    exact Real.exp_le_one_iff.mpr this
  have hnz2 : ‖Complex.exp z * Complex.exp z‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg (Complex.exp z)]
  have hnz4 : ‖(Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)‖ ≤ 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg (Complex.exp z * Complex.exp z)]
  have hnz8 : ‖((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) *
      ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z))‖ ≤ 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z))]
  set e2 := cmulSN q1.1 q1.2 q1.1 q1.2
  set e4 := cmulSN e2.1 e2.2 e2.1 e2.2
  set e8 := cmulSN e4.1 e4.2 e4.1 e4.2
  set e16 := cmulSN e8.1 e8.2 e8.1 e8.2
  have he2 : ‖snToC e2 - Complex.exp z * Complex.exp z‖ ≤ (87 : ℝ) / (D : ℝ) :=
    le_trans (sqStepSN_err hnz1 he1 (by norm_num)) (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have he4 : ‖snToC e4 - (Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)‖ ≤ (179 : ℝ) / (D : ℝ) :=
    le_trans (sqStepSN_err hnz2 he2 (by norm_num)) (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have he8 : ‖snToC e8 - ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) *
      ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z))‖ ≤ (363 : ℝ) / (D : ℝ) :=
    le_trans (sqStepSN_err hnz4 he4 (by norm_num)) (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have he16 : ‖snToC e16 - (((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) *
      ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z))) *
      (((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) *
      ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)))‖ ≤ (750 : ℝ) / (D : ℝ) :=
    le_trans (sqStepSN_err hnz8 he8 (by norm_num)) (div_le_div_of_nonneg_right (by norm_num [D]) hD.le)
  have hpow : (((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) *
      ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z))) *
      (((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) *
      ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z))) = Complex.exp w := by
    have : (((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) *
        ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z))) *
        (((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z)) *
        ((Complex.exp z * Complex.exp z) * (Complex.exp z * Complex.exp z))) = Complex.exp z ^ 16 := by ring
    rw [this, ← Complex.exp_nat_mul]; congr 1; simp [z]; ring
  have hcexp_eq : cexpSN16 wx wy = e16 := by
    simp only [cexpSN16, forceSN_eq, zx, zy, q1, q2, q3, q4, q5, q6, q7, q8, q9, e2, e4, e8, e16]
  rw [hcexp_eq, ← hpow]
  exact he16

def mNegW17Raw (logIv : ℕ → Iv) (tm : ℤ) (m : ℕ) : CIv :=
  if m == 1 then CIv.one
  else
    let I := logIv m
    forceInt (intDivNat (I.lo + I.hi) 2) fun lmidI =>
    let lmid : ℕ := lmidI.toNat
    forceSN ⟨true, (1782579 * lmid) / D⟩ fun wx =>
    forceSN ⟨true, (tm.toNat * lmid) / D⟩ fun wy =>
    match cexpSN16 wx wy with
    | (ex, ey) =>
      forceSN ex fun ex => forceSN ey fun ey =>
      ⟨⟨ex.toInt - 750, ex.toInt + 750⟩, ⟨ey.toInt - 750, ey.toInt + 750⟩⟩

lemma mNegW17Raw_mem {logIv : ℕ → Iv} {tm : ℤ} {m : ℕ}
    (htm1 : 0 ≤ tm) (htm2 : tm ≤ 2 * (D : ℤ))
    (hlog : (logIv m).Mem (Real.log (m : ℝ)))
    (hlog3 : Real.log (m : ℝ) ≤ 3)
    (hlo0 : 0 ≤ (logIv m).lo)
    (hw70 : (logIv m).hi - (logIv m).lo ≤ 70)
    (hm : 1 ≤ m) :
    (mNegW17Raw logIv tm m).Mem
      (((m : ℂ) ^ (-(⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩ : ℂ)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcpow : ((m : ℂ) ^ (-(⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩ : ℂ))) =
      Complex.exp (-(⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩ : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (ne_of_gt hm_pos)),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le, mul_comm]
  rw [hcpow]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [mNegW17Raw, beq_self_eq_true, ↓reduceIte, Nat.cast_one, Real.log_one,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    exact CIv.one_mem
  · simp only [mNegW17Raw, beq_iff_eq, hm1, ↓reduceIte, forceInt_eq, forceSN_eq, intDivNat_two]
    have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
    set w0 : ℂ := ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩
    set I := logIv m
    have hlo_hi : I.lo ≤ I.hi := by
      have : (I.lo : ℝ) / (D : ℝ) ≤ (I.hi : ℝ) / (D : ℝ) := le_trans hlog.1 hlog.2
      have : (I.lo : ℝ) ≤ (I.hi : ℝ) := (div_le_div_iff_of_pos_right hD).mp this
      exact_mod_cast this
    set lmid : ℕ := ((I.lo + I.hi) / 2).toNat
    have hlmid_cast : (lmid : ℤ) = (I.lo + I.hi) / 2 := Int.toNat_of_nonneg (by omega)
    have hlm_err : |((lmid : ℝ) / (D : ℝ)) - Real.log (m : ℝ)| ≤ (35 : ℝ) / (D : ℝ) := by
      have h1 : I.lo ≤ (lmid : ℤ) ∧ (lmid : ℤ) ≤ I.hi := by omega
      have h2 : (lmid : ℤ) - I.lo ≤ 35 ∧ I.hi - (lmid : ℤ) ≤ 35 := by omega
      have h2a : ((lmid : ℝ) - (I.lo : ℝ)) / (D : ℝ) ≤ (35 : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2.1) hD.le
      have h2b : ((I.hi : ℝ) - (lmid : ℝ)) / (D : ℝ) ≤ (35 : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2.2) hD.le
      rw [abs_le]; constructor <;>
        [have := hlog.2; have := hlog.1] <;>
        [rw [sub_div] at h2b; rw [sub_div] at h2a] <;> linarith
    have hln_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hlmid_le : (lmid : ℝ) / (D : ℝ) ≤ 3 + 35 / (D : ℝ) := by linarith [(abs_le.mp hlm_err).2]
    have htm_cast : (tm.toNat : ℝ) = (tm : ℝ) := by
      have : (tm.toNat : ℤ) = tm := Int.toNat_of_nonneg htm1
      exact_mod_cast this
    have htm_le2 : (tm : ℝ) / (D : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hD]
      have htmR : (tm : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast htm2
      linarith
    have htm_nn : 0 ≤ (tm : ℝ) / (D : ℝ) := div_nonneg (by exact_mod_cast htm1) hD.le
    set w : ℂ := -w0 * (Real.log (m : ℝ) : ℂ)
    have hwre : w.re ≤ 0 := by
      have : w.re = -(17 / 10 : ℝ) * Real.log (m : ℝ) := by
        simp only [w, w0, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
      rw [this]; nlinarith
    have hw12 : ‖w‖ ≤ 12 := by
      rw [norm_mul, norm_neg, Complex.norm_of_nonneg hln_nn]
      have hw0_n : ‖w0‖ ≤ 3 := by
        have hsq : ‖w0‖ ^ 2 ≤ 9 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [w0]; nlinarith
        nlinarith [norm_nonneg w0]
      nlinarith [norm_nonneg w0]
    set wx : SN := ⟨true, (1782579 * lmid) / D⟩
    set wy : SN := ⟨true, (tm.toNat * lmid) / D⟩
    have hwx_err : |wx.toReal - w.re| ≤ (65 : ℝ) / (D : ℝ) := by
      have hre : w.re = -(17 / 10 : ℝ) * Real.log (m : ℝ) := by
        simp only [w, w0, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
      have hwx_eq : wx.toReal = -((((1782579 * lmid) / D : ℕ) : ℝ) / (D : ℝ)) := by
        simp only [wx, SN.toReal, SN.toInt, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div]
      rw [hwx_eq, hre]
      have hnd := nat_div_err (1782579 * lmid) D (by norm_num [D])
      have htr : |((((1782579 * lmid) / D : ℕ) : ℝ) / (D : ℝ)) - ((1782579 : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))| ≤ (1 : ℝ) / (D : ℝ) := by
        have h1 : (((1782579 * lmid : ℕ) : ℝ) / (D : ℝ)) / (D : ℝ) = ((1782579 : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ)) := by
          push_cast; ring
        rw [← h1, ← sub_div, abs_div, abs_of_pos hD]
        exact div_le_div_of_nonneg_right hnd hD.le
      have h17 : |(1782579 : ℝ) / (D : ℝ) - (17 / 10 : ℝ)| ≤ (1 : ℝ) / (D : ℝ) := by
        rw [abs_le]; constructor <;> norm_num [D]
      have hdiff : -((((1782579 * lmid) / D : ℕ) : ℝ) / (D : ℝ)) - (-(17 / 10 : ℝ) * Real.log (m : ℝ)) =
          -((((1782579 * lmid) / D : ℕ) : ℝ) / (D : ℝ) - ((1782579 : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) -
          ((1782579 : ℝ) / (D : ℝ) - 17 / 10) * ((lmid : ℝ) / (D : ℝ)) -
          (17 / 10 : ℝ) * ((lmid : ℝ) / (D : ℝ) - Real.log (m : ℝ)) := by ring
      rw [hdiff]
      have htri1 := abs_sub (-((((1782579 * lmid) / D : ℕ) : ℝ) / (D : ℝ) - ((1782579 : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) -
          ((1782579 : ℝ) / (D : ℝ) - 17 / 10) * ((lmid : ℝ) / (D : ℝ)))
          ((17 / 10 : ℝ) * ((lmid : ℝ) / (D : ℝ) - Real.log (m : ℝ)))
      have htri2 := abs_sub (-((((1782579 * lmid) / D : ℕ) : ℝ) / (D : ℝ) - ((1782579 : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))))
          (((1782579 : ℝ) / (D : ℝ) - 17 / 10) * ((lmid : ℝ) / (D : ℝ)))
      rw [abs_neg] at htri2
      have hterm2 : |((1782579 : ℝ) / (D : ℝ) - 17 / 10) * ((lmid : ℝ) / (D : ℝ))| ≤ (4 : ℝ) / (D : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (lmid : ℝ) / (D : ℝ))]
        have hlm4 : (lmid : ℝ) / (D : ℝ) ≤ 4 := by norm_num [D] at hlmid_le ⊢; linarith
        have hprod := mul_le_mul h17 hlm4 (by positivity) (by positivity)
        have h4 : (1 : ℝ) / (D : ℝ) * 4 = (4 : ℝ) / (D : ℝ) := by ring
        linarith
      have hterm3 : |(17 / 10 : ℝ) * ((lmid : ℝ) / (D : ℝ) - Real.log (m : ℝ))| ≤ (60 : ℝ) / (D : ℝ) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 17 / 10)]
        have := mul_le_mul_of_nonneg_left hlm_err (by norm_num : (0 : ℝ) ≤ 17 / 10)
        have : (17 / 10 : ℝ) * ((35 : ℝ) / (D : ℝ)) ≤ (60 : ℝ) / (D : ℝ) := by norm_num [D]
        linarith
      have h65 : (65 : ℝ) / (D : ℝ) = 1 / (D : ℝ) + 4 / (D : ℝ) + 60 / (D : ℝ) := by ring
      linarith
    have hwy_err : |wy.toReal - w.im| ≤ (75 : ℝ) / (D : ℝ) := by
      have him : w.im = -((tm : ℝ) / (D : ℝ)) * Real.log (m : ℝ) := by
        simp only [w, w0, Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, neg_mul]
      have hwy_eq : wy.toReal = -((((tm.toNat * lmid) / D : ℕ) : ℝ) / (D : ℝ)) := by
        simp only [wy, SN.toReal, SN.toInt, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div]
      rw [hwy_eq, him]
      have hnd := nat_div_err (tm.toNat * lmid) D (by norm_num [D])
      have htr : |((((tm.toNat * lmid) / D : ℕ) : ℝ) / (D : ℝ)) - ((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))| ≤ (1 : ℝ) / (D : ℝ) := by
        have h1 : (((tm.toNat * lmid : ℕ) : ℝ) / (D : ℝ)) / (D : ℝ) = ((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ)) := by
          push_cast; rw [htm_cast]; ring
        rw [← h1, ← sub_div, abs_div, abs_of_pos hD]
        exact div_le_div_of_nonneg_right hnd hD.le
      have hdiff : -((((tm.toNat * lmid) / D : ℕ) : ℝ) / (D : ℝ)) - (-((tm : ℝ) / (D : ℝ)) * Real.log (m : ℝ)) =
          -((((tm.toNat * lmid) / D : ℕ) : ℝ) / (D : ℝ) - ((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))) -
          ((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ) - Real.log (m : ℝ)) := by ring
      rw [hdiff]
      have htri := abs_sub (-((((tm.toNat * lmid) / D : ℕ) : ℝ) / (D : ℝ) - ((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ))))
          (((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ) - Real.log (m : ℝ)))
      rw [abs_neg] at htri
      have hterm2 : |((tm : ℝ) / (D : ℝ)) * ((lmid : ℝ) / (D : ℝ) - Real.log (m : ℝ))| ≤ (70 : ℝ) / (D : ℝ) := by
        rw [abs_mul, abs_of_nonneg htm_nn]
        have := mul_le_mul htm_le2 hlm_err (abs_nonneg _) (by norm_num)
        have h70 : (2 : ℝ) * ((35 : ℝ) / (D : ℝ)) = (70 : ℝ) / (D : ℝ) := by ring
        linarith
      have h75 : (75 : ℝ) / (D : ℝ) = 1 / (D : ℝ) + 70 / (D : ℝ) + 4 / (D : ℝ) := by ring
      have hpos : (0 : ℝ) ≤ (4 : ℝ) / (D : ℝ) := by positivity
      linarith
    have herr := cexpSN16_err hwre hw12 hwx_err hwy_err
    have hre_e : |((cexpSN16 wx wy).1.toInt : ℝ) / (D : ℝ) - (Complex.exp w).re| ≤ (750 : ℝ) / (D : ℝ) :=
      le_trans (by simpa [snToC, SN.toReal] using Complex.abs_re_le_norm (snToC (cexpSN16 wx wy) - Complex.exp w)) herr
    have him_e : |((cexpSN16 wx wy).2.toInt : ℝ) / (D : ℝ) - (Complex.exp w).im| ≤ (750 : ℝ) / (D : ℝ) :=
      le_trans (by simpa [snToC, SN.toReal] using Complex.abs_im_le_norm (snToC (cexpSN16 wx wy) - Complex.exp w)) herr
    have hre_ab := abs_le.mp hre_e
    have him_ab := abs_le.mp him_e
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Int.cast_sub, Int.cast_add, Int.cast_ofNat, sub_div, add_div] <;> linarith

/-! ### Section 3: Exact Series & One-Step Euler–Maclaurin Identity for `deriv (LFunctionTrivChar₁ 1)` -/

noncomputable def hFun (w : ℂ) (x : ℝ) : ℂ :=
  (1 - (w - 1) * (Real.log x : ℂ)) * (x : ℂ) ^ (-w)

noncomputable def FFun (w : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (1 - w) * (Real.log x : ℂ)

noncomputable def hpFun (w : ℂ) (x : ℝ) : ℂ :=
  (-(2 * w - 1) + w * (w - 1) * (Real.log x : ℂ)) * (x : ℂ) ^ (-w - 1)

noncomputable def main15 (w : ℂ) : ℂ :=
  (∑ m ∈ Finset.Icc (1 : ℕ) 14, hFun w (m : ℝ)) + hFun w 15 / 2 - FFun w 15

lemma deriv_LFunctionTrivChar₁_eq_tsum {w : ℂ} (hw : 1 < w.re) :
    deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w = ∑' n : ℕ, hFun w (n + 1 : ℕ) ∧
    Summable (fun n : ℕ => hFun w (n + 1 : ℕ)) := by
  have hw1 : w ≠ 1 := by intro h; rw [h] at hw; simp at hw
  have hchar : (fun n : ℕ => ((1 : DirichletCharacter ℂ 1) n : ℂ)) = (1 : ℕ → ℂ) := by
    funext n
    have hsub : (n : ZMod 1) = 1 := Subsingleton.elim _ _
    simp [hsub]
  have habs : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < w.re := by
    have hle : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) ≤ 1 := by
      apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      intro x hx
      rw [LSeriesSummable_one_iff]; simpa using hx
    exact lt_of_le_of_lt hle (by exact_mod_cast hw)
  have hS1 : LSeriesSummable (1 : ℕ → ℂ) w := LSeriesSummable_one_iff.mpr hw
  have hS2 : LSeriesSummable (LSeries.logMul (1 : ℕ → ℂ)) w := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    simpa [LSeries.abscissaOfAbsConv_logMul] using habs
  have hScomb : Summable (fun n : ℕ => -((w - 1) * LSeries.term (LSeries.logMul (1 : ℕ → ℂ)) w n) +
      LSeries.term (1 : ℕ → ℂ) w n) := ((hS2.mul_left (w - 1)).neg).add hS1
  have hterm : ∀ n : ℕ, -((w - 1) * LSeries.term (LSeries.logMul (1 : ℕ → ℂ)) w (n + 1)) +
      LSeries.term (1 : ℕ → ℂ) w (n + 1) = hFun w (n + 1 : ℕ) := by
    intro n
    have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
    have hlogC : Complex.log ((n + 1 : ℕ) : ℂ) = (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    simp only [LSeries.term_of_ne_zero hn, LSeries.logMul, Pi.one_apply, mul_one,
      hFun, Complex.cpow_neg, div_eq_mul_inv, Complex.ofReal_natCast, hlogC]
    ring
  have hSh : Summable (fun n : ℕ => hFun w (n + 1 : ℕ)) := by
    have hshift := (summable_nat_add_iff 1).mpr hScomb
    exact hshift.congr fun n => hterm n
  refine ⟨?_, hSh⟩
  rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hw1,
      DirichletCharacter.LFunctionTrivChar,
      DirichletCharacter.LFunction_eq_LSeries _ hw,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hw,
      hchar, LSeries_deriv habs, LSeries, LSeries, mul_neg,
      ← tsum_mul_left, ← tsum_neg, ← Summable.tsum_add (hS2.mul_left (w - 1)).neg hS1,
      hScomb.tsum_eq_zero_add]
  simp only [LSeries.term_zero, mul_zero, neg_zero, add_zero, zero_add]
  exact tsum_congr fun n => hterm n

lemma hasDerivAt_ofReal_cpow (c : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1) * 1) (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).cpow_const (Or.inl (by simpa using hx))
  rw [mul_one] at h1
  exact h1.comp_ofReal

lemma hasDerivAt_ofReal_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x : ℂ)⁻¹) x := by
  have h1 := (Real.hasDerivAt_log (ne_of_gt hx)).ofReal_comp
  simpa using h1

lemma hasDerivAt_FFun (w : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (FFun w) (hFun w x) x := by
  unfold FFun hFun
  have h1 := hasDerivAt_ofReal_cpow (1 - w) hx
  have h2 := hasDerivAt_ofReal_log hx
  have hm := h1.mul h2
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hpow : (x : ℂ) ^ (1 - w) * (x : ℂ)⁻¹ = (x : ℂ) ^ (-w) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hxne]; congr 1; ring
  have heq : (1 - w) * (x : ℂ) ^ (1 - w - 1) * (Real.log x : ℂ) + (x : ℂ) ^ (1 - w) * (x : ℂ)⁻¹ =
      (1 - (w - 1) * (Real.log x : ℂ)) * (x : ℂ) ^ (-w) := by
    have hsub : 1 - w - 1 = -w := by ring
    rw [hsub, hpow]; ring
  exact heq ▸ hm

lemma hasDerivAt_hFun (w : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hFun w) (hpFun w x) x := by
  unfold hFun hpFun
  have h1 : HasDerivAt (fun t : ℝ => 1 - (w - 1) * (Real.log t : ℂ)) (-(w - 1) * (x : ℂ)⁻¹) x := by
    have ha := (hasDerivAt_const x (1 : ℂ)).fun_sub ((hasDerivAt_ofReal_log hx).const_mul (w - 1))
    have : (0 : ℂ) - (w - 1) * (x : ℂ)⁻¹ = -(w - 1) * (x : ℂ)⁻¹ := by ring
    exact this ▸ ha
  have h2 := hasDerivAt_ofReal_cpow (-w) hx
  have hm := h1.mul h2
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hpow : (x : ℂ)⁻¹ * (x : ℂ) ^ (-w) = (x : ℂ) ^ (-w - 1) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hxne]; congr 1; ring
  have heq : -(w - 1) * (x : ℂ)⁻¹ * (x : ℂ) ^ (-w) +
      (1 - (w - 1) * (Real.log x : ℂ)) * (-w * (x : ℂ) ^ (-w - 1)) =
      (-(2 * w - 1) + w * (w - 1) * (Real.log x : ℂ)) * (x : ℂ) ^ (-w - 1) := by
    rw [mul_assoc, hpow]; ring
  exact heq ▸ hm

lemma ibp_unit_step (w : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    (hFun w (k : ℝ) + hFun w ((k + 1 : ℕ) : ℝ)) / 2 - (FFun w ((k + 1 : ℕ) : ℝ) - FFun w (k : ℝ)) =
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (((x - (k : ℝ) - 1 / 2 : ℝ) : ℂ)) * hpFun w x := by
  have hk_pos : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), 0 < x := by
    intro x hx
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [Set.uIcc_of_le hle] at hx
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [hx.1]
  have hu : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => ((t - (k : ℝ) - 1 / 2 : ℝ) : ℂ)) 1 x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t - (k : ℝ) - 1 / 2) 1 x := by
      simpa using ((hasDerivAt_id x).sub_const (k : ℝ)).sub_const (1 / 2 : ℝ)
    simpa using h1.ofReal_comp
  have hv : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt (hFun w) (hpFun w x) x :=
    fun x hx => hasDerivAt_hFun w (hk_pos x hx)
  have hhp_cont : ContinuousOn (hpFun w) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro x hx
    have hpos := hk_pos x hx
    unfold hpFun
    refine ContinuousAt.continuousWithinAt ?_
    have hlog : ContinuousAt (fun t : ℝ => (Real.log t : ℂ)) x := (hasDerivAt_ofReal_log hpos).continuousAt
    have hpow : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-w - 1)) x := (hasDerivAt_ofReal_cpow (-w - 1) hpos).continuousAt
    exact (continuousAt_const.fun_add (continuousAt_const.fun_mul hlog)).fun_mul hpow
  have hF_int : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), hFun w x =
      FFun w ((k + 1 : ℕ) : ℝ) - FFun w (k : ℝ) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_FFun w (hk_pos x hx))
    exact ContinuousOn.intervalIntegrable (fun x hx => (hasDerivAt_hFun w (hk_pos x hx)).continuousAt.continuousWithinAt)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    continuousOn_const.intervalIntegrable hhp_cont.intervalIntegrable
  simp only [one_mul, hF_int] at hibp
  rw [hibp]
  have hb : ((((k + 1 : ℕ) : ℝ) - (k : ℝ) - 1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  have ha : (((k : ℝ) - (k : ℝ) - 1 / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) := by push_cast; ring
  rw [hb, ha]; ring

lemma telescoped_partial_sum (w : ℂ) {M : ℕ} (hM : 15 ≤ M) :
    (∑ n ∈ Finset.range M, hFun w (n + 1 : ℕ)) - main15 w =
      hFun w (M : ℝ) / 2 + FFun w (M : ℝ) +
      ∑ k ∈ Finset.Ico 15 M, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
        (((x - (k : ℝ) - 1 / 2 : ℝ) : ℂ)) * hpFun w x := by
  have hsum_eq : ∑ n ∈ Finset.range M, hFun w (n + 1 : ℕ) = ∑ m ∈ Finset.Icc (1 : ℕ) M, hFun w (m : ℝ) := by
    clear hM
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hIcc : Finset.Icc (1 : ℕ) (m + 1) = insert (m + 1) (Finset.Icc (1 : ℕ) m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      ring
  rw [hsum_eq]
  have hsplit : ∑ m ∈ Finset.Icc (1 : ℕ) M, hFun w (m : ℝ) =
      (∑ m ∈ Finset.Icc (1 : ℕ) 14, hFun w (m : ℝ)) + ∑ m ∈ Finset.Icc (15 : ℕ) M, hFun w (m : ℝ) := by
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) 14) (Finset.Icc (15 : ℕ) M) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.Icc (1 : ℕ) 14 ∪ Finset.Icc (15 : ℕ) M = Finset.Icc (1 : ℕ) M := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← Finset.sum_union hdisj, hunion]
  have htel : ∑ k ∈ Finset.Ico 15 M,
      ((hFun w (k : ℝ) + hFun w ((k + 1 : ℕ) : ℝ)) / 2 - (FFun w ((k + 1 : ℕ) : ℝ) - FFun w (k : ℝ))) =
      (∑ m ∈ Finset.Icc (15 : ℕ) M, hFun w (m : ℝ)) - hFun w 15 / 2 - hFun w (M : ℝ) / 2 - (FFun w (M : ℝ) - FFun w 15) := by
    clear hsum_eq hsplit
    induction M, hM using Nat.le_induction with
    | base =>
      simp only [Finset.Ico_self, Finset.sum_empty, Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat]
      ring
    | succ m hm ih =>
      have hIco : Finset.Ico 15 (m + 1) = insert m (Finset.Ico 15 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hIcc : Finset.Icc (15 : ℕ) (m + 1) = insert (m + 1) (Finset.Icc (15 : ℕ) m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih, hIcc, Finset.sum_insert (by simp)]
      ring
  have hibp_sum : ∑ k ∈ Finset.Ico 15 M,
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (((x - (k : ℝ) - 1 / 2 : ℝ) : ℂ)) * hpFun w x =
      ∑ k ∈ Finset.Ico 15 M,
        ((hFun w (k : ℝ) + hFun w ((k + 1 : ℕ) : ℝ)) / 2 - (FFun w ((k + 1 : ℕ) : ℝ) - FFun w (k : ℝ))) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := by simp only [Finset.mem_Ico] at hk; omega
    exact (ibp_unit_step w hk1).symm
  rw [hibp_sum, htel, hsplit, main15]
  ring

noncomputable def remAntideriv (x : ℝ) : ℝ :=
  ((467 / 100 : ℝ) * (10 / 17) + (557 / 100 : ℝ) * (Real.log x * (10 / 17) + 100 / 289)) *
    Real.exp (-(17 / 10 : ℝ) * Real.log x)

lemma hasDerivAt_remAntideriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt remAntideriv
      (-((467 / 100 : ℝ) + (557 / 100 : ℝ) * Real.log x) * Real.exp (-(27 / 10 : ℝ) * Real.log x)) x := by
  unfold remAntideriv
  have hlog := Real.hasDerivAt_log (ne_of_gt hx)
  have h1 : HasDerivAt (fun t : ℝ => (467 / 100 : ℝ) * (10 / 17) + (557 / 100 : ℝ) * (Real.log t * (10 / 17) + 100 / 289))
      ((557 / 100 : ℝ) * (x⁻¹ * (10 / 17))) x := by
    have ha := (hasDerivAt_const x ((467 / 100 : ℝ) * (10 / 17))).fun_add
      (((hlog.mul_const (10 / 17 : ℝ)).add_const (100 / 289 : ℝ)).const_mul (557 / 100 : ℝ))
    simpa only [zero_add] using ha
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(17 / 10 : ℝ) * Real.log t))
      (Real.exp (-(17 / 10 : ℝ) * Real.log x) * (-(17 / 10 : ℝ) * x⁻¹)) x :=
    (hlog.const_mul (-(17 / 10 : ℝ))).exp
  have hm := h1.fun_mul h2
  have hexp : Real.exp (-(17 / 10 : ℝ) * Real.log x) * x⁻¹ = Real.exp (-(27 / 10 : ℝ) * Real.log x) := by
    have hxinv : x⁻¹ = Real.exp (-Real.log x) := by rw [Real.exp_neg, Real.exp_log hx]
    rw [hxinv, ← Real.exp_add]; congr 1; ring
  have heq : (557 / 100 : ℝ) * (x⁻¹ * (10 / 17)) * Real.exp (-(17 / 10 : ℝ) * Real.log x) +
      ((467 / 100 : ℝ) * (10 / 17) + (557 / 100 : ℝ) * (Real.log x * (10 / 17) + 100 / 289)) *
        (Real.exp (-(17 / 10 : ℝ) * Real.log x) * (-(17 / 10 : ℝ) * x⁻¹)) =
      -((467 / 100 : ℝ) + (557 / 100 : ℝ) * Real.log x) * Real.exp (-(27 / 10 : ℝ) * Real.log x) := by
    rw [← hexp]; ring
  exact heq ▸ hm

lemma em_rem_bound {w : ℂ} (hw_re : w.re = 17 / 10) (hw_im1 : 1 ≤ w.im) (hw_im2 : w.im ≤ 2) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w - main15 w‖ ≤ remAntideriv 15 / 2 := by
  have hw1 : 1 < w.re := by linarith
  have htsum := deriv_LFunctionTrivChar₁_eq_tsum hw1
  have h2w1 : ‖2 * w - 1‖ ≤ 467 / 100 := by
    have hsq : ‖2 * w - 1‖ ^ 2 ≤ (467 / 100 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
        Complex.sub_im, Complex.mul_im, Complex.one_im, zero_mul, sub_zero, add_zero]
      nlinarith
    nlinarith [norm_nonneg (2 * w - 1)]
  have hww1 : ‖w * (w - 1)‖ ≤ 557 / 100 := by
    rw [norm_mul]
    have h1 : ‖w‖ ≤ 2625 / 1000 := by
      have hsq : ‖w‖ ^ 2 ≤ (2625 / 1000 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      nlinarith [norm_nonneg w]
    have h2 : ‖w - 1‖ ≤ 2119 / 1000 := by
      have hsq : ‖w - 1‖ ^ 2 ≤ (2119 / 1000 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        nlinarith
      nlinarith [norm_nonneg (w - 1)]
    have hprod := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    linarith
  have hstep_b : ∀ k : ℕ, 15 ≤ k →
      ‖∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (((x - (k : ℝ) - 1 / 2 : ℝ) : ℂ)) * hpFun w x‖ ≤
        (remAntideriv (k : ℝ) - remAntideriv ((k + 1 : ℕ) : ℝ)) / 2 := by
    intro k hk
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hk_pos : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), 0 < x := by
      intro x hx; rw [Set.uIcc_of_le hle] at hx
      have : (15 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [hx.1]
    have hpt : ∀ x ∈ Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        ‖(((x - (k : ℝ) - 1 / 2 : ℝ) : ℂ)) * hpFun w x‖ ≤
          ((467 / 100 : ℝ) + (557 / 100 : ℝ) * Real.log x) * Real.exp (-(27 / 10 : ℝ) * Real.log x) / 2 := by
      intro x hx
      have hx1 : 1 ≤ x := by
        have : (15 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith [hx.1]
      have hx_pos : 0 < x := by linarith
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb1 : |x - (k : ℝ) - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]; have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        constructor <;> linarith [hx.1, hx.2]
      have hpow_n : ‖(x : ℂ) ^ (-w - 1)‖ = Real.exp (-(27 / 10 : ℝ) * Real.log x) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (ne_of_gt hx_pos)),
            ← Complex.ofReal_log hx_pos.le, Complex.norm_exp]
        congr 1
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
          Complex.neg_re, Complex.one_re, hw_re]
        ring
      have hhp_n : ‖hpFun w x‖ ≤ ((467 / 100 : ℝ) + (557 / 100 : ℝ) * Real.log x) * Real.exp (-(27 / 10 : ℝ) * Real.log x) := by
        unfold hpFun
        rw [norm_mul, hpow_n]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_neg, norm_mul, Complex.norm_of_nonneg hlog_nn]
        have := mul_le_mul_of_nonneg_right hww1 hlog_nn
        linarith
      have hprod := mul_le_mul hb1 hhp_n (norm_nonneg _) (by norm_num)
      linarith
    have hcont : ContinuousOn (fun x : ℝ => ((467 / 100 : ℝ) + (557 / 100 : ℝ) * Real.log x) *
        Real.exp (-(27 / 10 : ℝ) * Real.log x) / 2) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      intro x hx
      have hpos := hk_pos x hx
      have hlogc : ContinuousAt Real.log x := Real.continuousAt_log (ne_of_gt hpos)
      have h1 : ContinuousAt (fun t : ℝ => (467 / 100 : ℝ) + (557 / 100 : ℝ) * Real.log t) x :=
        continuousAt_const.fun_add (continuousAt_const.fun_mul hlogc)
      have h2 : ContinuousAt (fun t : ℝ => Real.exp (-(27 / 10 : ℝ) * Real.log t)) x :=
        Real.continuous_exp.continuousAt.comp (continuousAt_const.fun_mul hlogc)
      exact ((h1.fun_mul h2).div_const 2).continuousWithinAt
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hle
      (Filter.Eventually.of_forall hpt) hcont.intervalIntegrable
    have hftc : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
        ((467 / 100 : ℝ) + (557 / 100 : ℝ) * Real.log x) * Real.exp (-(27 / 10 : ℝ) * Real.log x) / 2 =
        (remAntideriv (k : ℝ) - remAntideriv ((k + 1 : ℕ) : ℝ)) / 2 := by
      have hder : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          HasDerivAt (fun t : ℝ => -remAntideriv t / 2)
            (((467 / 100 : ℝ) + (557 / 100 : ℝ) * Real.log x) * Real.exp (-(27 / 10 : ℝ) * Real.log x) / 2) x := by
        intro x hx
        have h := ((hasDerivAt_remAntideriv (hk_pos x hx)).neg).div_const 2
        have heq : -(-((467 / 100 : ℝ) + (557 / 100 : ℝ) * Real.log x) * Real.exp (-(27 / 10 : ℝ) * Real.log x)) / 2 =
            ((467 / 100 : ℝ) + (557 / 100 : ℝ) * Real.log x) * Real.exp (-(27 / 10 : ℝ) * Real.log x) / 2 := by ring
        exact heq ▸ h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
      ring
    linarith
  have hpart_b : ∀ M : ℕ, 15 ≤ M →
      ‖(∑ n ∈ Finset.range M, hFun w (n + 1 : ℕ)) - main15 w‖ ≤
        ‖hFun w (M : ℝ)‖ / 2 + ‖FFun w (M : ℝ)‖ + remAntideriv 15 / 2 := by
    intro M hM
    rw [telescoped_partial_sum w hM]
    have ht1 := norm_add_le (hFun w (M : ℝ) / 2 + FFun w (M : ℝ))
      (∑ k ∈ Finset.Ico 15 M, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (((x - (k : ℝ) - 1 / 2 : ℝ) : ℂ)) * hpFun w x)
    have ht2 := norm_add_le (hFun w (M : ℝ) / 2) (FFun w (M : ℝ))
    have hdiv2 : ‖hFun w (M : ℝ) / 2‖ = ‖hFun w (M : ℝ)‖ / 2 := by rw [norm_div]; norm_num
    have hsum_b : ‖∑ k ∈ Finset.Ico 15 M, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
        (((x - (k : ℝ) - 1 / 2 : ℝ) : ℂ)) * hpFun w x‖ ≤ (remAntideriv 15 - remAntideriv (M : ℝ)) / 2 := by
      refine le_trans (norm_sum_le _ _) ?_
      have hle_sum : ∑ k ∈ Finset.Ico 15 M,
          ‖∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (((x - (k : ℝ) - 1 / 2 : ℝ) : ℂ)) * hpFun w x‖ ≤
          ∑ k ∈ Finset.Ico 15 M, (remAntideriv (k : ℝ) - remAntideriv ((k + 1 : ℕ) : ℝ)) / 2 :=
        Finset.sum_le_sum fun k hk => hstep_b k (Finset.mem_Ico.mp hk).1
      have htel_r : ∑ k ∈ Finset.Ico 15 M, (remAntideriv (k : ℝ) - remAntideriv ((k + 1 : ℕ) : ℝ)) / 2 =
          (remAntideriv 15 - remAntideriv (M : ℝ)) / 2 := by
        clear hle_sum hdiv2 ht2 ht1
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hIco : Finset.Ico 15 (m + 1) = insert m (Finset.Ico 15 m) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih]; ring
      linarith
    have hremM_nn : 0 ≤ remAntideriv (M : ℝ) := by
      unfold remAntideriv
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
      positivity
    linarith
  have hlog_tend : Filter.Tendsto (fun M : ℕ => Real.log (M : ℝ) / ((M : ℝ) ^ (7 / 10 : ℝ))) Filter.atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 10)).tendsto_div_nhds_zero
    exact h1.comp tendsto_natCast_atTop_atTop
  have hpow_tend : Filter.Tendsto (fun M : ℕ => ((M : ℝ) ^ (-(7 / 10 : ℝ)))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-(7 / 10 : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 10)
    exact h1.comp tendsto_natCast_atTop_atTop
  have hF_tend : Filter.Tendsto (fun M : ℕ => ‖FFun w (M : ℝ)‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun M : ℕ => Real.log (M : ℝ) / ((M : ℝ) ^ (7 / 10 : ℝ))) ?_ hlog_tend
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    unfold FFun
    rw [norm_mul, Complex.norm_of_nonneg (Real.log_nonneg hM1), Complex.ofReal_natCast,
        Complex.norm_natCast_cpow_of_pos (by omega : 0 < M)]
    have hre : (1 - w).re = -(7 / 10 : ℝ) := by simp [hw_re]; norm_num
    rw [hre, Real.rpow_neg hM_pos.le, mul_comm, ← div_eq_mul_inv]
  have hh_tend : Filter.Tendsto (fun M : ℕ => ‖hFun w (M : ℝ)‖) Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto (fun M : ℕ => ((M : ℝ) ^ (-(7 / 10 : ℝ))) + ‖w - 1‖ * (Real.log (M : ℝ) / ((M : ℝ) ^ (7 / 10 : ℝ))))
        Filter.atTop (nhds 0) := by
      have := hpow_tend.add (hlog_tend.const_mul ‖w - 1‖)
      simpa using this
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    unfold hFun
    rw [norm_mul, Complex.ofReal_natCast, Complex.norm_natCast_cpow_of_pos (by omega : 0 < M)]
    have hre : (-w).re = -(17 / 10 : ℝ) := by simp [hw_re]
    rw [hre]
    have hpow_le : (M : ℝ) ^ (-(17 / 10 : ℝ)) ≤ (M : ℝ) ^ (-(7 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have h1 : ‖1 - (w - 1) * (Real.log (M : ℝ) : ℂ)‖ ≤ 1 + ‖w - 1‖ * Real.log (M : ℝ) := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_one, norm_mul, Complex.norm_of_nonneg (Real.log_nonneg hM1)]
    have hprod := mul_le_mul h1 hpow_le (Real.rpow_nonneg hM_pos.le _) (by positivity)
    have hrhs : (1 + ‖w - 1‖ * Real.log (M : ℝ)) * (M : ℝ) ^ (-(7 / 10 : ℝ)) =
        (M : ℝ) ^ (-(7 / 10 : ℝ)) + ‖w - 1‖ * (Real.log (M : ℝ) / (M : ℝ) ^ (7 / 10 : ℝ)) := by
      rw [Real.rpow_neg hM_pos.le, div_eq_mul_inv]; ring
    linarith
  have hlhs_tend : Filter.Tendsto (fun M : ℕ => ‖(∑ n ∈ Finset.range M, hFun w (n + 1 : ℕ)) - main15 w‖)
      Filter.atTop (nhds ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w - main15 w‖) := by
    rw [htsum.1]
    exact ((htsum.2.hasSum.tendsto_sum_nat.sub tendsto_const_nhds).norm)
  have hrhs_tend : Filter.Tendsto (fun M : ℕ => ‖hFun w (M : ℝ)‖ / 2 + ‖FFun w (M : ℝ)‖ + remAntideriv 15 / 2)
      Filter.atTop (nhds (remAntideriv 15 / 2)) := by
    have := ((hh_tend.div_const 2).add hF_tend).add (tendsto_const_nhds (x := remAntideriv 15 / 2))
    simpa using this
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    (Filter.eventually_atTop.mpr ⟨15, fun M hM => hpart_b M hM⟩)

/-! ### Section 4: Lipschitz Bound on `main15` along `Re(w) = 17/10`, `Im(w) ∈ [1, 2]` -/

noncomputable def dMain15 (t : ℝ) : ℂ :=
  let w : ℂ := ⟨17 / 10, t⟩
  (∑ m ∈ Finset.Icc (1 : ℕ) 14, Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) + (w - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) * (m : ℂ) ^ (-w)) +
  (Complex.I * (-2 * (Real.log (15 : ℝ) : ℂ) + (w - 1) * (Real.log (15 : ℝ) : ℂ) ^ 2) * (15 : ℂ) ^ (-w)) / 2 +
  Complex.I * (Real.log (15 : ℝ) : ℂ) ^ 2 * (15 : ℂ) ^ (1 - w)

lemma hasDerivAt_hFun_im (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    HasDerivAt (fun u : ℝ => hFun ⟨17 / 10, u⟩ (m : ℝ))
      (Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) + (⟨17 / 10, t⟩ - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) * (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))) t := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hm_pos)
  have hlogC : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hm_pos.le]
  have hw : HasDerivAt (fun u : ℝ => (⟨17 / 10, u⟩ : ℂ)) Complex.I t := by
    have hfun : (fun u : ℝ => (⟨17 / 10, u⟩ : ℂ)) = (fun u : ℝ => (17 / 10 : ℂ) + (u : ℂ) * Complex.I) := by
      funext u; apply Complex.ext <;> simp
    rw [hfun]
    have h1 := (hasDerivAt_const t (17 / 10 : ℂ)).fun_add (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, zero_add, one_mul] using h1
  have hfun_eq : (fun u : ℝ => hFun ⟨17 / 10, u⟩ (m : ℝ)) =
      (fun u : ℝ => (1 - (⟨17 / 10, u⟩ - 1) * (Real.log (m : ℝ) : ℂ)) *
        Complex.exp (-⟨17 / 10, u⟩ * (Real.log (m : ℝ) : ℂ))) := by
    funext u; unfold hFun
    rw [Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hm_ne, hlogC]
    congr 1; congr 1; ring
  rw [hfun_eq]
  have h1 : HasDerivAt (fun u : ℝ => 1 - (⟨17 / 10, u⟩ - 1) * (Real.log (m : ℝ) : ℂ))
      (-(Complex.I * (Real.log (m : ℝ) : ℂ))) t := by
    have ha := (hasDerivAt_const t (1 : ℂ)).fun_sub ((hw.sub_const 1).mul_const (Real.log (m : ℝ) : ℂ))
    simpa only [zero_sub] using ha
  have h2 : HasDerivAt (fun u : ℝ => Complex.exp (-⟨17 / 10, u⟩ * (Real.log (m : ℝ) : ℂ)))
      (Complex.exp (-⟨17 / 10, t⟩ * (Real.log (m : ℝ) : ℂ)) * (-Complex.I * (Real.log (m : ℝ) : ℂ))) t :=
    (hw.neg.mul_const (Real.log (m : ℝ) : ℂ)).cexp
  have hprod := h1.fun_mul h2
  have hcp : Complex.exp (-⟨17 / 10, t⟩ * (Real.log (m : ℝ) : ℂ)) = (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hm_ne, hlogC, mul_comm]
  rw [hcp] at hprod
  have heq : -(Complex.I * (Real.log (m : ℝ) : ℂ)) * (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ)) +
      (1 - (⟨17 / 10, t⟩ - 1) * (Real.log (m : ℝ) : ℂ)) *
        ((m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ)) * (-Complex.I * (Real.log (m : ℝ) : ℂ))) =
      Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) + (⟨17 / 10, t⟩ - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) *
        (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ)) := by ring
  exact heq ▸ hprod

lemma hasDerivAt_main15_im (t : ℝ) :
    HasDerivAt (fun u : ℝ => main15 ⟨17 / 10, u⟩) (dMain15 t) t := by
  unfold main15 dMain15
  have hsum : HasDerivAt (fun u : ℝ => ∑ m ∈ Finset.Icc (1 : ℕ) 14, hFun ⟨17 / 10, u⟩ (m : ℝ))
      (∑ m ∈ Finset.Icc (1 : ℕ) 14, Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) + (⟨17 / 10, t⟩ - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) *
        (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))) t :=
    HasDerivAt.fun_sum fun m hm => hasDerivAt_hFun_im m (Finset.mem_Icc.mp hm).1 t
  have h15 : HasDerivAt (fun u : ℝ => hFun ⟨17 / 10, u⟩ (15 : ℝ) / 2)
      ((Complex.I * (-2 * (Real.log (15 : ℝ) : ℂ) + (⟨17 / 10, t⟩ - 1) * (Real.log (15 : ℝ) : ℂ) ^ 2) *
        (15 : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))) / 2) t := by
    have := (hasDerivAt_hFun_im 15 (by norm_num) t).div_const 2
    simpa only [Nat.cast_ofNat] using this
  have hF15 : HasDerivAt (fun u : ℝ => FFun ⟨17 / 10, u⟩ (15 : ℝ))
      (-Complex.I * (Real.log (15 : ℝ) : ℂ) ^ 2 * (15 : ℂ) ^ (1 - (⟨17 / 10, t⟩ : ℂ))) t := by
    have h15ne : (15 : ℂ) ≠ 0 := by norm_num
    have hlog15C : Complex.log (15 : ℂ) = (Real.log (15 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 15)]
    have hfun : (fun u : ℝ => FFun ⟨17 / 10, u⟩ (15 : ℝ)) =
        (fun u : ℝ => Complex.exp ((1 - (⟨17 / 10, u⟩ : ℂ)) * (Real.log (15 : ℝ) : ℂ)) * (Real.log (15 : ℝ) : ℂ)) := by
      funext u; unfold FFun
      rw [Complex.ofReal_ofNat, Complex.cpow_def_of_ne_zero h15ne, hlog15C]
      congr 1; congr 1; ring
    rw [hfun]
    have hw : HasDerivAt (fun u : ℝ => (⟨17 / 10, u⟩ : ℂ)) Complex.I t := by
      have hfn : (fun u : ℝ => (⟨17 / 10, u⟩ : ℂ)) = (fun u : ℝ => (17 / 10 : ℂ) + (u : ℂ) * Complex.I) := by
        funext u; apply Complex.ext <;> simp
      rw [hfn]
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, zero_add, one_mul] using
        (hasDerivAt_const t (17 / 10 : ℂ)).fun_add (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I)
    have hd := (((hasDerivAt_const t (1 : ℂ)).fun_sub hw).mul_const (Real.log (15 : ℝ) : ℂ)).cexp.mul_const (Real.log (15 : ℝ) : ℂ)
    have hcp : Complex.exp ((1 - (⟨17 / 10, t⟩ : ℂ)) * (Real.log (15 : ℝ) : ℂ)) = (15 : ℂ) ^ (1 - (⟨17 / 10, t⟩ : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero h15ne, hlog15C, mul_comm]
    rw [hcp] at hd
    have heq : (15 : ℂ) ^ (1 - (⟨17 / 10, t⟩ : ℂ)) * ((0 - Complex.I) * (Real.log (15 : ℝ) : ℂ)) * (Real.log (15 : ℝ) : ℂ) =
        -Complex.I * (Real.log (15 : ℝ) : ℂ) ^ 2 * (15 : ℂ) ^ (1 - (⟨17 / 10, t⟩ : ℂ)) := by ring
    exact heq ▸ hd
  have hall := (hsum.fun_add h15).fun_sub hF15
  have heq : (∑ m ∈ Finset.Icc (1 : ℕ) 14, Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) + (⟨17 / 10, t⟩ - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) *
        (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))) +
      (Complex.I * (-2 * (Real.log (15 : ℝ) : ℂ) + (⟨17 / 10, t⟩ - 1) * (Real.log (15 : ℝ) : ℂ) ^ 2) *
        (15 : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))) / 2 -
      -Complex.I * (Real.log (15 : ℝ) : ℂ) ^ 2 * (15 : ℂ) ^ (1 - (⟨17 / 10, t⟩ : ℂ)) =
      (∑ m ∈ Finset.Icc (1 : ℕ) 14, Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) + (⟨17 / 10, t⟩ - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) *
        (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))) +
      (Complex.I * (-2 * (Real.log (15 : ℝ) : ℂ) + (⟨17 / 10, t⟩ - 1) * (Real.log (15 : ℝ) : ℂ) ^ 2) *
        (15 : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))) / 2 +
      Complex.I * (Real.log (15 : ℝ) : ℂ) ^ 2 * (15 : ℂ) ^ (1 - (⟨17 / 10, t⟩ : ℂ)) := by ring
  exact heq ▸ hall

/-! ### Section 5: Certified Fixed-Point Evaluators & 64-Point Grid Certificate -/

def logIv15 : ℕ → Iv
  | 1 => Iv.pt 0
  | 2 => ⟨726783, 726840⟩
  | 3 => ⟨1151943, 1152000⟩
  | 4 => ⟨1453599, 1453664⟩
  | 5 => ⟨1687591, 1687640⟩
  | 6 => ⟨1878767, 1878816⟩
  | 7 => ⟨2040407, 2040456⟩
  | 8 => ⟨2180423, 2180472⟩
  | 9 => ⟨2303927, 2303976⟩
  | 10 => ⟨2414407, 2414456⟩
  | 11 => ⟨2514343, 2514400⟩
  | 12 => ⟨2605583, 2605640⟩
  | 13 => ⟨2689511, 2689560⟩
  | 14 => ⟨2767223, 2767272⟩
  | 15 => ⟨2839567, 2839616⟩
  | _ => Iv.pt 0

lemma checkLogTable15 : checkLogTable logIv15 15 = true := by decide +kernel

def computeRemUb (logIv : ℕ → Iv) : ℤ :=
  let neg17 : Iv := ⟨-1782580, -1782579⟩
  let r15 := realExpDiv8 (neg17.mul (logIv 15))
  let inv17 := Iv.pt 616810
  let inv17_2 := Iv.pt 362830
  (((r15.mul (((Iv.pt 4896850).mul inv17).add
    ((Iv.pt 5840569).mul (((logIv 15).mul inv17).add inv17_2))))).divNat 2).hi

def computeM1Ub (logIv : ℕ → Iv) : ℤ :=
  let neg17 : Iv := ⟨-1782580, -1782579⟩
  let neg07 : Iv := ⟨-734004, -734003⟩
  let c2 : Iv := Iv.pt (2 * (D : ℤ))
  let c212 : Iv := Iv.pt 2222982
  let termN (m : ℕ) : ℤ :=
    let L := logIv m
    let rn := realExpDiv8 (neg17.mul L)
    (((c2.mul L).add (c212.mul (L.mul L))).mul rn).hi
  let L15 := logIv 15
  let r15 := realExpDiv8 (neg17.mul L15)
  let r15_07 := realExpDiv8 (neg07.mul L15)
  let s14 := ((List.range 13).map (fun j => termN (j + 2))).foldl (· + ·) 0
  let t15 := ((((c2.mul L15).add (c212.mul (L15.mul L15))).mul r15).divNat 2).hi
  let tF15 := (r15_07.mul (L15.mul L15)).hi
  s14 + t15 + tF15

lemma checkRemUb : computeRemUb logIv15 ≤ 71200 := by decide +kernel
lemma checkM1Ub : computeM1Ub logIv15 ≤ 7240000 := by decide +kernel

lemma iv_neg17_mem : (⟨-1782580, -1782579⟩ : Iv).Mem (-(17 / 10 : ℝ)) := by
  refine ⟨?_, ?_⟩ <;> norm_num [D]

lemma iv_neg07_mem : (⟨-734004, -734003⟩ : Iv).Mem (-(7 / 10 : ℝ)) := by
  refine ⟨?_, ?_⟩ <;> norm_num [D]

lemma iv_07_mem : (⟨734003, 734004⟩ : Iv).Mem (7 / 10 : ℝ) := by
  refine ⟨?_, ?_⟩ <;> norm_num [D]

lemma iv_1535_mem : (⟨16095641, 16095642⟩ : Iv).Mem (15 + (7 / 10 : ℝ) / 2) := by
  refine ⟨?_, ?_⟩ <;> norm_num [D]

lemma remAntideriv15_le : remAntideriv 15 / 2 ≤ (71200 : ℝ) / (D : ℝ) := by
  have hlog := log_mem_of_checkLogTable checkLogTable15 (m := 15) (by norm_num) (by norm_num)
  have hL15 := hlog.1
  have hL15_nn : 0 ≤ Real.log (15 : ℝ) := Real.log_nonneg (by norm_num)
  have hL15_le3 : Real.log (15 : ℝ) ≤ 3 := by
    have h2 : (Real.log (15 : ℝ)) ≤ (2839616 : ℝ) / (D : ℝ) := hL15.2
    have : (2839616 : ℝ) / (D : ℝ) ≤ 3 := by norm_num [D]
    linarith
  have habs : |-(17 / 10 : ℝ) * Real.log (15 : ℝ)| ≤ 6 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 17 / 10), abs_of_nonneg hL15_nn]; linarith
  have hr15 := realExpDiv8_mem (iv_neg17_mem.mul_mem hL15) habs
  have h467 : (467 / 100 : ℝ) ≤ (4896850 : ℝ) / (D : ℝ) := by norm_num [D]
  have h557 : (557 / 100 : ℝ) ≤ (5840569 : ℝ) / (D : ℝ) := by norm_num [D]
  have hi17 : (10 / 17 : ℝ) ≤ (616810 : ℝ) / (D : ℝ) := by norm_num [D]
  have hi17_2 : (100 / 289 : ℝ) ≤ (362830 : ℝ) / (D : ℝ) := by norm_num [D]
  have ha : (467 / 100 : ℝ) * (10 / 17) ≤ (((Iv.pt 4896850).mul (Iv.pt 616810)).hi : ℝ) / (D : ℝ) :=
    Iv.mul_ub_nonneg (by norm_num) (by norm_num) h467 hi17
  have hb1 : Real.log (15 : ℝ) * (10 / 17) ≤ (((logIv15 15).mul (Iv.pt 616810)).hi : ℝ) / (D : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hi17 hL15_nn
    exact le_trans hm (hL15.mul_mem (Iv.pt_mem 616810)).2
  have hb2 : Real.log (15 : ℝ) * (10 / 17) + 100 / 289 ≤
      ((((logIv15 15).mul (Iv.pt 616810)).add (Iv.pt 362830)).hi : ℝ) / (D : ℝ) := by
    have h36 : (Iv.pt 362830).hi = 362830 := rfl
    simp only [Iv.add, h36, Int.cast_add, Int.cast_ofNat, add_div]; linarith
  set B := ((logIv15 15).mul (Iv.pt 616810)).add (Iv.pt 362830)
  have hB_lohi : (B.lo : ℝ) / (D : ℝ) ≤ (B.hi : ℝ) / (D : ℝ) := by
    have hm := (hL15.mul_mem (Iv.pt_mem 616810)).add_mem (Iv.pt_mem 362830)
    exact le_trans hm.1 hm.2
  have hb : (557 / 100 : ℝ) * (Real.log (15 : ℝ) * (10 / 17) + 100 / 289) ≤
      (((Iv.pt 5840569).mul B).hi : ℝ) / (D : ℝ) := by
    have hm := mul_le_mul h557 hb2 (by positivity) (by positivity)
    exact le_trans hm ((Iv.pt_mem 5840569).mul_mem ⟨hB_lohi, le_rfl⟩).2
  set S := ((Iv.pt 4896850).mul (Iv.pt 616810)).add ((Iv.pt 5840569).mul B)
  have hS_ub : (467 / 100 : ℝ) * (10 / 17) + (557 / 100 : ℝ) * (Real.log (15 : ℝ) * (10 / 17) + 100 / 289) ≤
      (S.hi : ℝ) / (D : ℝ) := by
    simp only [S, Iv.add, Int.cast_add, add_div]; linarith
  have hS_lohi : (S.lo : ℝ) / (D : ℝ) ≤ (S.hi : ℝ) / (D : ℝ) := by
    have h1 := ((Iv.pt_mem 4896850).mul_mem (Iv.pt_mem 616810)).add_mem
      ((Iv.pt_mem 5840569).mul_mem ⟨hB_lohi, le_rfl⟩)
    exact le_trans h1.1 h1.2
  have hrem_prod : remAntideriv 15 ≤ (((realExpDiv8 ((⟨-1782580, -1782579⟩ : Iv).mul (logIv15 15))).mul S).hi : ℝ) / (D : ℝ) := by
    unfold remAntideriv
    rw [mul_comm]
    have hm := mul_le_mul_of_nonneg_left hS_ub (Real.exp_pos (-(17 / 10 : ℝ) * Real.log (15 : ℝ))).le
    exact le_trans hm (hr15.mul_mem ⟨hS_lohi, le_rfl⟩).2
  have hdiv : remAntideriv 15 / 2 ≤ ((computeRemUb logIv15 : ℤ) : ℝ) / (D : ℝ) := by
    have := Iv.divNat_ub_nonneg (by norm_num : 0 < 2) hrem_prod
    simpa only [computeRemUb, Iv.divNat, Iv.pt, S, B, Nat.cast_ofNat] using this
  have hck : ((computeRemUb logIv15 : ℤ) : ℝ) / (D : ℝ) ≤ (71200 : ℝ) / (D : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast checkRemUb) D_pos_real.le
  linarith

lemma dMain15_norm_le {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    ‖dMain15 t‖ ≤ (7240000 : ℝ) / (D : ℝ) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  have hlog : ∀ m, 1 ≤ m → m ≤ 15 → (logIv15 m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 3 := by
    intro m hm1 hm15
    have h := log_mem_of_checkLogTable checkLogTable15 hm1 hm15
    have hle3 : Real.log (m : ℝ) ≤ 3 := by
      have hm_le : (m : ℝ) ≤ 15 := by exact_mod_cast hm15
      have h15 : Real.log (15 : ℝ) ≤ 3 := by
        have h15m : Real.log (15 : ℝ) ≤ (2839616 : ℝ) / (D : ℝ) :=
          (log_mem_of_checkLogTable checkLogTable15 (m := 15) (by norm_num) (by norm_num)).1.2
        have : (2839616 : ℝ) / (D : ℝ) ≤ 3 := by norm_num [D]
        linarith
      exact le_trans (Real.log_le_log (by exact_mod_cast hm1) hm_le) h15
    exact ⟨h.1, hle3⟩
  have hw1 : ‖(⟨17 / 10, t⟩ : ℂ) - 1‖ ≤ (2222982 : ℝ) / (D : ℝ) := by
    have h212 : ‖(⟨17 / 10, t⟩ : ℂ) - 1‖ ≤ 212 / 100 := by
      have hsq : ‖(⟨17 / 10, t⟩ : ℂ) - 1‖ ^ 2 ≤ (212 / 100 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        nlinarith
      nlinarith [norm_nonneg ((⟨17 / 10, t⟩ : ℂ) - 1)]
    have : (212 / 100 : ℝ) ≤ (2222982 : ℝ) / (D : ℝ) := by norm_num [D]
    linarith
  have htwo : (Iv.pt (2 * (D : ℤ))).Mem (2 : ℝ) := by
    have h : ((2 * (D : ℤ) : ℤ) : ℝ) / (D : ℝ) = 2 := by push_cast; field_simp [D_ne_zero_real]
    rw [← h]; exact Iv.pt_mem _
  have hterm_b : ∀ (m : ℕ), 2 ≤ m → m ≤ 15 →
      ‖Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) + ((⟨17 / 10, t⟩ : ℂ) - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) *
        (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))‖ ≤
        (((((Iv.pt (2 * (D : ℤ))).mul (logIv15 m)).add ((Iv.pt 2222982).mul ((logIv15 m).mul (logIv15 m)))).mul
          (realExpDiv8 ((⟨-1782580, -1782579⟩ : Iv).mul (logIv15 m)))).hi : ℝ) / (D : ℝ) := by
    intro m hm2 hm15
    have hlm := hlog m (by omega) hm15
    have hln_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have habs : |-(17 / 10 : ℝ) * Real.log (m : ℝ)| ≤ 6 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 17 / 10), abs_of_nonneg hln_nn]; linarith [hlm.2]
    have hrn := realExpDiv8_mem (iv_neg17_mem.mul_mem hlm.1) habs
    have hpow_n : ‖(m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))‖ = Real.exp (-(17 / 10 : ℝ) * Real.log (m : ℝ)) := by
      have hlogC : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by omega : m ≠ 0)), hlogC, Complex.norm_exp]
      congr 1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re]
      ring
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hpow_n]
    have hinner : ‖-2 * (Real.log (m : ℝ) : ℂ) + ((⟨17 / 10, t⟩ : ℂ) - 1) * (Real.log (m : ℝ) : ℂ) ^ 2‖ ≤
        2 * Real.log (m : ℝ) + ((2222982 : ℝ) / (D : ℝ)) * (Real.log (m : ℝ) * Real.log (m : ℝ)) := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_neg, norm_mul, norm_pow, Complex.norm_of_nonneg hln_nn]
      have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [hn2, sq]
      have := mul_le_mul_of_nonneg_right hw1 (mul_nonneg hln_nn hln_nn)
      linarith
    have hmem : (((Iv.pt (2 * (D : ℤ))).mul (logIv15 m)).add ((Iv.pt 2222982).mul ((logIv15 m).mul (logIv15 m)))).Mem
        (2 * Real.log (m : ℝ) + ((2222982 : ℝ) / (D : ℝ)) * (Real.log (m : ℝ) * Real.log (m : ℝ))) :=
      (htwo.mul_mem hlm.1).add_mem ((Iv.pt_mem 2222982).mul_mem (hlm.1.mul_mem hlm.1))
    have hprod := mul_le_mul_of_nonneg_right hinner (Real.exp_pos (-(17 / 10 : ℝ) * Real.log (m : ℝ))).le
    exact le_trans hprod (hmem.mul_mem hrn).2
  unfold dMain15
  dsimp only
  have h14_split : ∑ m ∈ Finset.Icc (1 : ℕ) 14, Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) +
      ((⟨17 / 10, t⟩ : ℂ) - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) * (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ)) =
      ∑ m ∈ Finset.Icc (2 : ℕ) 14, Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) +
      ((⟨17 / 10, t⟩ : ℂ) - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) * (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ)) := by
    have hIcc : Finset.Icc (1 : ℕ) 14 = insert 1 (Finset.Icc (2 : ℕ) 14) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp
  rw [h14_split]
  have hs14_b : ‖∑ m ∈ Finset.Icc (2 : ℕ) 14, Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) +
      ((⟨17 / 10, t⟩ : ℂ) - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) * (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))‖ ≤
      ((((List.range 13).map (fun j =>
        let L := logIv15 (j + 2)
        let rn := realExpDiv8 ((⟨-1782580, -1782579⟩ : Iv).mul L)
        ((((Iv.pt (2 * (D : ℤ))).mul L).add ((Iv.pt 2222982).mul (L.mul L))).mul rn).hi)).foldl (· + ·) 0 : ℤ) : ℝ) / (D : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hfold : ∀ (l : List ℤ) (a : ℤ), l.foldl (· + ·) a = a + l.sum := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih => intro a; simp only [List.foldl_cons, List.sum_cons, ih]; ring
    rw [hfold, zero_add]
    have hlist : ∑ m ∈ Finset.Icc (2 : ℕ) 14, ‖Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) +
        ((⟨17 / 10, t⟩ : ℂ) - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) * (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))‖ =
        ((List.range 13).map (fun j => ‖Complex.I * (-2 * (Real.log ((j + 2 : ℕ) : ℝ) : ℂ) +
        ((⟨17 / 10, t⟩ : ℂ) - 1) * (Real.log ((j + 2 : ℕ) : ℝ) : ℂ) ^ 2) * ((j + 2 : ℕ) : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))‖)).sum := by
      have hIcc : Finset.Icc (2 : ℕ) 14 = ((List.range 13).map (· + 2)).toFinset := by decide
      rw [hIcc, List.sum_toFinset _ (List.Nodup.map (fun _ _ h => by omega) List.nodup_range)]
      simp only [List.map_map, Function.comp_def]
    rw [hlist]
    have hsum_cast : ∀ (l : List ℕ) (f : ℕ → ℝ) (g : ℕ → ℤ),
        (∀ x ∈ l, f x ≤ (g x : ℝ) / (D : ℝ)) → (l.map f).sum ≤ ((l.map g).sum : ℝ) / (D : ℝ) := by
      intro l f g hfg
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        exact add_le_add (hfg x List.mem_cons_self) (ih fun y hy => hfg y (List.mem_cons_of_mem x hy))
    apply hsum_cast
    intro j hj
    have hj13 : j < 13 := List.mem_range.mp hj
    exact hterm_b (j + 2) (by omega) (by omega)
  have ht15_b : ‖(Complex.I * (-2 * (Real.log (15 : ℝ) : ℂ) + ((⟨17 / 10, t⟩ : ℂ) - 1) * (Real.log (15 : ℝ) : ℂ) ^ 2) *
      (15 : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))) / 2‖ ≤
      ((((((Iv.pt (2 * (D : ℤ))).mul (logIv15 15)).add ((Iv.pt 2222982).mul ((logIv15 15).mul (logIv15 15)))).mul
        (realExpDiv8 ((⟨-1782580, -1782579⟩ : Iv).mul (logIv15 15)))).divNat 2).hi : ℝ) / (D : ℝ) := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := Iv.divNat_ub_nonneg (by norm_num : 0 < 2)
      (by simpa only [Nat.cast_ofNat] using hterm_b 15 (by norm_num) (by norm_num))
    simpa only [Iv.divNat, Iv.pt, Nat.cast_ofNat] using this
  have htF15_b : ‖Complex.I * (Real.log (15 : ℝ) : ℂ) ^ 2 * (15 : ℂ) ^ (1 - (⟨17 / 10, t⟩ : ℂ))‖ ≤
      (((realExpDiv8 ((⟨-734004, -734003⟩ : Iv).mul (logIv15 15))).mul ((logIv15 15).mul (logIv15 15))).hi : ℝ) / (D : ℝ) := by
    have hL15 := hlog 15 (by norm_num) (by norm_num)
    have hL15_le : Real.log (15 : ℝ) ≤ 3 := by simpa only [Nat.cast_ofNat] using hL15.2
    have hln_nn : 0 ≤ Real.log (15 : ℝ) := Real.log_nonneg (by norm_num)
    have habs : |-(7 / 10 : ℝ) * Real.log (15 : ℝ)| ≤ 6 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10), abs_of_nonneg hln_nn]; linarith [hL15_le]
    have hr := realExpDiv8_mem (iv_neg07_mem.mul_mem hL15.1) habs
    have hpow_n : ‖(15 : ℂ) ^ (1 - (⟨17 / 10, t⟩ : ℂ))‖ = Real.exp (-(7 / 10 : ℝ) * Real.log (15 : ℝ)) := by
      have hlog15C : Complex.log (15 : ℂ) = (Real.log (15 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 15)]
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (15 : ℂ) ≠ 0), hlog15C, Complex.norm_exp]
      congr 1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re]
      ring
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_of_nonneg hln_nn, hpow_n, mul_comm, sq]
    exact (hr.mul_mem (hL15.1.mul_mem hL15.1)).2
  have htri1 := norm_add_le
    ((∑ m ∈ Finset.Icc (2 : ℕ) 14, Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) + ((⟨17 / 10, t⟩ : ℂ) - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) * (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))) +
     (Complex.I * (-2 * (Real.log (15 : ℝ) : ℂ) + ((⟨17 / 10, t⟩ : ℂ) - 1) * (Real.log (15 : ℝ) : ℂ) ^ 2) * (15 : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))) / 2)
    (Complex.I * (Real.log (15 : ℝ) : ℂ) ^ 2 * (15 : ℂ) ^ (1 - (⟨17 / 10, t⟩ : ℂ)))
  have htri2 := norm_add_le
    (∑ m ∈ Finset.Icc (2 : ℕ) 14, Complex.I * (-2 * (Real.log (m : ℝ) : ℂ) + ((⟨17 / 10, t⟩ : ℂ) - 1) * (Real.log (m : ℝ) : ℂ) ^ 2) * (m : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ)))
    ((Complex.I * (-2 * (Real.log (15 : ℝ) : ℂ) + ((⟨17 / 10, t⟩ : ℂ) - 1) * (Real.log (15 : ℝ) : ℂ) ^ 2) * (15 : ℂ) ^ (-(⟨17 / 10, t⟩ : ℂ))) / 2)
  have hck : ((computeM1Ub logIv15 : ℤ) : ℝ) / (D : ℝ) ≤ (7240000 : ℝ) / (D : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast checkM1Ub) hD.le
  unfold computeM1Ub at hck
  simp only [Int.cast_add, add_div] at hck
  linarith

def evalMain15 (logIv : ℕ → Iv) (tm : ℤ) : CIv :=
  forceCIv (mNegW17Raw logIv tm 2) fun p2 =>
  forceCIv (mNegW17Raw logIv tm 3) fun p3 =>
  forceCIv (mNegW17Raw logIv tm 5) fun p5 =>
  forceCIv (mNegW17Raw logIv tm 7) fun p7 =>
  forceCIv (mNegW17Raw logIv tm 11) fun p11 =>
  forceCIv (mNegW17Raw logIv tm 13) fun p13 =>
  forceCIv (mNegW17Raw logIv tm 15) fun p15 =>
  forceCIv (p2.mul p2) fun p4 =>
  forceCIv (p2.mul p3) fun p6 =>
  forceCIv (p4.mul p2) fun p8 =>
  forceCIv (p3.mul p3) fun p9 =>
  forceCIv (p2.mul p5) fun p10 =>
  forceCIv (p4.mul p3) fun p12 =>
  forceCIv (p2.mul p7) fun p14 =>
  let wm1 : CIv := ⟨⟨734003, 734004⟩, Iv.pt tm⟩
  let term (n : ℕ) (pn : CIv) : CIv :=
    (CIv.one.sub (civScaleIv (logIv n) wm1)).mul pn
  let c15_inner : CIv := ⟨⟨16095641, 16095642⟩, Iv.pt (intDivNat tm 2)⟩
  let c15 : CIv := (⟨Iv.pt (D / 2 : ℕ), Iv.pt 0⟩ : CIv).sub (civScaleIv (logIv 15) c15_inner)
  (((((((((((((CIv.one.add (term 2 p2)).add (term 3 p3)).add (term 4 p4)).add
    (term 5 p5)).add (term 6 p6)).add (term 7 p7)).add (term 8 p8)).add
    (term 9 p9)).add (term 10 p10)).add (term 11 p11)).add (term 12 p12)).add
    (term 13 p13)).add (term 14 p14)).add (c15.mul p15)

lemma cpow_nat_mul (w : ℂ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((a * b : ℕ) : ℂ) ^ (-w) = (a : ℂ) ^ (-w) * (b : ℂ) ^ (-w) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (ne_of_gt (mul_pos haR hbR))),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (ne_of_gt haR)),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (ne_of_gt hbR)),
      ← Complex.exp_add]
  congr 1
  rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_log (mul_nonneg haR.le hbR.le), ← Complex.ofReal_log haR.le, ← Complex.ofReal_log hbR.le,
      Real.log_mul (ne_of_gt haR) (ne_of_gt hbR)]
  push_cast; ring

lemma evalMain15_mem {tm : ℤ} (htm1 : 0 ≤ tm) (htm2 : tm ≤ 2 * (D : ℤ)) (heven : 2 * (tm / 2) = tm) :
    (evalMain15 logIv15 tm).Mem (main15 ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩) := by
  set w : ℂ := ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩
  have hlog : ∀ m, 1 ≤ m → m ≤ 15 →
      (logIv15 m).Mem (Real.log (m : ℝ)) ∧ Real.log (m : ℝ) ≤ 3 ∧
      0 ≤ (logIv15 m).lo ∧ (logIv15 m).hi - (logIv15 m).lo ≤ 70 := by
    intro m hm1 hm15
    have h := log_mem_of_checkLogTable checkLogTable15 hm1 hm15
    have hle3 : Real.log (m : ℝ) ≤ 3 := by
      have hm_le : (m : ℝ) ≤ 15 := by exact_mod_cast hm15
      have h15 : Real.log (15 : ℝ) ≤ 3 := by
        have h15m : Real.log (15 : ℝ) ≤ (2839616 : ℝ) / (D : ℝ) :=
          (log_mem_of_checkLogTable checkLogTable15 (m := 15) (by norm_num) (by norm_num)).1.2
        have : (2839616 : ℝ) / (D : ℝ) ≤ 3 := by norm_num [D]
        linarith
      exact le_trans (Real.log_le_log (by exact_mod_cast hm1) hm_le) h15
    exact ⟨h.1, hle3, h.2.2.1, h.2.2.2⟩
  have hraw : ∀ m, 1 ≤ m → m ≤ 15 → (mNegW17Raw logIv15 tm m).Mem ((m : ℂ) ^ (-w)) := by
    intro m hm1 hm15
    have hl := hlog m hm1 hm15
    exact mNegW17Raw_mem htm1 htm2 hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 hm1
  have hp2 := hraw 2 (by norm_num) (by norm_num)
  have hp3 := hraw 3 (by norm_num) (by norm_num)
  have hp5 := hraw 5 (by norm_num) (by norm_num)
  have hp7 := hraw 7 (by norm_num) (by norm_num)
  have hp11 := hraw 11 (by norm_num) (by norm_num)
  have hp13 := hraw 13 (by norm_num) (by norm_num)
  have hp15 := hraw 15 (by norm_num) (by norm_num)
  have hp4 : ((mNegW17Raw logIv15 tm 2).mul (mNegW17Raw logIv15 tm 2)).Mem ((4 : ℂ) ^ (-w)) := by
    simpa using (cpow_nat_mul w (a := 2) (b := 2) (by norm_num) (by norm_num)).symm ▸ hp2.mul_mem hp2
  have hp6 : ((mNegW17Raw logIv15 tm 2).mul (mNegW17Raw logIv15 tm 3)).Mem ((6 : ℂ) ^ (-w)) := by
    simpa using (cpow_nat_mul w (a := 2) (b := 3) (by norm_num) (by norm_num)).symm ▸ hp2.mul_mem hp3
  have hp8 : (((mNegW17Raw logIv15 tm 2).mul (mNegW17Raw logIv15 tm 2)).mul (mNegW17Raw logIv15 tm 2)).Mem ((8 : ℂ) ^ (-w)) := by
    simpa using (cpow_nat_mul w (a := 4) (b := 2) (by norm_num) (by norm_num)).symm ▸ hp4.mul_mem hp2
  have hp9 : ((mNegW17Raw logIv15 tm 3).mul (mNegW17Raw logIv15 tm 3)).Mem ((9 : ℂ) ^ (-w)) := by
    simpa using (cpow_nat_mul w (a := 3) (b := 3) (by norm_num) (by norm_num)).symm ▸ hp3.mul_mem hp3
  have hp10 : ((mNegW17Raw logIv15 tm 2).mul (mNegW17Raw logIv15 tm 5)).Mem ((10 : ℂ) ^ (-w)) := by
    simpa using (cpow_nat_mul w (a := 2) (b := 5) (by norm_num) (by norm_num)).symm ▸ hp2.mul_mem hp5
  have hp12 : (((mNegW17Raw logIv15 tm 2).mul (mNegW17Raw logIv15 tm 2)).mul (mNegW17Raw logIv15 tm 3)).Mem ((12 : ℂ) ^ (-w)) := by
    simpa using (cpow_nat_mul w (a := 4) (b := 3) (by norm_num) (by norm_num)).symm ▸ hp4.mul_mem hp3
  have hp14 : ((mNegW17Raw logIv15 tm 2).mul (mNegW17Raw logIv15 tm 7)).Mem ((14 : ℂ) ^ (-w)) := by
    simpa using (cpow_nat_mul w (a := 2) (b := 7) (by norm_num) (by norm_num)).symm ▸ hp2.mul_mem hp7
  have hwm1 : (⟨⟨734003, 734004⟩, Iv.pt tm⟩ : CIv).Mem (w - 1) := by
    refine ⟨?_, ?_⟩
    · have : (w - 1).re = 7 / 10 := by simp [w]; norm_num
      rw [this]; exact iv_07_mem
    · have : (w - 1).im = (tm : ℝ) / (D : ℝ) := by simp [w]
      rw [this]; exact Iv.pt_mem tm
  have htm : ∀ (n : ℕ) (pn : CIv), 1 ≤ n → n ≤ 14 → pn.Mem ((n : ℂ) ^ (-w)) →
      ((CIv.one.sub (civScaleIv (logIv15 n) ⟨⟨734003, 734004⟩, Iv.pt tm⟩)).mul pn).Mem (hFun w (n : ℝ)) := by
    intro n pn hn1 hn14 hpn
    have hln := (hlog n hn1 (by omega)).1
    have hsc := civScaleIv_mem hln hwm1
    have hmul : (Real.log (n : ℝ) : ℂ) * (w - 1) = (w - 1) * (Real.log (n : ℝ) : ℂ) := mul_comm _ _
    rw [hmul] at hsc
    exact (CIv.one_mem.sub_mem hsc).mul_mem hpn
  have hc15_in : (⟨⟨16095641, 16095642⟩, Iv.pt (intDivNat tm 2)⟩ : CIv).Mem (15 + (w - 1) / 2) := by
    rw [intDivNat_two]
    refine ⟨?_, ?_⟩
    · have : (15 + (w - 1) / 2).re = 15 + (7 / 10 : ℝ) / 2 := by
        rw [Complex.add_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
        simp [w]; norm_num
      rw [this]; exact iv_1535_mem
    · have hhalf : ((tm / 2 : ℤ) : ℝ) = (tm : ℝ) / 2 := by
        have : (2 : ℝ) * ((tm / 2 : ℤ) : ℝ) = (tm : ℝ) := by exact_mod_cast heven
        linarith
      have : (15 + (w - 1) / 2).im = ((tm / 2 : ℤ) : ℝ) / (D : ℝ) := by
        rw [Complex.add_im, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
        simp [w, hhalf]; ring
      rw [this]; exact Iv.pt_mem (tm / 2)
  have hc15_term : (((⟨Iv.pt (D / 2 : ℕ), Iv.pt 0⟩ : CIv).sub
      (civScaleIv (logIv15 15) ⟨⟨16095641, 16095642⟩, Iv.pt (intDivNat tm 2)⟩)).mul
      (mNegW17Raw logIv15 tm 15)).Mem (hFun w 15 / 2 - FFun w 15) := by
    have h15_eq : hFun w 15 / 2 - FFun w 15 =
        ((1 / 2 : ℂ) - (Real.log (15 : ℝ) : ℂ) * (15 + (w - 1) / 2)) * (15 : ℂ) ^ (-w) := by
      unfold hFun FFun
      have h15_pow : (15 : ℂ) ^ (1 - w) = 15 * (15 : ℂ) ^ (-w) := by
        calc (15 : ℂ) ^ (1 - w) = (15 : ℂ) ^ ((1 : ℂ) + (-w)) := by rw [sub_eq_add_neg]
          _ = (15 : ℂ) ^ (1 : ℂ) * (15 : ℂ) ^ (-w) := Complex.cpow_add _ _ (by norm_num)
          _ = 15 * (15 : ℂ) ^ (-w) := by rw [Complex.cpow_one]
      simp only [Complex.ofReal_ofNat]
      rw [h15_pow]; ring
    rw [h15_eq]
    have hhalf_civ : (⟨Iv.pt (D / 2 : ℕ), Iv.pt 0⟩ : CIv).Mem (1 / 2 : ℂ) :=
      ⟨by simpa using Iv.half_mem, by simpa using Iv.zero_mem⟩
    have hln15 := (hlog 15 (by norm_num) (by norm_num)).1
    exact (hhalf_civ.sub_mem (civScaleIv_mem hln15 hc15_in)).mul_mem hp15
  have hmain_eq : main15 w =
      ((((((((((((((1 + hFun w 2) + hFun w 3) + hFun w 4) + hFun w 5) + hFun w 6) + hFun w 7) +
        hFun w 8) + hFun w 9) + hFun w 10) + hFun w 11) + hFun w 12) + hFun w 13) + hFun w 14) +
        (hFun w 15 / 2 - FFun w 15)) := by
    unfold main15
    have h14 : ∑ m ∈ Finset.Icc (1 : ℕ) 14, hFun w (m : ℝ) =
        hFun w 1 + hFun w 2 + hFun w 3 + hFun w 4 + hFun w 5 + hFun w 6 + hFun w 7 +
        hFun w 8 + hFun w 9 + hFun w 10 + hFun w 11 + hFun w 12 + hFun w 13 + hFun w 14 := by
      rw [show Finset.Icc (1 : ℕ) 14 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} by decide]
      simp [Finset.sum_insert]; ring
    have h1 : hFun w 1 = 1 := by unfold hFun; simp
    rw [h14, h1]; ring
  unfold evalMain15
  simp only [forceCIv_eq]
  rw [hmain_eq]
  exact (((((((((((((CIv.one_mem.add_mem (by simpa using htm 2 _ (by norm_num) (by norm_num) hp2)).add_mem
    (by simpa using htm 3 _ (by norm_num) (by norm_num) hp3)).add_mem
    (by simpa using htm 4 _ (by norm_num) (by norm_num) hp4)).add_mem
    (by simpa using htm 5 _ (by norm_num) (by norm_num) hp5)).add_mem
    (by simpa using htm 6 _ (by norm_num) (by norm_num) hp6)).add_mem
    (by simpa using htm 7 _ (by norm_num) (by norm_num) hp7)).add_mem
    (by simpa using htm 8 _ (by norm_num) (by norm_num) hp8)).add_mem
    (by simpa using htm 9 _ (by norm_num) (by norm_num) hp9)).add_mem
    (by simpa using htm 10 _ (by norm_num) (by norm_num) hp10)).add_mem
    (by simpa using htm 11 _ (by norm_num) (by norm_num) hp11)).add_mem
    (by simpa using htm 12 _ (by norm_num) (by norm_num) hp12)).add_mem
    (by simpa using htm 13 _ (by norm_num) (by norm_num) hp13)).add_mem
    (by simpa using htm 14 _ (by norm_num) (by norm_num) hp14)).add_mem hc15_term

def checkGrid64 : Bool :=
  let limit : ℤ := (D : ℤ) - 71200 - 56563
  (List.range 64).all fun j =>
    let tm : ℤ := (D : ℤ) + (2 * (j : ℤ) + 1) * 8192
    forceCIv (evalMain15 logIv15 tm) fun v =>
    let rx := v.re.absUb
    let ry := v.im.absUb
    iLe (rx * rx + ry * ry) (limit * limit)

lemma checkGrid64_ok : checkGrid64 = true := by decide +kernel

theorem box_right_bound (w : ℂ) (h1 : w.re = 17 / 10) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos_real
  set t := w.im
  have hw_eq : w = ⟨17 / 10, t⟩ := Complex.ext h1 rfl
  -- Choose grid index j ∈ {0, ..., 63} with |t - (1 + (2j+1)/128)| ≤ 1/128
  set j : ℕ := min 63 ⌊(t - 1) * 64⌋₊
  have hj64 : j < 64 := lt_of_le_of_lt (min_le_left 63 _) (by norm_num)
  have ht_dist : |t - ((D + (2 * (j : ℤ) + 1) * 8192 : ℤ) : ℝ) / (D : ℝ)| ≤ 1 / 128 := by
    have htm_eq : ((D + (2 * (j : ℤ) + 1) * 8192 : ℤ) : ℝ) / (D : ℝ) = 1 + (2 * (j : ℝ) + 1) / 128 := by
      push_cast; norm_num [D]; ring
    rw [htm_eq, abs_le]
    by_cases hfl : ⌊(t - 1) * 64⌋₊ ≤ 63
    · have hj_eq : j = ⌊(t - 1) * 64⌋₊ := min_eq_right hfl
      rw [hj_eq]
      have hlo : (⌊(t - 1) * 64⌋₊ : ℝ) ≤ (t - 1) * 64 := Nat.floor_le (by linarith)
      have hhi : (t - 1) * 64 < (⌊(t - 1) * 64⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      constructor <;> linarith
    · have hj_eq : j = 63 := min_eq_left (by omega)
      rw [hj_eq]
      have hge64 : (64 : ℝ) ≤ (t - 1) * 64 := by
        have h64 : 64 ≤ ⌊(t - 1) * 64⌋₊ := by omega
        have hle : (64 : ℝ) ≤ (⌊(t - 1) * 64⌋₊ : ℝ) := by exact_mod_cast h64
        linarith [Nat.floor_le (by linarith : 0 ≤ (t - 1) * 64)]
      push_cast; constructor <;> linarith
  set tm : ℤ := (D : ℤ) + (2 * (j : ℤ) + 1) * 8192
  have htm1 : 0 ≤ tm := by dsimp only [tm, D]; omega
  have htm2 : tm ≤ 2 * (D : ℤ) := by dsimp only [tm, D]; omega
  have heven : 2 * (tm / 2) = tm := by dsimp only [tm, D]; omega
  have htm_box : 1 ≤ (tm : ℝ) / (D : ℝ) ∧ (tm : ℝ) / (D : ℝ) ≤ 2 := by
    constructor
    · rw [le_div_iff₀ hD]; have : (D : ℤ) ≤ tm := by dsimp only [tm, D]; omega
      exact_mod_cast this
    · rw [div_le_iff₀ hD]; exact_mod_cast htm2
  -- Extract grid check for index j
  have hchk_j : let v := evalMain15 logIv15 tm
      v.re.absUb * v.re.absUb + v.im.absUb * v.im.absUb ≤ ((D : ℤ) - 71200 - 56563) * ((D : ℤ) - 71200 - 56563) := by
    have hall := List.all_eq_true.mp checkGrid64_ok j (List.mem_range.mpr hj64)
    simp only [forceCIv_eq, iLe_eq, decide_eq_true_eq] at hall
    exact hall
  have hmain_tm_norm : ‖main15 ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩‖ ≤ (((D : ℤ) - 71200 - 56563 : ℤ) : ℝ) / (D : ℝ) := by
    have hmem := evalMain15_mem htm1 htm2 heven
    set v := evalMain15 logIv15 tm
    have hre := hmem.1.abs_le_absUb
    have him := hmem.2.abs_le_absUb
    have hsq : ‖main15 ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩‖ ^ 2 ≤ ((((D : ℤ) - 71200 - 56563 : ℤ) : ℝ) / (D : ℝ)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : (main15 ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩).re ^ 2 ≤ ((v.re.absUb : ℝ) / (D : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
      have h2 : (main15 ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩).im ^ 2 ≤ ((v.im.absUb : ℝ) / (D : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
      have hcast : (v.re.absUb : ℝ) * (v.re.absUb : ℝ) + (v.im.absUb : ℝ) * (v.im.absUb : ℝ) ≤
          (((D : ℤ) - 71200 - 56563 : ℤ) : ℝ) * (((D : ℤ) - 71200 - 56563 : ℤ) : ℝ) := by
        exact_mod_cast hchk_j
      have hdiv := div_le_div_of_nonneg_right hcast (mul_pos hD hD).le
      have hlhs : ((v.re.absUb : ℝ) / (D : ℝ)) ^ 2 + ((v.im.absUb : ℝ) / (D : ℝ)) ^ 2 =
          ((v.re.absUb : ℝ) * (v.re.absUb : ℝ) + (v.im.absUb : ℝ) * (v.im.absUb : ℝ)) / ((D : ℝ) * (D : ℝ)) := by ring
      have hrhs : ((((D : ℤ) - 71200 - 56563 : ℤ) : ℝ) / (D : ℝ)) ^ 2 =
          ((((D : ℤ) - 71200 - 56563 : ℤ) : ℝ) * (((D : ℤ) - 71200 - 56563 : ℤ) : ℝ)) / ((D : ℝ) * (D : ℝ)) := by ring
      rw [← sq, ← sq]; linarith
    have hlim_nn : (0 : ℝ) ≤ (((D : ℤ) - 71200 - 56563 : ℤ) : ℝ) / (D : ℝ) := by norm_num [D]
    nlinarith [norm_nonneg (main15 ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩)]
  have hlip : ‖main15 w - main15 ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩‖ ≤ (56563 : ℝ) / (D : ℝ) := by
    rw [hw_eq]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ => main15 ⟨17 / 10, u⟩) (f' := dMain15)
      (s := Set.Icc (1 : ℝ) 2) (C := (7240000 : ℝ) / (D : ℝ))
      (fun u _ => (hasDerivAt_main15_im u).hasDerivWithinAt)
      (fun u hu => dMain15_norm_le hu.1 hu.2)
      (convex_Icc 1 2) htm_box ⟨h3, h4⟩
    rw [Real.norm_eq_abs] at hmvt
    have hmul : ((7240000 : ℝ) / (D : ℝ)) * |t - (tm : ℝ) / (D : ℝ)| ≤ (56563 : ℝ) / (D : ℝ) := by
      have := mul_le_mul_of_nonneg_left ht_dist (by positivity : (0 : ℝ) ≤ (7240000 : ℝ) / (D : ℝ))
      have hnum : ((7240000 : ℝ) / (D : ℝ)) * (1 / 128) ≤ (56563 : ℝ) / (D : ℝ) := by norm_num [D]
      linarith
    linarith
  have hrem : ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w - main15 w‖ ≤ (71200 : ℝ) / (D : ℝ) :=
    le_trans (em_rem_bound h1 h3 h4) remAntideriv15_le
  have hdecomp : deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w =
      (deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w - main15 w) +
      (main15 w - main15 ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩) +
      main15 ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩ := by ring
  rw [hdecomp]
  have ht1 := norm_add_le
    ((deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w - main15 w) + (main15 w - main15 ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩))
    (main15 ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩)
  have ht2 := norm_add_le
    (deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w - main15 w)
    (main15 w - main15 ⟨17 / 10, (tm : ℝ) / (D : ℝ)⟩)
  have hsum_one : (71200 : ℝ) / (D : ℝ) + (56563 : ℝ) / (D : ℝ) +
      (((D : ℤ) - 71200 - 56563 : ℤ) : ℝ) / (D : ℝ) = 1 := by norm_num [D]
  linarith

end BoxRightEngine

open Real Complex

theorem solution (w : ℂ) (h1 : w.re = 17 / 10) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 :=
  BoxRightEngine.box_right_bound w h1 h3 h4
