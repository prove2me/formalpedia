-- Prove2me | solution 1 for LL_ZetaWire1201.zeta_line_ne_zero_fourteen_height
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T15:08:46.519485+00:00
-- url     : https://prove2.me/submissions/0bd9f461-7c8a-4b04-a91b-f0de914f1467

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

namespace Zeta14Engine

/-! ### Section 1: Fixed-Point Interval Arithmetic at Scale `D = 2^24` -/

abbrev D : ℕ := 16777216

lemma D_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
lemma D_ne_zero : (D : ℝ) ≠ 0 := ne_of_gt D_pos

def floorDiv (a : ℤ) (b : ℕ) : ℤ := a / (b : ℤ)
def ceilDiv (a : ℤ) (b : ℕ) : ℤ := -((-a) / (b : ℤ))

lemma floorDiv_le_div (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ((floorDiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h : (a / (b : ℤ)) * (b : ℤ) ≤ a := by
    have hmod := Int.mul_ediv_add_emod a (b : ℤ)
    have hnn : 0 ≤ a % (b : ℤ) := Int.emod_nonneg a (ne_of_gt hbZ)
    linarith [mul_comm (b : ℤ) (a / (b : ℤ))]
  exact_mod_cast h

lemma div_le_ceilDiv (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((ceilDiv a b : ℤ) : ℝ) := by
  have h := floorDiv_le_div (-a) hb
  simp only [ceilDiv, floorDiv, Int.cast_neg, neg_div] at h ⊢
  linarith

structure Iv where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

def Iv.Mem (I : Iv) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (D : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (D : ℝ)

def Iv.pt (a : ℤ) : Iv := ⟨a, a⟩

lemma Iv.pt_mem (a : ℤ) : (Iv.pt a).Mem ((a : ℝ) / (D : ℝ)) := ⟨le_rfl, le_rfl⟩

def Iv.zero : Iv := ⟨0, 0⟩
def Iv.one : Iv := ⟨D, D⟩

lemma Iv.zero_mem : Iv.zero.Mem (0 : ℝ) := by
  simp [Iv.Mem, Iv.zero]

lemma Iv.one_mem : Iv.one.Mem (1 : ℝ) := by
  simp [Iv.Mem, Iv.one]

def Iv.add (A B : Iv) : Iv := ⟨A.lo + B.lo, A.hi + B.hi⟩
def Iv.sub (A B : Iv) : Iv := ⟨A.lo - B.hi, A.hi - B.lo⟩
def Iv.neg (A : Iv) : Iv := ⟨-A.hi, -A.lo⟩
def Iv.widen (A : Iv) (e : ℤ) : Iv := ⟨A.lo - e, A.hi + e⟩
def Iv.divNat (A : Iv) (n : ℕ) : Iv := ⟨floorDiv A.lo n, ceilDiv A.hi n⟩

def Iv.mulInt (A : Iv) (k : ℤ) : Iv :=
  if 0 ≤ k then ⟨A.lo * k, A.hi * k⟩ else ⟨A.hi * k, A.lo * k⟩

def Iv.mul (A B : Iv) : Iv :=
  let p1 := A.lo * B.lo
  let p2 := A.lo * B.hi
  let p3 := A.hi * B.lo
  let p4 := A.hi * B.hi
  ⟨floorDiv (min (min p1 p2) (min p3 p4)) D,
   ceilDiv (max (max p1 p2) (max p3 p4)) D⟩

def Iv.invPos (A : Iv) : Iv :=
  ⟨floorDiv ((D : ℤ) * (D : ℤ)) A.hi.toNat,
   ceilDiv ((D : ℤ) * (D : ℤ)) A.lo.toNat⟩

lemma Iv.Mem.add_mem {A B : Iv} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (A.add B).Mem (x + y) := by
  simp only [Iv.Mem, Iv.add, Int.cast_add, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma Iv.Mem.sub_mem {A B : Iv} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (A.sub B).Mem (x - y) := by
  simp only [Iv.Mem, Iv.sub, Int.cast_sub, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

lemma Iv.Mem.neg_mem {A : Iv} {x : ℝ} (hx : A.Mem x) : (A.neg).Mem (-x) := by
  simp only [Iv.Mem, Iv.neg, Int.cast_neg, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

lemma Iv.Mem.widen_mem {A : Iv} {x y : ℝ} {e : ℤ} (hx : A.Mem x) (hxy : |y - x| ≤ (e : ℝ) / (D : ℝ)) :
    (A.widen e).Mem y := by
  rw [abs_le] at hxy
  simp only [Iv.Mem, Iv.widen, Int.cast_sub, Int.cast_add, sub_div, add_div]
  exact ⟨by linarith [hx.1, hxy.1], by linarith [hx.2, hxy.2]⟩

lemma Iv.Mem.divNat_mem {A : Iv} {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : A.Mem x) :
    (A.divNat n).Mem (x / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold Iv.Mem Iv.divNat; dsimp only
  constructor
  · have h1 := floorDiv_le_div A.lo hn
    have h2 : ((floorDiv A.lo n : ℤ) : ℝ) / (D : ℝ) ≤ ((A.lo : ℝ) / (n : ℝ)) / (D : ℝ) :=
      div_le_div_of_nonneg_right h1 D_pos.le
    have h3 : ((A.lo : ℝ) / (n : ℝ)) / (D : ℝ) = ((A.lo : ℝ) / (D : ℝ)) / (n : ℝ) := by ring
    linarith [div_le_div_of_nonneg_right hx.1 hnR.le]
  · have h1 := div_le_ceilDiv A.hi hn
    have h2 : ((A.hi : ℝ) / (n : ℝ)) / (D : ℝ) ≤ ((ceilDiv A.hi n : ℤ) : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_right h1 D_pos.le
    have h3 : ((A.hi : ℝ) / (n : ℝ)) / (D : ℝ) = ((A.hi : ℝ) / (D : ℝ)) / (n : ℝ) := by ring
    linarith [div_le_div_of_nonneg_right hx.2 hnR.le]

lemma Iv.Mem.mulInt_mem {A : Iv} {x : ℝ} (hx : A.Mem x) (k : ℤ) :
    (A.mulInt k).Mem ((k : ℝ) * x) := by
  unfold Iv.mulInt
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [Iv.Mem, Int.cast_mul, mul_div_right_comm]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    simp only [Iv.Mem, Int.cast_mul, mul_div_right_comm]
    exact ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩

lemma prod_between_corners {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b)
    (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  constructor
  · by_cases hy : 0 ≤ y
    · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy
      by_cases ha : 0 ≤ a
      · exact le_trans (min_le_of_left_le (min_le_left _ _)) (le_trans (mul_le_mul_of_nonneg_left hy1 ha) h1)
      · exact le_trans (min_le_of_left_le (min_le_right _ _)) (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha)) h1)
    · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy)
      by_cases hb : 0 ≤ b
      · exact le_trans (min_le_of_right_le (min_le_left _ _)) (le_trans (mul_le_mul_of_nonneg_left hy1 hb) h1)
      · exact le_trans (min_le_of_right_le (min_le_right _ _)) (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hb)) h1)
  · by_cases hy : 0 ≤ y
    · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx2 hy
      by_cases hb : 0 ≤ b
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hy2 hb) (le_max_of_le_right (le_max_right _ _)))
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hb)) (le_max_of_le_right (le_max_left _ _)))
    · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy)
      by_cases ha : 0 ≤ a
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hy2 ha) (le_max_of_le_left (le_max_right _ _)))
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha)) (le_max_of_le_left (le_max_left _ _)))

lemma Iv.Mem.mul_mem {A B : Iv} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (A.mul B).Mem (x * y) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hD2 : (0 : ℝ) < (D : ℝ) * (D : ℝ) := mul_pos hD hD
  have hbc := prod_between_corners hx.1 hx.2 hy.1 hy.2
  have hDnat : 0 < D := by norm_num [D]
  have hmin_div : ∀ u v : ℝ, min u v / ((D : ℝ) * (D : ℝ)) =
      min (u / ((D : ℝ) * (D : ℝ))) (v / ((D : ℝ) * (D : ℝ))) := fun u v => by
    rcases le_total u v with h | h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hD2.le)]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hD2.le)]
  have hmax_div : ∀ u v : ℝ, max u v / ((D : ℝ) * (D : ℝ)) =
      max (u / ((D : ℝ) * (D : ℝ))) (v / ((D : ℝ) * (D : ℝ))) := fun u v => by
    rcases le_total u v with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hD2.le)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hD2.le)]
  constructor
  · have hfl := floorDiv_le_div (min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))) hDnat
    have hdiv := div_le_div_of_nonneg_right hfl hD.le
    have hcast : ((min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi)) : ℤ) : ℝ) / (D : ℝ) / (D : ℝ) =
        min (min (((A.lo : ℝ) / (D : ℝ)) * ((B.lo : ℝ) / (D : ℝ))) (((A.lo : ℝ) / (D : ℝ)) * ((B.hi : ℝ) / (D : ℝ))))
            (min (((A.hi : ℝ) / (D : ℝ)) * ((B.lo : ℝ) / (D : ℝ))) (((A.hi : ℝ) / (D : ℝ)) * ((B.hi : ℝ) / (D : ℝ)))) := by
      simp only [Int.cast_min, Int.cast_mul]
      rw [div_div, hmin_div, hmin_div, hmin_div]
      simp only [mul_div_mul_comm]
    unfold Iv.mul; dsimp only; linarith [hbc.1]
  · have hcl := div_le_ceilDiv (max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))) hDnat
    have hdiv := div_le_div_of_nonneg_right hcl hD.le
    have hcast : ((max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi)) : ℤ) : ℝ) / (D : ℝ) / (D : ℝ) =
        max (max (((A.lo : ℝ) / (D : ℝ)) * ((B.lo : ℝ) / (D : ℝ))) (((A.lo : ℝ) / (D : ℝ)) * ((B.hi : ℝ) / (D : ℝ))))
            (max (((A.hi : ℝ) / (D : ℝ)) * ((B.lo : ℝ) / (D : ℝ))) (((A.hi : ℝ) / (D : ℝ)) * ((B.hi : ℝ) / (D : ℝ)))) := by
      simp only [Int.cast_max, Int.cast_mul]
      rw [div_div, hmax_div, hmax_div, hmax_div]
      simp only [mul_div_mul_comm]
    unfold Iv.mul; dsimp only; linarith [hbc.2]

lemma Iv.Mem.invPos_mem {A : Iv} {x : ℝ} (hpos : 0 < A.lo) (hx : A.Mem x) :
    (A.invPos).Mem (x⁻¹) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hloR : (0 : ℝ) < (A.lo : ℝ) := by exact_mod_cast hpos
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hloR hD) hx.1
  have hhi_pos : 0 < A.hi := by
    have : (A.lo : ℝ) / (D : ℝ) ≤ (A.hi : ℝ) / (D : ℝ) := le_trans hx.1 hx.2
    have : (A.lo : ℝ) ≤ (A.hi : ℝ) := by linarith [(div_le_div_iff_of_pos_right hD).mp this]
    have : A.lo ≤ A.hi := by exact_mod_cast this
    omega
  have hlo_nat : 0 < A.lo.toNat := by omega
  have hhi_nat : 0 < A.hi.toNat := by omega
  have hlo_cast : ((A.lo.toNat : ℕ) : ℝ) = (A.lo : ℝ) := by
    have : (A.lo.toNat : ℤ) = A.lo := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hhi_cast : ((A.hi.toNat : ℕ) : ℝ) = (A.hi : ℝ) := by
    have : (A.hi.toNat : ℤ) = A.hi := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hhiR : (0 : ℝ) < (A.hi : ℝ) := by exact_mod_cast hhi_pos
  unfold Iv.invPos
  constructor
  · have hfl := floorDiv_le_div ((D : ℤ) * (D : ℤ)) hhi_nat
    have hdiv := div_le_div_of_nonneg_right hfl hD.le
    rw [hhi_cast] at hdiv
    have h1 : (((D : ℤ) * (D : ℤ) : ℤ) : ℝ) / (A.hi : ℝ) / (D : ℝ) = ((A.hi : ℝ) / (D : ℝ))⁻¹ := by
      push_cast; field_simp [D_ne_zero, ne_of_gt hhiR]; norm_num
    have h2 : ((A.hi : ℝ) / (D : ℝ))⁻¹ ≤ x⁻¹ :=
      inv_anti₀ hx_pos hx.2
    linarith
  · have hcl := div_le_ceilDiv ((D : ℤ) * (D : ℤ)) hlo_nat
    have hdiv := div_le_div_of_nonneg_right hcl hD.le
    rw [hlo_cast] at hdiv
    have h1 : (((D : ℤ) * (D : ℤ) : ℤ) : ℝ) / (A.lo : ℝ) / (D : ℝ) = ((A.lo : ℝ) / (D : ℝ))⁻¹ := by
      push_cast; field_simp [D_ne_zero, ne_of_gt hloR]; norm_num
    have h2 : x⁻¹ ≤ ((A.lo : ℝ) / (D : ℝ))⁻¹ :=
      inv_anti₀ (div_pos hloR hD) hx.1
    linarith

def forceIv {α : Type} (x : Iv) (k : Iv → α) : α :=
  match x with
  | ⟨a, b⟩ => k ⟨a, b⟩

lemma forceIv_eq {α : Type} (x : Iv) (k : Iv → α) : forceIv x k = k x := by
  cases x; rfl

/-! ### Section 2: Certified Real `exp`, `log`, `invSqrt`, `cos`, `sin` at Scale `D = 2^24` -/

def realExpSmall7 (y : Iv) : Iv :=
  let a6 := Iv.one.add (y.divNat 7)
  let a5 := Iv.one.add ((y.mul a6).divNat 6)
  let a4 := Iv.one.add ((y.mul a5).divNat 5)
  let a3 := Iv.one.add ((y.mul a4).divNat 4)
  let a2 := Iv.one.add ((y.mul a3).divNat 3)
  let a1 := Iv.one.add ((y.mul a2).divNat 2)
  let a0 := Iv.one.add (y.mul a1)
  a0.widen 1

lemma realExpSmall7_mem {y : Iv} {x : ℝ} (hy : y.Mem x) (hx : |x| ≤ 1 / 4) :
    (realExpSmall7 y).Mem (Real.exp x) := by
  have hx1 : |x| ≤ 1 := by linarith
  have hb := Real.exp_bound hx1 (n := 8) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ) =
      1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x / 7) / 6) / 5) / 4) / 3) / 2) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num; ring
  have herr : |Real.exp x - (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x / 7) / 6) / 5) / 4) / 3) / 2))| ≤
      (1 : ℝ) / (D : ℝ) := by
    rw [← hsum]
    have hpow : |x| ^ 8 ≤ (1 / 4 : ℝ) ^ 8 := pow_le_pow_left₀ (abs_nonneg x) hx 8
    have hnum : (1 / 4 : ℝ) ^ 8 * ((Nat.succ 8 : ℝ) * ((Nat.factorial 8 : ℝ) * 8)⁻¹) ≤ (1 : ℝ) / (D : ℝ) := by
      norm_num [Nat.factorial, D]
    have hpos : (0 : ℝ) ≤ (Nat.succ 8 : ℝ) * ((Nat.factorial 8 : ℝ) * 8)⁻¹ := by positivity
    exact le_trans hb (le_trans (mul_le_mul_of_nonneg_right hpow hpos) hnum)
  unfold realExpSmall7
  have h6 := Iv.one_mem.add_mem (hy.divNat_mem (by norm_num : 0 < 7))
  have h5 := Iv.one_mem.add_mem ((hy.mul_mem h6).divNat_mem (by norm_num : 0 < 6))
  have h4 := Iv.one_mem.add_mem ((hy.mul_mem h5).divNat_mem (by norm_num : 0 < 5))
  have h3 := Iv.one_mem.add_mem ((hy.mul_mem h4).divNat_mem (by norm_num : 0 < 4))
  have h2 := Iv.one_mem.add_mem ((hy.mul_mem h3).divNat_mem (by norm_num : 0 < 3))
  have h1 := Iv.one_mem.add_mem ((hy.mul_mem h2).divNat_mem (by norm_num : 0 < 2))
  exact (Iv.one_mem.add_mem (hy.mul_mem h1)).widen_mem (by simpa using herr)

def realExpDiv16 (x : Iv) : Iv :=
  let r0 := realExpSmall7 (x.divNat 16)
  let r1 := r0.mul r0
  let r2 := r1.mul r1
  let r3 := r2.mul r2
  r3.mul r3

lemma realExpDiv16_mem {I : Iv} {x : ℝ} (hI : I.Mem x) (hx : |x| ≤ 4) :
    (realExpDiv16 I).Mem (Real.exp x) := by
  have hx16 : |x / 16| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
  have h0 := realExpSmall7_mem (hI.divNat_mem (by norm_num : 0 < 16)) hx16
  have h1 := h0.mul_mem h0
  have h2 := h1.mul_mem h1
  have h3 := h2.mul_mem h2
  have h4 := h3.mul_mem h3
  have hexp : Real.exp (x / 16) * Real.exp (x / 16) * (Real.exp (x / 16) * Real.exp (x / 16)) *
      (Real.exp (x / 16) * Real.exp (x / 16) * (Real.exp (x / 16) * Real.exp (x / 16))) *
      (Real.exp (x / 16) * Real.exp (x / 16) * (Real.exp (x / 16) * Real.exp (x / 16)) *
      (Real.exp (x / 16) * Real.exp (x / 16) * (Real.exp (x / 16) * Real.exp (x / 16)))) = Real.exp x := by
    simp only [← Real.exp_add]; congr 1; ring
  exact hexp ▸ h4

def logIv16 : ℕ → Iv
  | 1 => Iv.zero
  | 2 => ⟨11629040, 11629104⟩
  | 3 => ⟨18431616, 18431696⟩
  | 4 => ⟨23258128, 23258192⟩
  | 5 => ⟨27001856, 27001936⟩
  | 6 => ⟨30060704, 30060784⟩
  | 7 => ⟨32646928, 32646992⟩
  | 8 => ⟨34887200, 34887280⟩
  | 9 => ⟨36863264, 36863344⟩
  | 10 => ⟨38630928, 38631008⟩
  | 11 => ⟨40229968, 40230048⟩
  | 12 => ⟨41689792, 41689840⟩
  | 13 => ⟨43032672, 43032736⟩
  | 14 => ⟨44276000, 44276064⟩
  | 15 => ⟨45433504, 45433584⟩
  | 16 => ⟨46516288, 46516352⟩
  | _ => Iv.zero

def checkLogTable16 : Bool :=
  (List.range 15).all fun j =>
    let n := j + 2
    let L := logIv16 n
    let eLo := realExpDiv16 (Iv.pt L.lo)
    let eHi := realExpDiv16 (Iv.pt L.hi)
    decide (0 ≤ L.lo ∧ L.lo ≤ L.hi ∧ L.hi ≤ 4 * (D : ℤ) ∧
      eLo.hi ≤ (n : ℤ) * (D : ℤ) ∧ (n : ℤ) * (D : ℤ) ≤ eHi.lo)

lemma checkLogTable16_ok : checkLogTable16 = true := by decide +kernel

lemma logIv16_mem {n : ℕ} (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    (logIv16 n).Mem (Real.log (n : ℝ)) := by
  by_cases h1 : n = 1
  · subst h1; simpa [logIv16] using Iv.zero_mem
  have hj : n - 2 ∈ List.range 15 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp checkLogTable16_ok (n - 2) hj
  simp only [decide_eq_true_eq] at hall
  have hne : n - 2 + 2 = n := by omega
  rw [hne] at hall
  rcases hall with ⟨hlo_nn, hlohi, hhi4, heLo, heHi⟩
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hlo_abs : |((logIv16 n).lo : ℝ) / (D : ℝ)| ≤ 4 := by
    rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hlo_nn) hD.le), div_le_iff₀ hD]
    have hle : (logIv16 n).lo ≤ 4 * (D : ℤ) := le_trans hlohi hhi4
    have hcast : ((logIv16 n).lo : ℝ) ≤ ((4 * (D : ℤ) : ℤ) : ℝ) := by exact_mod_cast hle
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hcast; linarith
  have hhi_abs : |((logIv16 n).hi : ℝ) / (D : ℝ)| ≤ 4 := by
    rw [abs_of_nonneg (div_nonneg (by exact_mod_cast (le_trans hlo_nn hlohi)) hD.le), div_le_iff₀ hD]
    have hcast : ((logIv16 n).hi : ℝ) ≤ ((4 * (D : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi4
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hcast; linarith
  have h1 := (realExpDiv16_mem (Iv.pt_mem (logIv16 n).lo) hlo_abs).2
  have h2 := (realExpDiv16_mem (Iv.pt_mem (logIv16 n).hi) hhi_abs).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have heLoR : ((realExpDiv16 (Iv.pt (logIv16 n).lo)).hi : ℝ) / (D : ℝ) ≤ (n : ℝ) := by
    rw [div_le_iff₀ hD]
    have hcast : ((realExpDiv16 (Iv.pt (logIv16 n).lo)).hi : ℝ) ≤ (((n : ℤ) * (D : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast heLo
    simp only [Int.cast_mul, Int.cast_natCast] at hcast; linarith
  have heHiR : (n : ℝ) ≤ ((realExpDiv16 (Iv.pt (logIv16 n).hi)).lo : ℝ) / (D : ℝ) := by
    rw [le_div_iff₀ hD]
    have hcast : (((n : ℤ) * (D : ℤ) : ℤ) : ℝ) ≤ ((realExpDiv16 (Iv.pt (logIv16 n).hi)).lo : ℝ) := by
      exact_mod_cast heHi
    simp only [Int.cast_mul, Int.cast_natCast] at hcast; linarith
  constructor
  · rw [← Real.exp_le_exp, Real.exp_log hn_pos]; linarith
  · rw [← Real.exp_le_exp, Real.exp_log hn_pos]; linarith

def invSqrtIv16 : ℕ → Iv
  | 1 => ⟨16777216, 16777216⟩
  | 2 => ⟨11863283, 11863284⟩
  | 3 => ⟨9686330, 9686331⟩
  | 4 => ⟨8388608, 8388608⟩
  | 5 => ⟨7502999, 7503000⟩
  | 6 => ⟨6849269, 6849270⟩
  | 7 => ⟨6341191, 6341192⟩
  | 8 => ⟨5931641, 5931642⟩
  | 9 => ⟨5592405, 5592406⟩
  | 10 => ⟨5305421, 5305422⟩
  | 11 => ⟨5058520, 5058521⟩
  | 12 => ⟨4843165, 4843166⟩
  | 13 => ⟨4653162, 4653163⟩
  | 14 => ⟨4483899, 4483900⟩
  | 15 => ⟨4331858, 4331859⟩
  | 16 => ⟨4194304, 4194304⟩
  | _ => Iv.zero

def checkInvSqrt16 : Bool :=
  (List.range 16).all fun j =>
    let n := j + 1
    let I := invSqrtIv16 n
    decide (0 ≤ I.lo ∧ I.lo ≤ I.hi ∧
      (n : ℤ) * I.lo * I.lo ≤ (D : ℤ) * (D : ℤ) ∧
      (D : ℤ) * (D : ℤ) ≤ (n : ℤ) * I.hi * I.hi)

lemma checkInvSqrt16_ok : checkInvSqrt16 = true := by decide +kernel

lemma invSqrtIv16_mem {n : ℕ} (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    (invSqrtIv16 n).Mem ((Real.sqrt (n : ℝ))⁻¹) := by
  have hj : n - 1 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp checkInvSqrt16_ok (n - 1) hj
  simp only [decide_eq_true_eq] at hall
  have hne : n - 1 + 1 = n := by omega
  rw [hne] at hall
  rcases hall with ⟨hlo_nn, hlohi, hsq1, hsq2⟩
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_inv_sq : ((Real.sqrt (n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hn_pos.le]
  have hloR : (0 : ℝ) ≤ ((invSqrtIv16 n).lo : ℝ) / (D : ℝ) :=
    div_nonneg (by exact_mod_cast hlo_nn) hD.le
  have hhiR : (0 : ℝ) ≤ ((invSqrtIv16 n).hi : ℝ) / (D : ℝ) :=
    div_nonneg (by exact_mod_cast (le_trans hlo_nn hlohi)) hD.le
  have hsq1R : ((invSqrtIv16 n).lo : ℝ) / (D : ℝ) * (((invSqrtIv16 n).lo : ℝ) / (D : ℝ)) ≤ (n : ℝ)⁻¹ := by
    have h1 : (n : ℝ) * (((invSqrtIv16 n).lo : ℝ) * ((invSqrtIv16 n).lo : ℝ)) ≤ (D : ℝ) * (D : ℝ) := by
      have hcast : (((n : ℤ) * (invSqrtIv16 n).lo * (invSqrtIv16 n).lo : ℤ) : ℝ) ≤ (((D : ℤ) * (D : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hsq1
      simp only [Int.cast_mul, Int.cast_natCast] at hcast
      rw [mul_assoc] at hcast; exact hcast
    rw [← one_div, le_div_iff₀ hn_pos]
    calc ((invSqrtIv16 n).lo : ℝ) / (D : ℝ) * (((invSqrtIv16 n).lo : ℝ) / (D : ℝ)) * (n : ℝ)
        = (n : ℝ) * (((invSqrtIv16 n).lo : ℝ) * ((invSqrtIv16 n).lo : ℝ)) / ((D : ℝ) * (D : ℝ)) := by ring
      _ ≤ ((D : ℝ) * (D : ℝ)) / ((D : ℝ) * (D : ℝ)) := div_le_div_of_nonneg_right h1 (mul_pos hD hD).le
      _ = 1 := div_self (ne_of_gt (mul_pos hD hD))
  have hsq2R : (n : ℝ)⁻¹ ≤ ((invSqrtIv16 n).hi : ℝ) / (D : ℝ) * (((invSqrtIv16 n).hi : ℝ) / (D : ℝ)) := by
    have h1 : (D : ℝ) * (D : ℝ) ≤ (n : ℝ) * (((invSqrtIv16 n).hi : ℝ) * ((invSqrtIv16 n).hi : ℝ)) := by
      have hcast : (((D : ℤ) * (D : ℤ) : ℤ) : ℝ) ≤ (((n : ℤ) * (invSqrtIv16 n).hi * (invSqrtIv16 n).hi : ℤ) : ℝ) := by
        exact_mod_cast hsq2
      simp only [Int.cast_mul, Int.cast_natCast] at hcast
      rw [mul_assoc] at hcast; exact hcast
    rw [inv_le_iff_one_le_mul₀ hn_pos]
    calc (1 : ℝ) = ((D : ℝ) * (D : ℝ)) / ((D : ℝ) * (D : ℝ)) := (div_self (ne_of_gt (mul_pos hD hD))).symm
      _ ≤ (n : ℝ) * (((invSqrtIv16 n).hi : ℝ) * ((invSqrtIv16 n).hi : ℝ)) / ((D : ℝ) * (D : ℝ)) :=
          div_le_div_of_nonneg_right h1 (mul_pos hD hD).le
      _ = ((invSqrtIv16 n).hi : ℝ) / (D : ℝ) * (((invSqrtIv16 n).hi : ℝ) / (D : ℝ)) * (n : ℝ) := by ring
  constructor
  · nlinarith [hsq_inv_sq, inv_pos.mpr hsq_pos]
  · nlinarith [hsq_inv_sq, inv_pos.mpr hsq_pos]

def twoPiIv : Iv := ⟨105414357, 105414358⟩

lemma twoPiIv_mem : twoPiIv.Mem (2 * Real.pi) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  constructor <;> (unfold twoPiIv; norm_num [D]; linarith)

def cosSinSmall7 (x : Iv) : Iv × Iv :=
  let x2 := x.mul x
  let x4 := x2.mul x2
  let x6 := x4.mul x2
  let c := (((Iv.one.sub (x2.divNat 2)).add (x4.divNat 24)).sub (x6.divNat 720)).widen 1
  let s := (x.mul (((Iv.one.sub (x2.divNat 6)).add (x4.divNat 120)).sub (x6.divNat 5040))).widen 1
  (c, s)

lemma cosSinSmall7_mem {I : Iv} {x : ℝ} (hI : I.Mem x) (hx : |x| ≤ 1 / 4) :
    (cosSinSmall7 I).1.Mem (Real.cos x) ∧ (cosSinSmall7 I).2.Mem (Real.sin x) := by
  set z : ℂ := (x : ℂ) * Complex.I
  have hzn : ‖z‖ = |x| := by
    simp [z, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
  have hz1 : ‖z‖ ≤ 1 := by rw [hzn]; linarith
  have hb := Complex.exp_bound hz1 (n := 8) (by norm_num)
  have hpow : ‖z‖ ^ 8 ≤ (1 / 4 : ℝ) ^ 8 := by
    rw [hzn]; exact pow_le_pow_left₀ (abs_nonneg x) hx 8
  have hnum : (1 / 4 : ℝ) ^ 8 * ((Nat.succ 8 : ℝ) * ((Nat.factorial 8 : ℝ) * 8)⁻¹) ≤ (1 : ℝ) / (D : ℝ) := by
    norm_num [Nat.factorial, D]
  have hpos : (0 : ℝ) ≤ (Nat.succ 8 : ℝ) * ((Nat.factorial 8 : ℝ) * 8)⁻¹ := by positivity
  have htot : ‖Complex.exp z - ∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ)‖ ≤ (1 : ℝ) / (D : ℝ) :=
    le_trans hb (le_trans (mul_le_mul_of_nonneg_right hpow hpos) hnum)
  have hexp_eq : Complex.exp z = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    dsimp only [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_re : (Complex.exp z).re = Real.cos x := by
    rw [hexp_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have hexp_im : (Complex.exp z).im = Real.sin x := by
    rw [hexp_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring
  have hsum_val : ∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ) =
      ((1 - x * x / 2 + (x * x) * (x * x) / 24 - (x * x) * (x * x) * (x * x) / 720 : ℝ) : ℂ) +
      ((x * (1 - x * x / 6 + (x * x) * (x * x) / 120 - (x * x) * (x * x) * (x * x) / 5040) : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, z, pow_succ, pow_zero]
    apply Complex.ext <;> (simp; ring)
  have hre_err : |Real.cos x - (1 - x * x / 2 + (x * x) * (x * x) / 24 - (x * x) * (x * x) * (x * x) / 720)| ≤
      (1 : ℝ) / (D : ℝ) := by
    have h1 := le_trans (Complex.abs_re_le_norm (Complex.exp z - ∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ))) htot
    rw [Complex.sub_re, hexp_re, hsum_val] at h1
    simpa using h1
  have him_err : |Real.sin x - x * (1 - x * x / 6 + (x * x) * (x * x) / 120 - (x * x) * (x * x) * (x * x) / 5040)| ≤
      (1 : ℝ) / (D : ℝ) := by
    have h1 := le_trans (Complex.abs_im_le_norm (Complex.exp z - ∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ))) htot
    rw [Complex.sub_im, hexp_im, hsum_val] at h1
    simpa using h1
  have hx2 := hI.mul_mem hI
  have hx4 := hx2.mul_mem hx2
  have hx6 := hx4.mul_mem hx2
  have hc_poly := ((Iv.one_mem.sub_mem (hx2.divNat_mem (by norm_num : 0 < 2))).add_mem
    (hx4.divNat_mem (by norm_num : 0 < 24))).sub_mem (hx6.divNat_mem (by norm_num : 0 < 720))
  have hs_poly := hI.mul_mem (((Iv.one_mem.sub_mem (hx2.divNat_mem (by norm_num : 0 < 6))).add_mem
    (hx4.divNat_mem (by norm_num : 0 < 120))).sub_mem (hx6.divNat_mem (by norm_num : 0 < 5040)))
  unfold cosSinSmall7
  exact ⟨hc_poly.widen_mem (by simpa using hre_err), hs_poly.widen_mem (by simpa using him_err)⟩

def doubleCS (cs : Iv × Iv) : Iv × Iv :=
  forceIv cs.1 fun c =>
  forceIv cs.2 fun s =>
  ((c.mul c).sub (s.mul s), (c.mul s).mulInt 2)

lemma doubleCS_mem {cs : Iv × Iv} {θ : ℝ} (h : cs.1.Mem (Real.cos θ) ∧ cs.2.Mem (Real.sin θ)) :
    (doubleCS cs).1.Mem (Real.cos (2 * θ)) ∧ (doubleCS cs).2.Mem (Real.sin (2 * θ)) := by
  unfold doubleCS
  simp only [forceIv_eq]
  have hc : Real.cos (2 * θ) = Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ := by
    rw [two_mul, Real.cos_add]
  have hs : Real.sin (2 * θ) = (2 : ℤ) * (Real.cos θ * Real.sin θ) := by
    rw [two_mul, Real.sin_add]; push_cast; ring
  exact ⟨hc ▸ (h.1.mul_mem h.1).sub_mem (h.2.mul_mem h.2),
         hs ▸ (h.1.mul_mem h.2).mulInt_mem 2⟩

def redK (theta : Iv) : ℤ :=
  (theta.lo + theta.hi + twoPiIv.lo) / (2 * twoPiIv.lo)

def redTheta (theta : Iv) : Iv :=
  theta.sub (twoPiIv.mulInt (redK theta))

def cosSin16 (theta : Iv) : Iv × Iv :=
  let r := redTheta theta
  let cs0 := cosSinSmall7 (r.divNat 16)
  doubleCS (doubleCS (doubleCS (doubleCS cs0)))

lemma cosSin16_mem {theta : Iv} {x : ℝ} (hx : theta.Mem x)
    (hlo : -4 * (D : ℤ) ≤ (redTheta theta).lo) (hhi : (redTheta theta).hi ≤ 4 * (D : ℤ)) :
    (cosSin16 theta).1.Mem (Real.cos x) ∧ (cosSin16 theta).2.Mem (Real.sin x) := by
  set k := redK theta
  set r := x - (k : ℝ) * (2 * Real.pi)
  have hr_mem : (redTheta theta).Mem r :=
    hx.sub_mem (twoPiIv_mem.mulInt_mem k)
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hr_abs : |r| ≤ 4 := by
    rw [abs_le]
    have h1 : -(4 : ℝ) ≤ ((redTheta theta).lo : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hD]
      have hcast : ((-4 * (D : ℤ) : ℤ) : ℝ) ≤ ((redTheta theta).lo : ℝ) := by exact_mod_cast hlo
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast] at hcast; linarith
    have h2 : ((redTheta theta).hi : ℝ) / (D : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hD]
      have hcast : ((redTheta theta).hi : ℝ) ≤ ((4 * (D : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hcast; linarith
    exact ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
  have hr16_abs : |r / 16| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
  have h0 := cosSinSmall7_mem (hr_mem.divNat_mem (by norm_num : 0 < 16)) hr16_abs
  have h1 := doubleCS_mem h0
  have h2 := doubleCS_mem h1
  have h3 := doubleCS_mem h2
  have h4 := doubleCS_mem h3
  have heq : 2 * (2 * (2 * (2 * (r / ((16 : ℕ) : ℝ))))) = r := by push_cast; ring
  rw [heq] at h4
  have hcos : Real.cos r = Real.cos x := Real.cos_sub_int_mul_two_pi x k
  have hsin : Real.sin r = Real.sin x := Real.sin_sub_int_mul_two_pi x k
  rw [hcos, hsin] at h4
  exact h4

/-! ### Section 3: 4th-Order Euler–Maclaurin Analytic Continuation of `riemannZeta` ($N = 16$) -/

noncomputable def p1 (u : ℝ) : ℝ := u - 1 / 2
noncomputable def p2 (u : ℝ) : ℝ := (u ^ 2 - u + 1 / 6) / 2
noncomputable def p3 (u : ℝ) : ℝ := (u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u) / 6
noncomputable def p4 (u : ℝ) : ℝ := (u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30) / 24

noncomputable def P4 (x : ℝ) : ℝ := p4 (x - (⌊x⌋ : ℝ))

lemma abs_P4_le (x : ℝ) : |P4 x| ≤ 1 / 720 := by
  unfold P4 p4
  set u : ℝ := x - (⌊x⌋ : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le x)
  have hu1 : u ≤ 1 := by linarith [Int.lt_floor_add_one x]
  have hprod : 0 ≤ u * (1 - u) ∧ u * (1 - u) ≤ 1 / 4 := by
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (u - 1 / 2)]
  have hsq : u ^ 4 - 2 * u ^ 3 + u ^ 2 = (u * (1 - u)) ^ 2 := by ring
  rw [hsq, abs_le]
  constructor <;> nlinarith [hprod.1, hprod.2]

lemma hasDerivAt_ofReal_cpow_const (z : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
  have h1 : HasDerivAt (fun w : ℂ => w ^ z) (z * (x : ℂ) ^ (z - 1)) (x : ℂ) := by
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id (x : ℂ)).cpow_const (c := z) (Or.inl (by simp [hx]))
  exact h1.comp_ofReal

lemma ibp4_unit_step (s : ℂ) (hs1 : s ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℂ) ^ (-s) + ((k + 1 : ℕ) : ℂ) ^ (-s)) / 2 -
      (((k + 1 : ℕ) : ℂ) ^ (1 - s) - (k : ℂ) ^ (1 - s)) / (1 - s) =
    ((-s) * ((k + 1 : ℕ) : ℂ) ^ (-s - 1) - (-s) * (k : ℂ) ^ (-s - 1)) / 12 -
    ((-s * (s + 1) * (s + 2)) * ((k + 1 : ℕ) : ℂ) ^ (-s - 3) -
      (-s * (s + 1) * (s + 2)) * (k : ℂ) ^ (-s - 3)) / 720 -
    (s * (s + 1) * (s + 2) * (s + 3)) *
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-s - 4) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hk_pos : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), 0 < x := by
    intro x hx; rw [Set.uIcc_of_le hle] at hx
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [hx.1]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hp1_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (p1 (t - (k : ℝ)) : ℂ)) (1 : ℂ) x := by
    intro x
    have hr : HasDerivAt (fun t : ℝ => p1 (t - (k : ℝ))) 1 x := by
      unfold p1
      simpa using ((hasDerivAt_id x).sub_const (k : ℝ)).sub_const (1 / 2 : ℝ)
    simpa using hr.ofReal_comp
  have hp2_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (p2 (t - (k : ℝ)) : ℂ)) (p1 (x - (k : ℝ)) : ℂ) x := by
    intro x
    have hr : HasDerivAt (fun t : ℝ => p2 (t - (k : ℝ))) (p1 (x - (k : ℝ))) x := by
      unfold p2 p1
      have hsub : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 x := by simpa using (hasDerivAt_id x).sub_const (k : ℝ)
      have hd := (((hsub.pow 2).fun_sub hsub).add_const (1 / 6 : ℝ)).div_const 2
      have heq : ((2 * (x - (k : ℝ)) ^ 1 * 1 - 1) / 2 : ℝ) = x - (k : ℝ) - 1 / 2 := by ring
      exact heq ▸ hd
    exact hr.ofReal_comp
  have hp3_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (p3 (t - (k : ℝ)) : ℂ)) (p2 (x - (k : ℝ)) : ℂ) x := by
    intro x
    have hr : HasDerivAt (fun t : ℝ => p3 (t - (k : ℝ))) (p2 (x - (k : ℝ))) x := by
      unfold p3 p2
      have hsub : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 x := by simpa using (hasDerivAt_id x).sub_const (k : ℝ)
      have hd := ((((hsub.pow 3).fun_sub ((hsub.pow 2).const_mul (3 / 2 : ℝ))).fun_add
        (hsub.const_mul (1 / 2 : ℝ)))).div_const 6
      have heq : ((3 * (x - (k : ℝ)) ^ 2 * 1 - 3 / 2 * (2 * (x - (k : ℝ)) ^ 1 * 1) + 1 / 2 * 1) / 6 : ℝ) =
          ((x - (k : ℝ)) ^ 2 - (x - (k : ℝ)) + 1 / 6) / 2 := by ring
      exact heq ▸ hd
    exact hr.ofReal_comp
  have hp4_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (p4 (t - (k : ℝ)) : ℂ)) (p3 (x - (k : ℝ)) : ℂ) x := by
    intro x
    have hr : HasDerivAt (fun t : ℝ => p4 (t - (k : ℝ))) (p3 (x - (k : ℝ))) x := by
      unfold p4 p3
      have hsub : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 x := by simpa using (hasDerivAt_id x).sub_const (k : ℝ)
      have hd := (((((hsub.pow 4).fun_sub ((hsub.pow 3).const_mul (2 : ℝ))).fun_add
        (hsub.pow 2)).sub_const (1 / 30 : ℝ))).div_const 24
      have heq : ((4 * (x - (k : ℝ)) ^ 3 * 1 - 2 * (3 * (x - (k : ℝ)) ^ 2 * 1) + 2 * (x - (k : ℝ)) ^ 1 * 1) / 24 : ℝ) =
          ((x - (k : ℝ)) ^ 3 - 3 / 2 * (x - (k : ℝ)) ^ 2 + 1 / 2 * (x - (k : ℝ))) / 6 := by ring
      exact heq ▸ hd
    exact hr.ofReal_comp
  have hcpow_cont : ∀ z : ℂ, ContinuousOn (fun t : ℝ => (t : ℂ) ^ z) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro z x hx
    exact (hasDerivAt_ofReal_cpow_const z (hk_pos x hx)).continuousAt.continuousWithinAt
  have hcpow_d : ∀ (z : ℂ), ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x :=
    fun z x hx => hasDerivAt_ofReal_cpow_const z (hk_pos x hx)
  have hint0 : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s) =
      (((k + 1 : ℕ) : ℂ) ^ (1 - s) - (k : ℂ) ^ (1 - s)) / (1 - s) := by
    have hd : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      intro x hx
      have h := (hcpow_d (1 - s) x hx).div_const (1 - s)
      have heq : (1 - s) * (x : ℂ) ^ (1 - s - 1) / (1 - s) = (x : ℂ) ^ (-s) := by
        rw [show (1 : ℂ) - s - 1 = -s by ring]; field_simp [h1s]
      exact heq ▸ h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcpow_cont (-s)).intervalIntegrable]
    simp only [Complex.ofReal_natCast]; ring
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hp1_d x) (hcpow_d (-s))
    (continuousOn_const.intervalIntegrable)
    ((continuousOn_const.mul (hcpow_cont (-s - 1))).intervalIntegrable)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hp2_d x) (hcpow_d (-s - 1))
    (ContinuousOn.intervalIntegrable (fun x _ => (hp1_d x).continuousAt.continuousWithinAt))
    ((continuousOn_const.mul (hcpow_cont (-s - 1 - 1))).intervalIntegrable)
  have hibp3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hp3_d x) (hcpow_d (-s - 2))
    (ContinuousOn.intervalIntegrable (fun x _ => (hp2_d x).continuousAt.continuousWithinAt))
    ((continuousOn_const.mul (hcpow_cont (-s - 2 - 1))).intervalIntegrable)
  have hibp4 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hp4_d x) (hcpow_d (-s - 3))
    (ContinuousOn.intervalIntegrable (fun x _ => (hp3_d x).continuousAt.continuousWithinAt))
    ((continuousOn_const.mul (hcpow_cont (-s - 3 - 1))).intervalIntegrable)
  have h1c : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p1 (x - (k : ℝ)) : ℂ) * (-s * (x : ℂ) ^ (-s - 1)) =
      (-s) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p1 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have h2c : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p2 (x - (k : ℝ)) : ℂ) * ((-s - 1) * (x : ℂ) ^ (-s - 1 - 1)) =
      (-s - 1) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p2 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by rw [show -s - 1 - 1 = -s - 2 by ring]; ring
  have h3c : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p3 (x - (k : ℝ)) : ℂ) * ((-s - 2) * (x : ℂ) ^ (-s - 2 - 1)) =
      (-s - 2) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p3 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 3) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by rw [show -s - 2 - 1 = -s - 3 by ring]; ring
  have h4c : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p4 (x - (k : ℝ)) : ℂ) * ((-s - 3) * (x : ℂ) ^ (-s - 3 - 1)) =
      (-s - 3) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p4 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 4) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by rw [show -s - 3 - 1 = -s - 4 by ring]; ring
  have hp4_ae : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p4 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 4) =
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-s - 4) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne] with x hxne hxmem
    rw [Set.uIoc_of_le hle] at hxmem
    have hlt : x < ((k + 1 : ℕ) : ℝ) := lt_of_le_of_ne hxmem.2 hxne
    have hfl : ⌊x⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith [hxmem.1], by push_cast at hlt ⊢; linarith⟩
    simp only [P4, hfl, Int.cast_natCast]
  have hdiff1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  have hdiff0 : (k : ℝ) - (k : ℝ) = 0 := sub_self _
  simp only [one_mul, hint0, h1c, h2c, h3c, h4c, hp4_ae, hdiff1, hdiff0, Complex.ofReal_natCast] at hibp1 hibp2 hibp3 hibp4
  have hp1_1 : (p1 1 : ℂ) = 1 / 2 := by unfold p1; push_cast; norm_num
  have hp1_0 : (p1 0 : ℂ) = -1 / 2 := by unfold p1; push_cast; norm_num
  have hp2_1 : (p2 1 : ℂ) = 1 / 12 := by unfold p2; push_cast; norm_num
  have hp2_0 : (p2 0 : ℂ) = 1 / 12 := by unfold p2; push_cast; norm_num
  have hp3_1 : (p3 1 : ℂ) = 0 := by unfold p3; push_cast; norm_num
  have hp3_0 : (p3 0 : ℂ) = 0 := by unfold p3; push_cast; norm_num
  have hp4_1 : (p4 1 : ℂ) = -1 / 720 := by unfold p4; push_cast; norm_num
  have hp4_0 : (p4 0 : ℂ) = -1 / 720 := by unfold p4; push_cast; norm_num
  rw [hp1_1, hp1_0] at hibp1
  rw [hp2_1, hp2_0] at hibp2
  rw [hp3_1, hp3_0] at hibp3
  rw [hp4_1, hp4_0] at hibp4
  linear_combination -hibp1 + (-s) * hibp2 - (-s) * (-s - 1) * hibp3 + (-s) * (-s - 1) * (-s - 2) * hibp4

noncomputable def zetaMain16 (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc (1 : ℕ) 15, (n : ℂ) ^ (-s)) +
  (16 : ℂ) ^ (-s) / 2 +
  (16 : ℂ) ^ (1 - s) / (s - 1) +
  (s / 12) * (16 : ℂ) ^ (-s - 1) -
  (s * (s + 1) * (s + 2) / 720) * (16 : ℂ) ^ (-s - 3)

noncomputable def zetaRem16 (s : ℂ) : ℂ :=
  -(s * (s + 1) * (s + 2) * (s + 3)) *
    ∫ x in Set.Ioi (16 : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-s - 4)

noncomputable def zetaEM16 (s : ℂ) : ℂ := zetaMain16 s + zetaRem16 s

lemma measurable_P4 : Measurable P4 := by
  unfold P4 p4
  have hfl : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    Monotone.measurable (fun _ _ h => Int.cast_le.mpr (Int.floor_mono h))
  have hu : Measurable (fun x : ℝ => x - (⌊x⌋ : ℝ)) := measurable_id.sub hfl
  exact ((((hu.pow_const 4).sub ((hu.pow_const 3).const_mul 2)).add (hu.pow_const 2)).sub_const (1 / 30)).div_const 24

lemma integrableOn_P4_cpow {s : ℂ} (hs : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun x : ℝ => (P4 x : ℂ) * (x : ℂ) ^ (-s - 4)) (Set.Ioi (16 : ℝ)) MeasureTheory.volume := by
  have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-4 : ℝ)) (Set.Ioi (16 : ℝ)) MeasureTheory.volume :=
    (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 16)).mpr (by norm_num)
  refine hdom.mono' ?_ ?_
  · have hP : Measurable (fun x : ℝ => (P4 x : ℂ)) := Complex.continuous_ofReal.measurable.comp measurable_P4
    have hpow : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 4))
        (MeasureTheory.volume.restrict (Set.Ioi (16 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      have hx_pos : 0 < x := lt_trans (by norm_num) hx
      exact (hasDerivAt_ofReal_cpow_const (-s - 4) hx_pos).continuousAt.continuousWithinAt
    exact hP.aestronglyMeasurable.mul hpow
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := by linarith [Set.mem_Ioi.mp hx]
    have hx_pos : 0 < x := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (-s - 4).re ≤ -4 := by simp; linarith
    have hpow_le : x ^ (-s - 4).re ≤ x ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hre
    have hP_le : |P4 x| ≤ 1 := le_trans (abs_P4_le x) (by norm_num)
    calc |P4 x| * x ^ (-s - 4).re ≤ 1 * x ^ (-4 : ℝ) :=
          mul_le_mul hP_le hpow_le (Real.rpow_nonneg hx_pos.le _) zero_le_one
      _ = x ^ (-4 : ℝ) := one_mul _

lemma zetaEM16_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = zetaEM16 s := by
  have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  have hsum_shift : ∑' n : ℕ, 1 / (n : ℂ) ^ s = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    have hsumm := Complex.summable_one_div_nat_cpow.mpr hs
    rw [← hsumm.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp only [Nat.cast_zero, Complex.zero_cpow hs0, div_zero, zero_add]
    congr 1; ext n; rw [one_div, ← Complex.cpow_neg]
  rw [hsum_shift]
  have hsumm : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective (add_left_injective 1)
    exact h.congr fun n => by simp [one_div, Complex.cpow_neg]
  have htel : ∀ M : ℕ, 16 ≤ M →
      (∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) =
        zetaMain16 s -
        ((M : ℂ) ^ (1 - s) / (s - 1) - (M : ℂ) ^ (-s) / 2 +
          (s / 12) * (M : ℂ) ^ (-s - 1) - (s * (s + 1) * (s + 2) / 720) * (M : ℂ) ^ (-s - 3)) -
        (s * (s + 1) * (s + 2) * (s + 3)) *
          ∫ x in (16 : ℝ)..(M : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-s - 4) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have h16 : ∑ n ∈ Finset.range 16, ((n + 1 : ℕ) : ℂ) ^ (-s) =
          (∑ n ∈ Finset.Icc (1 : ℕ) 15, (n : ℂ) ^ (-s)) + (16 : ℂ) ^ (-s) := by
        rw [Finset.sum_range_succ]
        congr 1
      rw [h16, zetaMain16]
      simp only [Nat.cast_ofNat, intervalIntegral.integral_same, mul_zero, sub_zero]
      ring
    | succ m hm ih =>
      rw [Finset.sum_range_succ, ih]
      have hint_split : ∫ x in (16 : ℝ)..((m + 1 : ℕ) : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-s - 4) =
          (∫ x in (16 : ℝ)..(m : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-s - 4)) +
          (∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-s - 4)) := by
        have hint_all := integrableOn_P4_cpow (by linarith : 0 < s.re)
        have h1 : IntervalIntegrable (fun x : ℝ => (P4 x : ℂ) * (x : ℂ) ^ (-s - 4)) MeasureTheory.volume 16 (m : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hm)]
          exact hint_all.mono_set (fun x hx => hx.1)
        have h2 : IntervalIntegrable (fun x : ℝ => (P4 x : ℂ) * (x : ℂ) ^ (-s - 4)) MeasureTheory.volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)]
          exact hint_all.mono_set (fun x hx => lt_of_le_of_lt (by exact_mod_cast hm) hx.1)
        exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
      rw [hint_split]
      have hstep := ibp4_unit_step s hs1 (by omega : 1 ≤ m)
      have hdiv : ∀ a : ℂ, a / (1 - s) = -(a / (s - 1)) := fun a => by
        rw [show (1 : ℂ) - s = -(s - 1) by ring, div_neg]
      rw [hdiv] at hstep
      linear_combination hstep
  have hpow_lim : ∀ a : ℂ, a.re < 0 → Filter.Tendsto (fun M : ℕ => (M : ℂ) ^ a) Filter.atTop (nhds 0) := by
    intro a ha
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ a.re) Filter.atTop (nhds 0) := by
      have ht := tendsto_rpow_neg_atTop (by linarith : 0 < -a.re)
      simp only [neg_neg] at ht
      exact ht.comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    exact (Complex.norm_natCast_cpow_of_pos (by omega : 0 < M) a).symm
  have hbnd_tend : Filter.Tendsto (fun M : ℕ =>
      (M : ℂ) ^ (1 - s) / (s - 1) - (M : ℂ) ^ (-s) / 2 +
      (s / 12) * (M : ℂ) ^ (-s - 1) - (s * (s + 1) * (s + 2) / 720) * (M : ℂ) ^ (-s - 3))
      Filter.atTop (nhds 0) := by
    have h1 := (hpow_lim (1 - s) (by simp; linarith)).div_const (s - 1)
    have h2 := (hpow_lim (-s) (by simp; linarith)).div_const 2
    have h3 := (hpow_lim (-s - 1) (by simp; linarith)).const_mul (s / 12)
    have h4 := (hpow_lim (-s - 3) (by simp; linarith)).const_mul (s * (s + 1) * (s + 2) / 720)
    have h := ((h1.sub h2).add h3).sub h4
    simpa using h
  have hint_tend : Filter.Tendsto (fun M : ℕ =>
      ∫ x in (16 : ℝ)..(M : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-s - 4))
      Filter.atTop (nhds (∫ x in Set.Ioi (16 : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-s - 4))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (16 : ℝ)
      (integrableOn_P4_cpow (by linarith)) tendsto_natCast_atTop_atTop
  have hrhs_tend : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s))
      Filter.atTop (nhds (zetaEM16 s)) := by
    have h1 := ((tendsto_const_nhds (x := zetaMain16 s)).sub hbnd_tend).sub
      (hint_tend.const_mul (s * (s + 1) * (s + 2) * (s + 3)))
    have h2 : zetaMain16 s - 0 - s * (s + 1) * (s + 2) * (s + 3) *
        ∫ x in Set.Ioi (16 : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-s - 4) = zetaEM16 s := by
      unfold zetaEM16 zetaRem16; ring
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 16] with M hM
    exact (htel M hM).symm
  exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hrhs_tend

lemma hasDerivAt_zetaRem16_int {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z : ℂ => ∫ x in Set.Ioi (16 : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-z - 4))
      (∫ x in Set.Ioi (16 : ℝ), (P4 x : ℂ) * ((x : ℂ) ^ (-s - 4) * (-(Real.log x : ℂ)))) s := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (16 : ℝ))
  let F : ℂ → ℝ → ℂ := fun z x => (P4 x : ℂ) * (x : ℂ) ^ (-z - 4)
  let F' : ℂ → ℝ → ℂ := fun z x => (P4 x : ℂ) * ((x : ℂ) ^ (-z - 4) * (-(Real.log x : ℂ)))
  let bound : ℝ → ℝ := fun x => x ^ (-3 : ℝ)
  have hε : 0 < s.re / 2 := by linarith
  have hball_mem : Metric.ball s (s.re / 2) ∈ nhds s := Metric.ball_mem_nhds s hε
  have hball_re : ∀ z ∈ Metric.ball s (s.re / 2), 0 < z.re := by
    intro z hz
    have h1 : |z.re - s.re| ≤ ‖z - s‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - s)
    have h2 : ‖z - s‖ < s.re / 2 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
    linarith [(abs_le.mp (le_trans h1 h2.le)).1]
  have hF_meas : ∀ᶠ z in nhds s, MeasureTheory.AEStronglyMeasurable (F z) μ := by
    filter_upwards [hball_mem] with z hz
    exact (integrableOn_P4_cpow (hball_re z hz)).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F s) μ := integrableOn_P4_cpow hs
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' s) μ := by
    have hP : Measurable (fun x : ℝ => (P4 x : ℂ)) := Complex.continuous_ofReal.measurable.comp measurable_P4
    have hrest : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 4) * (-(Real.log x : ℂ))) μ := by
      refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      have hx_pos : 0 < x := lt_trans (by norm_num) hx
      have h1 := (hasDerivAt_ofReal_cpow_const (-s - 4) hx_pos).continuousAt
      have h2 := (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log (ne_of_gt hx_pos))).neg
      exact (h1.fun_mul h2).continuousWithinAt
    exact hP.aestronglyMeasurable.mul hrest
  have hbound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s (s.re / 2), ‖F' z x‖ ≤ bound x := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx z hz
    have hx1 : 1 ≤ x := by linarith [Set.mem_Ioi.mp hx]
    have hx_pos : 0 < x := by linarith
    have hz_pos : 0 < z.re := hball_re z hz
    simp only [F', bound, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, abs_of_nonneg (Real.log_nonneg hx1)]
    have hP_le : |P4 x| ≤ 1 := le_trans (abs_P4_le x) (by norm_num)
    have hre : (-z - 4).re ≤ -4 := by simp; linarith
    have hpow : x ^ (-z - 4).re ≤ x ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hre
    have hlog : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
    have hmul : x ^ (-4 : ℝ) * x = x ^ (-3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; norm_num
    calc |P4 x| * (x ^ (-z - 4).re * Real.log x)
        ≤ 1 * (x ^ (-4 : ℝ) * x) := by
          apply mul_le_mul hP_le
          · exact mul_le_mul hpow hlog (Real.log_nonneg hx1) (Real.rpow_nonneg hx_pos.le _)
          · exact mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.log_nonneg hx1)
          · norm_num
      _ = x ^ (-3 : ℝ) := by rw [one_mul, hmul]
  have hbound_int : MeasureTheory.Integrable bound μ :=
    (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 16)).mpr (by norm_num)
  have hdiff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s (s.re / 2), HasDerivAt (fun w => F w x) (F' z x) z := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx z _
    have hx_pos : 0 < x := lt_trans (by norm_num) hx
    have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx_pos)
    have hlogC : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx_pos.le).symm
    have hexp_eq : (fun w : ℂ => (x : ℂ) ^ (-w - 4)) = (fun w : ℂ => Complex.exp ((-w - 4) * (Real.log x : ℂ))) := by
      funext w; rw [Complex.cpow_def_of_ne_zero hx_ne, hlogC, mul_comm]
    have h1 : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w - 4)) ((x : ℂ) ^ (-z - 4) * (-(Real.log x : ℂ))) z := by
      rw [hexp_eq]
      have hd := (((hasDerivAt_id z).neg.sub_const 4).mul_const (Real.log x : ℂ)).cexp
      have heq : Complex.exp ((-z - 4) * (Real.log x : ℂ)) * (-1 * (Real.log x : ℂ)) =
          Complex.exp ((-z - 4) * (Real.log x : ℂ)) * (-(Real.log x : ℂ)) := by ring
      have hd2 := heq ▸ hd
      have hcp : Complex.exp ((-z - 4) * (Real.log x : ℂ)) = (x : ℂ) ^ (-z - 4) := by
        rw [Complex.cpow_def_of_ne_zero hx_ne, hlogC, mul_comm]
      rw [hcp] at hd2
      exact hd2
    exact h1.const_mul (P4 x : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_mem hF_meas hF_int hF'_meas hbound hbound_int hdiff).2

lemma differentiableOn_zetaEM16 :
    DifferentiableOn ℂ zetaEM16 {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  intro s ⟨hs1, hs_re⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold zetaEM16 zetaMain16 zetaRem16
  have hcp : ∀ (n : ℕ), 1 ≤ n → ∀ (a b : ℂ), DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (a * z + b)) s := by
    intro n hn a b
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hd := ((hasDerivAt_id s).const_mul a |>.add_const b).const_cpow (Or.inl hne)
    exact hd.differentiableAt
  have hsum : DifferentiableAt ℂ (fun z : ℂ => ∑ n ∈ Finset.Icc (1 : ℕ) 15, (n : ℂ) ^ (-z)) s := by
    apply DifferentiableAt.fun_sum
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have h := hcp n hn1 (-1) 0
    exact (by funext z; simp : (fun z : ℂ => (n : ℂ) ^ (-1 * z + 0)) = (fun z : ℂ => (n : ℂ) ^ (-z))) ▸ h
  have h16_0 : DifferentiableAt ℂ (fun z : ℂ => (16 : ℂ) ^ (-z) / 2) s := by
    have h := hcp 16 (by norm_num) (-1) 0
    have h' : DifferentiableAt ℂ (fun z : ℂ => (16 : ℂ) ^ (-z)) s :=
      (by funext z; simp : (fun z : ℂ => ((16 : ℕ) : ℂ) ^ (-1 * z + 0)) = (fun z : ℂ => (16 : ℂ) ^ (-z))) ▸ h
    exact h'.div_const 2
  have h16_1 : DifferentiableAt ℂ (fun z : ℂ => (16 : ℂ) ^ (1 - z) / (z - 1)) s := by
    have h := hcp 16 (by norm_num) (-1) 1
    have h' : DifferentiableAt ℂ (fun z : ℂ => (16 : ℂ) ^ (1 - z)) s :=
      (by funext z; simp [sub_eq_add_neg, add_comm] :
        (fun z : ℂ => ((16 : ℕ) : ℂ) ^ (-1 * z + 1)) = (fun z : ℂ => (16 : ℂ) ^ (1 - z))) ▸ h
    exact h'.div ((differentiableAt_id).sub (differentiableAt_const 1)) (sub_ne_zero.mpr hs1)
  have h16_2 : DifferentiableAt ℂ (fun z : ℂ => (z / 12) * (16 : ℂ) ^ (-z - 1)) s := by
    have h := hcp 16 (by norm_num) (-1) (-1)
    have h' : DifferentiableAt ℂ (fun z : ℂ => (16 : ℂ) ^ (-z - 1)) s :=
      (by funext z; simp [sub_eq_add_neg] :
        (fun z : ℂ => ((16 : ℕ) : ℂ) ^ (-1 * z + -1)) = (fun z : ℂ => (16 : ℂ) ^ (-z - 1))) ▸ h
    exact (differentiableAt_id.div_const 12).mul h'
  have h16_3 : DifferentiableAt ℂ (fun z : ℂ => (z * (z + 1) * (z + 2) / 720) * (16 : ℂ) ^ (-z - 3)) s := by
    have h := hcp 16 (by norm_num) (-1) (-3)
    have h' : DifferentiableAt ℂ (fun z : ℂ => (16 : ℂ) ^ (-z - 3)) s :=
      (by funext z; simp [sub_eq_add_neg] :
        (fun z : ℂ => ((16 : ℕ) : ℂ) ^ (-1 * z + -3)) = (fun z : ℂ => (16 : ℂ) ^ (-z - 3))) ▸ h
    have hp : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1) * (z + 2) / 720) s :=
      (((differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))).mul
        (differentiableAt_id.add (differentiableAt_const 2))).div_const 720)
    exact hp.mul h'
  have hrem : DifferentiableAt ℂ (fun z : ℂ => -(z * (z + 1) * (z + 2) * (z + 3)) *
      ∫ x in Set.Ioi (16 : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-z - 4)) s := by
    have hp : DifferentiableAt ℂ (fun z : ℂ => -(z * (z + 1) * (z + 2) * (z + 3))) s :=
      (((differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))).mul
        (differentiableAt_id.add (differentiableAt_const 2))).mul
        (differentiableAt_id.add (differentiableAt_const 3))).neg
    exact hp.mul (hasDerivAt_zetaRem16_int hs_re).differentiableAt
  exact ((((hsum.fun_add h16_0).fun_add h16_1).fun_add h16_2).fun_sub h16_3).fun_add hrem

lemma isPathConnected_halfPlaneSubOne : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine ⟨2, by norm_num, fun w hw => ?_⟩
  simp only [Set.mem_ofPred_eq] at hw
  by_cases him : w.im = 0
  · refine JoinedIn.trans (y := 1 + Complex.I) ?_ ?_
    · let f : ℝ → ℂ := fun t => (1 + Complex.I) * (t : ℂ) + 2 * (1 - (t : ℂ))
      have hf : Continuous f := by fun_prop
      refine JoinedIn.ofLine hf.continuousOn (by simp [f]) (by simp [f]) ?_
      rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_Icc] at ht
      refine ⟨?_, ?_⟩
      · intro h; have := congr_arg Complex.im h; simp [f] at this
        have hre := congr_arg Complex.re h; simp [f, this] at hre
      · simp [f]; linarith
    · let f : ℝ → ℂ := fun t => w * (t : ℂ) + (1 + Complex.I) * (1 - (t : ℂ))
      have hf : Continuous f := by fun_prop
      refine JoinedIn.ofLine hf.continuousOn (by simp [f]) (by simp [f]) ?_
      rintro _ ⟨t, ht, rfl⟩
      simp only [Set.mem_Icc] at ht
      refine ⟨?_, ?_⟩
      · intro h
        have h1 := congr_arg Complex.im h
        simp [f, him] at h1
        have ht1 : t = 1 := by linarith
        rw [ht1] at h; simp [f] at h; exact hw.1 h
      · simp [f]
        by_cases ht0 : t = 0
        · rw [ht0]; norm_num
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          nlinarith [hw.2, ht.2]
  · let f : ℝ → ℂ := fun t => w * (t : ℂ) + 2 * (1 - (t : ℂ))
    have hf : Continuous f := by fun_prop
    refine JoinedIn.ofLine hf.continuousOn (by simp [f]) (by simp [f]) ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_Icc] at ht
    refine ⟨?_, ?_⟩
    · intro h
      have h1 := congr_arg Complex.im h
      simp [f] at h1
      rcases h1 with him0 | ht0
      · exact him him0
      · rw [ht0] at h; simp [f] at h
    · simp [f]
      by_cases ht0 : t = 0
      · rw [ht0]; norm_num
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        nlinarith [hw.2, ht.2]

theorem riemannZeta_eq_zetaEM16 {s : ℂ} (hs_re : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = zetaEM16 s := by
  let U : Set ℂ := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have hU_open : IsOpen U :=
    isOpen_ne.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hf_diff : DifferentiableOn ℂ riemannZeta U :=
    fun z hz => (differentiableAt_riemannZeta hz.1).differentiableWithinAt
  have hf_an : AnalyticOnNhd ℂ riemannZeta U := hf_diff.analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ zetaEM16 U :=
    differentiableOn_zetaEM16.analyticOnNhd hU_open
  have hpre : IsPreconnected U := isPathConnected_halfPlaneSubOne.isConnected.isPreconnected
  have hev : riemannZeta =ᶠ[nhds (2 : ℂ)] zetaEM16 := by
    have hmem : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with z hz
    exact zetaEM16_eq_tsum hz
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hpre (by simp [U] : (2 : ℂ) ∈ U) hev ⟨hs1, hs_re⟩

lemma zetaRem16_norm_le {t : ℝ} (ht0 : 14 ≤ t) (ht1 : t ≤ 14.13) :
    ‖zetaRem16 (1 / 2 + (t : ℂ) * Complex.I)‖ ≤ 20000 / (D : ℝ) := by
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hn0 : ‖s‖ ≤ 1414 / 100 := by
    have hsq : ‖s‖ ^ 2 ≤ (1414 / 100 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, hs_re, hs_im]; nlinarith
    nlinarith [norm_nonneg s]
  have hn1 : ‖s + 1‖ ≤ 1421 / 100 := by
    have hsq : ‖s + 1‖ ^ 2 ≤ (1421 / 100 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [hs_re, hs_im]; nlinarith
    nlinarith [norm_nonneg (s + 1)]
  have hn2 : ‖s + 2‖ ≤ 1435 / 100 := by
    have hsq : ‖s + 2‖ ^ 2 ≤ (1435 / 100 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [hs_re, hs_im]; nlinarith
    nlinarith [norm_nonneg (s + 2)]
  have hn3 : ‖s + 3‖ ≤ 1456 / 100 := by
    have hsq : ‖s + 3‖ ^ 2 ≤ (1456 / 100 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [hs_re, hs_im]; nlinarith
    nlinarith [norm_nonneg (s + 3)]
  have hpoly : ‖s * (s + 1) * (s + 2) * (s + 3)‖ ≤ 42000 := by
    simp only [norm_mul]
    have h1 := mul_le_mul hn0 hn1 (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul h1 hn2 (norm_nonneg _) (by norm_num)
    have h3 := mul_le_mul h2 hn3 (norm_nonneg _) (by norm_num)
    linarith
  have hint_le : ‖∫ x in Set.Ioi (16 : ℝ), (P4 x : ℂ) * (x : ℂ) ^ (-s - 4)‖ ≤
      (1 / 720 : ℝ) * ∫ x in Set.Ioi (16 : ℝ), x ^ (-(9 / 2 : ℝ)) := by
    have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => (1 / 720 : ℝ) * x ^ (-(9 / 2 : ℝ)))
        (Set.Ioi (16 : ℝ)) MeasureTheory.volume :=
      ((integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 16)).mpr (by norm_num)).const_mul (1 / 720)
    have hpt : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi (16 : ℝ))),
        ‖(P4 x : ℂ) * (x : ℂ) ^ (-s - 4)‖ ≤ (1 / 720 : ℝ) * x ^ (-(9 / 2 : ℝ)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := lt_trans (by norm_num) hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre : (-s - 4).re = -(9 / 2 : ℝ) := by simp [hs_re]; norm_num
      rw [hre]
      exact mul_le_mul_of_nonneg_right (abs_P4_le x) (Real.rpow_nonneg hx_pos.le _)
    have hle := MeasureTheory.norm_integral_le_of_norm_le hdom hpt
    simpa only [MeasureTheory.integral_const_mul] using hle
  have hint_val : ∫ x in Set.Ioi (16 : ℝ), x ^ (-(9 / 2 : ℝ)) = 1 / 57344 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    have h16 : (16 : ℝ) ^ (-(9 / 2 : ℝ) + 1) = 1 / 16384 := by
      have h1 : (-(9 / 2 : ℝ) + 1) = -(7 / 2 : ℝ) := by norm_num
      rw [h1, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16)]
      have h2 : (16 : ℝ) ^ (7 / 2 : ℝ) = 16384 := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      rw [h2, one_div]
    rw [h16]; norm_num
  unfold zetaRem16
  rw [norm_mul, norm_neg]
  rw [hint_val] at hint_le
  have hprod := mul_le_mul hpoly hint_le (norm_nonneg _) (by norm_num)
  have hnum : (42000 : ℝ) * (1 / 720 * (1 / 57344)) ≤ 20000 / (D : ℝ) := by norm_num [D]
  linarith

/-! ### Section 4: Derivatives and Monotonicity of `M16(t) = (zetaMain16 (1/2 + t * I)).im` -/

noncomputable def M16 (t : ℝ) : ℝ := (zetaMain16 (1 / 2 + (t : ℂ) * Complex.I)).im

noncomputable def zetaMain16' (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc (2 : ℕ) 15, (-(Real.log (n : ℝ) : ℂ)) * (n : ℂ) ^ (-s)) -
  ((Real.log (16 : ℝ) : ℂ) / 2) * (16 : ℂ) ^ (-s) +
  (16 : ℂ) ^ (1 - s) * (-(Real.log (16 : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2) +
  (1 / 12 : ℂ) * (1 - s * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-s - 1) -
  (1 / 720 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-s - 3)

noncomputable def zetaMain16'' (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc (2 : ℕ) 15, ((Real.log (n : ℝ) : ℂ) ^ 2) * (n : ℂ) ^ (-s)) +
  ((Real.log (16 : ℝ) : ℂ) ^ 2 / 2) * (16 : ℂ) ^ (-s) +
  (16 : ℂ) ^ (1 - s) * ((Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1) + 2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3) +
  (1 / 12 : ℂ) * (-2 * (Real.log (16 : ℝ) : ℂ) + s * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 1) -
  (1 / 720 : ℂ) * ((6 * s + 6) - 2 * (3 * s ^ 2 + 6 * s + 2) * (Real.log (16 : ℝ) : ℂ) +
    s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 3)

lemma hasDerivAt_nat_cpow_shift (n : ℕ) (hn : 1 ≤ n) (c s : ℂ) :
    HasDerivAt (fun z : ℂ => (n : ℂ) ^ (c - z)) (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (c - s)) s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
  have hlogC : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  have hfun : (fun z : ℂ => (n : ℂ) ^ (c - z)) = (fun z : ℂ => Complex.exp ((c - z) * (Real.log (n : ℝ) : ℂ))) := by
    funext z; rw [Complex.cpow_def_of_ne_zero hn_ne, hlogC, mul_comm]
  rw [hfun]
  have hd := (((hasDerivAt_const s c).fun_sub (hasDerivAt_id s)).mul_const (Real.log (n : ℝ) : ℂ)).cexp
  simp only [id_eq] at hd
  have hcp : Complex.exp ((c - s) * (Real.log (n : ℝ) : ℂ)) = (n : ℂ) ^ (c - s) := by
    rw [Complex.cpow_def_of_ne_zero hn_ne, hlogC, mul_comm]
  rw [hcp] at hd
  have heq : (n : ℂ) ^ (c - s) * ((0 - 1) * (Real.log (n : ℝ) : ℂ)) = -(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (c - s) := by ring
  exact heq ▸ hd

lemma hasDerivAt_zetaMain16 {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt zetaMain16 (zetaMain16' s) s := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpow0 : ∀ (n : ℕ), 1 ≤ n →
      HasDerivAt (fun z : ℂ => (n : ℂ) ^ (-z)) (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) s := by
    intro n hn
    simpa only [zero_sub] using hasDerivAt_nat_cpow_shift n hn 0 s
  have hsum : HasDerivAt (fun z : ℂ => ∑ n ∈ Finset.Icc (1 : ℕ) 15, (n : ℂ) ^ (-z))
      (∑ n ∈ Finset.Icc (2 : ℕ) 15, (-(Real.log (n : ℝ) : ℂ)) * (n : ℂ) ^ (-s)) s := by
    have hd := HasDerivAt.fun_sum (u := Finset.Icc (1 : ℕ) 15) fun n hn => hpow0 n (Finset.mem_Icc.mp hn).1
    have hsplit : ∑ n ∈ Finset.Icc (1 : ℕ) 15, (-(Real.log (n : ℝ) : ℂ)) * (n : ℂ) ^ (-s) =
        ∑ n ∈ Finset.Icc (2 : ℕ) 15, (-(Real.log (n : ℝ) : ℂ)) * (n : ℂ) ^ (-s) := by
      have hIcc : Finset.Icc (1 : ℕ) 15 = insert 1 (Finset.Icc (2 : ℕ) 15) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]; simp
    exact hsplit ▸ hd
  have h16_0 : HasDerivAt (fun z : ℂ => (16 : ℂ) ^ (-z) / 2)
      (-((Real.log (16 : ℝ) : ℂ) / 2) * (16 : ℂ) ^ (-s)) s := by
    have h := (hpow0 16 (by norm_num)).div_const 2
    simp only [Nat.cast_ofNat] at h
    exact (by ring : -(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (-s) / 2 = -((Real.log (16 : ℝ) : ℂ) / 2) * (16 : ℂ) ^ (-s)) ▸ h
  have h16_1 : HasDerivAt (fun z : ℂ => (16 : ℂ) ^ (1 - z) / (z - 1))
      ((16 : ℂ) ^ (1 - s) * (-(Real.log (16 : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2)) s := by
    have hnum := hasDerivAt_nat_cpow_shift 16 (by norm_num) 1 s
    simp only [Nat.cast_ofNat] at hnum
    have hden : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hq := hnum.fun_div hden h1
    have heq : (-(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (1 - s) * (s - 1) - (16 : ℂ) ^ (1 - s) * 1) / (s - 1) ^ 2 =
        (16 : ℂ) ^ (1 - s) * (-(Real.log (16 : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2) := by
      field_simp [h1]
    exact heq ▸ hq
  have h16_2 : HasDerivAt (fun z : ℂ => (z / 12) * (16 : ℂ) ^ (-z - 1))
      ((1 / 12 : ℂ) * (1 - s * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-s - 1)) s := by
    have hpow := hasDerivAt_nat_cpow_shift 16 (by norm_num) (-1) s
    simp only [Nat.cast_ofNat] at hpow
    have hpow' : HasDerivAt (fun z : ℂ => (16 : ℂ) ^ (-z - 1)) (-(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (-s - 1)) s := by
      have hf : (fun z : ℂ => (16 : ℂ) ^ (-1 - z)) = (fun z : ℂ => (16 : ℂ) ^ (-z - 1)) := by
        funext z; congr 1; ring
      rw [hf, show (-1 : ℂ) - s = -s - 1 by ring] at hpow; exact hpow
    have hm := ((hasDerivAt_id s).div_const 12).fun_mul hpow'
    have heq : (1 / 12 : ℂ) * (16 : ℂ) ^ (-s - 1) + s / 12 * (-(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (-s - 1)) =
        (1 / 12 : ℂ) * (1 - s * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-s - 1) := by ring
    exact heq ▸ hm
  have h16_3 : HasDerivAt (fun z : ℂ => (z * (z + 1) * (z + 2) / 720) * (16 : ℂ) ^ (-z - 3))
      ((1 / 720 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-s - 3)) s := by
    have hpow := hasDerivAt_nat_cpow_shift 16 (by norm_num) (-3) s
    simp only [Nat.cast_ofNat] at hpow
    have hpow' : HasDerivAt (fun z : ℂ => (16 : ℂ) ^ (-z - 3)) (-(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (-s - 3)) s := by
      have hf : (fun z : ℂ => (16 : ℂ) ^ (-3 - z)) = (fun z : ℂ => (16 : ℂ) ^ (-z - 3)) := by
        funext z; congr 1; ring
      rw [hf, show (-3 : ℂ) - s = -s - 3 by ring] at hpow; exact hpow
    have hp : HasDerivAt (fun z : ℂ => z * (z + 1) * (z + 2) / 720) ((3 * s ^ 2 + 6 * s + 2) / 720) s := by
      have h1 := (((hasDerivAt_id s).fun_mul ((hasDerivAt_id s).add_const 1)).fun_mul ((hasDerivAt_id s).add_const 2)).div_const 720
      have heq : ((1 * (s + 1) + s * 1) * (s + 2) + s * (s + 1) * 1) / 720 = (3 * s ^ 2 + 6 * s + 2) / 720 := by ring
      exact heq ▸ h1
    have hm := hp.fun_mul hpow'
    have heq : (3 * s ^ 2 + 6 * s + 2) / 720 * (16 : ℂ) ^ (-s - 3) +
        s * (s + 1) * (s + 2) / 720 * (-(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (-s - 3)) =
        (1 / 720 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-s - 3) := by ring
    exact heq ▸ hm
  have hall := (((hsum.fun_add h16_0).fun_add h16_1).fun_add h16_2).fun_sub h16_3
  unfold zetaMain16 zetaMain16'
  have heq : (∑ n ∈ Finset.Icc (2 : ℕ) 15, (-(Real.log (n : ℝ) : ℂ)) * (n : ℂ) ^ (-s)) +
      -((Real.log (16 : ℝ) : ℂ) / 2) * (16 : ℂ) ^ (-s) +
      (16 : ℂ) ^ (1 - s) * (-(Real.log (16 : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2) +
      (1 / 12 : ℂ) * (1 - s * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-s - 1) -
      (1 / 720 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-s - 3) =
      (∑ n ∈ Finset.Icc (2 : ℕ) 15, (-(Real.log (n : ℝ) : ℂ)) * (n : ℂ) ^ (-s)) -
      ((Real.log (16 : ℝ) : ℂ) / 2) * (16 : ℂ) ^ (-s) +
      (16 : ℂ) ^ (1 - s) * (-(Real.log (16 : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2) +
      (1 / 12 : ℂ) * (1 - s * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-s - 1) -
      (1 / 720 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-s - 3) := by ring
  exact heq ▸ hall

lemma hasDerivAt_zetaMain16' {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt zetaMain16' (zetaMain16'' s) s := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpow0 : ∀ (n : ℕ), 1 ≤ n →
      HasDerivAt (fun z : ℂ => (n : ℂ) ^ (-z)) (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) s := by
    intro n hn; simpa only [zero_sub] using hasDerivAt_nat_cpow_shift n hn 0 s
  have hsum : HasDerivAt (fun z : ℂ => ∑ n ∈ Finset.Icc (2 : ℕ) 15, (-(Real.log (n : ℝ) : ℂ)) * (n : ℂ) ^ (-z))
      (∑ n ∈ Finset.Icc (2 : ℕ) 15, ((Real.log (n : ℝ) : ℂ) ^ 2) * (n : ℂ) ^ (-s)) s := by
    refine HasDerivAt.fun_sum fun n hn => ?_
    have h := (hpow0 n (by have := (Finset.mem_Icc.mp hn).1; omega)).const_mul (-(Real.log (n : ℝ) : ℂ))
    exact (by ring : -(Real.log (n : ℝ) : ℂ) * (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
      (Real.log (n : ℝ) : ℂ) ^ 2 * (n : ℂ) ^ (-s)) ▸ h
  have h16_0 : HasDerivAt (fun z : ℂ => ((Real.log (16 : ℝ) : ℂ) / 2) * (16 : ℂ) ^ (-z))
      (-((Real.log (16 : ℝ) : ℂ) ^ 2 / 2) * (16 : ℂ) ^ (-s)) s := by
    have h := (hpow0 16 (by norm_num)).const_mul ((Real.log (16 : ℝ) : ℂ) / 2)
    simp only [Nat.cast_ofNat] at h
    exact (by ring : (Real.log (16 : ℝ) : ℂ) / 2 * (-(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (-s)) =
      -((Real.log (16 : ℝ) : ℂ) ^ 2 / 2) * (16 : ℂ) ^ (-s)) ▸ h
  have h16_1 : HasDerivAt (fun z : ℂ => (16 : ℂ) ^ (1 - z) * (-(Real.log (16 : ℝ) : ℂ) / (z - 1) - 1 / (z - 1) ^ 2))
      ((16 : ℂ) ^ (1 - s) * ((Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1) + 2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3)) s := by
    have hpow := hasDerivAt_nat_cpow_shift 16 (by norm_num) 1 s
    simp only [Nat.cast_ofNat] at hpow
    have hden : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have hq1 : HasDerivAt (fun z : ℂ => -(Real.log (16 : ℝ) : ℂ) / (z - 1))
        ((Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2) s := by
      have h := (hasDerivAt_const s (-(Real.log (16 : ℝ) : ℂ))).fun_div hden h1
      exact (by field_simp [h1]; ring : (0 * (s - 1) - -(Real.log (16 : ℝ) : ℂ) * 1) / (s - 1) ^ 2 =
        (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2) ▸ h
    have hq2 : HasDerivAt (fun z : ℂ => (1 : ℂ) / (z - 1) ^ 2) (-2 / (s - 1) ^ 3) s := by
      have hd2 := hden.pow 2
      have h := (hasDerivAt_const s (1 : ℂ)).fun_div hd2 (pow_ne_zero 2 h1)
      exact (by field_simp [h1]; ring : (0 * (s - 1) ^ 2 - 1 * (2 * (s - 1) ^ 1 * 1)) / ((s - 1) ^ 2) ^ 2 =
        -2 / (s - 1) ^ 3) ▸ h
    have hm := hpow.fun_mul (hq1.fun_sub hq2)
    have heq : -(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (1 - s) * (-(Real.log (16 : ℝ) : ℂ) / (s - 1) - 1 / (s - 1) ^ 2) +
        (16 : ℂ) ^ (1 - s) * ((Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2 - -2 / (s - 1) ^ 3) =
        (16 : ℂ) ^ (1 - s) * ((Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1) + 2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3) := by ring
    exact heq ▸ hm
  have h16_2 : HasDerivAt (fun z : ℂ => (1 / 12 : ℂ) * (1 - z * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-z - 1))
      ((1 / 12 : ℂ) * (-2 * (Real.log (16 : ℝ) : ℂ) + s * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 1)) s := by
    have hpow := hasDerivAt_nat_cpow_shift 16 (by norm_num) (-1) s
    simp only [Nat.cast_ofNat] at hpow
    have hpow' : HasDerivAt (fun z : ℂ => (16 : ℂ) ^ (-z - 1)) (-(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (-s - 1)) s := by
      have hf : (fun z : ℂ => (16 : ℂ) ^ (-1 - z)) = (fun z : ℂ => (16 : ℂ) ^ (-z - 1)) := by funext z; congr 1; ring
      rw [hf, show (-1 : ℂ) - s = -s - 1 by ring] at hpow; exact hpow
    have hf1 : HasDerivAt (fun z : ℂ => (1 / 12 : ℂ) * (1 - z * (Real.log (16 : ℝ) : ℂ)))
        ((1 / 12 : ℂ) * (-(Real.log (16 : ℝ) : ℂ))) s := by
      have h := ((hasDerivAt_const s (1 : ℂ)).fun_sub ((hasDerivAt_id s).mul_const (Real.log (16 : ℝ) : ℂ))).const_mul (1 / 12 : ℂ)
      exact (by ring : (1 / 12 : ℂ) * (0 - 1 * (Real.log (16 : ℝ) : ℂ)) = (1 / 12 : ℂ) * -(Real.log (16 : ℝ) : ℂ)) ▸ h
    have hm := hf1.fun_mul hpow'
    have heq : (1 / 12 : ℂ) * -(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (-s - 1) +
        (1 / 12 : ℂ) * (1 - s * (Real.log (16 : ℝ) : ℂ)) * (-(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (-s - 1)) =
        (1 / 12 : ℂ) * (-2 * (Real.log (16 : ℝ) : ℂ) + s * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 1) := by ring
    exact heq ▸ hm
  have h16_3 : HasDerivAt (fun z : ℂ => (1 / 720 : ℂ) * ((3 * z ^ 2 + 6 * z + 2) - z * (z + 1) * (z + 2) * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-z - 3))
      ((1 / 720 : ℂ) * ((6 * s + 6) - 2 * (3 * s ^ 2 + 6 * s + 2) * (Real.log (16 : ℝ) : ℂ) +
        s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 3)) s := by
    have hpow := hasDerivAt_nat_cpow_shift 16 (by norm_num) (-3) s
    simp only [Nat.cast_ofNat] at hpow
    have hpow' : HasDerivAt (fun z : ℂ => (16 : ℂ) ^ (-z - 3)) (-(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (-s - 3)) s := by
      have hf : (fun z : ℂ => (16 : ℂ) ^ (-3 - z)) = (fun z : ℂ => (16 : ℂ) ^ (-z - 3)) := by funext z; congr 1; ring
      rw [hf, show (-3 : ℂ) - s = -s - 3 by ring] at hpow; exact hpow
    have hp1 : HasDerivAt (fun z : ℂ => 3 * z ^ 2 + 6 * z + 2) (6 * s + 6) s := by
      have h := (((((hasDerivAt_id s).pow 2).const_mul 3).fun_add ((hasDerivAt_id s).const_mul 6)).add_const 2)
      exact (by ring : 3 * (2 * s ^ 1 * 1) + 6 * 1 = 6 * s + 6) ▸ h
    have hp2 : HasDerivAt (fun z : ℂ => z * (z + 1) * (z + 2) * (Real.log (16 : ℝ) : ℂ))
        ((3 * s ^ 2 + 6 * s + 2) * (Real.log (16 : ℝ) : ℂ)) s := by
      have h := ((((hasDerivAt_id s).fun_mul ((hasDerivAt_id s).add_const 1)).fun_mul
        ((hasDerivAt_id s).add_const 2)).mul_const (Real.log (16 : ℝ) : ℂ))
      exact (by ring : ((1 * (s + 1) + s * 1) * (s + 2) + s * (s + 1) * 1) * (Real.log (16 : ℝ) : ℂ) =
        (3 * s ^ 2 + 6 * s + 2) * (Real.log (16 : ℝ) : ℂ)) ▸ h
    have hf1 := (hp1.fun_sub hp2).const_mul (1 / 720 : ℂ)
    have hm := hf1.fun_mul hpow'
    have heq : (1 / 720 : ℂ) * ((6 * s + 6) - (3 * s ^ 2 + 6 * s + 2) * (Real.log (16 : ℝ) : ℂ)) * (16 : ℂ) ^ (-s - 3) +
        (1 / 720 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ)) *
          (-(Real.log (16 : ℝ) : ℂ) * (16 : ℂ) ^ (-s - 3)) =
        (1 / 720 : ℂ) * ((6 * s + 6) - 2 * (3 * s ^ 2 + 6 * s + 2) * (Real.log (16 : ℝ) : ℂ) +
          s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 3) := by ring
    exact heq ▸ hm
  have hall := (((hsum.fun_sub h16_0).fun_add h16_1).fun_add h16_2).fun_sub h16_3
  unfold zetaMain16' zetaMain16''
  have heq : (∑ n ∈ Finset.Icc (2 : ℕ) 15, (Real.log (n : ℝ) : ℂ) ^ 2 * (n : ℂ) ^ (-s)) -
      -((Real.log (16 : ℝ) : ℂ) ^ 2 / 2) * (16 : ℂ) ^ (-s) +
      (16 : ℂ) ^ (1 - s) * ((Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1) + 2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3) +
      (1 / 12 : ℂ) * (-2 * (Real.log (16 : ℝ) : ℂ) + s * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 1) -
      (1 / 720 : ℂ) * ((6 * s + 6) - 2 * (3 * s ^ 2 + 6 * s + 2) * (Real.log (16 : ℝ) : ℂ) +
        s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 3) =
      (∑ n ∈ Finset.Icc (2 : ℕ) 15, (Real.log (n : ℝ) : ℂ) ^ 2 * (n : ℂ) ^ (-s)) +
      ((Real.log (16 : ℝ) : ℂ) ^ 2 / 2) * (16 : ℂ) ^ (-s) +
      (16 : ℂ) ^ (1 - s) * ((Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1) + 2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3) +
      (1 / 12 : ℂ) * (-2 * (Real.log (16 : ℝ) : ℂ) + s * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 1) -
      (1 / 720 : ℂ) * ((6 * s + 6) - 2 * (3 * s ^ 2 + 6 * s + 2) * (Real.log (16 : ℝ) : ℂ) +
        s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 3) := by ring
  exact heq ▸ hall

lemma hasDerivAt_M16 (t : ℝ) :
    HasDerivAt M16 ((zetaMain16' (1 / 2 + (t : ℂ) * Complex.I)).re) t := by
  have hs1 : (1 / 2 + (t : ℂ) * Complex.I) ≠ 1 := by
    intro h; have := congr_arg Complex.re h; simp at this
  have hline : HasDerivAt (fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * Complex.I) Complex.I t := by
    have h := (hasDerivAt_const t (1 / 2 : ℂ)).fun_add (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, zero_add, one_mul] using h
  have hf1 : HasFDerivAt zetaMain16
      ((ContinuousLinearMap.toSpanSingleton ℂ (zetaMain16' (1 / 2 + (t : ℂ) * Complex.I))).restrictScalars ℝ)
      (1 / 2 + (t : ℂ) * Complex.I) :=
    (hasDerivAt_zetaMain16 hs1).hasFDerivAt.restrictScalars ℝ
  have hcomp := hf1.comp_hasDerivAt t hline
  have him : HasDerivAt M16
      (Complex.imCLM ((ContinuousLinearMap.toSpanSingleton ℂ
        (zetaMain16' (1 / 2 + (t : ℂ) * Complex.I))).restrictScalars ℝ Complex.I)) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  have heq : Complex.imCLM ((ContinuousLinearMap.toSpanSingleton ℂ
      (zetaMain16' (1 / 2 + (t : ℂ) * Complex.I))).restrictScalars ℝ Complex.I) =
      (zetaMain16' (1 / 2 + (t : ℂ) * Complex.I)).re := by
    rw [Complex.imCLM_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Complex.mul_im]
    simp
  exact heq ▸ him

lemma hasDerivAt_dM16 (t : ℝ) :
    HasDerivAt (fun u : ℝ => (zetaMain16' (1 / 2 + (u : ℂ) * Complex.I)).re)
      (-(zetaMain16'' (1 / 2 + (t : ℂ) * Complex.I)).im) t := by
  have hs1 : (1 / 2 + (t : ℂ) * Complex.I) ≠ 1 := by
    intro h; have := congr_arg Complex.re h; simp at this
  have hline : HasDerivAt (fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * Complex.I) Complex.I t := by
    have h := (hasDerivAt_const t (1 / 2 : ℂ)).fun_add (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, zero_add, one_mul] using h
  have hf1 : HasFDerivAt zetaMain16'
      ((ContinuousLinearMap.toSpanSingleton ℂ (zetaMain16'' (1 / 2 + (t : ℂ) * Complex.I))).restrictScalars ℝ)
      (1 / 2 + (t : ℂ) * Complex.I) :=
    (hasDerivAt_zetaMain16' hs1).hasFDerivAt.restrictScalars ℝ
  have hcomp := hf1.comp_hasDerivAt t hline
  have hre : HasDerivAt (fun u : ℝ => (zetaMain16' (1 / 2 + (u : ℂ) * Complex.I)).re)
      (Complex.reCLM ((ContinuousLinearMap.toSpanSingleton ℂ
        (zetaMain16'' (1 / 2 + (t : ℂ) * Complex.I))).restrictScalars ℝ Complex.I)) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  have heq : Complex.reCLM ((ContinuousLinearMap.toSpanSingleton ℂ
      (zetaMain16'' (1 / 2 + (t : ℂ) * Complex.I))).restrictScalars ℝ Complex.I) =
      -(zetaMain16'' (1 / 2 + (t : ℂ) * Complex.I)).im := by
    rw [Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Complex.mul_re]
    simp
  exact heq ▸ hre

lemma log16_le : Real.log (16 : ℝ) ≤ 278 / 100 := by
  have h := (logIv16_mem (n := 16) (by norm_num) (by norm_num)).2
  have hhi : ((logIv16 16).hi : ℝ) / (D : ℝ) ≤ 278 / 100 := by norm_num [logIv16, D]
  have h16 : ((16 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
  rw [h16] at h
  linarith

lemma zetaMain16''_norm_le {t : ℝ} (ht0 : 14 ≤ t) (ht1 : t ≤ 14.13) :
    ‖zetaMain16'' (1 / 2 + (t : ℂ) * Complex.I)‖ ≤ 115 := by
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hL16_nn : 0 ≤ Real.log (16 : ℝ) := Real.log_nonneg (by norm_num)
  have hL16 : Real.log (16 : ℝ) ≤ 278 / 100 := log16_le
  have h16_pow : ∀ a : ℝ, ‖(16 : ℂ) ^ (a - s)‖ = (16 : ℝ) ^ (a - 1 / 2) := by
    intro a
    rw [show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 16)]
    simp [hs_re]
  have hn_s : ‖s‖ ≤ 1414 / 100 := by
    have hsq : ‖s‖ ^ 2 ≤ (1414 / 100 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, hs_re, hs_im]; nlinarith
    nlinarith [norm_nonneg s]
  have hn_sm1_ge : 14 ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero, hs_im, abs_of_nonneg (by linarith : 0 ≤ t)] at h
    linarith
  have hn_s1 : ‖s + 1‖ ≤ 1421 / 100 := by
    have hsq : ‖s + 1‖ ^ 2 ≤ (1421 / 100 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [hs_re, hs_im]; nlinarith
    nlinarith [norm_nonneg (s + 1)]
  have hn_s2 : ‖s + 2‖ ≤ 1435 / 100 := by
    have hsq : ‖s + 2‖ ^ 2 ≤ (1435 / 100 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [hs_re, hs_im]; nlinarith
    nlinarith [norm_nonneg (s + 2)]
  have hb0 : ‖∑ n ∈ Finset.Icc (2 : ℕ) 15, ((Real.log (n : ℝ) : ℂ) ^ 2) * (n : ℂ) ^ (-s)‖ ≤ 109 := by
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ n ∈ Finset.Icc (2 : ℕ) 15,
        ‖((Real.log (n : ℝ) : ℂ) ^ 2) * (n : ℂ) ^ (-s)‖ ≤ (278 / 100 : ℝ) ^ 2 := by
      intro n hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hn16 : (n : ℝ) ≤ 16 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).2; omega : n ≤ 16)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hln_le : Real.log (n : ℝ) ≤ 278 / 100 :=
        le_trans (Real.log_le_log hn_pos hn16) hL16
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg hln_nn, Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
      have hre : (-s).re = -(1 / 2 : ℝ) := by simp [hs_re]
      rw [hre]
      have hpow1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
      have hsq : Real.log (n : ℝ) ^ 2 ≤ (278 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hln_nn hln_le 2
      nlinarith [Real.rpow_nonneg hn_pos.le (-(1 / 2 : ℝ))]
    calc ∑ n ∈ Finset.Icc (2 : ℕ) 15, ‖((Real.log (n : ℝ) : ℂ) ^ 2) * (n : ℂ) ^ (-s)‖
        ≤ ∑ _n ∈ Finset.Icc (2 : ℕ) 15, (278 / 100 : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = 14 * (278 / 100 : ℝ) ^ 2 := by simp [Finset.sum_const]
      _ ≤ 109 := by norm_num
  have hb1 : ‖((Real.log (16 : ℝ) : ℂ) ^ 2 / 2) * (16 : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_of_nonneg hL16_nn, show ‖(2 : ℂ)‖ = 2 by norm_num,
        show (-s : ℂ) = ((0 : ℝ) : ℂ) - s by norm_num, h16_pow 0]
    have h16m : (16 : ℝ) ^ (0 - 1 / 2 : ℝ) = 1 / 4 := by
      rw [show (0 - 1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16),
          show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [h16m]; nlinarith
  have hb2 : ‖(16 : ℂ) ^ (1 - s) * ((Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1) +
      2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3)‖ ≤ 3 := by
    rw [norm_mul, show (1 - s : ℂ) = ((1 : ℝ) : ℂ) - s by norm_num, h16_pow 1]
    have h16p : (16 : ℝ) ^ ((1 : ℝ) - 1 / 2) = 4 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [h16p]
    have hinner : ‖(Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1) +
        2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3‖ ≤ 3 / 4 := by
      have ht1 := norm_add_le ((Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1) + 2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2)
        (2 / (s - 1) ^ 3)
      have ht2 := norm_add_le ((Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1)) (2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2)
      have hA : ‖(Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1)‖ ≤ (278 / 100 : ℝ) ^ 2 / 14 := by
        rw [norm_div, norm_pow, Complex.norm_of_nonneg hL16_nn]
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hL16_nn hL16 2) (by norm_num) hn_sm1_ge
      have hB : ‖2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2‖ ≤ 2 * (278 / 100 : ℝ) / 14 ^ 2 := by
        rw [norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_of_nonneg hL16_nn, norm_pow]
        exact div_le_div₀ (by positivity) (by linarith) (by norm_num) (pow_le_pow_left₀ (by norm_num) hn_sm1_ge 2)
      have hC : ‖(2 : ℂ) / (s - 1) ^ 3‖ ≤ 2 / 14 ^ 3 := by
        rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow]
        exact div_le_div₀ (by positivity) le_rfl (by norm_num) (pow_le_pow_left₀ (by norm_num) hn_sm1_ge 3)
      linarith
    linarith
  have hb3 : ‖(1 / 12 : ℂ) * (-2 * (Real.log (16 : ℝ) : ℂ) + s * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 1)‖ ≤ 1 := by
    rw [norm_mul, norm_mul, show ‖(1 / 12 : ℂ)‖ = 1 / 12 by norm_num,
        show (-s - 1 : ℂ) = ((-1 : ℝ) : ℂ) - s by norm_num; ring, h16_pow (-1)]
    have h16m : (16 : ℝ) ^ ((-1 : ℝ) - 1 / 2) = 1 / 64 := by
      rw [show (-1 : ℝ) - 1 / 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16),
          show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [h16m]
    have hinner : ‖-2 * (Real.log (16 : ℝ) : ℂ) + s * (Real.log (16 : ℝ) : ℂ) ^ 2‖ ≤ 120 := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_of_nonneg hL16_nn,
          norm_mul, norm_pow, Complex.norm_of_nonneg hL16_nn]
      have hsq : Real.log (16 : ℝ) ^ 2 ≤ (278 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hL16_nn hL16 2
      nlinarith [norm_nonneg s]
    linarith
  have hb4 : ‖(1 / 720 : ℂ) * ((6 * s + 6) - 2 * (3 * s ^ 2 + 6 * s + 2) * (Real.log (16 : ℝ) : ℂ) +
      s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 3)‖ ≤ 1 := by
    rw [norm_mul, norm_mul, show ‖(1 / 720 : ℂ)‖ = 1 / 720 by norm_num,
        show (-s - 3 : ℂ) = ((-3 : ℝ) : ℂ) - s by norm_num; ring, h16_pow (-3)]
    have h16m : (16 : ℝ) ^ ((-3 : ℝ) - 1 / 2) = 1 / 16384 := by
      rw [show (-3 : ℝ) - 1 / 2 = -(7 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16),
          show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [h16m]
    have hA : ‖6 * s + 6‖ ≤ 100 := by
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]; linarith
    have hB : ‖3 * s ^ 2 + 6 * s + 2‖ ≤ 700 := by
      refine le_trans (norm_add_le _ _) ?_
      refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
      rw [norm_mul, norm_pow, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, show ‖(6 : ℂ)‖ = 6 by norm_num,
          show ‖(2 : ℂ)‖ = 2 by norm_num]
      nlinarith [norm_nonneg s]
    have hC : ‖s * (s + 1) * (s + 2)‖ ≤ 3000 := by
      simp only [norm_mul]
      have h1 := mul_le_mul hn_s hn_s1 (norm_nonneg _) (by norm_num)
      have h2 := mul_le_mul h1 hn_s2 (norm_nonneg _) (by norm_num)
      linarith
    have hinner : ‖(6 * s + 6) - 2 * (3 * s ^ 2 + 6 * s + 2) * (Real.log (16 : ℝ) : ℂ) +
        s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ) ^ 2‖ ≤ 30000 := by
      refine le_trans (norm_add_le _ _) ?_
      refine le_trans (add_le_add (norm_sub_le _ _) le_rfl) ?_
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_of_nonneg hL16_nn,
          norm_mul, norm_pow, Complex.norm_of_nonneg hL16_nn]
      have hsq : Real.log (16 : ℝ) ^ 2 ≤ (278 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hL16_nn hL16 2
      nlinarith [norm_nonneg (3 * s ^ 2 + 6 * s + 2), norm_nonneg (s * (s + 1) * (s + 2))]
    linarith
  unfold zetaMain16''
  have ht1 := norm_sub_le
    ((∑ n ∈ Finset.Icc (2 : ℕ) 15, ((Real.log (n : ℝ) : ℂ) ^ 2) * (n : ℂ) ^ (-s)) +
     ((Real.log (16 : ℝ) : ℂ) ^ 2 / 2) * (16 : ℂ) ^ (-s) +
     (16 : ℂ) ^ (1 - s) * ((Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1) + 2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3) +
     (1 / 12 : ℂ) * (-2 * (Real.log (16 : ℝ) : ℂ) + s * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 1))
    ((1 / 720 : ℂ) * ((6 * s + 6) - 2 * (3 * s ^ 2 + 6 * s + 2) * (Real.log (16 : ℝ) : ℂ) +
      s * (s + 1) * (s + 2) * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 3))
  have ht2 := norm_add_le
    ((∑ n ∈ Finset.Icc (2 : ℕ) 15, ((Real.log (n : ℝ) : ℂ) ^ 2) * (n : ℂ) ^ (-s)) +
     ((Real.log (16 : ℝ) : ℂ) ^ 2 / 2) * (16 : ℂ) ^ (-s) +
     (16 : ℂ) ^ (1 - s) * ((Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1) + 2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3))
    ((1 / 12 : ℂ) * (-2 * (Real.log (16 : ℝ) : ℂ) + s * (Real.log (16 : ℝ) : ℂ) ^ 2) * (16 : ℂ) ^ (-s - 1))
  have ht3 := norm_add_le
    ((∑ n ∈ Finset.Icc (2 : ℕ) 15, ((Real.log (n : ℝ) : ℂ) ^ 2) * (n : ℂ) ^ (-s)) +
     ((Real.log (16 : ℝ) : ℂ) ^ 2 / 2) * (16 : ℂ) ^ (-s))
    ((16 : ℂ) ^ (1 - s) * ((Real.log (16 : ℝ) : ℂ) ^ 2 / (s - 1) + 2 * (Real.log (16 : ℝ) : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3))
  have ht4 := norm_add_le
    (∑ n ∈ Finset.Icc (2 : ℕ) 15, ((Real.log (n : ℝ) : ℂ) ^ 2) * (n : ℂ) ^ (-s))
    (((Real.log (16 : ℝ) : ℂ) ^ 2 / 2) * (16 : ℂ) ^ (-s))
  linarith

/-! ### Section 5: Certified Fixed-Point Evaluation of `M16(14.13)` and 16-Point Derivative Grid -/

lemma cpow_nat_half_im (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) =
      ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * ((Real.cos (t * Real.log (n : ℝ)) : ℂ) -
        (Real.sin (t * Real.log (n : ℝ)) : ℂ) * Complex.I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
  have hlogC : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_def_of_ne_zero hn_ne, hlogC]
  have harg : (Real.log (n : ℝ) : ℂ) * -(1 / 2 + (t : ℂ) * Complex.I) =
      ((-(1 / 2 : ℝ) * Real.log (n : ℝ) : ℝ) : ℂ) + (((-(t * Real.log (n : ℝ))) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
  have hexp_sq : Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos]; congr 1; ring
  rw [hexp_sq, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

def ratIv (p : ℤ) (q : ℕ) : Iv := ⟨floorDiv (p * (D : ℤ)) q, ceilDiv (p * (D : ℤ)) q⟩

lemma ratIv_mem (p : ℤ) {q : ℕ} (hq : 0 < q) : (ratIv p q).Mem ((p : ℝ) / (q : ℝ)) := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold ratIv Iv.Mem
  constructor
  · have h := div_le_div_of_nonneg_right (floorDiv_le_div (p * (D : ℤ)) hq) hD.le
    have heq : ((p * (D : ℤ) : ℤ) : ℝ) / (q : ℝ) / (D : ℝ) = (p : ℝ) / (q : ℝ) := by
      push_cast; field_simp [D_ne_zero, ne_of_gt hqR]
    linarith
  · have h := div_le_div_of_nonneg_right (div_le_ceilDiv (p * (D : ℤ)) hq) hD.le
    have heq : ((p * (D : ℤ) : ℤ) : ℝ) / (q : ℝ) / (D : ℝ) = (p : ℝ) / (q : ℝ) := by
      push_cast; field_simp [D_ne_zero, ne_of_gt hqR]
    linarith

def evalM16 (tIv : Iv) : Iv :=
  let sumBody := (List.range 14).foldl (fun acc j =>
    let n := j + 2
    let cs := cosSin16 (tIv.mul (logIv16 n))
    acc.sub ((invSqrtIv16 n).mul cs.2)) Iv.zero
  let cs16 := cosSin16 (tIv.mul (logIv16 16))
  let c16 := cs16.1
  let s16 := cs16.2
  let imSum := sumBody.sub (s16.divNat 8)
  let t2 := tIv.mul tIv
  let denom1 := (Iv.pt (D / 4 : ℕ)).add t2
  let t1 := (((s16.divNat 2).sub (tIv.mul c16)).mulInt 4).mul denom1.invPos
  let t2Term := ((tIv.mul c16).sub (s16.divNat 2)).divNat 768
  let t3Iv := t2.mul tIv
  let pre := (ratIv 15 8).sub ((t2.mulInt 9).divNat 2)
  let pim := ((tIv.mulInt 23).divNat 4).sub t3Iv
  let t3Term := ((pim.mul c16).sub (pre.mul s16)).divNat 11796480
  ((imSum.add t1).add t2Term).sub t3Term

def evalDM16Approx (tIv : Iv) : Iv :=
  let sumBody := (List.range 14).foldl (fun acc j =>
    let n := j + 2
    let cs := cosSin16 (tIv.mul (logIv16 n))
    acc.sub (((invSqrtIv16 n).mul (logIv16 n)).mul cs.1)) Iv.zero
  let L16 := logIv16 16
  let cs16 := cosSin16 (tIv.mul L16)
  let c16 := cs16.1
  let s16 := cs16.2
  let dSum := sumBody.sub ((L16.mul c16).divNat 8)
  let t2 := tIv.mul tIv
  let denom1 := (Iv.pt (D / 4 : ℕ)).add t2
  let invD1 := denom1.invPos
  let uRe := (invD1.divNat 2).neg
  let uIm := (tIv.mul invD1).neg
  let u2Re := (uRe.mul uRe).sub (uIm.mul uIm)
  let u2Im := (uRe.mul uIm).mulInt 2
  let gRe := ((L16.mul uRe).add u2Re).neg
  let gIm := ((L16.mul uIm).add u2Im).neg
  let dt1 := ((c16.mul gRe).add (s16.mul gIm)).mulInt 4
  let dt2 := ((c16.mul (Iv.one.sub (L16.divNat 2))).sub (s16.mul (tIv.mul L16))).divNat 768
  (dSum.add dt1).add dt2

def redOkForT (tIv : Iv) : Bool :=
  (List.range 15).all fun j =>
    let r := redTheta (tIv.mul (logIv16 (j + 2)))
    decide (-4 * (D : ℤ) ≤ r.lo ∧ r.hi ≤ 4 * (D : ℤ))

def t1413Iv : Iv := ratIv 1413 100
def gridTIv (j : ℕ) : Iv := ratIv (14 * 3200 + (2 * (j : ℤ) + 1) * 13) 3200

def checkM16_1413 : Bool :=
  redOkForT t1413Iv && decide ((evalM16 t1413Iv).hi ≤ -50000)

def checkDM16Grid : Bool :=
  (List.range 16).all fun j =>
    let tIv := gridTIv j
    redOkForT tIv && decide ((evalDM16Approx tIv).lo ≥ 12000000)

lemma checkM16_1413_ok : checkM16_1413 = true := by decide +kernel
lemma checkDM16Grid_ok : checkDM16Grid = true := by decide +kernel

lemma evalM16_mem {tIv : Iv} {t : ℝ} (ht : tIv.Mem t) (htlo : 0 < tIv.lo) (hred : redOkForT tIv = true) :
    (evalM16 tIv).Mem (M16 t) := by
  have hcs : ∀ n, 2 ≤ n → n ≤ 16 →
      (cosSin16 (tIv.mul (logIv16 n))).1.Mem (Real.cos (t * Real.log (n : ℝ))) ∧
      (cosSin16 (tIv.mul (logIv16 n))).2.Mem (Real.sin (t * Real.log (n : ℝ))) := by
    intro n hn2 hn16
    have hall := List.all_eq_true.mp hred (n - 2) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hall
    have hne : n - 2 + 2 = n := by omega
    rw [hne] at hall
    exact cosSin16_mem (ht.mul_mem (logIv16_mem (by omega) hn16)) hall.1 hall.2
  -- Step 1: foldl sum equals -∑_{n=2}^{15} sin(t log n)/√n
  have hsum_mem : ((List.range 14).foldl (fun acc j =>
      let n := j + 2
      let cs := cosSin16 (tIv.mul (logIv16 n))
      acc.sub ((invSqrtIv16 n).mul cs.2)) Iv.zero).Mem
      (-∑ n ∈ Finset.Icc (2 : ℕ) 15, (Real.sqrt (n : ℝ))⁻¹ * Real.sin (t * Real.log (n : ℝ))) := by
    have hgen : ∀ (m : ℕ), m ≤ 14 →
        ((List.range m).foldl (fun acc j =>
          let n := j + 2
          let cs := cosSin16 (tIv.mul (logIv16 n))
          acc.sub ((invSqrtIv16 n).mul cs.2)) Iv.zero).Mem
        (-(∑ j ∈ Finset.range m, (Real.sqrt ((j + 2 : ℕ) : ℝ))⁻¹ * Real.sin (t * Real.log ((j + 2 : ℕ) : ℝ)))) := by
      intro m hm
      induction m with
      | zero => simp [Iv.zero_mem]
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, neg_add]
        have hk := ih (by omega)
        have hstep := (invSqrtIv16_mem (n := k + 2) (by omega) (by omega)).mul_mem
          (hcs (k + 2) (by omega) (by omega)).2
        simpa only [sub_eq_add_neg] using hk.sub_mem hstep
    have h14 := hgen 14 le_rfl
    have hsum_eq : ∑ j ∈ Finset.range 14, (Real.sqrt ((j + 2 : ℕ) : ℝ))⁻¹ * Real.sin (t * Real.log ((j + 2 : ℕ) : ℝ)) =
        ∑ n ∈ Finset.Icc (2 : ℕ) 15, (Real.sqrt (n : ℝ))⁻¹ * Real.sin (t * Real.log (n : ℝ)) := by
      rw [show Finset.Icc (2 : ℕ) 15 = (Finset.range 14).map ⟨(· + 2), add_left_injective 2⟩ by decide]
      simp only [Finset.sum_map]; rfl
    rwa [hsum_eq] at h14
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hcs16 := hcs 16 (by norm_num) (by norm_num)
  have h16_c : ((16 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
  rw [h16_c] at hcs16
  set c16 := Real.cos (t * Real.log (16 : ℝ))
  set s16 := Real.sin (t * Real.log (16 : ℝ))
  have h16_m : (16 : ℂ) ^ (-s) = (1 / 4 : ℂ) * ((c16 : ℂ) - (s16 : ℂ) * Complex.I) := by
    have h := cpow_nat_half_im 16 (by norm_num) t
    have hsq : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [Nat.cast_ofNat, hsq] at h
    simpa [s, c16, s16] using h
  have h16_1 : (16 : ℂ) ^ (1 - s) = (4 : ℂ) * ((c16 : ℂ) - (s16 : ℂ) * Complex.I) := by
    have h : (16 : ℂ) ^ (1 - s) = (16 : ℂ) * (16 : ℂ) ^ (-s) := by
      calc (16 : ℂ) ^ (1 - s) = (16 : ℂ) ^ ((1 : ℂ) + (-s)) := by rw [sub_eq_add_neg]
        _ = (16 : ℂ) ^ (1 : ℂ) * (16 : ℂ) ^ (-s) := Complex.cpow_add _ _ (by norm_num)
        _ = 16 * (16 : ℂ) ^ (-s) := by rw [Complex.cpow_one]
    rw [h, h16_m]; ring
  have h16_m1 : (16 : ℂ) ^ (-s - 1) = (1 / 64 : ℂ) * ((c16 : ℂ) - (s16 : ℂ) * Complex.I) := by
    have h : (16 : ℂ) ^ (-s - 1) = (16 : ℂ) ^ (-s) * (16 : ℂ) ^ (-1 : ℂ) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
    rw [h, Complex.cpow_neg_one, h16_m]; ring
  have h16_m3 : (16 : ℂ) ^ (-s - 3) = (1 / 16384 : ℂ) * ((c16 : ℂ) - (s16 : ℂ) * Complex.I) := by
    have h : (16 : ℂ) ^ (-s - 3) = (16 : ℂ) ^ (-s) * ((16 : ℂ) ^ (3 : ℂ))⁻¹ := by
      calc (16 : ℂ) ^ (-s - 3) = (16 : ℂ) ^ (-s + (-3 : ℂ)) := by rw [sub_eq_add_neg]
        _ = (16 : ℂ) ^ (-s) * (16 : ℂ) ^ (-3 : ℂ) := Complex.cpow_add _ _ (by norm_num)
        _ = (16 : ℂ) ^ (-s) * ((16 : ℂ) ^ (3 : ℂ))⁻¹ := by rw [Complex.cpow_neg (16 : ℂ) (3 : ℂ)]
    rw [h, show (16 : ℂ) ^ (3 : ℂ) = 4096 by norm_cast, h16_m]; ring
  have hM16_eq : M16 t =
      ((-∑ n ∈ Finset.Icc (2 : ℕ) 15, (Real.sqrt (n : ℝ))⁻¹ * Real.sin (t * Real.log (n : ℝ))) - s16 / 8) +
      ((4 : ℤ) * (s16 / 2 - t * c16) * (1 / 4 + t * t)⁻¹) +
      ((t * c16 - s16 / 2) / 768) -
      ((((23 : ℤ) : ℝ) * t / 4 - t * t * t) * c16 - ((15 : ℝ) / 8 - (9 : ℤ) * (t * t) / 2) * s16) / 11796480 := by
    change (zetaMain16 s).im = _
    unfold zetaMain16
    have hsum_im : (∑ n ∈ Finset.Icc (1 : ℕ) 15, (n : ℂ) ^ (-s)).im =
        -∑ n ∈ Finset.Icc (2 : ℕ) 15, (Real.sqrt (n : ℝ))⁻¹ * Real.sin (t * Real.log (n : ℝ)) := by
      have hIcc : Finset.Icc (1 : ℕ) 15 = insert 1 (Finset.Icc (2 : ℕ) 15) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Complex.add_im, Nat.cast_one, Complex.one_cpow, Complex.one_im, zero_add,
          Complex.im_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [cpow_nat_half_im n hn1 t, ← Complex.ofReal_inv]
      simp only [Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have h16_0_im : ((16 : ℂ) ^ (-s) / 2).im = -s16 / 8 := by
      rw [h16_m, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
      simp [Complex.mul_im]; ring
    have hd_pos : 0 < (1 / 4 + t * t : ℝ) := by nlinarith [mul_self_nonneg t]
    have h16_1_im : ((16 : ℂ) ^ (1 - s) / (s - 1)).im = (4 : ℤ) * (s16 / 2 - t * c16) * (1 / 4 + t * t)⁻¹ := by
      rw [h16_1, Complex.div_im]
      have hns : Complex.normSq (s - 1) = 1 / 4 + t * t := by
        rw [Complex.normSq_apply]; simp [s]; ring
      rw [hns]
      simp [s, Complex.mul_re, Complex.mul_im]; field_simp [ne_of_gt hd_pos]; ring
    have h16_2_im : ((s / 12) * (16 : ℂ) ^ (-s - 1)).im = (t * c16 - s16 / 2) / 768 := by
      rw [h16_m1, show (s / 12) * (1 / 64 * ((c16 : ℂ) - (s16 : ℂ) * Complex.I)) =
          (s * ((c16 : ℂ) - (s16 : ℂ) * Complex.I)) / ((768 : ℝ) : ℂ) by push_cast; ring,
          Complex.div_ofReal_im]
      simp [s, Complex.mul_im]; ring
    have h16_3_im : ((s * (s + 1) * (s + 2) / 720) * (16 : ℂ) ^ (-s - 3)).im =
        ((((23 : ℤ) : ℝ) * t / 4 - t * t * t) * c16 - ((15 : ℝ) / 8 - (9 : ℤ) * (t * t) / 2) * s16) / 11796480 := by
      rw [h16_m3]
      have hpoly : s * (s + 1) * (s + 2) =
          (((15 : ℝ) / 8 - 9 / 2 * (t * t) : ℝ) : ℂ) + (((23 : ℝ) / 4 * t - t * t * t : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> (simp [s, Complex.mul_re, Complex.mul_im]; ring)
      rw [hpoly]
      have hrew : ((((15 : ℝ) / 8 - 9 / 2 * (t * t) : ℝ) : ℂ) + (((23 : ℝ) / 4 * t - t * t * t : ℝ) : ℂ) * Complex.I) / 720 *
          (1 / 16384 * ((c16 : ℂ) - (s16 : ℂ) * Complex.I)) =
          (((((15 : ℝ) / 8 - 9 / 2 * (t * t) : ℝ) : ℂ) + (((23 : ℝ) / 4 * t - t * t * t : ℝ) : ℂ) * Complex.I) *
            ((c16 : ℂ) - (s16 : ℂ) * Complex.I)) / ((11796480 : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, Complex.div_ofReal_im]
      simp [Complex.mul_im]; ring
    simp only [Complex.add_im, Complex.sub_im, hsum_im, h16_0_im, h16_1_im, h16_2_im, h16_3_im]
    ring
  rw [hM16_eq]
  have hq4 : (Iv.pt (D / 4 : ℕ)).Mem (1 / 4 : ℝ) := by
    have : (((D / 4 : ℕ) : ℤ) : ℝ) / (D : ℝ) = 1 / 4 := by norm_num [D]
    rw [← this]; exact Iv.pt_mem _
  have ht2 := ht.mul_mem ht
  have hden := hq4.add_mem ht2
  have hden_pos : 0 < ((Iv.pt (D / 4 : ℕ)).add (tIv.mul tIv)).lo := by
    have hlohi : tIv.lo ≤ tIv.hi := by
      have : (tIv.lo : ℝ) / (D : ℝ) ≤ (tIv.hi : ℝ) / (D : ℝ) := le_trans ht.1 ht.2
      have : (tIv.lo : ℝ) ≤ (tIv.hi : ℝ) := (div_le_div_iff_of_pos_right D_pos).mp this
      exact_mod_cast this
    have hnn : 0 ≤ (tIv.mul tIv).lo := by
      unfold Iv.mul floorDiv; dsimp only
      have h1 : 0 ≤ min (min (tIv.lo * tIv.lo) (tIv.lo * tIv.hi)) (min (tIv.hi * tIv.lo) (tIv.hi * tIv.hi)) := by
        refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> nlinarith
      exact Int.ediv_nonneg h1 (by positivity)
    simp only [Iv.add, Iv.pt]; dsimp only [D]; omega
  have himSum := hsum_mem.sub_mem (hcs16.2.divNat_mem (by norm_num : 0 < 8))
  have ht1 := (((hcs16.2.divNat_mem (by norm_num : 0 < 2)).sub_mem (ht.mul_mem hcs16.1)).mulInt_mem 4).mul_mem
    (hden.invPos_mem hden_pos)
  have ht2T := ((ht.mul_mem hcs16.1).sub_mem (hcs16.2.divNat_mem (by norm_num : 0 < 2))).divNat_mem (by norm_num : 0 < 768)
  have ht3Iv := ht2.mul_mem ht
  have hpre := (ratIv_mem 15 (by norm_num : 0 < 8)).sub_mem ((ht2.mulInt_mem 9).divNat_mem (by norm_num : 0 < 2))
  have hpim := ((ht.mulInt_mem 23).divNat_mem (by norm_num : 0 < 4)).sub_mem ht3Iv
  have ht3T := ((hpim.mul_mem hcs16.1).sub_mem (hpre.mul_mem hcs16.2)).divNat_mem (by norm_num : 0 < 11796480)
  exact ((himSum.add_mem ht1).add_mem ht2T).sub_mem ht3T

lemma evalDM16Approx_le {tIv : Iv} {t : ℝ} (ht : tIv.Mem t) (htlo : 0 < tIv.lo)
    (ht14 : 14 ≤ t) (ht1413 : t ≤ 14.13) (hred : redOkForT tIv = true) :
    ((evalDM16Approx tIv).lo : ℝ) / (D : ℝ) - 1 / 1000 ≤ (zetaMain16' (1 / 2 + (t : ℂ) * Complex.I)).re := by
  have hcs : ∀ n, 2 ≤ n → n ≤ 16 →
      (cosSin16 (tIv.mul (logIv16 n))).1.Mem (Real.cos (t * Real.log (n : ℝ))) ∧
      (cosSin16 (tIv.mul (logIv16 n))).2.Mem (Real.sin (t * Real.log (n : ℝ))) := by
    intro n hn2 hn16
    have hall := List.all_eq_true.mp hred (n - 2) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hall
    have hne : n - 2 + 2 = n := by omega
    rw [hne] at hall
    exact cosSin16_mem (ht.mul_mem (logIv16_mem (by omega) hn16)) hall.1 hall.2
  have hsum_mem : ((List.range 14).foldl (fun acc j =>
      let n := j + 2
      let cs := cosSin16 (tIv.mul (logIv16 n))
      acc.sub (((invSqrtIv16 n).mul (logIv16 n)).mul cs.1)) Iv.zero).Mem
      (-∑ n ∈ Finset.Icc (2 : ℕ) 15, (Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ) * Real.cos (t * Real.log (n : ℝ))) := by
    have hgen : ∀ (m : ℕ), m ≤ 14 →
        ((List.range m).foldl (fun acc j =>
          let n := j + 2
          let cs := cosSin16 (tIv.mul (logIv16 n))
          acc.sub (((invSqrtIv16 n).mul (logIv16 n)).mul cs.1)) Iv.zero).Mem
        (-(∑ j ∈ Finset.range m, (Real.sqrt ((j + 2 : ℕ) : ℝ))⁻¹ * Real.log ((j + 2 : ℕ) : ℝ) *
          Real.cos (t * Real.log ((j + 2 : ℕ) : ℝ)))) := by
      intro m hm
      induction m with
      | zero => simp [Iv.zero_mem]
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, neg_add]
        have hk := ih (by omega)
        have hstep := ((invSqrtIv16_mem (n := k + 2) (by omega) (by omega)).mul_mem
          (logIv16_mem (n := k + 2) (by omega) (by omega))).mul_mem (hcs (k + 2) (by omega) (by omega)).1
        simpa only [sub_eq_add_neg] using hk.sub_mem hstep
    have h14 := hgen 14 le_rfl
    have hsum_eq : ∑ j ∈ Finset.range 14, (Real.sqrt ((j + 2 : ℕ) : ℝ))⁻¹ * Real.log ((j + 2 : ℕ) : ℝ) *
          Real.cos (t * Real.log ((j + 2 : ℕ) : ℝ)) =
        ∑ n ∈ Finset.Icc (2 : ℕ) 15, (Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ) * Real.cos (t * Real.log (n : ℝ)) := by
      rw [show Finset.Icc (2 : ℕ) 15 = (Finset.range 14).map ⟨(· + 2), add_left_injective 2⟩ by decide]
      simp only [Finset.sum_map]; rfl
    rwa [hsum_eq] at h14
  set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hcs16 := hcs 16 (by norm_num) (by norm_num)
  have hL16_mem := logIv16_mem (n := 16) (by norm_num) (by norm_num)
  have h16_c : ((16 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
  rw [h16_c] at hcs16 hL16_mem
  set L16 := Real.log (16 : ℝ)
  set c16 := Real.cos (t * L16)
  set s16 := Real.sin (t * L16)
  have h16_m : (16 : ℂ) ^ (-s) = (1 / 4 : ℂ) * ((c16 : ℂ) - (s16 : ℂ) * Complex.I) := by
    have h := cpow_nat_half_im 16 (by norm_num) t
    have hsq : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [Nat.cast_ofNat, hsq] at h
    simpa [s, L16, c16, s16] using h
  have h16_1 : (16 : ℂ) ^ (1 - s) = (4 : ℂ) * ((c16 : ℂ) - (s16 : ℂ) * Complex.I) := by
    have h : (16 : ℂ) ^ (1 - s) = (16 : ℂ) * (16 : ℂ) ^ (-s) := by
      calc (16 : ℂ) ^ (1 - s) = (16 : ℂ) ^ ((1 : ℂ) + (-s)) := by rw [sub_eq_add_neg]
        _ = (16 : ℂ) ^ (1 : ℂ) * (16 : ℂ) ^ (-s) := Complex.cpow_add _ _ (by norm_num)
        _ = 16 * (16 : ℂ) ^ (-s) := by rw [Complex.cpow_one]
    rw [h, h16_m]; ring
  have h16_m1 : (16 : ℂ) ^ (-s - 1) = (1 / 64 : ℂ) * ((c16 : ℂ) - (s16 : ℂ) * Complex.I) := by
    have h : (16 : ℂ) ^ (-s - 1) = (16 : ℂ) ^ (-s) * (16 : ℂ) ^ (-1 : ℂ) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
    rw [h, Complex.cpow_neg_one, h16_m]; ring
  have h16_m3 : (16 : ℂ) ^ (-s - 3) = (1 / 16384 : ℂ) * ((c16 : ℂ) - (s16 : ℂ) * Complex.I) := by
    have h : (16 : ℂ) ^ (-s - 3) = (16 : ℂ) ^ (-s) * ((16 : ℂ) ^ (3 : ℂ))⁻¹ := by
      calc (16 : ℂ) ^ (-s - 3) = (16 : ℂ) ^ (-s + (-3 : ℂ)) := by rw [sub_eq_add_neg]
        _ = (16 : ℂ) ^ (-s) * (16 : ℂ) ^ (-3 : ℂ) := Complex.cpow_add _ _ (by norm_num)
        _ = (16 : ℂ) ^ (-s) * ((16 : ℂ) ^ (3 : ℂ))⁻¹ := by rw [Complex.cpow_neg (16 : ℂ) (3 : ℂ)]
    rw [h, show (16 : ℂ) ^ (3 : ℂ) = 4096 by norm_cast, h16_m]; ring
  have ht3_le : ‖(1 / 720 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (L16 : ℂ)) * (16 : ℂ) ^ (-s - 3)‖ ≤ 1 / 1000 := by
    have hs_re : s.re = 1 / 2 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hn_s : ‖s‖ ≤ 1414 / 100 := by
      have hsq : ‖s‖ ^ 2 ≤ (1414 / 100 : ℝ) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, hs_re, hs_im]; nlinarith
      nlinarith [norm_nonneg s]
    have hn_s1 : ‖s + 1‖ ≤ 1421 / 100 := by
      have hsq : ‖s + 1‖ ^ 2 ≤ (1421 / 100 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [hs_re, hs_im]; nlinarith
      nlinarith [norm_nonneg (s + 1)]
    have hn_s2 : ‖s + 2‖ ≤ 1435 / 100 := by
      have hsq : ‖s + 2‖ ^ 2 ≤ (1435 / 100 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [hs_re, hs_im]; nlinarith
      nlinarith [norm_nonneg (s + 2)]
    have hB : ‖3 * s ^ 2 + 6 * s + 2‖ ≤ 700 := by
      refine le_trans (norm_add_le _ _) ?_
      refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
      rw [norm_mul, norm_pow, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, show ‖(6 : ℂ)‖ = 6 by norm_num,
          show ‖(2 : ℂ)‖ = 2 by norm_num]
      nlinarith [norm_nonneg s]
    have hC : ‖s * (s + 1) * (s + 2)‖ ≤ 3000 := by
      simp only [norm_mul]
      have h1 := mul_le_mul hn_s hn_s1 (norm_nonneg _) (by norm_num)
      have h2 := mul_le_mul h1 hn_s2 (norm_nonneg _) (by norm_num)
      linarith
    have hL16_nn : 0 ≤ L16 := Real.log_nonneg (by norm_num)
    have hL16_le : L16 ≤ 278 / 100 := log16_le
    have hpow : ‖(16 : ℂ) ^ (-s - 3)‖ = 1 / 16384 := by
      rw [h16_m3, norm_mul, show ‖(1 / 16384 : ℂ)‖ = 1 / 16384 by norm_num]
      have hunit : ‖(c16 : ℂ) - (s16 : ℂ) * Complex.I‖ = 1 := by
        have hsq : ‖(c16 : ℂ) - (s16 : ℂ) * Complex.I‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
          have hpy := Real.cos_sq_add_sin_sq (t * L16)
          dsimp only [c16, s16]; nlinarith
        nlinarith [norm_nonneg ((c16 : ℂ) - (s16 : ℂ) * Complex.I)]
      rw [hunit, mul_one]
    rw [norm_mul, norm_mul, show ‖(1 / 720 : ℂ)‖ = 1 / 720 by norm_num, hpow]
    have hsub : ‖(3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (L16 : ℂ)‖ ≤ 9100 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, Complex.norm_of_nonneg hL16_nn]
      nlinarith [norm_nonneg (s * (s + 1) * (s + 2))]
    linarith
  set invD1 := (1 / 4 + t * t : ℝ)⁻¹
  set uRe := -(invD1 / 2)
  set uIm := -(t * invD1)
  set u2Re := uRe * uRe - uIm * uIm
  set u2Im := (2 : ℤ) * (uRe * uIm)
  set gRe := -(L16 * uRe + u2Re)
  set gIm := -(L16 * uIm + u2Im)
  have hq4 : (Iv.pt (D / 4 : ℕ)).Mem (1 / 4 : ℝ) := by
    have : (((D / 4 : ℕ) : ℤ) : ℝ) / (D : ℝ) = 1 / 4 := by norm_num [D]
    rw [← this]; exact Iv.pt_mem _
  have ht2 := ht.mul_mem ht
  have hden := hq4.add_mem ht2
  have hden_pos : 0 < ((Iv.pt (D / 4 : ℕ)).add (tIv.mul tIv)).lo := by
    have hlohi : tIv.lo ≤ tIv.hi := by
      have : (tIv.lo : ℝ) / (D : ℝ) ≤ (tIv.hi : ℝ) / (D : ℝ) := le_trans ht.1 ht.2
      have : (tIv.lo : ℝ) ≤ (tIv.hi : ℝ) := (div_le_div_iff_of_pos_right D_pos).mp this
      exact_mod_cast this
    have hnn : 0 ≤ (tIv.mul tIv).lo := by
      unfold Iv.mul floorDiv; dsimp only
      have h1 : 0 ≤ min (min (tIv.lo * tIv.lo) (tIv.lo * tIv.hi)) (min (tIv.hi * tIv.lo) (tIv.hi * tIv.hi)) := by
        refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> nlinarith
      exact Int.ediv_nonneg h1 (by positivity)
    simp only [Iv.add, Iv.pt]; dsimp only [D]; omega
  have hinvD1 := hden.invPos_mem hden_pos
  have huRe := (hinvD1.divNat_mem (by norm_num : 0 < 2)).neg_mem
  have huIm := (ht.mul_mem hinvD1).neg_mem
  have hu2Re := (huRe.mul_mem huRe).sub_mem (huIm.mul_mem huIm)
  have hu2Im := (huRe.mul_mem huIm).mulInt_mem 2
  have hgRe := ((hL16_mem.mul_mem huRe).add_mem hu2Re).neg_mem
  have hgIm := ((hL16_mem.mul_mem huIm).add_mem hu2Im).neg_mem
  have hdSum := hsum_mem.sub_mem ((hL16_mem.mul_mem hcs16.1).divNat_mem (by norm_num : 0 < 8))
  have hdt1 := ((hcs16.1.mul_mem hgRe).add_mem (hcs16.2.mul_mem hgIm)).mulInt_mem 4
  have hdt2 := ((hcs16.1.mul_mem (Iv.one_mem.sub_mem (hL16_mem.divNat_mem (by norm_num : 0 < 2)))).sub_mem
    (hcs16.2.mul_mem (ht.mul_mem hL16_mem))).divNat_mem (by norm_num : 0 < 768)
  have hmain_mem : (evalDM16Approx tIv).Mem
      (((-∑ n ∈ Finset.Icc (2 : ℕ) 15, (Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ) * Real.cos (t * Real.log (n : ℝ))) -
        L16 * c16 / 8) +
      ((4 : ℤ) * (c16 * gRe + s16 * gIm)) +
      ((c16 * (1 - L16 / 2) - s16 * (t * L16)) / 768)) :=
    (hdSum.add_mem hdt1).add_mem hdt2
  have hd_pos : 0 < (1 / 4 + t * t : ℝ) := by positivity
  have hmain_eq : (zetaMain16' s).re =
      (((-∑ n ∈ Finset.Icc (2 : ℕ) 15, (Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ) * Real.cos (t * Real.log (n : ℝ))) -
        L16 * c16 / 8) +
      ((4 : ℤ) * (c16 * gRe + s16 * gIm)) +
      ((c16 * (1 - L16 / 2) - s16 * (t * L16)) / 768)) -
      ((1 / 720 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (L16 : ℂ)) * (16 : ℂ) ^ (-s - 3)).re := by
    unfold zetaMain16'
    have hsum_re : (∑ n ∈ Finset.Icc (2 : ℕ) 15, (-(Real.log (n : ℝ) : ℂ)) * (n : ℂ) ^ (-s)).re =
        -∑ n ∈ Finset.Icc (2 : ℕ) 15, (Real.sqrt (n : ℝ))⁻¹ * Real.log (n : ℝ) * Real.cos (t * Real.log (n : ℝ)) := by
      rw [Complex.re_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [cpow_nat_half_im n hn1 t, ← Complex.ofReal_inv]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have h16_0_re : (((L16 : ℂ) / 2) * (16 : ℂ) ^ (-s)).re = L16 * c16 / 8 := by
      rw [h16_m, show ((L16 : ℂ) / 2) * (1 / 4 * ((c16 : ℂ) - (s16 : ℂ) * Complex.I)) =
          ((L16 : ℂ) * ((c16 : ℂ) - (s16 : ℂ) * Complex.I)) / ((8 : ℝ) : ℂ) by push_cast; ring,
          Complex.div_ofReal_re]
      simp [Complex.mul_re]
    have hs_re : s.re = 1 / 2 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hinv_eq : (s - 1)⁻¹ = (uRe : ℂ) + (uIm : ℂ) * Complex.I := by
      have hne : s - 1 ≠ 0 := by intro h; have := congr_arg Complex.re h; simp [hs_re] at this; norm_num at this
      apply mul_left_cancel₀ hne
      rw [mul_inv_cancel₀ hne]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.one_im, Complex.add_im,
          Complex.mul_im, hs_re, hs_im, uRe, uIm, invD1]
        field_simp [ne_of_gt hd_pos]; ring
      · simp only [Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.one_im, Complex.add_im,
          Complex.mul_re, hs_re, hs_im, uRe, uIm, invD1]
        field_simp [ne_of_gt hd_pos]; ring
    have h16_1_re : ((16 : ℂ) ^ (1 - s) * (-(L16 : ℂ) / (s - 1) - 1 / (s - 1) ^ 2)).re =
        (4 : ℤ) * (c16 * gRe + s16 * gIm) := by
      have hsub : -(L16 : ℂ) / (s - 1) - 1 / (s - 1) ^ 2 = (gRe : ℂ) + (gIm : ℂ) * Complex.I := by
        rw [div_eq_mul_inv, one_div, ← inv_pow, hinv_eq]
        apply Complex.ext
        · simp [gRe, u2Re, pow_two, Complex.mul_re]; ring
        · simp [gIm, u2Im, pow_two, Complex.mul_im]; ring
      rw [h16_1, hsub]
      simp [Complex.mul_re]; ring
    have h16_2_re : ((1 / 12 : ℂ) * (1 - s * (L16 : ℂ)) * (16 : ℂ) ^ (-s - 1)).re =
        (c16 * (1 - L16 / 2) - s16 * (t * L16)) / 768 := by
      rw [h16_m1, show (1 / 12 : ℂ) * (1 - s * (L16 : ℂ)) * (1 / 64 * ((c16 : ℂ) - (s16 : ℂ) * Complex.I)) =
          ((1 - s * (L16 : ℂ)) * ((c16 : ℂ) - (s16 : ℂ) * Complex.I)) / ((768 : ℝ) : ℂ) by push_cast; ring,
          Complex.div_ofReal_re]
      simp [s, Complex.mul_re, Complex.mul_im]; ring
    simp only [Complex.add_re, Complex.sub_re]
    rw [hsum_re, h16_0_re, h16_1_re, h16_2_re]
  have ht3_re : |((1 / 720 : ℂ) * ((3 * s ^ 2 + 6 * s + 2) - s * (s + 1) * (s + 2) * (L16 : ℂ)) * (16 : ℂ) ^ (-s - 3)).re| ≤
      1 / 1000 :=
    le_trans (Complex.abs_re_le_norm _) ht3_le
  rw [hmain_eq]
  linarith [hmain_mem.1, (abs_le.mp ht3_re).2]

theorem zeta_line_ne_zero_fourteen {t : ℝ} (ht0 : 14 < t) (ht : t ≤ 14.13) :
    riemannZeta (1 / 2 + (t : ℂ) * Complex.I) ≠ 0 := by
  have hD : (0 : ℝ) < (D : ℝ) := D_pos
  have hdM_nn : ∀ u ∈ Set.Icc (14 : ℝ) 14.13, 0 ≤ (zetaMain16' (1 / 2 + (u : ℂ) * Complex.I)).re := by
    intro u ⟨hu0, hu1⟩
    set j : ℕ := min 15 ⌊(u - 14) * (1600 / 13 : ℝ)⌋₊
    have hj16 : j < 16 := lt_of_le_of_lt (min_le_left 15 _) (by norm_num)
    set tj : ℝ := ((14 * 3200 + (2 * (j : ℤ) + 1) * 13 : ℤ) : ℝ) / (3200 : ℝ)
    have htj_eq : tj = 14 + (2 * (j : ℝ) + 1) * 13 / 3200 := by
      dsimp only [tj]; push_cast; ring
    have htj_mem : tj ∈ Set.Icc (14 : ℝ) 14.13 := by
      rw [htj_eq]; constructor
      · have hpos : 0 ≤ (2 * (j : ℝ) + 1) * 13 / 3200 := by positivity
        linarith
      · have hj15 : (j : ℝ) ≤ 15 := by exact_mod_cast (Nat.lt_succ_iff.mp hj16)
        linarith
    have hdist : |u - tj| ≤ 13 / 3200 := by
      rw [htj_eq, abs_le]
      by_cases hfl : ⌊(u - 14) * (1600 / 13 : ℝ)⌋₊ ≤ 15
      · have hj_eq : j = ⌊(u - 14) * (1600 / 13 : ℝ)⌋₊ := min_eq_right hfl
        rw [hj_eq]
        have hlo := Nat.floor_le (by linarith : 0 ≤ (u - 14) * (1600 / 13 : ℝ))
        have hhi := Nat.lt_floor_add_one ((u - 14) * (1600 / 13 : ℝ))
        constructor <;> linarith
      · have hj_eq : j = 15 := min_eq_left (by omega)
        rw [hj_eq]
        have h16 : (16 : ℝ) ≤ (u - 14) * (1600 / 13 : ℝ) := by
          have : 16 ≤ ⌊(u - 14) * (1600 / 13 : ℝ)⌋₊ := by omega
          have : (16 : ℝ) ≤ (⌊(u - 14) * (1600 / 13 : ℝ)⌋₊ : ℝ) := by exact_mod_cast this
          linarith [Nat.floor_le (by linarith : 0 ≤ (u - 14) * (1600 / 13 : ℝ))]
        push_cast; constructor <;> linarith
    have hall := List.all_eq_true.mp checkDM16Grid_ok j (List.mem_range.mpr hj16)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    have htj_iv : (gridTIv j).Mem tj := ratIv_mem _ (by norm_num : 0 < 3200)
    have htj_lo : 0 < (gridTIv j).lo := by
      unfold gridTIv ratIv floorDiv; dsimp only [D]; omega
    have hdm_tj := evalDM16Approx_le htj_iv htj_lo htj_mem.1 htj_mem.2 hall.1
    have hlo_ge : (12000000 : ℝ) / (D : ℝ) ≤ ((evalDM16Approx (gridTIv j)).lo : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hall.2) hD.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v : ℝ => (zetaMain16' (1 / 2 + (v : ℂ) * Complex.I)).re)
      (f' := fun v : ℝ => -(zetaMain16'' (1 / 2 + (v : ℂ) * Complex.I)).im)
      (s := Set.Icc (14 : ℝ) 14.13) (C := 115)
      (fun v _ => (hasDerivAt_dM16 v).hasDerivWithinAt)
      (fun v hv => by
        rw [Real.norm_eq_abs, abs_neg]
        exact le_trans (Complex.abs_im_le_norm _) (zetaMain16''_norm_le hv.1 hv.2))
      (convex_Icc 14 14.13) htj_mem ⟨hu0, hu1⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hnum : (12000000 : ℝ) / (D : ℝ) - 1 / 1000 - 115 * (13 / 3200) ≥ 0 := by norm_num [D]
    linarith [(abs_le.mp hmvt).1, hdist, hdm_tj, hlo_ge, hnum]
  have hmono : MonotoneOn M16 (Set.Icc (14 : ℝ) 14.13) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 14 14.13)
    · exact fun x _ => (hasDerivAt_M16 x).continuousAt.continuousWithinAt
    · exact fun x _ => (hasDerivAt_M16 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hasDerivAt_M16 x).deriv]
      exact hdM_nn x (interior_subset hx)
  have hM_le : M16 t ≤ M16 14.13 := hmono ⟨ht0.le, ht⟩ ⟨by norm_num, le_rfl⟩ ht
  have hchk := checkM16_1413_ok
  unfold checkM16_1413 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have ht1413_mem : t1413Iv.Mem (14.13 : ℝ) := by
    have : (1413 : ℝ) / (100 : ℝ) = (14.13 : ℝ) := by norm_num
    rw [← this]; exact ratIv_mem 1413 (by norm_num : 0 < 100)
  have ht1413_lo : 0 < t1413Iv.lo := by decide
  have hM1413 : M16 14.13 ≤ (-50000 : ℝ) / (D : ℝ) := by
    have h1 := (evalM16_mem ht1413_mem ht1413_lo hchk.1).2
    have h2 : ((evalM16 t1413Iv).hi : ℝ) / (D : ℝ) ≤ (-50000 : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk.2) hD.le
    linarith
  have hs_re : (0 : ℝ) < (1 / 2 + (t : ℂ) * Complex.I).re := by simp
  have hs1 : (1 / 2 + (t : ℂ) * Complex.I) ≠ 1 := by
    intro h; have := congr_arg Complex.re h; simp at this
  have hzeta := riemannZeta_eq_zetaEM16 hs_re hs1
  have hrem := zetaRem16_norm_le ht0.le ht
  have hrem_im : (zetaRem16 (1 / 2 + (t : ℂ) * Complex.I)).im ≤ 20000 / (D : ℝ) :=
    le_trans (le_abs_self _) (le_trans (Complex.abs_im_le_norm _) hrem)
  have him_neg : (riemannZeta (1 / 2 + (t : ℂ) * Complex.I)).im < 0 := by
    rw [hzeta, zetaEM16, Complex.add_im]
    change M16 t + (zetaRem16 (1 / 2 + (t : ℂ) * Complex.I)).im < 0
    have hneg : (-50000 : ℝ) / (D : ℝ) + 20000 / (D : ℝ) < 0 := by norm_num [D]
    linarith
  intro hzero
  rw [hzero, Complex.zero_im] at him_neg
  exact lt_irrefl 0 him_neg

end Zeta14Engine

open Complex
open scoped ComplexConjugate

theorem solution {t : ℝ} (ht0 : 14 < t) (ht : t ≤ 14.13) :
    riemannZeta (1 / 2 + t * I) ≠ 0 :=
  Zeta14Engine.zeta_line_ne_zero_fourteen ht0 ht

