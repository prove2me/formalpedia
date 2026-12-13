-- Prove2me | solution 1 for MagicSquares.TypeP.linSq_hasPBlockProperty_v3
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T15:49:25.561474+00:00
-- url     : https://prove2.me/submissions/63e1d3e5-7b38-4118-990f-d998f45e6007

import Definitions.hex_af.hex_20.Def_LorchLinear_v3

set_option autoImplicit false

namespace MagicSquares
namespace TypeP

open Finset

variable {p r : ℕ} [Fact p.Prime]

def dg (a s : ℕ) : ZMod p := ((a / p ^ s : ℕ) : ZMod p)

lemma dg_zero (a : ℕ) : dg (p := p) a 0 = (a : ZMod p) := by simp [dg]

lemma dg_eq_zero {a : ℕ} (h : a < p ^ r) : dg (p := p) a r = 0 := by
  rw [dg, Nat.div_eq_of_lt h]; simp

variable {A : Type*} [AddCommGroup A]

lemma sum_range_telescope (f : ℕ → A) (n : ℕ) :
    ∑ t ∈ range n, (f t - f (t + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; abel

lemma sum_range_ite_telescope (f : ℕ → A) {m n : ℕ} (hmn : m ≤ n) :
    ∑ t ∈ range n, (if m ≤ t then f t - f (t + 1) else 0) = f m - f n := by
  induction n, hmn using Nat.le_induction with
  | base =>
      rw [Finset.sum_eq_zero]
      · simp
      · intro t ht
        have h : ¬ (m ≤ t) := by
          simp only [mem_range] at ht
          omega
        simp [h]
  | succ n hmn ih =>
      rw [sum_range_succ, ih, if_pos hmn]; abel

lemma sum_range_ite_shift (cc : A) (hr : 0 < r) :
    ∑ t ∈ range r, (if t + 1 = r then cc else 0) = cc := by
  have h : ∀ t, (t + 1 = r) ↔ (t = r - 1) := fun t => by omega
  simp only [h]
  rw [Finset.sum_eq_single (r - 1)]
  · simp
  · intro b _ hb; simp [hb]
  · intro hmem; exact absurd (by simp [hr]) hmem

lemma sum_range_ite_shift_two (cc : A) (hr : 2 ≤ r) :
    ∑ t ∈ range r, (if t + 2 = r then cc else 0) = cc := by
  have h : ∀ t, (t + 2 = r) ↔ (t = r - 2) := fun t => by omega
  simp only [h]
  rw [Finset.sum_eq_single (r - 2)]
  · simp
  · intro b _ hb; simp [hb]
  · intro hmem; exact absurd (by simp only [mem_range]; omega) hmem

/-- The `t`-th coordinate of `L̃⁻¹ v`, for one half of the digit vector. -/
def hstep (F : ℕ → ZMod p) (cc : ZMod p) (t : ℕ) : ZMod p :=
  F t - F (t + 1) + cc * (if t + 1 = r then 1 else 0) - cc * (if t + 2 = r then 1 else 0)

lemma hstep_sum (hr : 2 ≤ r) (F : ℕ → ZMod p) (cc : ZMod p) :
    ∑ t ∈ range r, hstep (p := p) (r := r) F cc t = F 0 - F r := by
  have hr1 : 0 < r := by omega
  simp only [hstep]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_telescope, sum_range_ite_shift (cc := (1 : ZMod p)) hr1,
    sum_range_ite_shift_two (cc := (1 : ZMod p)) hr]
  ring

lemma hstep_apply (hr : 2 ≤ r) (F : ℕ → ZMod p) (cc : ZMod p) {a : ℕ} (ha : a < r) :
    ∑ t ∈ range r, (if a + t + 2 > r then hstep (p := p) (r := r) F cc t else 0)
      = F (r - 1 - a) - F r + cc * (if a = 0 then 1 else 0) := by
  have hr1 : 0 < r := by omega
  have hcond : ∀ t, (a + t + 2 > r) ↔ (r - 1 - a ≤ t) := fun t => by omega
  have hm : r - 1 - a ≤ r := by omega
  simp only [hcond]
  have hsplit : ∀ t, (if (r - 1 - a) ≤ t then hstep (p := p) (r := r) F cc t else 0)
      = (if (r - 1 - a) ≤ t then F t - F (t + 1) else 0)
        + cc * (if (r - 1 - a) ≤ t then (if t + 1 = r then 1 else 0) else 0)
        - cc * (if (r - 1 - a) ≤ t then (if t + 2 = r then 1 else 0) else 0) := by
    intro t
    by_cases h : (r - 1 - a) ≤ t <;> simp [hstep, h]
  rw [Finset.sum_congr rfl (fun t _ => hsplit t), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_ite_telescope (f := F) hm]
  have hS1 : ∑ t ∈ range r, (if (r - 1 - a) ≤ t then (if t + 1 = r then 1 else 0) else 0)
      = (1 : ZMod p) := by
    rw [Finset.sum_congr rfl (fun t _ => ?_), sum_range_ite_shift (cc := (1 : ZMod p)) hr1]
    by_cases h : t + 1 = r
    · have h2 : r - 1 - a ≤ t := by omega
      simp [h, h2]
    · simp [h]
  have hS2 : ∑ t ∈ range r, (if (r - 1 - a) ≤ t then (if t + 2 = r then 1 else 0) else 0)
      = (if a = 0 then 0 else 1 : ZMod p) := by
    rw [Finset.sum_congr rfl (fun t _ => ?_),
      sum_range_ite_shift_two (cc := (if a = 0 then 0 else 1 : ZMod p)) hr]
    by_cases h : t + 2 = r
    · by_cases ha0 : a = 0
      · have ht : t + 1 < r := by omega
        simp [h, ha0, ht]
      · have hle : r - 1 - a ≤ t := by omega
        simp [h, ha0, hle]
    · simp [h]
  rw [hS1, hS2]
  by_cases ha0 : a = 0 <;> simp [ha0]

/-- `Lfull` with values in `ZMod p`. -/
def LfullZ (a k : Fin (2 * r)) : ZMod p := ((Lfull r a k : ℕ) : ZMod p)

/-- `L̃` with values in `ZMod p`. -/
def Lt (a k : Fin (2 * r)) : ZMod p := ((Ltilde r a k : ℤ) : ZMod p)

/-- The candidate for `M⁻¹ · locVec i j`, before undoing the column operations. -/
def yVec (i j : ℕ) : Fin (2 * r) → ZMod p :=
  fun k =>
    if k.val < r then hstep (p := p) (r := r) (dg (p := p) j) ((i : ZMod p) + (j : ZMod p)) k.val
    else hstep (p := p) (r := r) (dg (p := p) i) ((i : ZMod p) + (j : ZMod p)) (k.val - r)

lemma yVec_low {i j : ℕ} {k : Fin (2 * r)} (hk : k.val < r) :
    yVec (p := p) (r := r) i j k
      = hstep (p := p) (r := r) (dg (p := p) j) ((i : ZMod p) + (j : ZMod p)) k.val := by
  simp only [yVec, hk, if_true]

lemma yVec_high {i j : ℕ} {k : Fin (2 * r)} (hk : ¬ k.val < r) :
    yVec (p := p) (r := r) i j k
      = hstep (p := p) (r := r) (dg (p := p) i) ((i : ZMod p) + (j : ZMod p)) (k.val - r) := by
  simp only [yVec, hk, if_false]

lemma yVec_at_low {i j : ℕ} (t : ℕ) (ht : t < r) :
    yVec (p := p) (r := r) i j ⟨t, by omega⟩
      = hstep (p := p) (r := r) (dg (p := p) j) ((i : ZMod p) + (j : ZMod p)) t := by
  rw [yVec_low (p := p) (r := r) (by omega)]

lemma yVec_at_high {i j : ℕ} (t : ℕ) (ht : t < r) :
    yVec (p := p) (r := r) i j ⟨r + t, by omega⟩
      = hstep (p := p) (r := r) (dg (p := p) i) ((i : ZMod p) + (j : ZMod p)) t := by
  rw [yVec_high (p := p) (r := r) (by simp)]
  simp only [Fin.val_mk]
  congr 1
  omega

lemma LfullZ_zero_low {a s : Fin (2 * r)} (ha : a.val < r) (hs : s.val < r) :
    LfullZ (p := p) (r := r) a s = 0 := by
  have h1 : ¬ (r ≤ s.val) := by omega
  have h2 : ¬ (r ≤ a.val) := by omega
  simp only [LfullZ, Lfull]
  simp [h1, h2]

lemma LfullZ_apply_top {a : Fin (2 * r)} (ha : a.val < r) (t : ℕ) (ht : t < r) :
    LfullZ (p := p) (r := r) a ⟨r + t, by omega⟩ = if a.val + t + 2 > r then 1 else 0 := by
  have h2 : ¬ (r ≤ a.val) := by omega
  simp only [LfullZ, Lfull]
  have hsub : (r + t) - r = t := by omega
  simp [h2, hsub, ha]

lemma LfullZ_apply_bot {a : Fin (2 * r)} (ha : r ≤ a.val) (t : ℕ) (ht : t < r) :
    LfullZ (p := p) (r := r) a ⟨t, by omega⟩ = if (a.val - r) + t + 2 > r then 1 else 0 := by
  have h1 : ¬ (r ≤ t) := by omega
  simp only [LfullZ, Lfull]
  simp [ha, h1, ht]

lemma LfullZ_zero_high {a s : Fin (2 * r)} (ha : r ≤ a.val) (hs : r ≤ s.val) :
    LfullZ (p := p) (r := r) a s = 0 := by
  have h1 : ¬ (s.val < r) := by omega
  simp only [LfullZ, Lfull]
  simp [ha, h1]

/-! ## Splitting a `Fin (2r)`-sum into two consecutive ranges -/

/-- A `Fin n`-indexed summand, extended by zero to all of `ℕ`. -/
def gfun {n : ℕ} (g : Fin n → ZMod p) (s : ℕ) : ZMod p := if h : s < n then g ⟨s, h⟩ else 0

lemma gfun_of_lt {n : ℕ} (g : Fin n → ZMod p) {s : ℕ} (h : s < n) :
    gfun g s = g ⟨s, h⟩ := by
  simp only [gfun, h, dif_pos]

lemma fin_sum_eq_range {n : ℕ} (g : Fin n → ZMod p) :
    ∑ k : Fin n, g k = ∑ s ∈ range n, gfun g s := by
  rw [← Fin.sum_univ_eq_sum_range (fun s => gfun g s) n]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [gfun_of_lt _ k.isLt]

lemma mulVec_eq_sum_range {i j : ℕ} (a : Fin (2 * r)) :
    Matrix.mulVec (LfullZ (p := p) (r := r)) (yVec (p := p) (r := r) i j) a
      = ∑ s ∈ range (2 * r),
          gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) s := by
  rw [show Matrix.mulVec (LfullZ (p := p) (r := r)) (yVec (p := p) (r := r) i j) a
      = ∑ k : Fin (2 * r),
          LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k from rfl]
  exact fin_sum_eq_range _

/-! ## The matrix–vector computation -/

lemma LfullZ_mulVec_low {i j : ℕ} (hr : 2 ≤ r) {a : Fin (2 * r)} (ha : a.val < r) :
    Matrix.mulVec (LfullZ (p := p) (r := r)) (yVec (p := p) (r := r) i j) a
      = dg (p := p) i (r - 1 - a.val) - dg (p := p) i r
        + ((i : ZMod p) + (j : ZMod p)) * (if a.val = 0 then 1 else 0) := by
  rw [mulVec_eq_sum_range]
  rw [show (∑ s ∈ range (2 * r),
        gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) s)
      = (∑ s ∈ range r,
          gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) s)
        + ∑ t ∈ range r,
          gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) (r + t) from by
    have h := Finset.sum_range_add
      (f := fun s => gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) s) r r
    rwa [show r + r = 2 * r by ring] at h]
  have hzero : ∑ s ∈ range r,
      gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) s = 0 := by
    rw [Finset.sum_eq_zero]
    intro s hs
    simp only [mem_range] at hs
    rw [gfun_of_lt _ (by omega), LfullZ_zero_low (p := p) (r := r) ha hs, zero_mul]
  rw [hzero, zero_add]
  have hstep : ∀ t ∈ range r,
      gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) (r + t)
      = (if a.val + t + 2 > r then
          hstep (p := p) (r := r) (dg (p := p) i) ((i : ZMod p) + (j : ZMod p)) t else 0) := by
    intro t ht
    simp only [mem_range] at ht
    rw [gfun_of_lt _ (by omega), LfullZ_apply_top (p := p) (r := r) ha t ht,
      yVec_at_high (p := p) (r := r) (i := i) (j := j) t ht]
    by_cases h : a.val + t + 2 > r <;> simp [h]
  rw [Finset.sum_congr rfl hstep, hstep_apply (p := p) (r := r) hr (dg (p := p) i) _ ha]

lemma LfullZ_mulVec_high {i j : ℕ} (hr : 2 ≤ r) {a : Fin (2 * r)} (ha : r ≤ a.val) :
    Matrix.mulVec (LfullZ (p := p) (r := r)) (yVec (p := p) (r := r) i j) a
      = dg (p := p) j (r - 1 - (a.val - r)) - dg (p := p) j r
        + ((i : ZMod p) + (j : ZMod p)) * (if a.val - r = 0 then 1 else 0) := by
  rw [mulVec_eq_sum_range]
  rw [show (∑ s ∈ range (2 * r),
        gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) s)
      = (∑ s ∈ range r,
          gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) s)
        + ∑ t ∈ range r,
          gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) (r + t) from by
    have h := Finset.sum_range_add
      (f := fun s => gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) s) r r
    rwa [show r + r = 2 * r by ring] at h]
  have hzero : ∑ t ∈ range r,
      gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) (r + t) = 0 := by
    rw [Finset.sum_eq_zero]
    intro t ht
    simp only [mem_range] at ht
    rw [gfun_of_lt _ (by omega),
      LfullZ_zero_high (p := p) (r := r) ha (by simp), zero_mul]
  rw [hzero, add_zero]
  have hstep : ∀ s ∈ range r,
      gfun (fun k => LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k) s
      = (if (a.val - r) + s + 2 > r then
          hstep (p := p) (r := r) (dg (p := p) j) ((i : ZMod p) + (j : ZMod p)) s else 0) := by
    intro s hs
    simp only [mem_range] at hs
    rw [gfun_of_lt _ (by omega), LfullZ_apply_bot (p := p) (r := r) ha s hs,
      yVec_at_low (p := p) (r := r) (i := i) (j := j) s hs]
    by_cases h : (a.val - r) + s + 2 > r <;> simp [h]
  rw [Finset.sum_congr rfl hstep, hstep_apply (p := p) (r := r) hr (dg (p := p) j) _ (by omega)]

/-! ## The consistency of the digit vector and the `L̃` identity -/

lemma sum_yVec {i j : ℕ} (hr : 2 ≤ r) (hi : i < p ^ r) (hj : j < p ^ r) :
    ∑ k : Fin (2 * r), yVec (p := p) (r := r) i j k = (i : ZMod p) + (j : ZMod p) := by
  rw [fin_sum_eq_range]
  rw [show (∑ s ∈ range (2 * r), gfun (yVec (p := p) (r := r) i j) s)
      = (∑ s ∈ range r, gfun (yVec (p := p) (r := r) i j) s)
        + ∑ t ∈ range r, gfun (yVec (p := p) (r := r) i j) (r + t) from by
    have h := Finset.sum_range_add (f := fun s => gfun (yVec (p := p) (r := r) i j) s) r r
    rwa [show r + r = 2 * r by ring] at h]
  have h1 : ∑ s ∈ range r, gfun (yVec (p := p) (r := r) i j) s
      = (j : ZMod p) := by
    have h : ∑ s ∈ range r, gfun (yVec (p := p) (r := r) i j) s
        = ∑ s ∈ range r,
            hstep (p := p) (r := r) (dg (p := p) j) ((i : ZMod p) + (j : ZMod p)) s := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      simp only [mem_range] at hs
      rw [gfun_of_lt _ (by omega), yVec_at_low (p := p) (r := r) (i := i) (j := j) s hs]
    rw [h, hstep_sum hr, dg_zero, dg_eq_zero hj, sub_zero]
  have h2 : ∑ t ∈ range r, gfun (yVec (p := p) (r := r) i j) (r + t)
      = (i : ZMod p) := by
    have h : ∑ t ∈ range r, gfun (yVec (p := p) (r := r) i j) (r + t)
        = ∑ t ∈ range r,
            hstep (p := p) (r := r) (dg (p := p) i) ((i : ZMod p) + (j : ZMod p)) t := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      simp only [mem_range] at ht
      rw [gfun_of_lt _ (by omega), yVec_at_high (p := p) (r := r) (i := i) (j := j) t ht]
    rw [h, hstep_sum hr, dg_zero, dg_eq_zero (p := p) (r := r) hi, sub_zero]
  rw [h1, h2]
  ring

/-- The symbol digit vector `yVec` is a solution of `L̃ y = locVec`. -/
theorem Lt_mulVec_yVec {i j : ℕ} (hr : 2 ≤ r) (hi : i < p ^ r) (hj : j < p ^ r) :
    Matrix.mulVec (Lt (p := p) (r := r)) (yVec (p := p) (r := r) i j)
      = locVec (p := p) r i j := by
  funext a
  have hLt : ∀ k, Lt (p := p) (r := r) a k
      = LfullZ (p := p) (r := r) a k - (if a.val = 0 ∨ a.val = r then 1 else 0) := by
    intro k
    simp [Lt, LfullZ, Ltilde]
  have hsum : Matrix.mulVec (Lt (p := p) (r := r)) (yVec (p := p) (r := r) i j) a
      = Matrix.mulVec (LfullZ (p := p) (r := r)) (yVec (p := p) (r := r) i j) a
        - (if a.val = 0 ∨ a.val = r then
            ((i : ZMod p) + (j : ZMod p)) else 0) := by
    rw [show Matrix.mulVec (Lt (p := p) (r := r)) (yVec (p := p) (r := r) i j) a
        = ∑ k : Fin (2 * r), Lt (p := p) (r := r) a k * yVec (p := p) (r := r) i j k from rfl]
    rw [show Matrix.mulVec (LfullZ (p := p) (r := r)) (yVec (p := p) (r := r) i j) a
        = ∑ k : Fin (2 * r),
            LfullZ (p := p) (r := r) a k * yVec (p := p) (r := r) i j k from rfl]
    simp only [hLt, sub_mul, Finset.sum_sub_distrib]
    congr 1
    have hcoe : ∑ k : Fin (2 * r),
        (if a.val = 0 ∨ a.val = r then (1 : ZMod p) else 0) * yVec (p := p) (r := r) i j k
        = if a.val = 0 ∨ a.val = r then
            ∑ k : Fin (2 * r), yVec (p := p) (r := r) i j k else 0 := by
      by_cases hC : (a.val = 0 ∨ a.val = r) <;> simp [hC]
    rw [hcoe, sum_yVec hr hi hj]
  rw [hsum]
  rcases Nat.lt_or_ge a.val r with ha | ha
  · rw [LfullZ_mulVec_low (p := p) (r := r) (i := i) (j := j) hr ha, dg_eq_zero hi]
    have hloc : locVec (p := p) r i j a = dg (p := p) i (r - 1 - a.val) := by
      simp [locVec, dg, ha]
    have hcoe : (if a.val = 0 ∨ a.val = r then ((i : ZMod p) + (j : ZMod p)) else 0)
        = ((i : ZMod p) + (j : ZMod p)) * (if a.val = 0 then 1 else 0) := by
      have hne : a.val ≠ r := by omega
      by_cases h0 : a.val = 0 <;> simp [h0, hne]
    rw [hcoe, hloc]
    ring
  · rw [LfullZ_mulVec_high (p := p) (r := r) (i := i) (j := j) hr ha, dg_eq_zero hj]
    have hloc : locVec (p := p) r i j a = dg (p := p) j (r - 1 - (a.val - r)) := by
      simp [locVec, dg, show ¬ a.val < r by omega]
    have hcoe : (if a.val = 0 ∨ a.val = r then ((i : ZMod p) + (j : ZMod p)) else 0)
        = ((i : ZMod p) + (j : ZMod p)) * (if a.val - r = 0 then 1 else 0) := by
      by_cases hr0 : a.val = r
      · have hz : a.val - r = 0 := by omega
        rw [if_pos (Or.inr hr0), if_pos hz, mul_one]
      · have hC : ¬ (a.val = 0 ∨ a.val = r) := by omega
        have hz : ¬ (a.val - r = 0) := by omega
        rw [if_neg hC, if_neg hz, mul_zero]
    rw [hcoe, hloc]
    ring

/-! ## The two modified columns -/

/-- Coefficients of the first modified column. -/
def vF (k : Fin (2 * r)) : ZMod p := if k.val + 3 ≤ r then (-1 : ZMod p) ^ (r - k.val) else 0

/-- Coefficients of the last modified column. -/
def vL (k : Fin (2 * r)) : ZMod p :=
  if r ≤ k.val ∧ k.val + 3 ≤ 2 * r then (-1 : ZMod p) ^ (2 * r - k.val) else 0

lemma corrFirst_eq (a : Fin (2 * r)) :
    corrFirst (p := p) r a = ∑ k : Fin (2 * r), Lt (p := p) (r := r) a k * vF (p := p) (r := r) k := by
  rw [corrFirst]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [vF, Lt]
  by_cases hk : k.val + 3 ≤ r
  · rw [if_pos hk, if_pos hk, mul_comm]
  · rw [if_neg hk, if_neg hk, mul_zero]

lemma corrLast_eq (a : Fin (2 * r)) :
    corrLast (p := p) r a = ∑ k : Fin (2 * r), Lt (p := p) (r := r) a k * vL (p := p) (r := r) k := by
  rw [corrLast]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [vL, Lt]
  by_cases hk : r ≤ k.val ∧ k.val + 3 ≤ 2 * r
  · rw [if_pos hk, if_pos hk, mul_comm]
  · rw [if_neg hk, if_neg hk, mul_zero]

/-- A single-index sum of an indicator. -/
lemma sum_ite_val_single {g : Fin (2 * r) → ZMod p} (cc : ZMod p) {t : ℕ} (ht : t < 2 * r) :
    ∑ j : Fin (2 * r), (if j.val = t then cc * g j else 0) = cc * g ⟨t, ht⟩ := by
  rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin (2 * r))]
  · simp
  · intro b _ hb
    have h : b.val ≠ t := by
      intro h; exact hb (Fin.ext h)
    simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `LorchM = L̃` followed by the two elementary column operations. -/
theorem LorchM_mulVec (hr : 2 ≤ r) (w : Fin (2 * r) → ZMod p) :
    Matrix.mulVec (LorchM (p := p) r) w
      = Matrix.mulVec (Lt (p := p) (r := r))
          (fun k => w k + vF (p := p) (r := r) k * w ⟨r - 1, by omega⟩
            + vL (p := p) (r := r) k * w ⟨2 * r - 1, by omega⟩) := by
  funext a
  have hexp : ∀ j : Fin (2 * r), LorchM (p := p) r a j
      = Lt (p := p) (r := r) a j + (if j.val = r - 1 then corrFirst (p := p) r a else 0)
        + (if j.val = 2 * r - 1 then corrLast (p := p) r a else 0) := fun j => rfl
  rw [show Matrix.mulVec (LorchM (p := p) r) w a
      = ∑ j : Fin (2 * r), LorchM (p := p) r a j * w j from rfl]
  rw [show Matrix.mulVec (Lt (p := p) (r := r))
      (fun k => w k + vF (p := p) (r := r) k * w ⟨r - 1, by omega⟩
        + vL (p := p) (r := r) k * w ⟨2 * r - 1, by omega⟩) a
      = ∑ k : Fin (2 * r), Lt (p := p) (r := r) a k
          * (w k + vF (p := p) (r := r) k * w ⟨r - 1, by omega⟩
            + vL (p := p) (r := r) k * w ⟨2 * r - 1, by omega⟩) from rfl]
  have hterm : ∀ j : Fin (2 * r), LorchM (p := p) r a j * w j
      = Lt (p := p) (r := r) a j * w j
        + (if j.val = r - 1 then corrFirst (p := p) r a * w j else 0)
        + (if j.val = 2 * r - 1 then corrLast (p := p) r a * w j else 0) := by
    intro j
    have hne1 : ¬ (r - 1 = 2 * r - 1) := by omega
    have hne2 : ¬ (2 * r - 1 = r - 1) := by omega
    by_cases h1 : j.val = r - 1
    · have h2 : ¬ (j.val = 2 * r - 1) := by omega
      simp [hexp j, h1, h2, hne1, hne2]
      ring
    · by_cases h2 : j.val = 2 * r - 1
      · simp [hexp j, h1, h2, hne1, hne2]
        ring
      · simp [hexp j, h1, h2, hne1, hne2]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_ite_val_single (p := p) (r := r) (corrFirst (p := p) r a) (t := r - 1) (by omega),
    sum_ite_val_single (p := p) (r := r) (corrLast (p := p) r a) (t := 2 * r - 1) (by omega),
    corrFirst_eq, corrLast_eq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- The candidate for `M⁻¹ · locVec i j`, after undoing the column operations. -/
def wVec (hr : 2 ≤ r) (i j : ℕ) : Fin (2 * r) → ZMod p :=
  fun k => yVec (p := p) (r := r) i j k
    - vF (p := p) (r := r) k * yVec (p := p) (r := r) i j ⟨r - 1, by omega⟩
    - vL (p := p) (r := r) k * yVec (p := p) (r := r) i j ⟨2 * r - 1, by omega⟩

lemma vF_last (hr : 2 ≤ r) : vF (p := p) (r := r) ⟨r - 1, by omega⟩ = 0 := by
  simp only [vF]
  rw [if_neg (by omega)]

lemma vL_last (hr : 2 ≤ r) : vL (p := p) (r := r) ⟨r - 1, by omega⟩ = 0 := by
  simp only [vL]
  rw [if_neg (by omega)]

lemma vF_top (hr : 2 ≤ r) : vF (p := p) (r := r) ⟨2 * r - 1, by omega⟩ = 0 := by
  simp only [vF]
  rw [if_neg (by omega)]

lemma vL_top (hr : 2 ≤ r) : vL (p := p) (r := r) ⟨2 * r - 1, by omega⟩ = 0 := by
  simp only [vL]
  rw [if_neg (by omega)]

lemma TW_wVec {i j : ℕ} (hr : 2 ≤ r) :
    (fun k => wVec (p := p) (r := r) hr i j k
        + vF (p := p) (r := r) k * wVec (p := p) (r := r) hr i j ⟨r - 1, by omega⟩
        + vL (p := p) (r := r) k * wVec (p := p) (r := r) hr i j ⟨2 * r - 1, by omega⟩)
      = yVec (p := p) (r := r) i j := by
  funext k
  have h1 := vF_last (p := p) (r := r) hr
  have h2 := vL_last (p := p) (r := r) hr
  have h3 := vF_top (p := p) (r := r) hr
  have h4 := vL_top (p := p) (r := r) hr
  simp only [wVec, h1, h2, h3, h4, mul_zero, sub_zero]
  ring

theorem LorchM_mulVec_wVec {i j : ℕ} (hr : 2 ≤ r) (hi : i < p ^ r) (hj : j < p ^ r) :
    Matrix.mulVec (LorchM (p := p) r) (wVec (p := p) (r := r) hr i j)
      = locVec (p := p) r i j := by
  rw [LorchM_mulVec (p := p) (r := r) hr (w := wVec (p := p) (r := r) hr i j),
    TW_wVec (p := p) (r := r) (i := i) (j := j) hr, Lt_mulVec_yVec (p := p) (r := r) hr hi hj]

theorem mulVec_inv_eq_wVec {i j : ℕ} (hr : 2 ≤ r) (hdet : (LorchM (p := p) r).det ≠ 0)
    (hi : i < p ^ r) (hj : j < p ^ r) :
    Matrix.mulVec (LorchM (p := p) r)⁻¹ (locVec (p := p) r i j)
      = wVec (p := p) (r := r) hr i j := by
  have hMM : (LorchM (p := p) r)⁻¹ * LorchM (p := p) r = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  rw [← LorchM_mulVec_wVec (p := p) (r := r) hr hi hj, Matrix.mulVec_mulVec, hMM,
    Matrix.one_mulVec]

/-! ## Sums over a complete residue system -/

lemma natCast_mod_pow {n : ℕ} (hr : 1 ≤ r) : ((n % p ^ r : ℕ) : ZMod p) = (n : ZMod p) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq n (p ^ r)).of_dvd (dvd_pow_self p (by omega))

lemma two_mul_sum_univ_val : 2 * ∑ x : ZMod p, x.val = p * (p - 1) := by
  have h : (∑ x : ZMod p, x.val) = ∑ b ∈ range p, b := by
    refine Finset.sum_bij' (fun (x : ZMod p) (_ : x ∈ univ) => x.val)
      (fun (b : ℕ) (_ : b ∈ range p) => ((b : ℕ) : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_range.mpr a.val_lt
    · intro b _; exact Finset.mem_univ _
    · intro a _; exact ZMod.natCast_zmod_val a
    · intro b hb; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hb)
    · intro a _; rfl
  rw [h]
  have := Finset.sum_range_id_mul_two p
  rw [mul_comm] at this
  exact this

/-- Summing a canonical representative over a complete residue system. -/
lemma sum_range_val_shift (X t : ZMod p) (ht : t ≠ 0) :
    2 * ∑ b ∈ range p, (X + t * ((b : ℕ) : ZMod p)).val = p * (p - 1) := by
  have h1 : ∑ b ∈ range p, (X + t * ((b : ℕ) : ZMod p)).val
      = ∑ x : ZMod p, (X + t * x).val := by
    refine Finset.sum_bij' (fun (b : ℕ) (_ : b ∈ range p) => ((b : ℕ) : ZMod p))
      (fun (x : ZMod p) (_ : x ∈ univ) => x.val) ?_ ?_ ?_ ?_ ?_
    · intro b _; exact Finset.mem_univ _
    · intro x _; exact Finset.mem_range.mpr x.val_lt
    · intro b hb; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hb)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro b _; rfl
  rw [h1]
  have h2 : ∑ x : ZMod p, (X + t * x).val = ∑ y : ZMod p, y.val := by
    refine Finset.sum_bij (fun (x : ZMod p) (_ : x ∈ univ) => X + t * x) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h
      have h' : t * x₁ = t * x₂ := by
        simpa using h
      exact mul_left_cancel₀ ht h'
    · intro y _
      exact ⟨t⁻¹ * (y - X), Finset.mem_univ _,
        show X + t * (t⁻¹ * (y - X)) = y by rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]; abel⟩
    · intro x _; rfl
  rw [h2, two_mul_sum_univ_val]

/-! ## The digit coefficients -/

lemma neg_one_ne_zero : ((-1 : ZMod p)) ≠ 0 := by
  intro h
  exact one_ne_zero (neg_eq_zero.mp h)

lemma neg_one_pow_ne_zero (n : ℕ) : ((-1 : ZMod p)) ^ n ≠ 0 :=
  pow_ne_zero n neg_one_ne_zero

/-- Coefficient of the row index in the `k`-th digit, for `k < r`. -/
def mu (k : Fin (2 * r)) : ZMod p :=
  (if k.val + 1 = r then 1 else 0) - (if k.val + 2 = r then 1 else 0) - vF (p := p) (r := r) k

/-- Coefficient of the column index in the `k`-th digit, for `k ≥ r`. -/
def lam (k : Fin (2 * r)) : ZMod p :=
  (if k.val - r + 1 = r then 1 else 0) - (if k.val - r + 2 = r then 1 else 0)
    - vL (p := p) (r := r) k

lemma mu_of_last {k : Fin (2 * r)} (h : k.val + 1 = r) : mu (p := p) (r := r) k = 1 := by
  have h2 : ¬ (k.val + 2 = r) := by omega
  have h3 : ¬ (k.val + 3 ≤ r) := by omega
  simp only [mu, vF, h2, h3, if_false]
  rw [if_pos h]
  ring

lemma mu_of_second {k : Fin (2 * r)} (h : k.val + 2 = r) : mu (p := p) (r := r) k = -1 := by
  have h1 : ¬ (k.val + 1 = r) := by omega
  have h3 : ¬ (k.val + 3 ≤ r) := by omega
  simp only [mu, vF, h1, h3, if_false]
  rw [if_pos h]
  ring

lemma mu_of_other {k : Fin (2 * r)} (h1 : ¬ (k.val + 1 = r)) (h2 : ¬ (k.val + 2 = r))
    (h3 : k.val + 3 ≤ r) :
    mu (p := p) (r := r) k = -((-1 : ZMod p) ^ (r - k.val)) := by
  simp only [mu, vF, h1, h2, h3, if_false, if_true]
  ring

lemma mu_ne {k : Fin (2 * r)} (hk : k.val < r) : mu (p := p) (r := r) k ≠ 0 := by
  rcases Nat.lt_trichotomy (k.val + 2) r with h | h | h
  · rw [mu_of_other (by omega) (by omega) (by omega)]
    exact neg_ne_zero.mpr (neg_one_pow_ne_zero _)
  · rw [mu_of_second h]
    exact neg_ne_zero.mpr one_ne_zero
  · rw [mu_of_last (by omega)]
    exact one_ne_zero

lemma lam_of_last {k : Fin (2 * r)} (h : k.val - r + 1 = r) : lam (p := p) (r := r) k = 1 := by
  have h2 : ¬ (k.val - r + 2 = r) := by omega
  have hv : vL (p := p) (r := r) k = 0 := by
    simp only [vL]
    rw [if_neg (by omega)]
  simp only [lam, h2, hv, if_false]
  rw [if_pos h]
  ring

lemma lam_of_second {k : Fin (2 * r)} (h : k.val - r + 2 = r) : lam (p := p) (r := r) k = -1 := by
  have h1 : ¬ (k.val - r + 1 = r) := by omega
  have hv : vL (p := p) (r := r) k = 0 := by
    simp only [vL]
    rw [if_neg (by omega)]
  simp only [lam, h1, hv, if_false]
  rw [if_pos h]
  ring

lemma lam_of_other {k : Fin (2 * r)} (hk : r ≤ k.val) (h1 : ¬ (k.val - r + 1 = r))
    (h2 : ¬ (k.val - r + 2 = r)) (h3 : k.val + 3 ≤ 2 * r) :
    lam (p := p) (r := r) k = -((-1 : ZMod p) ^ (2 * r - k.val)) := by
  have hv : vL (p := p) (r := r) k = (-1 : ZMod p) ^ (2 * r - k.val) := by
    simp only [vL]
    rw [if_pos ⟨hk, h3⟩]
  simp only [lam, h1, h2, hv, if_false]
  ring

lemma lam_ne {k : Fin (2 * r)} (hk : r ≤ k.val) : lam (p := p) (r := r) k ≠ 0 := by
  rcases Nat.lt_trichotomy (k.val - r + 2) r with h | h | h
  · rw [lam_of_other hk (by omega) (by omega) (by omega)]
    exact neg_ne_zero.mpr (neg_one_pow_ne_zero _)
  · rw [lam_of_second h]
    exact neg_ne_zero.mpr one_ne_zero
  · rw [lam_of_last (by omega)]
    exact one_ne_zero
/-! ## The dependence of one digit on the two indices -/

lemma wVec_low {i j : ℕ} (hr : 2 ≤ r) (hj : j < p ^ r) {k : Fin (2 * r)} (hk : k.val < r) :
    wVec (p := p) (r := r) hr i j k
      = (dg (p := p) j k.val - dg (p := p) j (k.val + 1)
          - vF (p := p) (r := r) k * dg (p := p) j (r - 1)
          + mu (p := p) (r := r) k * (j : ZMod p))
        + mu (p := p) (r := r) k * (i : ZMod p) := by
  have hv : vL (p := p) (r := r) k = 0 := by
    simp only [vL]
    rw [if_neg (by omega)]
  have hy : yVec (p := p) (r := r) i j ⟨r - 1, by omega⟩
      = dg (p := p) j (r - 1) + ((i : ZMod p) + (j : ZMod p)) := by
    rw [yVec_at_low (p := p) (r := r) (i := i) (j := j) (r - 1) (by omega)]
    simp only [hstep]
    rw [if_pos (by omega : r - 1 + 1 = r), if_neg (by omega : ¬ (r - 1 + 2 = r)),
      show r - 1 + 1 = r by omega, dg_eq_zero hj, sub_zero]
    ring
  simp only [wVec, yVec_low (p := p) (r := r) (i := i) (j := j) hk, hy, hv, mul_zero,
    sub_zero, hstep, mu]
  ring

lemma wVec_high {i j : ℕ} (hr : 2 ≤ r) (hi : i < p ^ r) {k : Fin (2 * r)} (hk : r ≤ k.val) :
    wVec (p := p) (r := r) hr i j k
      = (dg (p := p) i (k.val - r) - dg (p := p) i (k.val - r + 1)
          - vL (p := p) (r := r) k * dg (p := p) i (r - 1)
          + lam (p := p) (r := r) k * (i : ZMod p))
        + lam (p := p) (r := r) k * (j : ZMod p) := by
  have hF : vF (p := p) (r := r) k = 0 := by
    simp only [vF]
    rw [if_neg (by omega)]
  have hy : yVec (p := p) (r := r) i j ⟨2 * r - 1, by omega⟩
      = dg (p := p) i (r - 1) + ((i : ZMod p) + (j : ZMod p)) := by
    rw [yVec_high (p := p) (r := r) (i := i) (j := j) (k := ⟨2 * r - 1, by omega⟩) (by simp only [Fin.val_mk]; omega)]
    simp only [hstep]
    rw [show 2 * r - 1 - r = r - 1 by omega,
      if_pos (by omega : r - 1 + 1 = r), if_neg (by omega : ¬ (r - 1 + 2 = r)),
      show r - 1 + 1 = r by omega, dg_eq_zero hi, sub_zero]
    ring
  simp only [wVec, yVec_high (p := p) (r := r) (i := i) (j := j) (k := k) (by omega), hy, hF,
    mul_zero, zero_mul, sub_zero, zero_sub, hstep, lam]
  ring

/-! ## Per-digit sums over a `p × p` block -/

lemma digit_block_sum {i j : ℕ} {k : Fin (2 * r)} (hr : 2 ≤ r) (hdet : (LorchM (p := p) r).det ≠ 0) :
    2 * (∑ a ∈ range p, ∑ b ∈ range p,
        (wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
          ((cyc (n := p ^ r) (j + b)).val) k).val) = p * (p * (p - 1)) := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hmod : ∀ m : ℕ, ((cyc (n := p ^ r) m).val : ZMod p) = (m : ZMod p) := by
    intro m
    rw [cyc_val, natCast_mod_pow (p := p) (r := r) (by omega)]
  rcases Nat.lt_or_ge k.val r with hk | hk
  · have key : ∀ b : ℕ, 2 * (∑ a ∈ range p,
        (wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
          ((cyc (n := p ^ r) (j + b)).val) k).val) = p * (p - 1) := by
      intro b
      have hcell : ∀ a : ℕ,
          wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
            ((cyc (n := p ^ r) (j + b)).val) k
          = (dg (p := p) ((cyc (n := p ^ r) (j + b)).val) k.val
              - dg (p := p) ((cyc (n := p ^ r) (j + b)).val) (k.val + 1)
              - vF (p := p) (r := r) k * dg (p := p) ((cyc (n := p ^ r) (j + b)).val) (r - 1)
              + mu (p := p) (r := r) k * (j : ZMod p) + mu (p := p) (r := r) k * (b : ZMod p)
              + mu (p := p) (r := r) k * (i : ZMod p))
            + mu (p := p) (r := r) k * (a : ZMod p) := by
        intro a
        rw [wVec_low (p := p) (r := r) (i := (cyc (n := p ^ r) (i + a)).val)
          (j := (cyc (n := p ^ r) (j + b)).val) hr (cyc (n := p ^ r) (j + b)).isLt hk]
        rw [hmod (i + a), hmod (j + b), Nat.cast_add, Nat.cast_add]
        ring
      rw [Finset.sum_congr rfl (fun a _ => by rw [hcell a])]
      exact sum_range_val_shift (p := p)
        (X := dg (p := p) ((cyc (n := p ^ r) (j + b)).val) k.val
          - dg (p := p) ((cyc (n := p ^ r) (j + b)).val) (k.val + 1)
          - vF (p := p) (r := r) k * dg (p := p) ((cyc (n := p ^ r) (j + b)).val) (r - 1)
          + mu (p := p) (r := r) k * (j : ZMod p) + mu (p := p) (r := r) k * (b : ZMod p)
          + mu (p := p) (r := r) k * (i : ZMod p))
        (t := mu (p := p) (r := r) k) (ht := mu_ne (p := p) (r := r) (k := k) hk)
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun b _ => key b)]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  · have key : ∀ a : ℕ, 2 * (∑ b ∈ range p,
        (wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
          ((cyc (n := p ^ r) (j + b)).val) k).val) = p * (p - 1) := by
      intro a
      have hcell : ∀ b : ℕ,
          wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
            ((cyc (n := p ^ r) (j + b)).val) k
          = (dg (p := p) ((cyc (n := p ^ r) (i + a)).val) (k.val - r)
              - dg (p := p) ((cyc (n := p ^ r) (i + a)).val) (k.val - r + 1)
              - vL (p := p) (r := r) k * dg (p := p) ((cyc (n := p ^ r) (i + a)).val) (r - 1)
              + lam (p := p) (r := r) k * (i : ZMod p) + lam (p := p) (r := r) k * (a : ZMod p)
              + lam (p := p) (r := r) k * (j : ZMod p))
            + lam (p := p) (r := r) k * (b : ZMod p) := by
        intro b
        rw [wVec_high (p := p) (r := r) (i := (cyc (n := p ^ r) (i + a)).val)
          (j := (cyc (n := p ^ r) (j + b)).val) hr (cyc (n := p ^ r) (i + a)).isLt hk]
        rw [hmod (j + b), hmod (i + a), Nat.cast_add, Nat.cast_add]
        ring
      rw [Finset.sum_congr rfl (fun b _ => by rw [hcell b])]
      exact sum_range_val_shift (p := p)
        (X := dg (p := p) ((cyc (n := p ^ r) (i + a)).val) (k.val - r)
          - dg (p := p) ((cyc (n := p ^ r) (i + a)).val) (k.val - r + 1)
          - vL (p := p) (r := r) k * dg (p := p) ((cyc (n := p ^ r) (i + a)).val) (r - 1)
          + lam (p := p) (r := r) k * (i : ZMod p) + lam (p := p) (r := r) k * (a : ZMod p)
          + lam (p := p) (r := r) k * (j : ZMod p))
        (t := lam (p := p) (r := r) k) (ht := lam_ne (p := p) (r := r) (k := k) hk)
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun a _ => key a)]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ## The `p × p` property -/

theorem linSq_hasPBlockProperty_v3_of_det (hr : 2 ≤ r) (hdet : (LorchM (p := p) r).det ≠ 0) :
    HasPBlockProperty p (linSq r (LorchM (p := p) r)) := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  intro i j
  have hentry : ∀ (I J : Fin (p ^ r)),
      linSq (p := p) r (LorchM (p := p) r) I J
        = ∑ k : Fin (2 * r), (wVec (p := p) (r := r) hr I.val J.val k).val * p ^ k.val := by
    intro I J
    rw [linSq, symVal, mulVec_inv_eq_wVec (p := p) (r := r) hr hdet I.isLt J.isLt]
  simp only [hentry]
  have hswap : ∑ a ∈ range p, ∑ b ∈ range p,
      ∑ k : Fin (2 * r),
        (wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
          ((cyc (n := p ^ r) (j + b)).val) k).val * p ^ k.val
      = ∑ k : Fin (2 * r), (∑ a ∈ range p, ∑ b ∈ range p,
          (wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
            ((cyc (n := p ^ r) (j + b)).val) k).val) * p ^ k.val := by
    calc ∑ a ∈ range p, ∑ b ∈ range p,
        ∑ k : Fin (2 * r),
          (wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
            ((cyc (n := p ^ r) (j + b)).val) k).val * p ^ k.val
        = ∑ a ∈ range p, ∑ k : Fin (2 * r), ∑ b ∈ range p,
            (wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
              ((cyc (n := p ^ r) (j + b)).val) k).val * p ^ k.val := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          exact Finset.sum_comm
      _ = ∑ k : Fin (2 * r), ∑ a ∈ range p, ∑ b ∈ range p,
            (wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
              ((cyc (n := p ^ r) (j + b)).val) k).val * p ^ k.val :=
          Finset.sum_comm
      _ = ∑ k : Fin (2 * r), (∑ a ∈ range p, ∑ b ∈ range p,
            (wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
              ((cyc (n := p ^ r) (j + b)).val) k).val) * p ^ k.val := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_mul]
  rw [hswap]
  have hgeom : (∑ k : Fin (2 * r), p ^ k.val) * (p - 1) = p ^ (2 * r) - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun s => p ^ s) (2 * r)]
    exact geom_sum_mul_of_one_le (le_of_lt (Fact.out : p.Prime).one_lt) (2 * r)
  have hstep : 2 * (∑ k : Fin (2 * r), (∑ a ∈ range p, ∑ b ∈ range p,
        (wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
          ((cyc (n := p ^ r) (j + b)).val) k).val) * p ^ k.val)
      = p * (p * (p - 1)) * ∑ k : Fin (2 * r), p ^ k.val := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hk := digit_block_sum (p := p) (r := r) (i := i) (j := j) (k := k) hr hdet
    calc 2 * ((∑ a ∈ range p, ∑ b ∈ range p,
            (wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
              ((cyc (n := p ^ r) (j + b)).val) k).val) * p ^ k.val)
        = (2 * (∑ a ∈ range p, ∑ b ∈ range p,
            (wVec (p := p) (r := r) hr ((cyc (n := p ^ r) (i + a)).val)
              ((cyc (n := p ^ r) (j + b)).val) k).val)) * p ^ k.val := by ring
      _ = p * (p * (p - 1)) * p ^ k.val := by rw [hk]
  rw [hstep]
  have h2r : p ^ (2 * r) = (p ^ r) ^ 2 := by
    rw [pow_two, ← pow_add, show r + r = 2 * r by ring]
  calc p * (p * (p - 1)) * ∑ k : Fin (2 * r), p ^ k.val
      = p * p * ((p - 1) * ∑ k : Fin (2 * r), p ^ k.val) := by ring
    _ = p * p * (p ^ (2 * r) - 1) := by rw [mul_comm (p - 1), hgeom]
    _ = p ^ 2 * ((p ^ r) ^ 2 - 1) := by rw [h2r]; ring

/-! ## Base-`p` digit bookkeeping (helpers taken from the accepted Lemma 4.1 v3 proof) -/

lemma prime_one_lt (p : ℕ) [Fact p.Prime] : 1 < p := (Fact.out : p.Prime).one_lt

theorem symVal_eq_ofDigits : ∀ (m : ℕ) (d : Fin m → ZMod p),
    symVal (p := p) m d = Nat.ofDigits p (List.ofFn fun k : Fin m => (d k).val)
  | 0, _ => by simp [symVal]
  | n + 1, d => by
    rw [symVal, Fin.sum_univ_succ]
    have h0 : (d 0).val * p ^ (((0 : Fin (n + 1)) : ℕ)) = (d 0).val := by simp
    rw [h0]
    have hsplit : (∑ k : Fin n, (d k.succ).val * p ^ (((k.succ : Fin (n + 1)) : ℕ)))
        = p * symVal (p := p) n (fun k : Fin n => d k.succ) := by
      rw [symVal, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hsplit, symVal_eq_ofDigits n (fun k : Fin n => d k.succ), List.ofFn_succ,
      Nat.ofDigits_cons]

theorem symVal_lt (m : ℕ) (d : Fin m → ZMod p) : symVal (p := p) m d < p ^ m := by
  rw [symVal_eq_ofDigits]
  have h := Nat.ofDigits_lt_base_pow_length (b := p)
    (l := List.ofFn fun k : Fin m => (d k).val) (prime_one_lt p) (by
      intro x hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      exact ZMod.val_lt (d k))
  simpa using h

theorem symVal_inj (m : ℕ) : Function.Injective (symVal (p := p) m) := by
  intro d d' h
  have h' : Nat.ofDigits p (List.ofFn fun k : Fin m => (d k).val) =
      Nat.ofDigits p (List.ofFn fun k : Fin m => (d' k).val) := by
    rw [← symVal_eq_ofDigits, ← symVal_eq_ofDigits]
    exact h
  have hlen : (List.ofFn fun k : Fin m => (d k).val).length =
      (List.ofFn fun k : Fin m => (d' k).val).length := by simp
  have hb1 : ∀ x ∈ (List.ofFn fun k : Fin m => (d k).val), x < p := by
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact ZMod.val_lt (d k)
  have hb2 : ∀ x ∈ (List.ofFn fun k : Fin m => (d' k).val), x < p := by
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact ZMod.val_lt (d' k)
  have hlist := Nat.ofDigits_inj_of_len_eq (prime_one_lt p) hlen hb1 hb2 h'
  have hfun : (fun k : Fin m => (d k).val) = (fun k : Fin m => (d' k).val) :=
    List.ofFn_inj.mp hlist
  funext k
  exact ZMod.val_injective p (by simpa using congrFun hfun k)

theorem digit_sum_add : ∀ (m Λ : ℕ),
    (∑ k : Fin m, ((Λ / p ^ (k : ℕ)) % p) * p ^ (k : ℕ)) + p ^ m * (Λ / p ^ m) = Λ
  | 0, Λ => by simp
  | n + 1, Λ => by
    rw [Fin.sum_univ_succ]
    have h0 : ((Λ / p ^ (((0 : Fin (n + 1)) : ℕ))) % p) * p ^ (((0 : Fin (n + 1)) : ℕ)) = Λ % p := by
      simp
    rw [h0]
    have htail : (∑ k : Fin n, ((Λ / p ^ (((k.succ : Fin (n + 1)) : ℕ))) % p) *
        p ^ (((k.succ : Fin (n + 1)) : ℕ)))
        = p * (∑ k : Fin n, (((Λ / p) / p ^ (k : ℕ)) % p) * p ^ (k : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have h1 : Λ / p ^ (((k.succ : Fin (n + 1)) : ℕ)) = (Λ / p) / p ^ (k : ℕ) := by
        rw [Fin.val_succ, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
      rw [h1, Fin.val_succ, pow_succ]
      ring
    rw [htail]
    have hih : (∑ k : Fin n, (((Λ / p) / p ^ (k : ℕ)) % p) * p ^ (k : ℕ)) +
        p ^ n * (Λ / p ^ (n + 1)) = Λ / p := by
      have h2 := digit_sum_add n (Λ / p)
      have h3 : (Λ / p) / p ^ n = Λ / p ^ (n + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← pow_succ]
      rwa [h3] at h2
    have hlast : p ^ (n + 1) * (Λ / p ^ (n + 1)) = p * (p ^ n * (Λ / p ^ (n + 1))) := by
      rw [pow_succ]
      ring
    rw [hlast, Nat.add_assoc, ← mul_add, hih, Nat.add_comm]
    exact Nat.div_add_mod Λ p

theorem symVal_digitVec {m Λ : ℕ} (hΛ : Λ < p ^ m) :
    symVal (p := p) m (digitVec (p := p) m Λ) = Λ := by
  have h : symVal (p := p) m (digitVec (p := p) m Λ) =
      ∑ k : Fin m, ((Λ / p ^ (k : ℕ)) % p) * p ^ (k : ℕ) := by
    rw [symVal]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [digitVec, ZMod.val_natCast]
  rw [h]
  have h2 := digit_sum_add (p := p) m Λ
  have h3 : Λ / p ^ m = 0 := Nat.div_eq_of_lt hΛ
  rw [h3, Nat.mul_zero, Nat.add_zero] at h2
  exact h2

/-- The location vector map hits every vector of `Z_p^{2r}`. -/
theorem locVec_surjective (hr : 1 ≤ r) (v : Fin (2 * r) → ZMod p) :
    ∃ i j : ℕ, i < p ^ r ∧ j < p ^ r ∧ locVec (p := p) r i j = v := by
  classical
  refine ⟨symVal (p := p) r (fun k => v ⟨r - 1 - (k : ℕ), by omega⟩),
    symVal (p := p) r (fun k => v ⟨2 * r - 1 - (k : ℕ), by omega⟩),
    symVal_lt _ _, symVal_lt _ _, ?_⟩
  have hrow : ∀ s : Fin r, dg (p := p) (symVal (p := p) r (fun k => v ⟨r - 1 - (k : ℕ), by omega⟩)) (s : ℕ)
      = v ⟨r - 1 - (s : ℕ), by omega⟩ := by
    intro s
    have h1 : symVal (p := p) r (digitVec (p := p) r
        (symVal (p := p) r (fun k => v ⟨r - 1 - (k : ℕ), by omega⟩))) =
        symVal (p := p) r (fun k => v ⟨r - 1 - (k : ℕ), by omega⟩) := by
      rw [symVal_digitVec (symVal_lt _ _)]
    have h2 := symVal_inj (p := p) r h1
    have h3 : digitVec (p := p) r (symVal (p := p) r (fun k => v ⟨r - 1 - (k : ℕ), by omega⟩)) s
        = v ⟨r - 1 - (s : ℕ), by omega⟩ := by
      rw [h2]
    simpa [dg, digitVec] using h3
  have hcol : ∀ s : Fin r, dg (p := p) (symVal (p := p) r (fun k => v ⟨2 * r - 1 - (k : ℕ), by omega⟩)) (s : ℕ)
      = v ⟨2 * r - 1 - (s : ℕ), by omega⟩ := by
    intro s
    have h1 : symVal (p := p) r (digitVec (p := p) r
        (symVal (p := p) r (fun k => v ⟨2 * r - 1 - (k : ℕ), by omega⟩))) =
        symVal (p := p) r (fun k => v ⟨2 * r - 1 - (k : ℕ), by omega⟩) := by
      rw [symVal_digitVec (symVal_lt _ _)]
    have h2 := symVal_inj (p := p) r h1
    have h3 : digitVec (p := p) r (symVal (p := p) r (fun k => v ⟨2 * r - 1 - (k : ℕ), by omega⟩)) s
        = v ⟨2 * r - 1 - (s : ℕ), by omega⟩ := by
      rw [h2]
    simpa [dg, digitVec] using h3
  funext s
  by_cases hs : s.val < r
  · rw [locVec, if_pos hs]
    have h := hrow ⟨r - 1 - s.val, by omega⟩
    simp only [dg] at h ⊢
    rw [h]
    congr 1
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  · rw [locVec, if_neg hs]
    have h := hcol ⟨r - 1 - (s.val - r), by omega⟩
    simp only [dg] at h ⊢
    rw [h]
    congr 1
    apply Fin.ext
    simp only [Fin.val_mk]
    omega

/-- `LorchM r` is nonsingular, obtained from the explicit solution formula. -/
theorem LorchM_det_ne_zero (hr : 2 ≤ r) : (LorchM (p := p) r).det ≠ 0 := by
  have hsurj : Function.Surjective (Matrix.mulVec (LorchM (p := p) r)) := by
    intro v
    obtain ⟨i, j, hi, hj, hloc⟩ := locVec_surjective (p := p) (r := r) (by omega) v
    exact ⟨wVec (p := p) (r := r) hr i j, by
      rw [LorchM_mulVec_wVec (p := p) (r := r) hr hi hj, hloc]⟩
  have hinj : Function.Injective (Matrix.mulVec (LorchM (p := p) r)) :=
    Finite.injective_iff_surjective.mpr hsurj
  have hu : IsUnit (LorchM (p := p) r) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- Lorch's Lemma 4.3 for the v3 construction: the constructed square has the
`p × p` property.  The only input from outside this file is the nonsingularity part of
the published Lemma 4.1 (platform module
`Theorems.Thm_MagicSquares_TypeP_lorch_lemma_4_1_v3`). -/
theorem linSq_hasPBlockProperty_v3 (hr : 2 ≤ r) :
    HasPBlockProperty p (linSq r (LorchM (p := p) r)) :=
  linSq_hasPBlockProperty_v3_of_det hr (LorchM_det_ne_zero hr)

end TypeP
end MagicSquares

open MagicSquares MagicSquares.TypeP

/-- Lorch's Lemma 4.3 for the v3 definitions, in exactly the form of
`Theorems/Lemma_4_3_v3.lean`. -/
theorem solution {p r : ℕ} [Fact p.Prime] (hr : 2 ≤ r) :
    HasPBlockProperty p (linSq r (LorchM (p := p) r)) :=
  MagicSquares.TypeP.linSq_hasPBlockProperty_v3 hr

#print axioms solution
