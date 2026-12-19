-- Prove2me | solution 1 for MounirSy.CyclicMeanAndMaximum
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-19T13:50:33.508214+00:00
-- url     : https://prove2.me/submissions/0f045d50-d589-4fc6-9ee1-330a0df94fb5

/-
Mean and maximum representation counts in cyclic bases
Mounir Sy, 19 December 2026
Mounir Sy directed this work with OpenAI Codex.
Lean 4.33.0 with Mathlib v4.33.0. Apache-2.0.

Start with MeanPeak.sigma, MeanPeak.Basis, MeanPeak.R, MeanPeak.K and
MeanPeak.ell_isLeast. The main results are MeanPeak.ell_limit,
MeanPeak.optimal_peak, MeanPeak.strict_mean and MeanPeak.not_DZ35.
The questions are Conjectures 3.3 and 3.5 of arXiv:2307.12311v6.
MeanPeak.obstruction is a necessary condition only for a violation of 3.4.
MeanPeak.diff_limit treats the subtractive question in arXiv:2407.02344v2.

Parts I and II incorporate the needed portions of Mounir Sy's
Directions.lean (restricted bases) and CyclicBases.lean (difference bases).
Part IV adapts line_branch, the counting definitions and the parabola row
from the Apache-2.0 project erdos-logarithmic-representations by
Asaka-Astronage, revision 1255b77afe71f5fd83797b301e6c0fa810f2e3e7.
https://github.com/Asaka-Astronage/erdos-logarithmic-representations
The finite inequality uses the argument of V. Vajpeyi, Theorem 1.5,
https://doi.org/10.5281/zenodo.24442355. The proof here extracts only the plane argument from the earlier
Erdős–Turán work, with consolidated imports and a new cyclic transfer.
Prove2Me submission of the combined conclusion. Dependency reports are in the public file.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LiminfLimsup

/-! # I. Strict additive bases of prescribed order -/
open Finset Filter
open scoped BigOperators Topology
noncomputable section

/-! ## 1. A common carry from weighted modular coordinates -/

namespace Pikhurko

/-! Modular arithmetic and a simultaneous lift for pairs of integer matrices. -/

theorem modSum {α : Type*} {p : ℤ} (s : Finset α) (f g : α → ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD p]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD p] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => Int.modEq_iff_dvd.mp (h i hi)

theorem invMod {x m : ℤ} (h : IsCoprime x m) : ∃ z, x * z ≡ 1 [ZMOD m] := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨u, Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -h⟩⟩

theorem cancelMod {a b x m : ℤ} (h : IsCoprime x m)
    (h' : x * a ≡ x * b [ZMOD m]) : a ≡ b [ZMOD m] :=
  Int.modEq_iff_dvd.mpr (h.symm.dvd_of_dvd_mul_left
    (by rw [mul_sub]; exact Int.modEq_iff_dvd.mp h'))

theorem prodOneMod {α : Type*} {m : ℤ} (s : Finset α) (f : α → ℤ)
    (h : ∀ i, f i ≡ 1 [ZMOD m]) : ∏ i ∈ s, f i ≡ 1 [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simpa [prod_insert ha] using (h a).mul ih

theorem coprimeOfOne {x m : ℤ} (h : x ≡ 1 [ZMOD m]) : IsCoprime x m := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨1,z,by linear_combination -hz⟩

namespace Lift
variable {J : Type} [Fintype J] [DecidableEq J]

def period (m : J → ℤ) := ∏ j, m j
def weight (m : J → ℤ) (i : J) := ∏ j ∈ univ.erase i, m j

theorem weight_mul (m : J → ℤ) (i : J) : weight m i * m i = period m :=
  prod_erase_mul univ m (mem_univ i)

theorem weight_dvd (m : J → ℤ) (i : J) : weight m i ∣ period m :=
  ⟨m i, (weight_mul m i).symm⟩

theorem off_dvd {i j : J} (m : J → ℤ) (h : j ≠ i) : m j ∣ weight m i :=
  dvd_prod_of_mem m (mem_erase.mpr ⟨h, mem_univ _⟩)

theorem selectors {m : J → ℤ} (cop : Pairwise fun i j => IsCoprime (m i) (m j)) :
    ∃ e : J → ℤ, (∀ i, weight m i ∣ e i) ∧ ∑ i, e i ≡ 1 [ZMOD period m] := by
  have hc (i : J) : IsCoprime (weight m i) (m i) :=
    IsCoprime.prod_left fun _ h => cop (mem_erase.mp h).1
  choose u hu using fun i => invMod (hc i)
  let e := fun i => weight m i * u i
  refine ⟨e, fun i => dvd_mul_right _ _, Int.modEq_iff_dvd.mpr ?_⟩
  apply Finset.prod_dvd_of_coprime (fun _ _ _ _ h => cop h)
  intro j _
  rw [← Int.modEq_iff_dvd]
  have aux : ∑ i, e i ≡ ∑ i : J, (if i = j then 1 else 0) [ZMOD m j] := by
    apply modSum
    intro i _
    split
    · subst i; exact hu j
    · rename_i h
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (off_dvd m (Ne.symm h)) _)
  simpa using aux

omit [DecidableEq J] in
theorem mv_congr (W : Matrix J J ℤ) {v u : J → ℤ} {p : ℤ}
    (h : ∀ i, v i ≡ u i [ZMOD p]) (i : J) :
    W.mulVec v i ≡ W.mulVec u i [ZMOD p] :=
  modSum univ _ _ (fun j _ => (h j).mul_left (W i j))

theorem solve_mod (W : Matrix J J ℤ) {p : ℤ} (h : IsCoprime W.det p) (v : J → ℤ) :
    ∃ y : J → ℤ, ∀ i, W.mulVec y i ≡ v i [ZMOD p] := by
  obtain ⟨u, hu⟩ := invMod h
  refine ⟨W.adjugate.mulVec (u • v), fun i => ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using hu.mul_right (v i)

/-- A row common to the two ends reads the left input. Summing all rows
recovers the sum of the two distinguished inputs. -/
structure Reads (W : Matrix J J ℤ) (l r a : J) : Prop where
  ne : l ≠ r
  left : ∀ v, W.mulVec v a = v l
  total : ∀ v, ∑ i, W.mulVec v i = v l + v r

theorem chooseY {W : Matrix J J ℤ} {l r a : J} (hw : Reads W l r a)
    {m e : J → ℤ} (hp : 0 < period m) (hc : IsCoprime W.det (period m))
    (he : ∀ i, weight m i ∣ e i) (hs : ∑ i, e i ≡ 1 [ZMOD period m])
    (t u : ℤ) (hu : u ≡ e a * t [ZMOD period m]) :
    ∃ y : J → ℤ, y l = u ∧ y r = t-u ∧
      (∀ i, i ≠ l → i ≠ r → 0 ≤ y i ∧ y i < period m) ∧
      ∀ i, weight m i ∣ W.mulVec y i := by
  obtain ⟨v,hv⟩ := solve_mod W hc (fun i => e i * t)
  have hl : v l ≡ u [ZMOD period m] := by
    rw [← hw.left v]
    exact (hv a).trans hu.symm
  have ht : v l + v r ≡ t [ZMOD period m] := by
    rw [← hw.total v]
    refine (modSum _ _ _ (fun i _ => hv i)).trans ?_
    rw [← sum_mul]
    simpa using hs.mul_right t
  have hr : v r ≡ t-u [ZMOD period m] := by
    simpa using ht.sub hl
  let y := fun i => if i = l then u else if i = r then t-u else v i % period m
  have hy (i) : v i ≡ y i [ZMOD period m] := by
    dsimp [y]
    split
    · subst i; exact hl
    split
    · subst i; exact hr
    exact (Int.mod_modEq ..).symm
  refine ⟨y, by simp [y], by simp [y, hw.ne.symm], ?_, ?_⟩
  · intro i il ir
    simpa [y, il, ir] using And.intro (Int.emod_nonneg (v i) hp.ne') (Int.emod_lt_of_pos (v i) hp)
  · intro i
    apply Int.modEq_zero_iff_dvd.mp
    exact (((mv_congr W hy i).symm.trans (hv i)).of_dvd (weight_dvd m i)).trans
      (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (he i) t))

theorem unweight {W : Matrix J J ℤ} {m : J → ℤ}
    (hm : ∀ i, m i ≡ 1 [ZMOD W.det]) {y : J → ℤ}
    (hy : ∀ i, weight m i ∣ W.mulVec y i) :
    ∃ x : J → ℤ, ∀ i, weight m i * W.mulVec x i = W.mulVec y i := by
  choose v hv using hy
  have hv' (i) : W.det ∣ v i - W.mulVec y i := by
    rw [← Int.modEq_iff_dvd, hv i]
    simpa [weight] using (prodOneMod (univ.erase i) m hm).mul_right (v i)
  choose a ha using hv'
  refine ⟨y + W.adjugate.mulVec a, fun i => ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← ha]
  simpa using (hv i).symm

def size (W : Matrix J J ℤ) : ℤ := ∑ i, ∑ j, |W i j|

omit [DecidableEq J] in
theorem size_nonneg (W : Matrix J J ℤ) : 0 ≤ size W :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

omit [DecidableEq J] in
theorem mv_bound (W : Matrix J J ℤ) {v : J → ℤ} {b : ℤ} (hb : 0 ≤ b)
    (hv : ∀ i, |v i| ≤ b) (i : J) : |W.mulVec v i| ≤ size W * b := by
  calc
    _ ≤ ∑ j, |W i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |W i j| * b := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ ≤ size W * b := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (single_le_sum (f := fun k => ∑ j, |W k j|)
          (fun k _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)) hb

theorem coord_bound {W : Matrix J J ℤ} (hw : W.det ≠ 0) {m : J → ℤ}
    {q A : ℤ} (ha : 0 ≤ A) (hm : ∀ i, |m i - q| ≤ A) (hp : 0 < period m)
    {x y : J → ℤ} (hxy : ∀ i, weight m i * W.mulVec x i = W.mulVec y i)
    (hy : ∀ i, |y i| ≤ 2 * period m) (i : J) :
    |period m * x i - q * y i| ≤ (2 * size W.adjugate * A * size W) * period m := by
  let v := period m • x - q • y
  have hv (j) : |W.mulVec v j| ≤ A * (size W * (2 * period m)) := by
    have eq : W.mulVec v j = (m j - q) * W.mulVec y j := by
      dsimp [v]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← weight_mul m j, sub_mul, ← hxy j]
      ring
    rw [eq, abs_mul]
    exact mul_le_mul (hm _) (mv_bound W (by omega) hy j) (abs_nonneg _) ha
  have z := mv_bound W.adjugate (mul_nonneg ha (mul_nonneg (size_nonneg W) (by omega))) hv i
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, abs_mul] at z
  calc
    _ = |v i| := rfl
    _ ≤ |W.det| * |v i| :=
      le_mul_of_one_le_left (abs_nonneg _) (by have := abs_pos.mpr hw; omega)
    _ ≤ _ := z.trans_eq (by ring)

/-- For a fixed private row and target, the distinguished left value and
the output carry are chosen before the edge. -/
theorem carry {m e : J → ℤ} {a g : J} (hag : a ≠ g)
    (hp : 0 < period m) (he : ∀ i, weight m i ∣ e i)
    {Q z : ℤ} (hQ : 0 < Q) (hc : IsCoprime Q (period m))
    (hz : 0 ≤ z ∧ z < Q * period m) :
    ∃ u c : ℤ, (0 ≤ u ∧ u < period m) ∧ (c = 0 ∨ c = 1) ∧
      (0 ≤ z + Q * period m * c - Q * u ∧ z + Q * period m * c - Q * u < Q * period m) ∧
      ∀ t b : ℤ, Q*t + b * weight m g = z + Q * period m * c →
        u ≡ e a * t [ZMOD period m] := by
  obtain ⟨inv, hinv⟩ := invMod hc
  let u := (inv * (e a * z)) % period m
  have hu : 0 ≤ u ∧ u < period m := ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  have hQu : Q * u ≡ e a * z [ZMOD period m] := by
    refine ((Int.mod_modEq _ _).mul_left Q).trans ?_
    simpa [mul_assoc] using hinv.mul_right (e a * z)
  let c : ℤ := if Q * u ≤ z then 0 else 1
  refine ⟨u,c,hu,by dsimp [c]; split <;> simp,?_,?_⟩
  · have := mul_lt_mul_of_pos_left hu.2 hQ
    have := mul_nonneg hQ.le hu.1
    dsimp [c]
    split <;> simp only [mul_zero, mul_one] <;> omega
  · intro t b hb
    have hdiv : period m ∣ e a * weight m g := by
      rw [← weight_mul m a]
      exact mul_dvd_mul (he a) (off_dvd m hag)
    apply cancelMod hc
    refine hQu.trans (Int.modEq_iff_dvd.mpr ?_)
    rw [show Q * (e a * t) - e a * z =
        (e a * Q * c) * period m - b * (e a * weight m g) by linear_combination e a * hb]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdiv b)

theorem right_range {Q P q w z c u t b : ℤ} (hQ : 0 < Q) (hq : 2 ≤ q)
    (hw : 0 < w) (hwp : w * q = P) (hb : 0 ≤ b ∧ b ≤ 2*Q)
    (hc : 0 ≤ z + Q*P*c - Q*u ∧ z + Q*P*c - Q*u < Q*P)
    (ht : Q*t + b*w = z + Q*P*c) :
    -2*P ≤ q*(t-u) ∧ t-u ≤ P ∧ |t-u| ≤ 2*P := by
  have hp : 0 < P := hwp ▸ mul_pos hw (by omega)
  have low : -2*w ≤ t-u := by
    apply le_of_mul_le_mul_left _ hQ
    nlinarith only [ht,hc.1,mul_le_mul_of_nonneg_right hb.2 hw.le]
  have hi : t-u ≤ P := by
    apply le_of_mul_le_mul_left _ hQ
    nlinarith only [ht,hc.2,mul_nonneg hb.1 hw.le]
  have hwP : w ≤ P := hwp ▸ le_mul_of_one_le_right hw.le (by omega)
  exact ⟨by nlinarith only [hwp,mul_le_mul_of_nonneg_left low (show 0 ≤ q by omega)],
    hi, abs_le.mpr (by omega)⟩

theorem realize {W : Matrix J J ℤ} {l r a : J} (hw : Reads W l r a)
    (hd : W.det ≠ 0) {m e : J → ℤ} {q A : ℤ} (ha : 0 ≤ A)
    (hm : ∀ i, |m i - q| ≤ A) (hm1 : ∀ i, m i ≡ 1 [ZMOD W.det])
    (hp : 0 < period m) (hq : 2 ≤ q)
    (he : ∀ i, weight m i ∣ e i) (hs : ∑ i, e i ≡ 1 [ZMOD period m])
    {t u : ℤ} (hu : u ≡ e a * t [ZMOD period m])
    (hul : 0 ≤ u ∧ u < period m)
    (hr : -2*period m ≤ q*(t-u) ∧ t-u ≤ period m ∧ |t-u| ≤ 2*period m) :
    ∃ x : J → ℤ, (∀ i, -(2 * size W.adjugate * A * size W + 2) ≤ x i ∧
      x i ≤ q + (2 * size W.adjugate * A * size W + 2)) ∧
      ∑ i, weight m i * W.mulVec x i = t := by
  have hc : IsCoprime W.det (period m) :=
    (coprimeOfOne (prodOneMod univ m hm1)).symm
  obtain ⟨y,yl,yr,yother,hdiv⟩ := chooseY hw hp hc he hs t u hu
  obtain ⟨x,hx⟩ := unweight hm1 hdiv
  have hy (i : J) : |y i| ≤ 2 * period m ∧ -2 * period m ≤ q * y i ∧ y i ≤ period m := by
    by_cases ir : i = r
    · rw [ir,yr]; exact ⟨hr.2.2,hr.1,hr.2.1⟩
    have hi : 0 ≤ y i ∧ y i < period m := by
      by_cases il : i = l
      · rw [il,yl]; exact hul
      exact yother _ il ir
    rw [abs_of_nonneg hi.1]
    have := mul_nonneg (show 0 ≤ q by omega) hi.1
    omega
  refine ⟨x,fun i => ?_,?_⟩
  · obtain ⟨hl,hh⟩ := abs_le.mp (coord_bound hd ha hm hp hx (fun i => (hy i).1) i)
    constructor
    · apply le_of_mul_le_mul_left _ hp
      nlinarith only [hl,(hy i).2.1]
    · apply le_of_mul_le_mul_left _ hp
      nlinarith only [hp,hh,mul_le_mul_of_nonneg_left (hy i).2.2 (show 0 ≤ q by omega)]
  · rw [sum_congr rfl (fun i _ => hx i), hw.total,yl,yr]
    ring

end Lift
end Pikhurko

/-! ## 2. Simultaneous integer matrices for the selected pairs -/

namespace Pikhurko

namespace Lift
abbrev Row (R : Type) := Bool × Option R
abbrev Frame (V R : Type) := V → Row R → Option R → ℤ
variable {V R : Type} [Fintype R] [DecidableEq R]

def combine (U : Frame V R) (v w : V) : Matrix (Row R) (Row R) ℤ :=
  Matrix.of fun i j => U (if j.1 then w else v) i j.2

def alpha (x : Row R → ℤ) (b : Bool) := fun i => x (b,i)

def readRow (U : Frame V R) (v : V) (i : Row R) (x : Option R → ℤ) : ℤ :=
  ∑ j, U v i j * x j

omit [DecidableEq R] in
theorem combine_apply (U : Frame V R) (v w : V) (x : Row R → ℤ) (i : Row R) :
    (combine U v w).mulVec x i =
    readRow U v i (alpha x false) + readRow U w i (alpha x true) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, combine,
    readRow, alpha, add_comm]

structure Fits (tag : V → R → Option Bool) (U : Frame V R) : Prop where
  total : ∀ v k, ∑ i, U v i k = if k = none then 1 else 0
  forced : ∀ v a b, tag v a = some b → ∀ k, U v (false,some a) k =
    if b = false ∧ k = none then 1 else 0

structure Linked (tag : V → R → Option Bool) (v w : V) (a : R) : Prop where
  left : tag v a = some false
  right : tag w a = some true
  sep : ∀ r, r ≠ a → tag v r = none ∨ tag w r = none

theorem Fits.reads {U : Frame V R} {tag : V → R → Option Bool} (h : Fits tag U)
    {v w a} (ha : Linked tag v w a) :
    Reads (combine U v w) (false,none) (true,none) (false,some a) := by
  refine ⟨by simp, fun x => ?_, fun x => ?_⟩
  · rw [combine_apply]
    simp [readRow, h.forced _ _ _ ha.left, h.forced _ _ _ ha.right, alpha]
  · have tot (u : V) (z : Option R → ℤ) : ∑ i, readRow U u i z = z none := by
      unfold readRow
      rw [sum_comm]
      simp_rw [← sum_mul, h.total]
      simp
    simp_rw [combine_apply, sum_add_distrib, tot]
    rfl

def force (tag : V → R → Option Bool) (U : Frame V R) : Frame V R
  | v, (false,some a), k =>
    match tag v a with
    | none => U v (false,some a) k
    | some b => if b = false ∧ k = none then 1 else 0
  | v, (true,a), k => U v (true,a) k
  | _, (false,none), _ => 0

def complete (tag : V → R → Option Bool) (U : Frame V R) : Frame V R :=
  fun v i k => force tag U v i k +
    if i = (false,none) then (if k = none then 1 else 0) - ∑ j, force tag U v j k else 0

theorem fits_complete (tag : V → R → Option Bool) (U : Frame V R) :
    Fits tag (complete tag U) := by
  constructor
  · intro v k
    simp [complete, sum_add_distrib]
  · intro v a b hb k
    simp [complete, force, hb]

theorem onPrivate {tag : V → R → Option Bool} {U : Frame V R} {v : V} {a : R}
    (x : Option R → ℤ) (hx : x none = 0) :
    readRow (complete tag U) v (false,some a) x =
      if tag v a = none then readRow U v (false,some a) x else 0 := by
  cases h : tag v a with
  | none => simp [readRow, complete, force, h]
  | some b => cases b <;> simp [readRow,complete,force,h,hx]

theorem onFree (tag : V → R → Option Bool) (U : Frame V R) (v : V) (a : Option R)
    (x : Option R → ℤ) :
    readRow (complete tag U) v (true,a) x = readRow U v (true,a) x := by
  simp [readRow, complete, force]

def wire (side : V → Bool) (f : Row R → Row R) : Frame V R :=
  fun v i k => if (side v,k) = f i then 1 else 0

theorem wire_read (side : V → Bool) (f : Row R → Row R)
    (u : V) (i : Row R) (x : Option R → ℤ) :
    readRow (wire side f) u i x = if side u = (f i).1 then x (f i).2 else 0 := by
  obtain ⟨b,j,h⟩ : ∃ b j, f i = (b,j) := ⟨_,_, rfl⟩
  by_cases e : side u = b <;> simp [readRow,wire,h,e]

theorem wire_free (tag : V → R → Option Bool) {v w : V} {side : V → Bool}
    (hv : side v = false) (hw : side w = true) (f : Row R → Row R)
    (j : Option R) (x : Row R → ℤ) :
    (combine (complete tag (wire side f)) v w).mulVec x (true,j) = x (f (true,j)) := by
  rw [combine_apply,onFree,onFree,wire_read,wire_read,hv,hw]
  cases h : f (true,j) with
  | mk b k => cases b <;> simp [alpha]

theorem wire_private {tag : V → R → Option Bool} {v w : V} {side : V → Bool}
    (hv : side v = false) (hw : side w = true) (f : Row R → Row R)
    (j : R) (x : Row R → ℤ) (hl : x (false,none) = 0) (hr : x (true,none) = 0)
    (ok : tag (if (f (false,some j)).1 then w else v) j = none) :
    (combine (complete tag (wire side f)) v w).mulVec x (false,some j) =
      x (f (false,some j)) := by
  rw [combine_apply, onPrivate _ hl, onPrivate _ hr, wire_read, wire_read, hv, hw]
  cases h : f (false,some j) with
  | mk b k =>
    rw [h] at ok
    cases b <;> simp at ok <;> simp [ok,alpha]

theorem single_frame {tag : V → R → Option Bool} {v w : V} {a : R}
    (ha : Linked tag v w a) :
    ∃ U, Fits tag U ∧ (combine U v w).det ≠ 0 := by
  classical
  have vw : v ≠ w := by
    intro h
    have := ha.left
    rw [h,ha.right] at this
    contradiction
  let side := fun u => decide (u = w)
  have hv : side v = false := by simp [side,vw]
  have hw : side w = true := by simp [side]
  let b := fun j => decide (tag v j ≠ none)
  let f : Row R → Row R
    | (false,some j) => (b j,some j)
    | (true,some j) => (!(b j),some j)
    | (true,none) => (b a,some a)
    | (false,none) => (false,none)
  let U := complete tag (wire side f)
  have hu : Fits tag U := fits_complete ..
  refine ⟨U,hu,fun hd => ?_⟩
  obtain ⟨x,hx,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h := hu.reads ha
  have hl : x (false,none) = 0 := by rw [← h.left x,hz]; rfl
  have hr : x (true,none) = 0 := by simpa [hz,hl] using (h.total x).symm
  have free (j) : x (f (true,j)) = 0 := (wire_free tag hv hw f j x).symm.trans (congrFun hz _)
  have priv (j) : x (b j,some j) = 0 := by
    by_cases ja : j = a
    · subst j; exact free none
    have ok : tag (if b j then w else v) j = none := by
      by_cases q : tag v j = none
      · simp [b,q]
      · simpa [b,q] using (ha.sep j ja).resolve_left q
    exact (wire_private hv hw f j x hl hr ok).symm.trans (congrFun hz _)
  apply hx
  funext p
  obtain ⟨d,_|j⟩ := p
  · cases d
    · exact hl
    · exact hr
  · have first := priv j
    have other : x (!(b j),some j) = 0 := free (some j)
    cases he : b j <;> rw [he] at first other <;> cases d <;> first | exact first | exact other

theorem modProd {I : Type} {p : ℤ} (s : Finset I) (f g : I → ℤ)
    (h : ∀ i, f i ≡ g i [ZMOD p]) :
    ∏ i ∈ s, f i ≡ ∏ i ∈ s, g i [ZMOD p] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, prod_insert ha]; exact (h a).mul ih

theorem det_congr {A B : Frame V R} {p : ℤ} (h : ∀ v i k, A v i k ≡ B v i k [ZMOD p])
    (v w : V) : (combine A v w).det ≡ (combine B v w).det [ZMOD p] := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply modSum
  intro σ _
  exact (modProd _ _ _ (fun i => h _ _ _)).mul_left _

def blend (A B : Frame V R) (n : ℤ) : Frame V R :=
  fun v i k => A v i k + n * (B v i k - A v i k)

omit [DecidableEq R] in
theorem fits_blend {tag : V → R → Option Bool} {A B : Frame V R} (h : Fits tag A)
    (k : Fits tag B) (n : ℤ) : Fits tag (blend A B n) := by
  constructor
  · intro v i
    simp [blend, sum_add_distrib, ← mul_sum, sum_sub_distrib, h.total, k.total]
  · intro v a b hv i
    simp [blend,h.forced v a b hv,k.forced v a b hv]

theorem keep {x y m : ℤ} (hx : x ≠ 0) (h : x ≡ y [ZMOD m]) (hm : |x| < m) : y ≠ 0 := by
  rintro rfl
  exact (not_le.mpr hm) (Int.le_of_dvd (abs_pos.mpr hx)
    (by rcases abs_choice x with hx | hx <;> rw [hx] <;> simpa using (Int.modEq_zero_iff_dvd.mp h)))

/-- Integral specialization by two congruences. This avoids an appeal to
genericity over an infinite field. -/
theorem joint_frame (tag : V → R → Option Bool) (s : Finset (V × V)) :
    ∃ U, Fits tag U ∧ ∀ z ∈ s, ∀ a, Linked tag z.1 z.2 a → (combine U z.1 z.2).det ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,fits_complete tag (fun _ _ _ => 0),by simp⟩
  | @insert z s hz ih =>
    obtain ⟨A,ha,hs⟩ := ih
    by_cases e : ∃ a, Linked tag z.1 z.2 a
    · obtain ⟨a,link⟩ := e
      obtain ⟨B,hb,good⟩ := single_frame link
      let cost := fun y : V × V => |(combine A y.1 y.2).det|
      let m := |(combine B z.1 z.2).det| + ∑ y ∈ s, cost y + 2
      have ca (v i k) : A v i k ≡ blend A B m v i k [ZMOD m] :=
        Int.modEq_iff_dvd.mpr ⟨B v i k - A v i k, by unfold blend; ring⟩
      have cb (v i k) : B v i k ≡ blend A B m v i k [ZMOD m-1] :=
        Int.modEq_iff_dvd.mpr ⟨B v i k - A v i k, by unfold blend; ring⟩
      have nn (y) (_ : y ∈ s) : 0 ≤ cost y := abs_nonneg _
      refine ⟨_, fits_blend ha hb m, ?_⟩
      intro y hy b hyb
      rcases mem_insert.mp hy with rfl | h
      · apply keep good (det_congr cb _ _)
        dsimp [m]
        linarith only [sum_nonneg nn]
      · apply keep (hs _ h _ hyb) (det_congr ca _ _)
        change cost y < m
        dsimp only [m]
        linarith only [single_le_sum nn h, abs_nonneg (combine B z.1 z.2).det]
    · refine ⟨A,ha,?_⟩
      intro y hy a h
      rcases mem_insert.mp hy with rfl | hy
      · exact (e ⟨a,h⟩).elim
      exact hs y hy a h

theorem frames [Fintype V] (tag : V → R → Option Bool) :
    ∃ U, Fits tag U ∧ ∀ v w a, Linked tag v w a → (combine U v w).det ≠ 0 := by
  obtain ⟨U,h,H⟩ := joint_frame tag univ
  exact ⟨U,h,fun v w a => H (v,w) (mem_univ _) a⟩

def address (U : Frame V R) (m : Row R → ℤ) (v : V) (x : Option R → ℤ) :=
  ∑ i, weight m i * readRow U v i x

theorem address_pair (U : Frame V R) (m : Row R → ℤ) (v w : V) (x : Row R → ℤ) :
    address U m v (alpha x false) + address U m w (alpha x true) =
      ∑ i, weight m i * (combine U v w).mulVec x i := by
  simp_rw [combine_apply, mul_add, sum_add_distrib]; rfl

def cost (U : Frame V R) (v : V) := ∑ i, ∑ j, |U v i j|

theorem address_error {U : Frame V R} {tag : V → R → Option Bool}
    (fit : Fits tag U) (v : V) {m : Row R → ℤ} {q A : ℤ}
    (hq : 0 < q) (hm : ∀ i, q ≤ m i ∧ m i ≤ q+A)
    {x : Option R → ℤ} (hx : ∀ i, |x i| ≤ 2*q) :
    |period m * x none - q * address U m v x| ≤ 2 * A * cost U v * period m := by
  have hp (i) : 0 < m i := hq.trans_le (hm i).1
  have wp (i) : 0 < weight m i := prod_pos fun j _ => hp j
  have ha : 0 ≤ A := by have := hm (false,none); omega
  have pp : 0 < period m := prod_pos fun j _ => hp j
  have tot : ∑ i, readRow U v i x = x none := by
    unfold readRow
    rw [sum_comm]
    simp_rw [← sum_mul, fit.total]
    simp
  have ident : period m * x none - q * address U m v x =
      ∑ i, (m i-q)*weight m i * readRow U v i x := by
    rw [← tot]
    unfold address
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← weight_mul m i]
    ring
  rw [ident]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold cost
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  have hread : |readRow U v i x| ≤ (∑ j, |U v i j|) * (2*q) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sum_mul]
    exact sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact hx j
  have hwp : weight m i * q ≤ period m :=
    (mul_le_mul_of_nonneg_left (hm i).1 (wp i).le).trans_eq (weight_mul m i)
  rw [abs_mul, abs_mul, abs_of_pos (wp i), abs_of_nonneg (sub_nonneg.mpr (hm i).1)]
  calc
    _ ≤ A * weight m i * ((∑ j, |U v i j|)*(2*q)) := by
      have := wp i
      have := (hm i).2
      gcongr; omega
    _ = 2 * A * (∑ j, |U v i j|) * (weight m i * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwp (by positivity)

def globalRow (R : Type) : Row R := (false,none)
def digit (U : Frame V R) (m : Row R → ℤ) (Q : ℤ) (res : V → ℤ) (v : V)
    (x : Option R → ℤ) :=
  res v * weight m (globalRow R) + Q * address U m v x

theorem digit_bound {U : Frame V R} {tag : V → R → Option Bool}
    (fit : Fits tag U) {v : V} {m : Row R → ℤ} {q A C Q : ℤ}
    (hq : 0 < q) (hle : C ≤ q)
    (hcost : 2 * A * cost U v + C ≤ q) (hm : ∀ i, q ≤ m i ∧ m i ≤ q+A)
    {res : V → ℤ} (hv : 0 ≤ res v ∧ res v < Q)
    {x : Option R → ℤ} (hx : ∀ i, -C ≤ x i ∧ x i ≤ q+C) :
    -(Q*period m) ≤ digit U m Q res v x ∧ digit U m Q res v x < 3*(Q*period m) := by
  have hQ : 0 < Q := by omega
  have pos (i) := hq.trans_le (hm i).1
  have hp : 0 < period m := prod_pos fun i _ => pos i
  have hw : 0 < weight m (globalRow R) := prod_pos fun i _ => pos i
  have hw' : weight m (globalRow R) ≤ period m :=
    (le_mul_of_one_le_right hw.le (show 1 ≤ m (globalRow R) from pos _)).trans_eq (weight_mul ..)
  obtain ⟨lo,hi⟩ := abs_le.mp (address_error fit v hq hm (x := x)
    (fun i => abs_le.mpr (by have := hx i; omega)))
  have hn : -period m ≤ address U m v x := by
    apply le_of_mul_le_mul_left _ hq
    nlinarith only [hi,mul_le_mul_of_nonneg_right hcost hp.le,
      mul_le_mul_of_nonneg_right (hx none).1 hp.le]
  have hx' : address U m v x ≤ 2*period m := by
    apply le_of_mul_le_mul_left _ hq
    nlinarith only [lo,mul_le_mul_of_nonneg_right hcost hp.le,
      mul_le_mul_of_nonneg_right (hx none).2 hp.le]
  unfold digit
  constructor
  · nlinarith only [mul_nonneg hv.1 hw.le,mul_le_mul_of_nonneg_left hn hQ.le]
  · nlinarith only [mul_le_mul_of_nonneg_left hx' hQ.le,
      mul_lt_mul_of_pos_right hv.2 hw,mul_le_mul_of_nonneg_left hw' hQ.le]

end Lift
end Pikhurko

/-! ## 3. The block enlargement theorem -/

namespace Pikhurko

/-- One copy of each ordered type pair (i < j) for each usable residue.
Each vertex is an original type equipped with a residue. -/
structure Routing (n Q : ℕ) where
  verts : Finset (Fin n × ℤ)
  bad : Finset ℤ
  tag : (Fin n × ℤ) → Fin Q → Option Bool
  bounds : ∀ v ∈ verts, 0 ≤ v.2 ∧ v.2 < (Q:ℤ)
  routes : ∀ a : Fin Q, ((a.val:ℕ):ℤ) ∉ bad → ∀ i j : Fin n, i < j →
    ∃ x y : ℤ, (i,x) ∈ verts ∧ (j,y) ∈ verts ∧ x ≠ y ∧
      x+y ≡ (a.val:ℤ) [ZMOD (Q:ℤ)] ∧ Lift.Linked tag (i,x) (j,y) a

def DistSum (A : Finset ℤ) (z : ℤ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x+y=z

structure Blocks {n : ℕ} (lab : Fin n → ℤ) (h Q F : ℤ) (bad S : Finset ℤ) : Prop where
  bounds : ∀ x ∈ S, 0 ≤ x ∧ x < (h+5)*F
  covers : ∀ z : ℤ, 0 ≤ z → z < F → z%Q ∉ bad →
    ∃ c : ℤ, (c = 0 ∨ c = 1) ∧ ∀ i j : Fin n, i < j →
      DistSum S ((lab i + lab j + 4 + c)*F + z)

namespace Lift
variable {n Q : ℕ}
abbrev Ind (Q : ℕ) := Row (Fin Q)
abbrev Shape (n Q : ℕ) := Frame (Fin n × ℤ) (Fin Q)

def outputs (U : Shape n Q) (m : Ind Q → ℤ) (v : Fin n × ℤ) (x : Option (Fin Q) → ℤ) :=
  digit U m Q Prod.snd v x

def full (m : Ind Q → ℤ) := (Q:ℤ) * period m

def vert (lab : Fin n → ℤ) (U : Shape n Q) (m : Ind Q → ℤ) (v : Fin n × ℤ)
    (x : Option (Fin Q) → ℤ) :=
  (lab v.1 + 2) * full m + outputs U m v x

theorem vert_mod {m : Ind Q → ℤ} (hm : ∀ i, m i ≡ 1 [ZMOD (Q:ℤ)])
    (lab : Fin n → ℤ) (U : Shape n Q) (v : Fin n × ℤ) (x : Option (Fin Q) → ℤ) :
    vert lab U m v x ≡ v.2 [ZMOD (Q:ℤ)] := by
  have h : weight m (globalRow (Fin Q)) ≡ 1 [ZMOD (Q:ℤ)] := prodOneMod _ m hm
  have h₀ : (lab v.1+2)*full m ≡ 0 [ZMOD (Q:ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have h₁ : (Q:ℤ)*address U m v x ≡ 0 [ZMOD (Q:ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  simpa [vert, outputs, digit] using h₀.add ((h.mul_left v.2).add h₁)

def box (Q : ℕ) (q C : ℤ) : Finset (Option (Fin Q) → ℤ) :=
  Fintype.piFinset fun _ => Icc (-C) (q+C)

def points (rt : Routing n Q) (lab : Fin n → ℤ) (U : Shape n Q)
    (m : Ind Q → ℤ) (q C : ℤ) :=
  (rt.verts ×ˢ box Q q C).image (fun p => vert lab U m p.1 p.2)

theorem points_card (rt : Routing n Q) (lab : Fin n → ℤ) (U : Shape n Q)
    (m : Ind Q → ℤ) (q C : ℤ) :
    (points rt lab U m q C).card ≤ rt.verts.card * (q+2*C+1).toNat^(Q+1) := by
  apply card_image_le.trans
  rw [card_product]
  simp [box,Fintype.card_piFinset,Int.card_Icc, show q+C+1- -C = q+2*C+1 by ring]

theorem vert_mem {rt : Routing n Q} {v : Fin n × ℤ} (hv : v ∈ rt.verts)
    {x : Option (Fin Q) → ℤ} {q C : ℤ} (hx : ∀ i, -C ≤ x i ∧ x i ≤ q+C)
    (lab : Fin n → ℤ) (U : Shape n Q) (m : Ind Q → ℤ) :
    vert lab U m v x ∈ points rt lab U m q C :=
  mem_image.mpr ⟨(v,x), mem_product.mpr ⟨hv,
    Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (hx i)⟩, rfl⟩

theorem vert_ne {rt : Routing n Q} {v w : Fin n × ℤ}
    (hv : v ∈ rt.verts) (hw : w ∈ rt.verts) (hvw : v.2 ≠ w.2)
    {m : Ind Q → ℤ} (hm : ∀ i, m i ≡ 1 [ZMOD (Q:ℤ)])
    (lab : Fin n → ℤ) (U : Shape n Q) (x y : Option (Fin Q) → ℤ) :
    vert lab U m v x ≠ vert lab U m w y := by
  intro eq
  have h := (vert_mod hm lab U v x).symm
  rw [eq] at h
  have e : v.2 % (Q:ℤ) = w.2 % (Q:ℤ) := h.trans (vert_mod hm lab U w y)
  exact hvw (by simpa [Int.emod_eq_of_lt (rt.bounds _ hv).1 (rt.bounds _ hv).2,
    Int.emod_eq_of_lt (rt.bounds _ hw).1 (rt.bounds _ hw).2] using e)

def allowance {J : Type} [Fintype J] [DecidableEq J] (W : Matrix J J ℤ) (A : ℤ) :=
  2 * size W.adjugate * A * size W + 2

structure Prepared (rt : Routing n Q) (U : Shape n Q) (m : Ind Q → ℤ) (q C A : ℤ) : Prop where
  pos : 0 < (Q:ℤ)
  fit : Fits rt.tag U
  two : 2 ≤ q
  nn : 0 ≤ A
  cq : C ≤ q
  range : ∀ i, q ≤ m i ∧ m i ≤ q + A
  base : m (globalRow (Fin Q)) = q
  mc : ∀ i, m i ≡ 1 [ZMOD (Q:ℤ)]
  cop : Pairwise fun i j => IsCoprime (m i) (m j)
  costs : ∀ v ∈ rt.verts, 2 * A * cost U v + C ≤ q
  mat : ∀ v ∈ rt.verts, ∀ w ∈ rt.verts, ∀ a, Linked rt.tag v w a →
    (combine U v w).det ≠ 0 ∧ allowance (combine U v w) A ≤ C ∧
      ∀ i, m i ≡ 1 [ZMOD (combine U v w).det]

variable {rt : Routing n Q} {U : Shape n Q} {m : Ind Q → ℤ} {q C A : ℤ}

theorem Prepared.pp (p : Prepared rt U m q C A) : 0 < period m :=
  prod_pos fun i _ => lt_of_lt_of_le (by linarith [p.two]) (p.range i).1

theorem Prepared.pf (p : Prepared rt U m q C A) : 0 < full m := mul_pos p.pos p.pp

theorem Prepared.inside (p : Prepared rt U m q C A) {lab : Fin n → ℤ} {h : ℤ}
    (bounds : ∀ i, 0 ≤ lab i ∧ lab i < h) :
    ∀ s ∈ points rt lab U m q C, 0 ≤ s ∧ s < (h+5)*full m := by
  intro s hs
  obtain ⟨⟨v,x⟩,hvx,rfl⟩ := mem_image.mp hs
  obtain ⟨hv,hx⟩ := mem_product.mp hvx
  have bd := digit_bound p.fit (by linarith [p.two]) p.cq (p.costs _ hv) p.range
    (res := Prod.snd) (rt.bounds _ hv)
    (x := x) (fun i => mem_Icc.mp (Fintype.mem_piFinset.mp hx i))
  change -(full m) ≤ outputs U m v x ∧ outputs U m v x < 3*full m at bd
  change 0 ≤ (lab v.1 + 2)*full m + outputs U m v x ∧
    (lab v.1 + 2)*full m + outputs U m v x < (h+5)*full m
  constructor
  · nlinarith only [bd.1, p.pf, mul_nonneg (bounds v.1).1 p.pf.le]
  · nlinarith only [bd.2, mul_lt_mul_of_pos_right (bounds v.1).2 p.pf]

theorem Prepared.choose_inputs (p : Prepared rt U m q C A)
    {v w : Fin n × ℤ} (hv : v ∈ rt.verts) (hw : w ∈ rt.verts)
    {a : Fin Q} (ha : Linked rt.tag v w a)
    {e : Ind Q → ℤ} (he : ∀ i, weight m i ∣ e i)
    (hs : ∑ i, e i ≡ 1 [ZMOD period m])
    {z u c : ℤ} (hul : 0 ≤ u ∧ u < period m)
    (hc : 0 ≤ z + (Q:ℤ) * period m * c - Q * u ∧
      z + (Q:ℤ) * period m * c - Q * u < (Q:ℤ) * period m)
    (hu : ∀ t b : ℤ, (Q:ℤ)*t + b * weight m (globalRow (Fin Q)) = z + Q * period m * c →
        u ≡ e (false, some a) * t [ZMOD period m])
    (hz : v.2+w.2 ≡ z [ZMOD (Q:ℤ)]) :
    ∃ x y : Option (Fin Q) → ℤ, (∀ i, -C ≤ x i ∧ x i ≤ q+C) ∧
      (∀ i, -C ≤ y i ∧ y i ≤ q+C) ∧ outputs U m v x + outputs U m w y = z + full m*c := by
  let g := globalRow (Fin Q)
  have wg : weight m g ≡ 1 [ZMOD (Q:ℤ)] := prodOneMod _ _ p.mc
  have e₀ : (v.2+w.2)*weight m g ≡ z + Q * period m * c [ZMOD (Q:ℤ)] := by
    have h₀ : (Q:ℤ) * period m * c ≡ 0 [ZMOD (Q:ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    simpa using (hz.mul wg).trans (by simpa using ((Int.ModEq.refl z).add h₀).symm :
      z*1 ≡ z + (Q:ℤ)*period m*c [ZMOD (Q:ℤ)])
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp e₀
  have ht' : (Q:ℤ)*t + (v.2+w.2)*weight m g = z + Q*period m*c := by omega
  have wp : 0 < weight m g :=
    prod_pos fun j _ => lt_of_lt_of_le (by linarith [p.two]) (p.range j).1
  have wq : weight m g * q = period m := by
    simpa only [g,p.base] using weight_mul m g
  have b : 0 ≤ v.2+w.2 ∧ v.2+w.2 ≤ 2*(Q:ℤ) := by
    have := rt.bounds _ hv
    have := rt.bounds _ hw
    omega
  have hri := right_range p.pos p.two wp wq b hc ht'
  obtain ⟨hd,lim,hm⟩ := p.mat _ hv _ hw _ ha
  obtain ⟨X,hX,h⟩ := realize (p.fit.reads ha) hd p.nn
    (m := m) (fun i => abs_le.mpr (by have := p.range i; have := p.nn; omega))
    hm p.pp p.two he hs (hu t _ ht') hul hri
  have lim' (i) : -C ≤ X i ∧ X i ≤ q+C := by
    unfold allowance at lim
    have := hX i
    omega
  refine ⟨alpha X false,alpha X true,fun i => lim' _,fun i => lim' _,?_⟩
  rw [← address_pair] at h
  unfold outputs digit full
  change v.2 * weight m g + _ + (w.2 * weight m g + _) = _
  linear_combination (Q:ℤ) * h + ht'

theorem Prepared.blocks (p : Prepared rt U m q C A) {lab : Fin n → ℤ} {h : ℤ}
    (bounds : ∀ i, 0 ≤ lab i ∧ lab i < h) :
    Blocks lab h Q (full m) rt.bad (points rt lab U m q C) := by
  refine ⟨p.inside bounds,?_⟩
  intro z hz₀ hz₁ hgood
  have lo := Int.emod_nonneg z p.pos.ne'
  have hi := Int.emod_lt_of_pos z p.pos
  let a : Fin Q := ⟨(z%Q).toNat, by omega⟩
  have ae : (a.val:ℤ) = z%Q := Int.toNat_of_nonneg lo
  have hab : (a.val:ℤ) ∉ rt.bad := ae ▸ hgood
  obtain ⟨e,he,hs⟩ := selectors p.cop
  have hQ : IsCoprime (Q:ℤ) (period m) :=
    (coprimeOfOne (prodOneMod _ _ p.mc)).symm
  obtain ⟨u,c,hu,hc,hc',hu'⟩ := carry (a := (false,some a)) (g := globalRow (Fin Q))
    (by simp [globalRow]) p.pp he p.pos hQ (z := z) ⟨hz₀,hz₁⟩
  refine ⟨c,hc,?_⟩
  intro i j ij
  obtain ⟨s,t,hv,hw,st,cong,link⟩ := rt.routes a hab i j ij
  have hst : s+t ≡ z [ZMOD (Q:ℤ)] := by
    rw [ae] at cong
    exact cong.trans (Int.mod_modEq _ _)
  obtain ⟨x,y,hx,hy,hxy⟩ := p.choose_inputs hv hw link he hs hu hc' hu' hst
  refine ⟨_,vert_mem hv hx lab U m,_,vert_mem hw hy lab U m,vert_ne hv hw st p.mc lab U x y,?_⟩
  simp only [vert]
  linear_combination hxy

theorem offset_coprime {q D i j : ℤ} (h : q ≡ 1 [ZMOD D]) (hd : j-i ∣ D) :
    IsCoprime (q+D*i) (q+D*j) := by
  have s : q+D*i ≡ 1 [ZMOD D] := by
    simpa using h.add (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right D i))
  have t := coprimeOfOne s
  have r := t.mul_right (t.of_isCoprime_of_dvd_right hd)
  rw [show q+D*j = D*(j-i)+(q+D*i)*1 by ring]
  exact r.add_mul_left_right 1

def rankOf (i : Ind Q) : ℕ :=
  if i = globalRow (Fin Q) then 0 else (Fintype.equivFin (Ind Q) i).val + 1

theorem rank_inj : Function.Injective (@rankOf Q) := by
  intro i j
  by_cases h : i = globalRow (Fin Q) <;> by_cases k : j = globalRow (Fin Q) <;>
    simp [rankOf,h,k,Fin.val_inj]

theorem rank_bd (i : Ind Q) : rankOf i ≤ Fintype.card (Ind Q) := by
  unfold rankOf
  split
  · exact Nat.zero_le _
  · exact (Fintype.equivFin (Ind Q) i).isLt

theorem rank_dvd {i j : Ind Q} (ne : i ≠ j) {N : ℕ}
    (hN : Fintype.card (Ind Q) ≤ N) :
    (rankOf j : ℤ) - rankOf i ∣ (N.factorial:ℤ) := by
  have n : rankOf i ≠ rankOf j := fun h => ne (rank_inj h)
  have := (rank_bd i).trans hN
  have := (rank_bd j).trans hN
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact Nat.dvd_factorial (by omega) (by omega)

theorem boundFinite {I : Type} (s : Finset I) (f : I → ℤ) :
    ∃ B : ℕ, ∀ i ∈ s, |f i| ≤ (B:ℤ) :=
  ⟨s.sup (fun i => (f i).natAbs), fun i hi => by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_sup (f := fun i => (f i).natAbs) hi)⟩

theorem get_prepared (rt : Routing n Q) (hQ : 0 < Q) :
    ∃ D B : ℕ, 0 < D ∧ ∀ q : ℕ, B ≤ q → (q:ℤ) ≡ 1 [ZMOD (D:ℤ)] →
      ∃ U m C A, Prepared rt U m q C A ∧ 0 ≤ C ∧ 2*C+1 ≤ B ∧ A ≤ B := by
  obtain ⟨U,fit,det⟩ := joint_frame rt.tag (rt.verts ×ˢ rt.verts)
  obtain ⟨N,hN⟩ := boundFinite (rt.verts ×ˢ rt.verts)
    (fun z => (combine U z.1 z.2).det)
  let E := Fintype.card (Ind Q)
  let D := (N+E+Q).factorial
  have dpos : 0 < D := Nat.factorial_pos _
  let A : ℤ := (D:ℤ)*E
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨C,hC⟩ := boundFinite (rt.verts ×ˢ rt.verts)
    (fun z => allowance (combine U z.1 z.2) A)
  obtain ⟨K,hK⟩ := boundFinite rt.verts (fun v => 2*A*cost U v + C)
  refine ⟨D,K+2*C+2+A.toNat,dpos,?_⟩
  intro q hq qd
  let m := fun i : Ind Q => (q:ℤ) + D * rankOf i
  have hmd (i) : m i ≡ 1 [ZMOD (D:ℤ)] := by
    simpa [m] using qd.add (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (D:ℤ) (rankOf i:ℤ)))
  refine ⟨U,m,C,A,?_,by omega,by omega,by omega⟩
  refine ⟨by omega,fit,by omega,ha,by omega,?_,?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ _⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast rank_bd i) (by positivity)
  · simp [m,rankOf]
  · intro i
    exact (hmd i).of_dvd (by exact_mod_cast Nat.dvd_factorial hQ (show Q ≤ N+E+Q by omega))
  · intro i j ne
    exact offset_coprime qd (rank_dvd ne (by dsimp [E]; omega))
  · intro v hv
    exact (le_abs_self _).trans ((hK v hv).trans (by omega))
  · intro v hv w hw a link
    have hne : (combine U v w).det ≠ 0 := det (v,w) (mem_product.mpr ⟨hv,hw⟩) a link
    have le : |(combine U v w).det| ≤ (N:ℤ) := hN (v,w) (mem_product.mpr ⟨hv,hw⟩)
    refine ⟨hne,(le_abs_self _).trans (hC (v,w) (mem_product.mpr ⟨hv,hw⟩)),fun i => ?_⟩
    apply (hmd i).of_dvd
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    rw [← Int.natCast_natAbs] at le
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr hne) (by omega)

theorem boundsP (p : Prepared rt U m q C A) :
    q ^ (2*(Q+1)) ≤ period m ∧ period m ≤ (q+A) ^ (2*(Q+1)) := by
  have non : 0 ≤ q := by linarith [p.two]
  have eq (x : ℤ) : (∏ _ : Ind Q, x) = x ^ (2*(Q+1)) := by
    simp [Ind,Row,Fintype.card_prod,Fintype.card_option]
  rw [← eq, ← eq]
  exact ⟨Finset.prod_le_prod (fun _ _ => non) (fun i _ => (p.range i).1),
    Finset.prod_le_prod (fun i _ => non.trans (p.range i).1) (fun i _ => (p.range i).2)⟩

/-- The graph of residue choices is fixed. One arithmetic progression
of parameters now works for every seed labelling on the same types. -/
theorem enlarge (rt : Routing n Q) (hQ : 0 < Q) :
    ∃ D B : ℕ, 0 < D ∧ ∀ q : ℕ, B ≤ q → (q:ℤ) ≡ 1 [ZMOD (D:ℤ)] →
      ∃ P : ℕ, 0 < P ∧ (q^(Q+1))^2 ≤ P ∧ P ≤ ((q+B)^(Q+1))^2 ∧
        ∀ (lab : Fin n → ℤ) (h : ℤ), (∀ i, 0 ≤ lab i ∧ lab i < h) →
        ∃ S, Blocks lab h Q ((Q:ℤ)*P) rt.bad S ∧ S.card ≤ rt.verts.card * (q+B)^(Q+1) := by
  obtain ⟨D,B,hD,h⟩ := get_prepared rt hQ
  refine ⟨D,B,hD,?_⟩
  intro q bq qd
  obtain ⟨U,m,C,A,p,hC,hCB,hA⟩ := h q bq qd
  have pos := p.pp
  obtain ⟨lo,hi⟩ := boundsP p
  have hu : period m ≤ ((q:ℤ)+B) ^ (2*(Q+1)) :=
    hi.trans (pow_le_pow_left₀ (by have := p.nn; omega) (by omega) _)
  refine ⟨(period m).toNat,by omega,?_,?_,?_⟩
  · rw [← pow_mul, Nat.mul_comm (Q+1)]
    rw [← Int.toNat_of_nonneg pos.le] at lo
    exact_mod_cast lo
  · rw [← pow_mul, Nat.mul_comm (Q+1)]
    rw [← Int.toNat_of_nonneg pos.le] at hu
    exact_mod_cast hu
  · intro lab H hl
    refine ⟨_,?_,(points_card rt lab U m q C).trans ?_⟩
    · rw [Int.toNat_of_nonneg pos.le]
      exact p.blocks hl
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
end Lift
end Pikhurko

/-! ## 4. A primitive-root graph with both axes repaired -/

namespace Pikhurko

namespace Sparse
abbrev Plane := ℤ × ℤ

structure Core (p H : ℤ) (U : Finset Plane) : Prop where
  complete : ∀ a b : ℤ, ∃ u ∈ U, ∃ v ∈ U,
    u.1-v.1 ≡ a [ZMOD (p-1)] ∧ u.2-v.2 ≡ b [ZMOD p]
  fst : ∀ x : ℤ, -H ≤ x → x ≤ p+H → ∃ u ∈ U, u.1 = x
  snd : ∀ y : ℤ, -H ≤ y → y ≤ p+H → ∃ u ∈ U, u.2 = y

variable {p : ℕ} [Fact p.Prime]

def point (g : (ZMod p)ˣ) (i : ℤ) : Plane := (i, ((g ^ i : (ZMod p)ˣ).val.val:ℤ))
def graph (g : (ZMod p)ˣ) := (Ico (0:ℤ) (orderOf g : ℤ)).image (point g)

theorem point_entry (g : (ZMod p)ˣ) (x : ℤ) :
    ∃ u ∈ graph g, u.1 = x % (orderOf g:ℤ) ∧ u.2 = ((g^x : (ZMod p)ˣ).val.val:ℤ) := by
  have h : 0 < (orderOf g:ℤ) := by exact_mod_cast orderOf_pos g
  refine ⟨_,mem_image_of_mem _ (mem_Ico.mpr
    ⟨Int.emod_nonneg x h.ne', Int.emod_lt_of_pos x h⟩),rfl,?_⟩
  simp only [point,zpow_mod_orderOf]

theorem graph_diff (g : (ZMod p)ˣ) (gen : ∀ x, x ∈ Subgroup.zpowers g)
    {a b : ℤ} (ha : ¬(orderOf g : ℤ) ∣ a) (hb : ¬(p:ℤ) ∣ b) :
    ∃ u ∈ graph g, ∃ v ∈ graph g,
      u.1-v.1 ≡ a [ZMOD (orderOf g:ℤ)] ∧ u.2-v.2 ≡ b [ZMOD (p:ℤ)] := by
  have hn : (g^a).val - (1 : ZMod p) ≠ 0 := by
    intro h
    exact ha (orderOf_dvd_iff_zpow_eq_one.mpr (Units.ext (sub_eq_zero.mp h)))
  have bn : (b:ZMod p) ≠ 0 := by
    intro h
    exact hb (Int.modEq_zero_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff b 0 p).mp (by simpa)))
  let y := (b:ZMod p) / ((g^a).val - 1)
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (gen (Units.mk0 y (div_ne_zero bn hn)))
  obtain ⟨u,hu,u₁,u₂⟩ := point_entry g (j+a)
  obtain ⟨v,hv,v₁,v₂⟩ := point_entry g j
  refine ⟨u,hu,v,hv,?_,?_⟩
  · rw [u₁,v₁]
    simpa using (Int.mod_modEq (j+a) (orderOf g:ℤ)).sub (Int.mod_modEq j _)
  · rw [u₂,v₂,← ZMod.intCast_eq_intCast_iff]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, zpow_add, Units.val_mul, hj]
    change y * (g ^ a).val - y = (b:ZMod p)
    simpa only [mul_sub,mul_one] using div_mul_cancel₀ (b:ZMod p) hn

theorem graph_proj (g : (ZMod p)ˣ) (gen : ∀ x, x ∈ Subgroup.zpowers g)
    (x : ℤ) (h₀ : 0 < x) (h₁ : x < (p:ℤ)) :
    ∃ u ∈ graph g, u.2 = x := by
  have nz : (x:ZMod p) ≠ 0 := by
    intro h
    have hh := ZMod.val_intCast (n := p) x
    rw [h,Int.emod_eq_of_lt h₀.le h₁] at hh
    simp at hh
    omega
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (gen (Units.mk0 _ nz))
  obtain ⟨u,hu,_,he⟩ := point_entry g j
  refine ⟨u,hu,?_⟩
  rw [he,hj]
  exact (ZMod.val_intCast x).trans (Int.emod_eq_of_lt h₀.le h₁)

def rulers (p T : ℕ) : Finset ℤ :=
  Icc (-(T:ℤ)) 0 ∪ (Icc 0 (p/T:ℕ)).image (fun i : ℕ => (T:ℤ)*i)

theorem rulers_card (p T : ℕ) : (rulers p T).card ≤ T + 1 + (p/T+1) := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add _ (card_image_le.trans _)
  · rw [Int.card_Icc]; omega
  · simp

theorem rulers_diff (p T : ℕ) (ht : 0 < T) (m : ℤ) (hm : 0 < m) (hb : m ≤ p)
    (a : ℤ) : ∃ x ∈ rulers p T, ∃ y ∈ rulers p T, x-y ≡ a [ZMOD m] := by
  let b := (a%m).toNat
  have b₀ := Int.emod_nonneg a hm.ne'
  have b₁ := Int.emod_lt_of_pos a hm
  have bp : b ≤ p := by dsimp [b]; omega
  have rn := Nat.mod_lt b ht
  refine ⟨_,mem_union_right _ (mem_image_of_mem (fun i : ℕ => (T:ℤ)*i)
    (mem_Icc.mpr ⟨Nat.zero_le _,Nat.div_le_div_right bp⟩)),
    -((b%T:ℕ):ℤ),mem_union_left _ (mem_Icc.mpr ⟨by omega,by omega⟩),?_⟩
  have eq : (T:ℤ)*((b/T:ℕ):ℤ) - -((b%T:ℕ):ℤ) = a%m := by
    rw [sub_neg_eq_add,add_comm,← Int.natCast_mul,← Int.natCast_add,Nat.mod_add_div]
    exact Int.toNat_of_nonneg b₀
  rw [eq]
  exact Int.mod_modEq _ _

theorem core_exists (p T H : ℕ) [Fact p.Prime] (ht : 0 < T) :
    ∃ U, Core p H U ∧ U.card ≤ p + 2*(T+p/T+H+5) := by
  obtain ⟨g,gen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have op : orderOf g = p-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers gen,Nat.card_eq_fintype_card,
        Fintype.card_units,ZMod.card]
  have two := (Fact.out : p.Prime).two_le
  have op' : (orderOf g:ℤ) = (p:ℤ)-1 := by omega
  let pad := Icc (-(H:ℤ)) 0 ∪ Icc ((p:ℤ)-1) ((p:ℤ)+H)
  let U := graph g ∪ (rulers p T).image (fun x => (x,0)) ∪
    (rulers p T).image (fun y => (0,y)) ∪ pad.image (fun x => (x,x))
  have sub : graph g ⊆ U :=
    fun _ h => mem_union_left _ (mem_union_left _ (mem_union_left _ h))
  have axis₁ (x) (h : x ∈ rulers p T) : (x,0) ∈ U :=
    mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h)))
  have axis₂ (y) (h : y ∈ rulers p T) : (0,y) ∈ U :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h))
  have endpt (x : ℤ) (h₀ : -(H:ℤ) ≤ x) (h₁ : x ≤ (p:ℤ)+H)
      (h : ¬(0 < x ∧ x < (p:ℤ)-1)) : (x,x) ∈ U := by
    have hx : x ∈ pad := by simp only [pad,mem_union,mem_Icc]; omega
    exact mem_union_right _ (mem_image_of_mem (fun i => (i,i)) hx)
  refine ⟨U,⟨?_,?_,?_⟩,?_⟩
  · intro a b
    by_cases ha : (p:ℤ)-1 ∣ a
    · obtain ⟨x,hx,y,hy,h⟩ := rulers_diff p T ht p (by omega) le_rfl b
      exact ⟨_,axis₂ x hx,_,axis₂ y hy,by simpa using (Int.modEq_zero_iff_dvd.mpr ha).symm,h⟩
    by_cases hb : (p:ℤ) ∣ b
    · obtain ⟨x,hx,y,hy,h⟩ := rulers_diff p T ht ((p:ℤ)-1) (by omega) (by omega) a
      exact ⟨_,axis₁ x hx,_,axis₁ y hy,h,by simpa using (Int.modEq_zero_iff_dvd.mpr hb).symm⟩
    obtain ⟨u,hu,v,hv,h₁,h₂⟩ := graph_diff g gen (a := a) (by rwa [op']) hb
    exact ⟨u,sub hu,v,sub hv,op' ▸ h₁,h₂⟩
  · intro x h₀ h₁
    by_cases h : 0 < x ∧ x < (p:ℤ)-1
    · obtain ⟨u,hu,hx,_⟩ := point_entry g x
      exact ⟨u,sub hu,hx.trans (Int.emod_eq_of_lt h.1.le (by omega))⟩
    exact ⟨_,endpt x h₀ h₁ h,rfl⟩
  · intro y h₀ h₁
    by_cases h : 0 < y ∧ y < (p:ℤ)-1
    · obtain ⟨u,hu,hx⟩ := graph_proj g gen y h.1 (by omega)
      exact ⟨u,sub hu,hx⟩
    exact ⟨_,endpt y h₀ h₁ h,rfl⟩
  · have gp : (graph g).card ≤ p := by
      apply card_image_le.trans
      rw [Int.card_Ico]; omega
    have pd : pad.card ≤ 2*H+3 := by
      apply (card_union_le ..).trans
      rw [Int.card_Icc,Int.card_Icc]; omega
    have r := rulers_card p T
    unfold U
    apply (card_union_le ..).trans
    apply (Nat.add_le_add (card_union_le ..) (card_image_le.trans pd)).trans
    apply (Nat.add_le_add (Nat.add_le_add (card_union_le ..) (card_image_le.trans r)) le_rfl).trans
    apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add gp (card_image_le.trans r)) le_rfl) le_rfl).trans
    omega
end Sparse
end Pikhurko

/-! ## 5. Integer progressions with bounded carry corrections -/

namespace Pikhurko

namespace Sparse
variable {I : Type}

theorem slopesOn (s : Finset I) :
    ∃ b : I → ℤ, (∀ i ∈ s, 0 < b i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ≠ b j ∧ (b i - b j) ∣ b j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨b,pos,sep⟩ := ih
    let t := ∏ i ∈ s, b i
    have ht : 0 < t := prod_pos pos
    let f := fun i => if i = a then t else b i + t
    have old (i) (hi : i ∈ s) : f i = b i + t :=
      if_neg (fun e : i = a => ha (e ▸ hi))
    have new : f a = t := if_pos rfl
    refine ⟨f,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with h|h
      · rwa [h,new]
      rw [old i h]
      exact add_pos (pos i h) ht
    · intro i hi j hj ne
      rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hj with hj|hj
      · exact (ne (hi.trans hj.symm)).elim
      · rw [hi,new,old j hj]
        have := pos _ hj
        rw [show t-(b j+t) = -b j by ring,neg_dvd]
        exact ⟨by omega,dvd_add (dvd_refl _) (dvd_prod_of_mem b hj)⟩
      · rw [hj,new,old i hi,add_sub_cancel_right]
        have := pos _ hi
        exact ⟨by omega,dvd_prod_of_mem b hi⟩
      · rw [old i hi,old j hj,add_sub_add_right_eq_sub]
        obtain ⟨h,d⟩ := sep _ hi _ hj ne
        exact ⟨by omega,dvd_add d (d.trans (dvd_prod_of_mem b hj))⟩

structure Palette (I : Type) where
  F : ℤ
  pos : 0 < F
  b : Option I → ℤ
  zero : b none = 0
  step : ∀ i j, i ≠ j → ∃ d e : ℤ, |d| ≤ F ∧ |e| ≤ F ∧
    (b i-b j)*d = F ∧ (b i-b j)*e = b j

theorem factor_bound {x y z F : ℤ} (hx : x ≠ 0) (h : x*y=z) (hz : |z| ≤ F) : |y| ≤ F := by
  rw [← h,abs_mul] at hz
  have h₁ : 1 ≤ |x| := abs_pos.mpr hx
  exact (le_mul_of_one_le_left (abs_nonneg y) h₁).trans hz

theorem palette (I : Type) [Fintype I] : Nonempty (Palette I) := by
  obtain ⟨b,hp,hs⟩ := slopesOn (univ : Finset I)
  let F := ∏ i, b i
  have pos : 0 < F := prod_pos hp
  have bd (i : I) : b i ∣ F := dvd_prod_of_mem b (mem_univ _)
  let a : Option I → ℤ := fun i => i.elim 0 b
  have le (j) : |a j| ≤ F := by
    cases j with
    | none => simpa [a] using pos.le
    | some j => simpa [a,abs_of_pos (hp j (mem_univ _))] using Int.le_of_dvd pos (bd j)
  have dif (i j) (ne : i ≠ j) : a i - a j ≠ 0 ∧ (a i - a j) ∣ F ∧ (a i - a j) ∣ a j := by
    cases i with
    | none =>
      cases j with
      | none => contradiction
      | some j => simp [a,(hp j (mem_univ _)).ne',bd j]
    | some i =>
      cases j with
      | none => simp [a,(hp i (mem_univ _)).ne',bd i]
      | some j =>
        obtain ⟨n,h⟩ := hs _ (mem_univ i) _ (mem_univ j) (fun e => ne (congrArg some e))
        exact ⟨sub_ne_zero.mpr n,h.trans (bd _),h⟩
  refine ⟨⟨F,pos,a,rfl,?_⟩⟩
  intro i j ne
  obtain ⟨n,⟨d,hd⟩,⟨e,he⟩⟩ := dif i j ne
  exact ⟨d,e,factor_bound n hd.symm (abs_of_pos pos).le,factor_bound n he.symm (le j),
    hd.symm,he.symm⟩

def pad (P : Palette I) := P.F + P.F*P.F

theorem pad_pos (P : Palette I) : 0 < pad P := add_pos P.pos (mul_pos P.pos P.pos)

structure Channel (P : Palette I) where
  R : ℤ
  T : ℤ
  inv : ℤ
  pos : 0 < T
  le : T ≤ R
  close : R-T ≤ P.F
  good : P.F * inv ≡ 1 [ZMOD T]

namespace Channel
variable {P : Palette I} (c : Channel P)

def slope (i : Option I) := P.b i * c.inv
def values := Icc (-pad P) (c.R + pad P)
def line (i : Option I) (x : ℤ) := x + c.R*(c.slope i * x)

theorem rp : 0 < c.R := c.pos.trans_le c.le

theorem line_none (x) : c.line none x = x := by simp [line,slope,P.zero]

theorem solve_step (i j : Option I) (h : i ≠ j) :
    ∃ d k : ℤ, |k| ≤ pad P ∧ (c.slope i - c.slope j)*d ≡ 1 [ZMOD c.T] ∧
      (c.slope i - c.slope j)*k ≡ 1 + c.R * c.slope j [ZMOD c.T] := by
  obtain ⟨d,e,hd,he,h₁,h₂⟩ := P.step i j h
  have h₀ : (c.slope i - c.slope j)*d ≡ 1 [ZMOD c.T] := by
    rw [slope,slope,← sub_mul, mul_right_comm, h₁]
    exact c.good
  have h₃ : (c.slope i - c.slope j)*e = c.slope j := by
    rw [slope,slope,← sub_mul,mul_right_comm,h₂]
  refine ⟨d,d+(c.R-c.T)*e,?_,h₀,?_⟩
  · apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr c.le)]
    exact add_le_add hd (mul_le_mul c.close he (abs_nonneg _) P.pos.le)
  · have hm : c.R-c.T ≡ c.R [ZMOD c.T] := Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
    rw [mul_add, mul_left_comm _ (c.R-c.T), h₃]
    exact h₀.add (hm.mul_right _)

theorem line_pair (i j : Option I) (ij : i ≠ j) (z : ℤ) :
    ∃ x ∈ c.values, ∃ y ∈ c.values, c.line i x + c.line j y ≡ z [ZMOD c.R*c.T] := by
  let s := z%c.R
  have s₀ : 0 ≤ s := Int.emod_nonneg _ c.rp.ne'
  have s₁ : s < c.R := Int.emod_lt_of_pos _ c.rp
  obtain ⟨t,ht⟩ : c.R ∣ z-s := Int.modEq_iff_dvd.mp (Int.mod_modEq ..)
  obtain ⟨d,k,hk,inv,cor⟩ := c.solve_step i j ij
  let x₀ := (d*(t-c.slope j*s)) % c.T
  have x₁ : 0 ≤ x₀ := Int.emod_nonneg _ c.pos.ne'
  have x₂ : x₀ < c.R := (Int.emod_lt_of_pos _ c.pos).trans_le c.le
  have eq : (c.slope i - c.slope j)*x₀ ≡ t-c.slope j*s [ZMOD c.T] := by
    refine ((Int.mod_modEq _ _).mul_left _).trans ?_
    rw [← mul_assoc]
    simpa using inv.mul_right (t-c.slope j*s)
  let b : ℤ := if x₀ ≤ s then 0 else 1
  let x := x₀ - k*b
  let y := s+c.R*b-x
  have hxy : x ∈ c.values ∧ y ∈ c.values := by
    obtain ⟨h₀,h₁⟩ := abs_le.mp hk
    have := pad_pos P
    simp only [values,mem_Icc,x,y,b]
    split <;> simp only [mul_zero,mul_one] <;> omega
  have hi : c.slope i*x + c.slope j*y + b ≡ t [ZMOD c.T] := by
    have e := (eq.sub (cor.mul_right b)).add_right (c.slope j*(s+c.R*b)+b)
    convert e using 1 <;> (try unfold y x) <;> ring
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hi
  refine ⟨x,hxy.1,y,hxy.2,Int.modEq_iff_dvd.mpr ⟨a,?_⟩⟩
  have lo : x+y = s+c.R*b := by unfold y; ring
  unfold line
  linear_combination ht + c.R*ha - lo

theorem line_mod (i : Option I) (x : ℤ) : c.line i x ≡ x [ZMOD c.R] :=
  Int.modEq_iff_dvd.mpr ⟨-(c.slope i*x),by unfold line; ring⟩

theorem high_digit {s z : ℤ} (h : s ≡ z [ZMOD c.R]) :
    ∃ k ∈ Ico (0:ℤ) c.T, s+c.R*k ≡ z [ZMOD c.R*c.T] := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨a%c.T,mem_Ico.mpr ⟨Int.emod_nonneg _ c.pos.ne', Int.emod_lt_of_pos _ c.pos⟩,?_⟩
  have eq : z = s+c.R*a := by omega
  rw [eq]
  exact (Int.mod_modEq a c.T).mul_left'.add_left s

theorem mixed (i : I) (u z : ℤ) :
    ∃ x ∈ c.values, ∃ k ∈ Ico (0:ℤ) c.T,
      u+c.R*k+c.line (some i) x ≡ z [ZMOD c.R*c.T] := by
  let x := (z-u)%c.R
  have hx : x ∈ c.values := by
    have := pad_pos P
    have l : 0 ≤ x := Int.emod_nonneg _ c.rp.ne'
    have r : x < c.R := Int.emod_lt_of_pos _ c.rp
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have e : u + c.line (some i) x ≡ z [ZMOD c.R] := by
    simpa using ((c.line_mod (some i) x).trans (Int.mod_modEq _ _)).add_left u
  obtain ⟨k,hk,e'⟩ := c.high_digit e
  exact ⟨x,hx,k,hk,by rwa [add_right_comm]⟩

end Channel
end Sparse
end Pikhurko

/-! ## 6. A single sparse-difference block -/

namespace Pikhurko

namespace Sparse
def diff (A B : Finset ℤ) := (A ×ˢ B).image (fun z => z.1-z.2)

theorem diff_card (A B : Finset ℤ) : (diff A B).card ≤ A.card * B.card :=
  card_image_le.trans_eq (card_product ..)

theorem diff_mem {A B : Finset ℤ} {x y} (hx : x ∈ A) (hy : y ∈ B) :
    x-y ∈ diff A B := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

def covers (D : ℤ) (A B : Finset ℤ) : Prop :=
  ∀ z : ℤ, ∃ x ∈ A, ∃ y ∈ B, x+y ≡ z [ZMOD D]

theorem covers.flip {D : ℤ} {A B} (h : covers D A B) : covers D B A := by
  intro z
  obtain ⟨x,hx,y,hy,he⟩ := h z
  exact ⟨y,hy,x,hx,by rwa [add_comm]⟩

def symSums {α : Type} (f : α → ℤ) (s : Finset α) :=
  (s ×ˢ s).image (fun z => f z.1 + f z.2)

theorem sym_card {α : Type} (f : α → ℤ) (s : Finset α) :
    2*(symSums f s).card ≤ s.card*(s.card+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symSums]
  | @insert a s ha ih =>
    have sub : symSums f (insert a s) ⊆
        symSums f s ∪ (insert a s).image (fun b => f a + f b) := by
      intro z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      dsimp only at hx hy ⊢
      rcases mem_insert.mp hx with e|h
      · subst x; exact mem_union_right _ (mem_image_of_mem _ hy)
      rcases mem_insert.mp hy with e|k
      · subst y; exact mem_union_right _ (mem_image.mpr ⟨x,hx,add_comm ..⟩)
      exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨h,k⟩,rfl⟩)
    have le := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
    rw [card_insert_of_notMem ha] at le ⊢
    nlinarith only [ih,le]

variable {I : Type} {P : Palette I}

structure Gadget (P : Palette I) where
  c : Channel P
  d : Channel P
  rel : c.R = d.R - 1
  U : Finset Plane
  core : Core d.R (pad P) U
  A : ℤ
  B : ℤ
  left : c.R*c.T ∣ B
  right : d.R*d.T ∣ A
  sum : A + B = 1
  cop : IsCoprime (c.R*c.T) (d.R*d.T)

namespace Gadget
variable (G : Gadget P)

def modn := G.c.R * G.c.T * (G.d.R * G.d.T)
def pack (x y : ℤ) := G.A*x + G.B*y
def base (u : Plane) := G.pack u.1 u.2

def L := (G.U ×ˢ Ico (0:ℤ) G.c.T).image
  (fun z => G.pack (z.1.1+G.c.R*z.2) z.1.2)
def R := (G.U ×ˢ Ico (0:ℤ) G.d.T).image
  (fun z => G.pack (G.d.R-z.1.1) (G.d.R-z.1.2+G.d.R*z.2))
def O (i : I) := (G.c.values ×ˢ G.d.values).image
  (fun z => G.pack (G.c.line (some i) z.1) (G.d.line (some i) z.2))

theorem memL {u : Plane} (hu : u ∈ G.U) {k : ℤ} (hk : k ∈ Ico (0:ℤ) G.c.T) :
    G.pack (u.1+G.c.R*k) u.2 ∈ G.L :=
  mem_image.mpr ⟨(u,k),mem_product.mpr ⟨hu,hk⟩,rfl⟩

theorem memR {u : Plane} (hu : u ∈ G.U) {k : ℤ} (hk : k ∈ Ico (0:ℤ) G.d.T) :
    G.pack (G.d.R-u.1) (G.d.R-u.2+G.d.R*k) ∈ G.R :=
  mem_image.mpr ⟨(u,k),mem_product.mpr ⟨hu,hk⟩,rfl⟩

theorem memO (i : I) {x y : ℤ} (hx : x ∈ G.c.values) (hy : y ∈ G.d.values) :
    G.pack (G.c.line (some i) x) (G.d.line (some i) y) ∈ G.O i :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem packed {x y x' y' z : ℤ}
    (h₁ : x+x' ≡ z [ZMOD G.c.R*G.c.T]) (h₂ : y+y' ≡ z [ZMOD G.d.R*G.d.T]) :
    G.pack x y + G.pack x' y' ≡ z [ZMOD G.modn] := by
  rw [Int.modEq_iff_dvd]
  have eq : z-(G.pack x y+G.pack x' y') = G.A*(z-(x+x')) + G.B*(z-(y+y')) := by
    unfold pack
    linear_combination -z * G.sum
  rw [eq]
  exact G.cop.mul_dvd
    (dvd_add (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp h₁) _) (dvd_mul_of_dvd_left G.left _))
    (dvd_add (dvd_mul_of_dvd_left G.right _) (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp h₂) _))

theorem LR : covers G.modn G.L G.R := by
  intro z
  obtain ⟨u,hu,v,hv,huv,hvu⟩ := G.core.complete (z-G.d.R) (z-G.d.R)
  rw [← G.rel] at huv
  obtain ⟨k,hk,ek⟩ := G.c.high_digit (huv.add_right G.d.R)
  obtain ⟨l,hl,el⟩ := G.d.high_digit (hvu.add_right G.d.R)
  refine ⟨_,G.memL hu hk,_,G.memR hv hl,G.packed ?_ ?_⟩
  · convert ek using 1 <;> ring
  · convert el using 1 <;> ring

theorem LO (i : I) : covers G.modn G.L (G.O i) := by
  intro z
  obtain ⟨a,ha,y,hy,eq⟩ := G.d.line_pair none (some i) (by simp) z
  rw [G.d.line_none] at eq
  obtain ⟨u,hu,e⟩ := G.core.snd a (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
  obtain ⟨x,hx,k,hk,h⟩ := G.c.mixed i u.1 z
  exact ⟨_,G.memL hu hk,_,G.memO i hx hy,G.packed h (by rwa [e])⟩

theorem RO (i : I) : covers G.modn G.R (G.O i) := by
  intro z
  obtain ⟨a,ha,x,hx,eq⟩ := G.c.line_pair none (some i) (by simp) z
  rw [G.c.line_none] at eq
  obtain ⟨lo,hi⟩ := mem_Icc.mp ha
  have := G.rel
  obtain ⟨u,hu,e⟩ := G.core.fst (G.d.R-a) (by omega) (by omega)
  obtain ⟨y,hy,k,hk,h⟩ := G.d.mixed i (G.d.R-u.2) z
  exact ⟨_,G.memR hu hk,_,G.memO i hx hy,G.packed (by rwa [e,sub_sub_cancel]) h⟩

theorem OO (i j : I) (h : i ≠ j) : covers G.modn (G.O i) (G.O j) := by
  intro z
  have ne : some i ≠ some j := mt Option.some.inj h
  obtain ⟨x,hx,x',hx',hx₀⟩ := G.c.line_pair _ _ ne z
  obtain ⟨y,hy,y',hy',hy₀⟩ := G.d.line_pair _ _ ne z
  exact ⟨_,G.memO i hx hy,_,G.memO j hx' hy',G.packed hx₀ hy₀⟩

variable [DecidableEq I]

def labels (a b i : I) := if i = a then G.L else if i = b then G.R else G.O i

theorem cross (a b i j : I) (h : i ≠ j) :
    covers G.modn (G.labels a b i) (G.labels a b j) := by
  unfold labels

  by_cases ia : i = a
  · have ja : j ≠ a := fun e => h (ia.trans e.symm)
    rw [if_pos ia, if_neg ja]
    split
    · exact G.LR
    · exact G.LO _
  rw [if_neg ia]
  by_cases ib : i = b
  · have jb : j ≠ b := fun e => h (ib.trans e.symm)
    rw [if_pos ib,if_neg jb]
    split
    · exact G.LR.flip
    · exact G.RO _
  rw [if_neg ib]
  split
  · exact (G.LO _).flip
  split
  · exact (G.RO _).flip
  exact G.OO _ _ h

omit [DecidableEq I] in
theorem minusLR : (diff G.L G.R).card ≤
    (symSums G.base G.U).card * (G.c.T.toNat * G.d.T.toNat) := by
  let T := Ico (0:ℤ) G.c.T ×ˢ Ico (0:ℤ) G.d.T
  let f := fun w : ℤ × (ℤ × ℤ) => w.1 + G.A * (G.c.R*w.2.1-G.d.R) -
    G.B*(G.d.R+G.d.R*w.2.2)
  have sub : diff G.L G.R ⊆ (symSums G.base G.U ×ˢ T).image f := by
    intro z hz
    obtain ⟨⟨b,d⟩,hbd,rfl⟩ := mem_image.mp hz
    obtain ⟨hb,hd⟩ := mem_product.mp hbd
    dsimp only at hb hd ⊢
    obtain ⟨⟨u,k⟩,h₁,rfl⟩ := mem_image.mp hb
    obtain ⟨⟨v,l⟩,h₂,rfl⟩ := mem_image.mp hd
    obtain ⟨hu,hk⟩ := mem_product.mp h₁
    obtain ⟨hv,hl⟩ := mem_product.mp h₂
    have hm : G.base u + G.base v ∈ symSums G.base G.U :=
      mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩
    refine mem_image.mpr ⟨(G.base u + G.base v,k,l),mem_product.mpr
      ⟨hm,mem_product.mpr ⟨hk,hl⟩⟩,?_⟩
    dsimp only [f,base,pack]
    ring
  exact (card_le_card sub).trans (card_image_le.trans (by simp [T,card_product,Int.card_Ico]))

omit [DecidableEq I] in
theorem minusLL : (diff G.L G.L).card ≤
    (G.U.card * G.U.card) * (2*G.c.T.toNat+1) := by
  let T := Icc (-G.c.T) G.c.T
  let f := fun w : (Plane × Plane) × ℤ => G.base w.1.1 - G.base w.1.2 + G.A * G.c.R * w.2
  have sub : diff G.L G.L ⊆ ((G.U ×ˢ G.U) ×ˢ T).image f := by
    intro z hz
    obtain ⟨⟨b,d⟩,hbd,rfl⟩ := mem_image.mp hz
    obtain ⟨hb,hd⟩ := mem_product.mp hbd
    dsimp only at hb hd ⊢
    obtain ⟨⟨u,k⟩,h₁,rfl⟩ := mem_image.mp hb
    obtain ⟨⟨v,l⟩,h₂,rfl⟩ := mem_image.mp hd
    obtain ⟨hu,hk⟩ := mem_product.mp h₁
    obtain ⟨hv,hl⟩ := mem_product.mp h₂
    have hm : k-l ∈ T := by
      have kl : 0 ≤ k ∧ k < G.c.T := mem_Ico.mp hk
      have ll : 0 ≤ l ∧ l < G.c.T := mem_Ico.mp hl
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    refine mem_image.mpr ⟨((u,v),k-l),mem_product.mpr
      ⟨mem_product.mpr ⟨hu,hv⟩,hm⟩,?_⟩
    dsimp only [f,base,pack]
    ring
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_product,card_product]
  apply Nat.mul_le_mul_left
  unfold T; rw [Int.card_Icc]; omega

structure Budget (M : ℕ) : Prop where
  large : 4 ≤ M
  u : G.U.card ≤ M
  t : G.c.T.toNat ≤ M
  s : G.d.T.toNat ≤ M
  v : G.c.values.card ≤ M
  w : G.d.values.card ≤ M

theorem card_labels {M : ℕ} (h : G.Budget M) (a b i : I) :
    (G.labels a b i).card ≤ M*M := by
  unfold labels
  split
  · apply card_image_le.trans
    rw [card_product,Int.card_Ico,sub_zero]
    exact Nat.mul_le_mul h.u h.t
  split
  · apply card_image_le.trans
    rw [card_product,Int.card_Ico,sub_zero]
    exact Nat.mul_le_mul h.u h.s
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul h.v h.w

theorem special {M : ℕ} (h : G.Budget M) (a b : I) :
    4 * (diff (G.labels a b a) (G.labels a b b)).card ≤ 3 * ((M*M)*(M*M)) := by
  have hm := h.large
  by_cases ab : b = a
  · subst b
    simp only [labels, if_true]
    have bd := G.minusLL.trans (Nat.mul_le_mul (Nat.mul_le_mul h.u h.u)
      (show 2*G.c.T.toNat+1 ≤ 2*M+1 by have := h.t; omega))
    have le : 4*(2*M+1) ≤ 3*(M*M) := by nlinarith
    apply (Nat.mul_le_mul_left 4 bd).trans
    nlinarith only [Nat.mul_le_mul_left (M*M) le]
  simp only [labels, if_true, if_neg ab]
  have bd := G.minusLR.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.t h.s))
  have u := h.u
  have le : 4*(symSums G.base G.U).card ≤ 3*(M*M) := by
    nlinarith [sym_card G.base G.U,Nat.mul_le_mul u (Nat.add_le_add_right u 1)]
  apply (Nat.mul_le_mul_left 4 bd).trans
  nlinarith only [Nat.mul_le_mul_right (M*M) le]
end Gadget
end Sparse
end Pikhurko

/-! ## 7. Products and the simultaneous sparse family -/

namespace Pikhurko

namespace Sparse
variable {I : Type} (P : Palette I)

theorem coprime_prime {p : ℕ} (hp : p.Prime) {x : ℤ} (h : 0 < x) (hx : x < p) :
    IsCoprime x (p:ℤ) := by
  have hc := Nat.coprime_of_lt_prime (show x.toNat ≠ 0 by omega)
    (show x.toNat < p by omega) hp
  simpa [Int.toNat_of_nonneg h.le] using Nat.isCoprime_iff_coprime.mpr hc.symm

theorem build_gadget {p T : ℕ} (hp : p.Prime) (h : P.F+2 < (p:ℤ)) (ht : 0 < T) :
    ∃ G : Gadget P, G.Budget (p + 2*(T+p/T+(pad P).toNat+5)) ∧
      ((p:ℤ)-P.F-2)^4 ≤ G.modn := by
  let _ : Fact p.Prime := ⟨hp⟩
  let s := (p:ℤ)-1 - ((p:ℤ)-2)%P.F
  have fp := P.pos
  have lo := Int.emod_nonneg ((p:ℤ)-2) fp.ne'
  have hi := Int.emod_lt_of_pos ((p:ℤ)-2) fp
  have hb : (p:ℤ)-P.F-2 ≤ s ∧ s ≤ (p:ℤ)-1 ∧ (p:ℤ)-1-s ≤ P.F := by
    dsimp [s]; omega
  have sp : 0 < s := by omega
  have sc : IsCoprime P.F s := by
    apply IsCoprime.symm
    apply coprimeOfOne
    rw [Int.modEq_iff_dvd]
    have d := Int.modEq_iff_dvd.mp (Int.mod_modEq ((p:ℤ)-2) P.F)
    rw [show 1-s = -(((p:ℤ)-2) - ((p:ℤ)-2)%P.F) by unfold s; ring]
    exact dvd_neg.mpr d
  obtain ⟨k,hk⟩ := invMod sc
  obtain ⟨l,hl⟩ := invMod (coprime_prime hp fp (by omega))
  let c : Channel P := ⟨(p:ℤ)-1,s,k,sp,hb.2.1,hb.2.2,hk⟩
  let d : Channel P := ⟨p,p,l,by omega,le_rfl,by omega,hl⟩
  have cp : IsCoprime ((p:ℤ)-1) (p:ℤ) := coprime_prime hp (by omega) (by omega)
  have sq := coprime_prime hp sp (by omega)
  have cop : IsCoprime (c.R*c.T) (d.R*d.T) := (cp.mul_left sq).mul_right (cp.mul_left sq)
  obtain ⟨a,b,ab⟩ := cop
  obtain ⟨U,hu,hcard⟩ := core_exists p T (pad P).toNat ht
  have np := pad_pos P
  have div_nonneg : (0:ℤ) ≤ (p:ℤ) / T := Int.ediv_nonneg (by positivity) (by positivity)
  rw [Int.toNat_of_nonneg np.le] at hu
  let G : Gadget P := ⟨c,d,rfl,U,hu,b*(d.R*d.T),a*(c.R*c.T),
    dvd_mul_left _ _,dvd_mul_left _ _,by rwa [add_comm],(cp.mul_left sq).mul_right (cp.mul_left sq)⟩
  refine ⟨G,⟨by omega, hcard, ?_, ?_, ?_, ?_⟩,?_⟩
  · change s.toNat ≤ _; omega
  · change (p:ℤ).toNat ≤ _; omega
  · change (Icc (-pad P) ((p:ℤ)-1+pad P)).card ≤ _
    rw [Int.card_Icc]; omega
  · change (Icc (-pad P) ((p:ℤ)+pad P)).card ≤ _
    rw [Int.card_Icc]; omega
  · change ((p:ℤ)-P.F-2)^4 ≤ ((p:ℤ)-1)*s*((p:ℤ)*p)
    let v := (p:ℤ)-P.F-2
    have hv : 0 ≤ v := by unfold v; omega
    have vl : v ≤ (p:ℤ)-1 := by unfold v; omega
    have vp : v ≤ (p:ℤ) := by omega
    rw [show ((p:ℤ)-P.F-2)^4 = v*v*(v*v) by unfold v; ring]
    exact mul_le_mul (mul_le_mul vl hb.1 hv (by omega))
      (mul_le_mul vp vp hv (by omega)) (mul_nonneg hv hv) (mul_nonneg (by omega) sp.le)

/-- Every ordered pair, including a diagonal pair, can be singled out
for a difference discount, while every two different labels add onto
the entire cyclic group. The modulus and bounds work for all choices. -/
theorem big_block (I : Type) [Fintype I] (K N : ℕ) :
    ∃ M L D : ℕ, 0 < M ∧ 0 < L ∧ N ≤ L ∧ L^4 ≤ D ∧ K*M ≤ (K+1)*L ∧
      ∀ a b : I, ∃ A : I → Finset ℤ, (∀ i, (A i).card ≤ M*M) ∧
        (∀ i j, i ≠ j → covers D (A i) (A j)) ∧
        4 * (diff (A a) (A b)).card ≤ 3 * ((M*M)*(M*M)) := by
  classical
  obtain ⟨P⟩ := palette I
  let T := 4*(K+1)
  let B := P.F.toNat + 2
  let C := T + (pad P).toNat + 5
  obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes (N+B+1+4*K*C+2*(K+1)*B)
  have fp := P.pos
  have bound : P.F+2 < (p:ℤ) := by unfold B at large; omega
  obtain ⟨G,hM,hD⟩ := build_gadget P hp bound (show 0 < T by dsimp [T]; omega)
  let M := p + 2*(T+p/T+(pad P).toNat+5)
  let L := p-B
  have ll : 0 < L := by unfold L; omega
  have ll' : (L:ℤ) = (p:ℤ)-P.F-2 := by unfold L; unfold B at *; omega
  refine ⟨M,L,G.modn.toNat,by unfold M; omega,ll,by unfold L; omega,?_,?_,?_⟩
  · rw [← ll'] at hD
    have hn : 0 ≤ G.modn := (by positivity : (0:ℤ) ≤ (L:ℤ)^4).trans hD
    rw [← Int.toNat_of_nonneg hn] at hD
    exact_mod_cast hD
  · have t : T * (p/T) ≤ p := Nat.mul_div_le _ _
    have pd : 4*K*(p/T) ≤ p := (Nat.mul_le_mul_right _ (by dsimp [T]; omega : 4*K ≤ T)).trans t
    have pe : L+B=p := Nat.sub_add_cancel (by omega)
    have me : M = p + 2*(C + p/T) := by dsimp [M,C]; omega
    rw [me]
    nlinarith only [pd, large, Nat.zero_le N, pe, congrArg (fun x => K*x) pe]
  · intro a b
    have hn : 0 ≤ G.modn := (by positivity : (0:ℤ) ≤ ((p:ℤ)-P.F-2)^4).trans hD
    exact ⟨G.labels a b,G.card_labels hM a b,by rw [Int.toNat_of_nonneg hn]; exact G.cross a b,
      G.special hM a b⟩

def mix (D : ℕ) (A B : Finset ℤ) :=
  (A ×ˢ B).image fun z => z.1 + (D:ℤ)*z.2

theorem mem_mix {D : ℕ} {A B : Finset ℤ} {x y : ℤ} (hx : x ∈ A) (hy : y ∈ B) :
    x+(D:ℤ)*y ∈ mix D A B :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem mix_card (D : ℕ) (A B : Finset ℤ) : (mix D A B).card ≤ A.card * B.card :=
  card_image_le.trans_eq (card_product ..)

theorem mix_cover {D E : ℕ} {A B A' B' : Finset ℤ}
    (h : covers D A A') (k : covers E B B') :
    covers ((D*E : ℕ):ℤ) (mix D A B) (mix D A' B') := by
  intro z
  obtain ⟨x,hx,x',hx',e⟩ := h z
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp e
  obtain ⟨y,hy,y',hy',f⟩ := k t
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp f
  refine ⟨_,mem_mix hx hy,_,mem_mix hx' hy',Int.modEq_iff_dvd.mpr ⟨b,?_⟩⟩
  push_cast
  linear_combination ht + (D:ℤ) * hb

theorem mix_diff (D : ℕ) (A B A' B' : Finset ℤ) :
    (diff (mix D A B) (mix D A' B')).card ≤ (diff A A').card * (diff B B').card := by
  apply le_trans _ (mix_card D (diff A A') (diff B B'))
  apply card_le_card
  intro z hz
  obtain ⟨⟨s,t⟩,hst,rfl⟩ := mem_image.mp hz
  obtain ⟨hs,ht⟩ := mem_product.mp hst
  dsimp only at hs ht ⊢
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy⟩ := mem_product.mp hx
  obtain ⟨hu,hv⟩ := mem_product.mp hu
  dsimp only at hx hy hu hv ⊢
  rw [show x+D*y-(u+D*v) = x-u+(D:ℤ)*(y-v) by ring]
  exact mem_mix (diff_mem hx hu) (diff_mem hy hv)

def BlockBound (I : Type) (D M : ℕ) (s : Finset (I × I)) : Prop :=
  ∃ A : I → Finset ℤ, (∀ i, (A i).card ≤ M) ∧
    (∀ i j, i ≠ j → covers D (A i) (A j)) ∧
    ∀ z ∈ s, 4 * (diff (A z.1) (A z.2)).card ≤ 3 * (M*M)

theorem stock_one {D M : ℕ}
    (h : ∀ a b : I, ∃ A : I → Finset ℤ, (∀ i, (A i).card ≤ M) ∧
      (∀ i j, i ≠ j → covers D (A i) (A j)) ∧
        4 * (diff (A a) (A b)).card ≤ 3 * (M*M)) (s : Finset (I × I)) :
    BlockBound I (D^s.card) (M^s.card) s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty,pow_zero]
    refine ⟨fun _ => {0},by simp,?_,by simp⟩
    intro i j _ z
    exact ⟨0,by simp,0,by simp,by simp [Int.ModEq]⟩
  | @insert z s hz ih =>
    obtain ⟨A,hA,cA,dA⟩ := h z.1 z.2
    obtain ⟨B,hB,cB,dB⟩ := ih
    rw [card_insert_of_notMem hz,pow_succ',pow_succ']
    refine ⟨fun i => mix D (A i) (B i), fun i =>
      (mix_card ..).trans (Nat.mul_le_mul (hA _) (hB _)),
      fun i j he => mix_cover (D := D) (E := D^s.card) (cA _ _ he) (cB _ _ he), ?_⟩
    intro w hw
    apply (Nat.mul_le_mul_left 4 (mix_diff D (A w.1) (B w.1) (A w.2) (B w.2))).trans
    rcases mem_insert.mp hw with eq | hs
    · subst w
      have db := (diff_card (B z.1) (B z.2)).trans (Nat.mul_le_mul (hB _) (hB _))
      nlinarith only [Nat.mul_le_mul dA db]
    · have da := (diff_card (A w.1) (A w.2)).trans (Nat.mul_le_mul (hA _) (hA _))
      nlinarith only [Nat.mul_le_mul da (dB w hs)]

theorem repeat_stock [Fintype I] {D M : ℕ}
    (h : BlockBound I D M univ) (k : ℕ) :
    ∃ A : I → Finset ℤ, (∀ i, (A i).card ≤ M^k) ∧
      (∀ i j, i ≠ j → covers ((D^k:ℕ):ℤ) (A i) (A j)) ∧
      ∀ i j, 4^k * (diff (A i) (A j)).card ≤ 3^k * (M^k*M^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    refine ⟨fun _ => {0},by simp,?_,?_⟩
    · intro i j _ z
      exact ⟨0,by simp,0,by simp,by simp [Int.ModEq]⟩
    · simp [diff]
  | succ k ih =>
    obtain ⟨A,hA,cA,dA⟩ := h
    obtain ⟨B,hB,cB,dB⟩ := ih
    simp only [pow_succ']
    refine ⟨fun i => mix D (A i) (B i), fun i =>
      (mix_card ..).trans (Nat.mul_le_mul (hA _) (hB _)),
      fun i j he => mix_cover (D := D) (E := D^k) (cA _ _ he) (cB _ _ he), ?_⟩
    intro i j
    apply (Nat.mul_le_mul_left _ (mix_diff D (A i) (B i) (A j) (B j))).trans
    nlinarith only [Nat.mul_le_mul (dA (i,j) (mem_univ _)) (dB i j)]

theorem growth {M L H : ℕ} (bound : H*M ≤ (H+1)*L)
    (e : ℕ) (he : e ≤ H) :
    (H-e)*M^e ≤ H*L^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have ih' := ih (by omega)
    have h : (H-(e+1))*M ≤ (H-e)*L := by
      have t : L*(H-(e+1)) ≤ L*H := Nat.mul_le_mul_left _ (by omega)
      have r : (H-(e+1))+1 = H-e := by omega
      have h₁ := Nat.mul_le_mul_left (H-(e+1)) bound
      apply le_of_mul_le_mul_left _ (show 0 < H by omega)
      nlinarith only [h₁,t,congrArg (fun x => H*x*L) r]
    rw [pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_right (M^e) h, Nat.mul_le_mul_right L ih']

theorem growth_ratio {M L K e : ℕ} (ep : 0 < e)
    (bound : ((K+1)*e)*M ≤ ((K+1)*e+1)*L) :
    K*M^e ≤ (K+1)*L^e := by
  have z := growth bound e (by nlinarith)
  rw [show (K+1)*e-e = K*e by rw [add_mul,one_mul,Nat.add_sub_cancel]] at z
  apply le_of_mul_le_mul_left _ ep
  nlinarith only [z]

theorem discount (k : ℕ) : (k+3)*3^k ≤ 3*4^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [ih,Nat.zero_le (k*3^k)]

theorem save {k K M L x : ℕ} (h : 4^k * x ≤ 3^k * (M*M))
    (hm : M ≤ 2*L) (hk : 12*K ≤ k) : K*x ≤ L^2 := by
  have d : (4*K)*3^k ≤ 4^k := by
    have b : 12*K*3^k ≤ (k+3)*3^k := Nat.mul_le_mul_right _ (by omega)
    linarith [discount k]
  have b := h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm))
  apply le_of_mul_le_mul_left _ (show 0 < 4^k by positivity)
  nlinarith only [Nat.mul_le_mul_left K b, Nat.mul_le_mul_right (L^2) d]

theorem family (I : Type) [Fintype I] [Nonempty I] (K N : ℕ) (hk : 0 < K) :
    ∃ L : ℕ, 0 < L ∧ N ≤ L ∧ ∃ A : I → Finset ℤ,
      (∀ i, K*(A i).card ≤ (K+1)*L) ∧
      (∀ i j, i ≠ j → covers ((L^2:ℕ):ℤ) (A i) (A j)) ∧
      ∀ i j, K*(diff (A i) (A j)).card ≤ L^2 := by
  let s := (univ : Finset (I×I)).card
  have sp : 0 < s := card_pos.mpr univ_nonempty
  let k := 6*K
  have kp : 0 < k := by unfold k; omega
  let e := 4*(s*k)
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨M,L,D,mp,lp,bL,ld,km,h⟩ := big_block I ((K+1)*e) N
  have one : BlockBound I (D^s) ((M*M)^s) univ := stock_one h _
  obtain ⟨A,hA,cover,diff₀⟩ := repeat_stock one (k*2)
  let Z := D^(s*k)
  have dp : 0 < D := (show 0 < L^4 by positivity).trans_le ld
  have zp : 0 < Z := by unfold Z; positivity
  have le : L^e ≤ Z := by
    unfold e Z
    rw [pow_mul]
    exact Nat.pow_le_pow_left ld _
  have nle : N ≤ Z :=
    bL.trans ((le_self_pow₀ (by omega : 1 ≤ L) ep.ne').trans le)
  have me : ((M*M)^s)^(k*2) = M^e := by
    rw [← pow_two,← pow_mul,← pow_mul]
    congr 1
    unfold e
    ring
  have de : (D^s)^(k*2) = Z^2 := by
    unfold Z
    rw [← pow_mul,← pow_mul,← mul_assoc s k 2]
  have ratio := (growth_ratio ep km).trans (Nat.mul_le_mul_left (K+1) le)
  have cheap : M^e ≤ 2*Z := by
    apply le_of_mul_le_mul_left _ hk
    nlinarith only [ratio,Nat.mul_le_mul_right Z (show K+1 ≤ 2*K by omega)]
  refine ⟨Z,zp,nle,A,fun i => ?_,?_,?_⟩
  · apply le_trans (Nat.mul_le_mul_left _ (hA i))
    rwa [me]
  · rw [de] at cover
    exact cover
  · intro i j
    have d := diff₀ i j
    rw [me] at d
    exact save d cheap (by unfold k; omega)
end Sparse
end Pikhurko

/-! ## 8. Translations and compatible representatives -/

namespace Pikhurko

namespace Routes
open Sparse

theorem balance {B G : Type} [AddCommGroup B] [Fintype B] [AddCommGroup G]
    [Fintype G] [DecidableEq G] (f : B → G) (S : Finset G)
    (shift : ∀ t, ∃ d, ∀ b, f (b+d) = f b + t) :
    Fintype.card G * (∑ b, if f b ∈ S then 1 else 0 : ℕ) = Fintype.card B * S.card := by
  let count := fun a : G => if a ∈ S then (1:ℕ) else 0
  have const (t : G) : ∑ b, count (f b+t) = ∑ b, count (f b) := by
    obtain ⟨d,hd⟩ := shift t
    simpa only [Equiv.coe_addRight,hd] using Equiv.sum_comp (Equiv.addRight d) (fun b => count (f b))
  have each (b : B) : ∑ t : G, count (f b + t) = S.card := by
    have eq : ∑ t, count t = S.card := by simp [count]
    exact (Equiv.sum_comp (Equiv.addLeft (f b)) count).trans eq
  calc
    _ = ∑ _ : G, ∑ b, count (f b) := by simp [count]
    _ = ∑ t : G, ∑ b, count (f b+t) := sum_congr rfl fun t _ => (const t).symm
    _ = _ := by rw [sum_comm]; simp [each]

variable {I : Type} [DecidableEq I] {Q : ℕ} [NeZero Q]
abbrev Quad (I : Type) := (I × I) × (I × I)
def clash (p : Quad I) : Prop := p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.1.2 ∧
  p.2.2 ≠ p.1.1 ∧ p.2 ≠ p.1

def phase (p : Quad I) (z : ℤ × ℤ) (b : I → ZMod Q) :=
  (z.1 : ZMod Q) + b p.1.1 - (z.2 + b p.1.2) - (b p.2.1 - b p.2.2)

omit [NeZero Q] in
theorem shift_phase {p : Quad I} (h : clash p) (z : ℤ × ℤ) (t : ZMod Q) :
    ∃ d : I → ZMod Q, ∀ b, phase p z (b+d) = phase p z b + t := by
  obtain ⟨ij,kj,li,ne⟩ := h
  by_cases ki : p.2.1 = p.1.1
  · have lj : p.2.2 ≠ p.1.2 := fun e => ne (Prod.ext ki e)
    refine ⟨Pi.single p.1.2 (-t),fun b => ?_⟩
    simp only [phase,Pi.add_apply,Pi.single_apply,if_neg ij,if_neg lj,if_neg kj,if_true]
    ring
  refine ⟨Pi.single p.1.1 t,fun b => ?_⟩
  simp only [phase,Pi.add_apply,Pi.single_apply,if_neg ij.symm,if_neg li,if_neg ki,if_true]
  ring

variable [Fintype I]
def casesOf (I : Type) [Fintype I] : Finset (Quad I) := by
  classical
  exact univ.filter clash

def targets (Q : ℕ) (A : I → Finset ℤ) (p : Quad I) :=
  (diff (A p.2.1) (A p.2.2)).image (fun z : ℤ => (z:ZMod Q))

def hit (A : I → Finset ℤ) (p : Quad I) (b : I → ZMod Q) :=
  (A p.1.1 ×ˢ A p.1.2).filter fun z => phase p z b ∈ targets Q A p

def residue (p : Quad I) (b : I → ZMod Q) (z : ℤ × ℤ) :=
  (((z.1:ZMod Q) + b p.1.1 + ((z.2:ZMod Q)+b p.1.2)).val:ℤ)

def rejected (A : I → Finset ℤ) (b : I → ZMod Q) :=
  (casesOf I).biUnion fun p => (hit A p b).image (residue p b)

omit [DecidableEq I] [NeZero Q] in
theorem reject_card (A : I → Finset ℤ) (b : I → ZMod Q) :
    (rejected A b).card ≤ ∑ p ∈ casesOf I, (hit A p b).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem hit_count (A : I → Finset ℤ) {p : Quad I} (h : clash p) :
    Q * ∑ b : I → ZMod Q, (hit A p b).card =
      ((A p.1.1).card*(A p.1.2).card) *
        (Fintype.card (I → ZMod Q) * (targets Q A p).card) := by
  simp only [hit,card_filter]
  rw [sum_comm, mul_sum]
  have eq (z : ℤ × ℤ) := balance (phase p z) (targets Q A p) (shift_phase h z)
  simp only [ZMod.card] at eq
  simp only [eq,sum_const,smul_eq_mul,card_product]

theorem average (A : I → Finset ℤ) (K H : ℕ) (qpos : 0 < Q) (kpos : 0 < K)
    (hk : 4 * H * (casesOf I).card ≤ K)
    (hc : ∀ i j, (A i).card*(A j).card ≤ 4*Q)
    (hd : ∀ i j, K * (diff (A i) (A j)).card ≤ Q) :
    ∃ b : I → ZMod Q, H * (rejected A b).card ≤ Q := by
  let N := Fintype.card (I → ZMod Q)
  have per (p : Quad I) (hp : p ∈ casesOf I) :
      K * (∑ b : I → ZMod Q, (hit A p b).card) ≤ 4*N*Q := by
    have cp : clash p := by simpa [casesOf] using hp
    have bd : K*(targets Q A p).card ≤ Q :=
      (Nat.mul_le_mul_left K card_image_le).trans (hd _ _)
    apply le_of_mul_le_mul_left _ qpos
    rw [mul_left_comm, hit_count A cp]
    have b := Nat.mul_le_mul (hc p.1.1 p.1.2) bd
    dsimp only [N]
    nlinarith only [Nat.mul_le_mul_left (Fintype.card (I → ZMod Q)) b]
  have total : K * (∑ b : I → ZMod Q, (rejected A b).card) ≤ (casesOf I).card*(4*N*Q) := by
    apply (Nat.mul_le_mul_left _ (sum_le_sum fun b _ => reject_card A b)).trans
    rw [sum_comm,mul_sum]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum per
  have goal : ∑ b : I → ZMod Q, H * (rejected A b).card ≤ ∑ _ : I → ZMod Q, Q := by
    rw [← mul_sum,sum_const,card_univ,smul_eq_mul]
    apply le_of_mul_le_mul_left _ kpos
    change _ ≤ K*(N*Q)
    nlinarith only [Nat.mul_le_mul_left H total,Nat.mul_le_mul_right (N*Q) hk]
  obtain ⟨b,_,hb⟩ := exists_le_of_sum_le univ_nonempty goal
  exact ⟨b,hb⟩

def shift (b : I → ZMod Q) (i : I) (x : ℤ) := (((x:ZMod Q) + b i).val:ℤ)
def moved (A : I → Finset ℤ) (b : I → ZMod Q) (i : I) := (A i).image (shift b i)

omit [Fintype I] [DecidableEq I] in
theorem shift_cast (b : I → ZMod Q) (i : I) (x : ℤ) :
    (shift b i x : ZMod Q) = (x:ZMod Q)+b i := by simp [shift]

omit [Fintype I] [DecidableEq I] in
theorem moved_bounds {A : I → Finset ℤ} {b : I → ZMod Q} {i x}
    (h : x ∈ moved A b i) : 0 ≤ x ∧ x < (Q:ℤ) := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp h
  exact ⟨Int.natCast_nonneg _,by unfold shift; exact_mod_cast ZMod.val_lt _⟩

omit [Fintype I] [DecidableEq I] in
theorem moved_covers {A : I → Finset ℤ} {i j : I} (b : I → ZMod Q)
    (h : covers Q (A i) (A j)) : covers Q (moved A b i) (moved A b j) := by
  intro z
  obtain ⟨x,hx,y,hy,he⟩ := h (z - ((b i).val:ℤ) - (b j).val)
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_sub,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at he
  refine ⟨_,mem_image_of_mem (shift b i) hx,_,mem_image_of_mem (shift b j) hy,?_⟩
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_add,shift_cast,shift_cast]
  linear_combination he

omit [DecidableEq I] in
theorem forbid {A : I → Finset ℤ} {b : I → ZMod Q} {i j k l : I} {x y u v : ℤ}
    (h : clash ((i,j),(k,l))) (hx : x ∈ moved A b i) (hy : y ∈ moved A b j)
    (hu : u ∈ moved A b k) (hv : v ∈ moved A b l)
    (eq : x-y ≡ u-v [ZMOD (Q:ℤ)]) :
    (x+y)%(Q:ℤ) ∈ rejected A b := by
  obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
  obtain ⟨u',hu',rfl⟩ := mem_image.mp hu
  obtain ⟨v',hv',rfl⟩ := mem_image.mp hv
  let p : Quad I := ((i,j),(k,l))
  have hp : p ∈ casesOf I := by simpa [casesOf,p] using h
  have e : phase p (x',y') b = ((u'-v':ℤ):ZMod Q) := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_sub, Int.cast_sub,
      shift_cast,shift_cast,shift_cast,shift_cast] at eq
    dsimp only [phase,p]
    rw [Int.cast_sub]
    linear_combination eq
  have hh : (x',y') ∈ hit A p b :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx',hy'⟩,by
      rw [e]
      exact mem_image_of_mem (fun x : ℤ => (x:ZMod Q)) (diff_mem hu' hv')⟩
  refine mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨(x',y'),hh,?_⟩⟩
  rw [← ZMod.val_intCast,Int.cast_add,shift_cast,shift_cast]
  rfl

structure Safe (n Q : ℕ) where
  S : Fin n → Finset ℤ
  bad : Finset ℤ
  bounds : ∀ i, ∀ x ∈ S i, 0 ≤ x ∧ x < (Q:ℤ)
  sums : ∀ i j, i ≠ j → covers Q (S i) (S j)
  unique : ∀ i j k l, i ≠ j → k ≠ j → l ≠ i →
    ∀ x ∈ S i, ∀ y ∈ S j, ∀ u ∈ S k, ∀ v ∈ S l,
    (x+y)%(Q:ℤ) ∉ bad → x-y ≡ u-v [ZMOD (Q:ℤ)] → (k,l) = (i,j)

theorem safe {n : ℕ} (hn : 0 < n) (H : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∃ d : Safe n (L^2),
      H*d.bad.card ≤ L^2 ∧ ∑ i, (d.S i).card ≤ (n+1)*L := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let K := 4*H*(casesOf (Fin n)).card+n
  have k : 0 < K := by unfold K; omega
  obtain ⟨L,hl,_,A,size,cover,diff₀⟩ := family (Fin n) K 1 k
  have hp : 0 < L^2 := pow_pos hl _
  let _ : NeZero (L^2) := ⟨hp.ne'⟩
  have bound (i) : (A i).card ≤ 2*L := by
    apply le_of_mul_le_mul_left _ k
    nlinarith only [size i,Nat.mul_le_mul_right L (show K+1 ≤ 2*K by omega)]
  have hc (i j) : (A i).card * (A j).card ≤ 4*L^2 :=
    (Nat.mul_le_mul (bound i) (bound j)).trans_eq (by ring)
  obtain ⟨b,hb⟩ := average A K H hp k (by unfold K; omega) hc diff₀
  refine ⟨L,hl,⟨moved A b,rejected A b,fun _ _ h => moved_bounds h,
    fun i j ne => moved_covers b (cover i j ne),?_⟩,hb,?_⟩
  · intro i j k l ij kj li x hx y hy u hu v hv good e
    by_contra ne
    exact good (forbid (i := i) (j := j) (k := k) (l := l) ⟨ij,kj,li,ne⟩ hx hy hu hv e)
  · change ∑ i, (moved A b i).card ≤ (n+1)*L
    apply le_of_mul_le_mul_left _ k
    rw [mul_sum]
    have le (i : Fin n) (_ : i ∈ univ) : K*(moved A b i).card ≤ (K+1)*L :=
      (Nat.mul_le_mul_left _ card_image_le).trans (size i)
    apply (sum_le_sum le).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    nlinarith only [Nat.mul_le_mul_right L (show n ≤ K by unfold K; omega)]

namespace Safe
variable {n M : ℕ} (d : Safe n M)

theorem different (hn : 3 ≤ n) {i j : Fin n} (ij : i < j) {x y : ℤ}
    (hx : x ∈ d.S i) (hy : y ∈ d.S j) (good : (x+y)%(M:ℤ) ∉ d.bad) : x ≠ y := by
  have h : ({i,j} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    apply lt_of_le_of_lt (card_insert_le _ _)
    simp; omega
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_insert,mem_singleton,not_or] at hk
  obtain ⟨u,hu,_⟩ := d.sums k i hk.1 0
  intro he
  have eq := d.unique i j k k ij.ne hk.2 hk.1 x hx y hy u hu u hu good
    (by simp [he])
  exact hk.1 (congrArg Prod.fst eq)

def verts := univ.biUnion (fun i => (d.S i).image (fun x => (i,x)))

theorem mem_verts (v : Fin n × ℤ) : v ∈ d.verts ↔ v.2 ∈ d.S v.1 := by
  rcases v with ⟨i,x⟩
  simp [verts]

theorem card_verts : d.verts.card ≤ ∑ i, (d.S i).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem picks :
    ∃ f : Fin M → Fin n → Fin n → Plane,
      ∀ a i j, i < j → (f a i j).1 ∈ d.S i ∧ (f a i j).2 ∈ d.S j ∧
        (f a i j).1 + (f a i j).2 ≡ (a.val:ℤ) [ZMOD (M:ℤ)] := by
  have pick (a : Fin M) (i j : Fin n) : ∃ p : Plane,
      i < j → p.1 ∈ d.S i ∧ p.2 ∈ d.S j ∧ p.1+p.2 ≡ (a.val:ℤ) [ZMOD (M:ℤ)] := by
    by_cases h : i < j
    · obtain ⟨x,hx,y,hy,e⟩ := d.sums i j h.ne a.val
      exact ⟨(x,y),fun _ => ⟨hx,hy,e⟩⟩
    exact ⟨(0,0),fun e => (h e).elim⟩
  choose f hf using pick
  exact ⟨f,hf⟩

abbrev Vtx (n : ℕ) := Fin n × ℤ
abbrev Edges (n M : ℕ) := Fin M → Vtx n → Vtx n → Prop

def tag (E : Edges n M) (v : Vtx n) (a : Fin M) : Option Bool := by
  classical
  exact if ∃ w, E a v w then some false else if ∃ w, E a w v then some true else none

structure Selection (E : Edges n M) : Prop where
  total : ∀ a i j, i < j → ∃ x y, E a (i,x) (j,y)
  correct : ∀ a v w, E a v w → v.1 < w.1 ∧ v.2 ∈ d.S v.1 ∧ w.2 ∈ d.S w.1 ∧
    (v.2+w.2)%(M:ℤ) = (a.val:ℤ)
  unique : ∀ a v w s t, E a v w → E a s t → v.1 = s.1 → w.1 = t.1 → v = s ∧ w = t

theorem selection : ∃ E, d.Selection E := by
  obtain ⟨f,hf⟩ := d.picks
  let E : Edges n M := fun a v w =>
    v.1 < w.1 ∧ (v.2,w.2) = f a v.1 w.1
  refine ⟨E,⟨?_,?_,?_⟩⟩
  · intro a i j ij
    exact ⟨(f a i j).1,(f a i j).2,ij,rfl⟩
  · intro a v w h
    obtain ⟨ij,eq⟩ := h
    obtain ⟨l,r,h⟩ := hf a v.1 w.1 ij
    rw [← eq] at l r h
    change (v.2+w.2)%(M:ℤ) = (a.val:ℤ)%(M:ℤ) at h
    exact ⟨ij,l,r,h.trans (Int.emod_eq_of_lt (by omega) (by omega))⟩
  · intro a v w s t h k e₁ e₂
    have eq : (v.2,w.2) = (s.2,t.2) := h.2.trans (by rw [e₁,e₂]; exact k.2.symm)
    have e3 := congrArg Prod.fst eq
    have e4 := congrArg Prod.snd eq
    exact ⟨Prod.ext e₁ e3, Prod.ext e₂ e4⟩

variable {d} {E : Edges n M}

theorem neighbor (sel : d.Selection E) {b : Fin M} {v : Vtx n} (hv : tag E v b ≠ none) :
    ∃ u : Vtx n, (E b v u ∨ E b u v) ∧ u.1 ≠ v.1 ∧ u.2 ∈ d.S u.1 ∧
        (v.2+u.2)%(M:ℤ) = (b.val:ℤ) := by
  classical
  by_cases h : ∃ u, E b v u
  · obtain ⟨u,hu⟩ := h
    obtain ⟨lt,_,su,eq⟩ := sel.correct _ _ _ hu
    exact ⟨u,Or.inl hu,lt.ne',su,eq⟩
  by_cases k : ∃ u, E b u v
  · obtain ⟨u,hu⟩ := k
    obtain ⟨lt,su,_,eq⟩ := sel.correct _ _ _ hu
    exact ⟨u,Or.inr hu,lt.ne,su,by rwa [add_comm]⟩
  simp [tag,h,k] at hv

theorem linked (sel : d.Selection E) {a : Fin M} {v w : Vtx n}
    (av : (a.val:ℤ) ∉ d.bad) (vw : E a v w) : Lift.Linked (tag E) v w a := by
  classical
  obtain ⟨ij,x,y,sm⟩ := sel.correct a v w vw
  have good : (v.2+w.2)%(M:ℤ) ∉ d.bad := sm ▸ av
  have notLeft : ¬∃ u, E a w u := by
    rintro ⟨u,h⟩
    obtain ⟨jk,_,z,sm'⟩ := sel.correct a w u h
    have eq : v.2+w.2 ≡ w.2+u.2 [ZMOD (M:ℤ)] := sm.trans sm'.symm
    rw [add_comm w.2 u.2] at eq
    have e := d.unique _ _ _ _ ij.ne jk.ne' ij.ne' _ x _ y _ z _ y good
      ((Int.ModEq.add_right_cancel (Int.ModEq.refl w.2) eq).sub_right w.2)
    have ki : u.1 = v.1 := (Prod.mk.inj e).1
    exact (ij.trans jk).ne ki.symm
  refine ⟨by simp [tag,show ∃ w, E a v w from ⟨w,vw⟩],
    by simp [tag,notLeft,show ∃ v, E a v w from ⟨v,vw⟩],?_⟩
  intro b ba
  by_contra! both
  obtain ⟨s,sv,li,hs,es⟩ := neighbor sel both.1
  obtain ⟨t,tw,kj,ht,et⟩ := neighbor sel both.2
  have eq : v.2+s.2 ≡ w.2+t.2 [ZMOD (M:ℤ)] := es.trans et.symm
  have diff : v.2-w.2 ≡ t.2-s.2 [ZMOD (M:ℤ)] := by
    rw [Int.modEq_iff_dvd] at eq ⊢
    rwa [show t.2-s.2-(v.2-w.2) = w.2+t.2-(v.2+s.2) by ring]
  have ej := d.unique _ _ _ _ ij.ne kj li _ x _ y _ ht _ hs good diff
  have e₁ : t.1 = v.1 := (Prod.mk.inj ej).1
  have e₂ : s.1 = w.1 := (Prod.mk.inj ej).2
  have u : E b v s := sv.resolve_right fun h =>
    (sel.correct _ _ _ h).1.not_ge (by rw [e₂]; exact ij.le)
  have k : E b t w := tw.resolve_left fun h =>
    (sel.correct _ _ _ h).1.not_ge (by rw [e₁]; exact ij.le)
  have e := (sel.unique _ _ _ _ _ u k e₁.symm e₂).2
  rw [e,sm] at es
  exact ba (Fin.ext (by omega))

theorem to_routing (d : Safe n M) (hn : 3 ≤ n) :
    ∃ rt : Routing n M, rt.verts = d.verts ∧ rt.bad = d.bad := by
  obtain ⟨E,sel⟩ := d.selection
  refine ⟨⟨d.verts,d.bad,tag E,fun v hv => d.bounds _ _ ((d.mem_verts v).mp hv),?_⟩,rfl,rfl⟩
  intro a good i j ij
  obtain ⟨x,y,h⟩ := sel.total a i j ij
  obtain ⟨_,hx,hy,sm⟩ := sel.correct _ _ _ h
  refine ⟨x,y,(d.mem_verts _).mpr hx,(d.mem_verts _).mpr hy,
    d.different hn ij hx hy (by rw [sm]; exact good),?_,linked sel good h⟩
  change (x+y)%(M:ℤ) = (a.val:ℤ)%(M:ℤ)
  rw [Int.emod_eq_of_lt (show 0 ≤ (a.val:ℤ) by omega) (show (a.val:ℤ) < M by omega)]
  exact sm
end Safe

theorem routing {n : ℕ} (hn : 3 ≤ n) (H : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∃ rt : Routing n (L^2),
      H*rt.bad.card ≤ L^2 ∧ rt.verts.card ≤ (n+1)*L := by
  obtain ⟨L,hl,d,bd,sz⟩ := safe (n := n) (by omega) H
  obtain ⟨rt,hv,hb⟩ := d.to_routing hn
  exact ⟨L,hl,rt,by rwa [hb],by rw [hv]; exact d.card_verts.trans sz⟩
end Routes
end Pikhurko

/-! ## 9. Near-optimal seeds at an unbounded sequence of orders -/

open Pikhurko Pikhurko.Lift
open scoped Pointwise

namespace Thin
variable {n Q : ℕ}

/-! The hidden row enforces that the two auxiliary variables add to zero. -/

abbrev root (Q : ℕ) : Ind Q := (false, none)
abbrev right (Q : ℕ) : Ind Q := (true, none)
abbrev key (a : Fin Q) : Ind Q := (false, some a)

def square (U : Shape n Q) (v w : Fin n × ℤ) : Matrix (Ind Q) (Ind Q) ℤ :=
  Matrix.of fun i j => if i = root Q then (if j.2 = none then 1 else 0)
    else combine U v w i j

variable {U : Shape n Q} {v w : Fin n × ℤ} {a : Fin Q} {rt : Routing n Q}

theorem ordinary (U : Shape n Q) (v w : Fin n × ℤ) (x : Ind Q → ℤ)
    {i : Ind Q} (h : i ≠ root Q) :
    (square U v w).mulVec x i = (combine U v w).mulVec x i := by
  simp [Matrix.mulVec, dotProduct, square, h]

theorem hidden (U : Shape n Q) (v w : Fin n × ℤ) (x : Ind Q → ℤ) :
    (square U v w).mulVec x (root Q) = x (root Q) + x (right Q) := by
  simp [Matrix.mulVec, dotProduct, square, Fintype.sum_prod_type,
    root, right, add_comm]

theorem regular (hf : Fits rt.tag U) (h : Linked rt.tag v w a)
    (hd : (combine U v w).det ≠ 0) : (square U v w).det ≠ 0 := by
  intro e
  obtain ⟨x, hx, ex⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  have tot := (hf.reads h).total x
  have e0 := hidden U v w x
  rw [ex] at e0
  have rest (i : Ind Q) (hi : i ≠ root Q) : (combine U v w).mulVec x i = 0 :=
    (ordinary U v w x hi).symm.trans (congrFun ex i)
  apply hd
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x, hx, ?_⟩
  funext i
  by_cases hi : i = root Q
  · subst i
    rw [sum_eq_single (root Q) (fun j _ hj => rest j hj) (by simp)] at tot
    exact tot.trans e0.symm
  · exact rest i hi

theorem short_box {J : Type} [Fintype J] [DecidableEq J] {W : Matrix J J ℤ}
    (hd : W.det ≠ 0) {m : J → ℤ} {q A : ℤ} (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hm : ∀ i, |m i - q| ≤ A) (hm1 : ∀ i, m i ≡ 1 [ZMOD W.det])
    (hp : 0 < period m) (z : J → ℤ) :
    ∃ x : J → ℤ, (∀ i, -allowance W A ≤ x i ∧ x i ≤ q + allowance W A) ∧
      (∀ i, W.mulVec x i ≡ z i [ZMOD m i]) ∧
      ∀ i, z i = 0 → (∀ u : J → ℤ, (∀ j, 0 ≤ u j ∧ u j < period m) →
        (∀ j, z j = 0 → W.mulVec u j ≡ 0 [ZMOD period m]) → W.mulVec u i = 0) → W.mulVec x i = 0 := by
  have hc : IsCoprime W.det (period m) :=
    (coprimeOfOne (prodOneMod univ m hm1)).symm
  obtain ⟨v, hv⟩ := solve_mod W hc (fun i => weight m i * z i)
  let y := fun i => v i % period m
  have hy (i) : 0 ≤ y i ∧ y i < period m :=
    ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  have eq (i) : W.mulVec y i ≡ weight m i * z i [ZMOD period m] :=
    (mv_congr W (v := y) (fun j => Int.mod_modEq (v j) _) i).trans (hv i)
  have dv (i) : weight m i ∣ W.mulVec y i :=
    (Int.modEq_zero_iff_dvd.mp (((eq i).of_dvd (weight_dvd m i)).trans
      (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))))
  obtain ⟨x, he⟩ := unweight hm1 dv
  have hw (i) : weight m i ≠ 0 := left_ne_zero_of_mul (by rw [weight_mul]; exact hp.ne')
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨lo,hi⟩ := abs_le.mp (coord_bound hd ha hm hp he
      (fun j => by rw [abs_of_nonneg (hy j).1]; linarith [(hy j).2]) i)
    unfold allowance
    constructor
    · apply le_of_mul_le_mul_left _ hp
      nlinarith only [lo, hp, mul_nonneg hq (hy i).1]
    · apply le_of_mul_le_mul_left _ hp
      nlinarith only [hi, hp, mul_le_mul_of_nonneg_left (hy i).2.le hq]
  · intro i
    have e := Int.modEq_iff_dvd.mp (eq i)
    rw [← he, ← mul_sub, ← weight_mul m i] at e
    exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (hw i)).mp e)
  · intro i _ hi
    apply mul_left_cancel₀ (hw i)
    rw [he, mul_zero]
    exact hi y hy (fun j hj => by simpa [hj] using eq j)


end Thin

namespace Thin
variable {n Q : ℕ}

structure Ready (rt : Routing n Q) (U : Shape n Q) (m : Ind Q → ℤ) (q C A : ℤ) : Prop where
  pos : 0 < (Q:ℤ)
  fit : Fits rt.tag U
  two : 2 ≤ q
  nn : 0 ≤ A
  cq : C ≤ q
  range : ∀ i, q ≤ m i ∧ m i ≤ q + A
  base : m (globalRow (Fin Q)) = q
  mc : ∀ i, m i ≡ 1 [ZMOD (Q:ℤ)]
  cop : Pairwise fun i j => IsCoprime (m i) (m j)
  mat : ∀ v ∈ rt.verts, ∀ w ∈ rt.verts, ∀ a, Linked rt.tag v w a →
    (square U v w).det ≠ 0 ∧ allowance (square U v w) A ≤ C ∧
      ∀ i, m i ≡ 1 [ZMOD (square U v w).det]

variable {rt : Routing n Q} {U : Shape n Q} {m : Ind Q → ℤ} {q C A : ℤ}

theorem Ready.pp (p : Ready rt U m q C A) : 0 < period m :=
  prod_pos fun i _ => lt_of_lt_of_le (by linarith [p.two]) (p.range i).1
theorem prepare (rt : Routing n Q) (hQ : 0 < Q) :
    ∃ D B : ℕ, 0 < D ∧ ∀ q : ℕ, B ≤ q → (q:ℤ) ≡ 1 [ZMOD (D:ℤ)] →
      ∃ U m C A, Ready rt U m q C A ∧ 0 ≤ C ∧ 2*C+1 ≤ B ∧ A ≤ B := by
  obtain ⟨U,fit,det⟩ := joint_frame rt.tag (rt.verts ×ˢ rt.verts)
  obtain ⟨N,hN⟩ := boundFinite (rt.verts ×ˢ rt.verts)
    (fun z => (square U z.1 z.2).det)
  let E := Fintype.card (Ind Q)
  let D := (N+E+Q).factorial
  have dpos : 0 < D := Nat.factorial_pos _
  let A : ℤ := (D:ℤ)*E
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨C,hC⟩ := boundFinite (rt.verts ×ˢ rt.verts)
    (fun z => allowance (square U z.1 z.2) A)
  refine ⟨D,2*C+2+A.toNat,dpos,?_⟩
  intro q hq qd
  let m := fun i : Ind Q => (q:ℤ) + D * rankOf i
  have hmd (i) : m i ≡ 1 [ZMOD (D:ℤ)] := by
    simpa [m] using qd.add (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (D:ℤ) (rankOf i:ℤ)))
  refine ⟨U,m,C,A,?_,by omega,by omega,by omega⟩
  refine ⟨by omega,fit,by omega,ha,by omega,?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ _⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast rank_bd i) (by positivity)
  · simp [m,rankOf]
  · intro i
    exact (hmd i).of_dvd (by exact_mod_cast Nat.dvd_factorial hQ (show Q ≤ N+E+Q by omega))
  · intro i j ne
    exact offset_coprime qd (rank_dvd ne (by dsimp [E]; omega))
  · intro v hv w hw a link
    have hne : (square U v w).det ≠ 0 :=
        regular fit link (det (v,w) (mem_product.mpr ⟨hv,hw⟩) a link)
    have le : |(square U v w).det| ≤ (N:ℤ) := hN (v,w) (mem_product.mpr ⟨hv,hw⟩)
    refine ⟨hne,(le_abs_self _).trans (hC (v,w) (mem_product.mpr ⟨hv,hw⟩)),fun i => ?_⟩
    apply (hmd i).of_dvd
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    rw [← Int.natCast_natAbs] at le
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr hne) (by omega)

def spanM (m : Ind Q → ℤ) := weight m (root Q)

theorem Ready.volume (p : Ready rt U m q C A) :
    q ^ (2*Q+1) ≤ spanM m ∧ spanM m ≤ (q+A) ^ (2*Q+1) := by
  have non : 0 ≤ q := by linarith [p.two]
  have eq (x : ℤ) : (∏ _ ∈ (univ : Finset (Ind Q)).erase (root Q), x) = x ^ (2*Q+1) := by
    rw [prod_const, card_erase_of_mem (mem_univ _), card_univ]
    congr 1
    simp [Ind, Row, Fintype.card_prod, Fintype.card_option]
    omega
  rw [← eq, ← eq]
  exact ⟨Finset.prod_le_prod (fun _ _ => non) (fun i _ => (p.range i).1),
    Finset.prod_le_prod (fun i _ => non.trans (p.range i).1) (fun i _ => (p.range i).2)⟩

theorem Ready.mp (p : Ready rt U m q C A) (i) : 0 < m i :=
  (lt_of_lt_of_le (show 0 < q by linarith [p.two]) (p.range i).1)

def pad0 (x : Fin Q → ℤ) : Option (Fin Q) → ℤ := fun i => i.elim 0 x

theorem Ready.supply (p : Ready rt U m q C A)
    {v w : Fin n × ℤ} (hv : v ∈ rt.verts) (hw : w ∈ rt.verts) {a : Fin Q}
    (ha : Linked rt.tag v w a) (z : Ind Q → ℤ) (hz : z (key a) ≡ 0 [ZMOD m (key a)]) :
    ∃ x y : Fin Q → ℤ, (∀ i, -C ≤ x i ∧ x i ≤ q+C) ∧ (∀ i, -C ≤ y i ∧ y i ≤ q+C) ∧
      ∀ i, i ≠ root Q →
        readRow U v i (pad0 x) + readRow U w i (pad0 y) ≡ z i [ZMOD m i] := by
  let f := fun i => if i = key a ∨ i = root Q then 0 else z i
  have kn : key a ≠ root Q := by simp [key,root]
  have fk : f (key a) = 0 := by simp [f]
  have fr : f (root Q) = 0 := by simp [f]
  have sk (u : Ind Q → ℤ) : (square U v w).mulVec u (key a) = u (root Q) :=
    (ordinary U v w u kn).trans ((p.fit.reads ha).left u)
  obtain ⟨hd, hc, hdv⟩ := p.mat v hv w hw a ha
  have near (i) : |m i - q| ≤ A := by
    rw [abs_of_nonneg (sub_nonneg.mpr (p.range i).1)]
    linarith [(p.range i).2]
  obtain ⟨u, hu, he, zero⟩ :=
    short_box hd p.nn (by linarith [p.two]) near hdv p.pp f
  have small {b : ℤ} (hb : 0 ≤ b ∧ b < period m) (e : b ≡ 0 [ZMOD period m]) : b = 0 := by
    change b % period m = 0 % period m at e
    simpa [Int.emod_eq_of_lt hb.1 hb.2] using e
  have l : u (root Q) = 0 := by
    rw [← sk u]
    apply zero _ fk
    intro t ht h
    rw [sk]
    exact small (ht _) (by rw [← sk t]; exact h _ fk)
  have r : u (right Q) = 0 := by
    have e := zero _ fr (by
      intro t ht h
      have tl := small (ht (root Q)) (by rw [← sk t]; exact h _ fk)
      rw [hidden,tl,zero_add]
      exact small (ht _) (by simpa [hidden,tl] using h _ fr))
    simpa [hidden,l] using e
  have b (i) : -C ≤ u i ∧ u i ≤ q+C := by have := hu i; omega
  let part := fun j (i : Fin Q) => u (j,some i)
  have split (j) : pad0 (part j) = alpha u j := by
    funext i
    cases i with
    | none => cases j <;> first | exact l.symm | exact r.symm
    | some i => rfl
  refine ⟨part false,part true,fun i => b _,fun i => b _,?_⟩
  intro i h
  rw [split,split,← combine_apply,← ordinary U v w u h]
  apply (he i).trans
  by_cases ik : i = key a
  · subst i
    rw [fk]
    exact hz.symm
  · simp [f,ik,h]

end Thin

namespace Thin
variable {n Q : ℕ}

def tri (n : ℕ) := n * (n-1) / 2

theorem twice (n : ℕ) : 2*tri n = n*(n-1) := by
  unfold tri
  rcases Nat.even_or_odd n with ⟨a,h⟩ | ⟨a,h⟩
  · rw [show n*(n-1) = 2*(a*(n-1)) by rw [h]; ring]; omega
  · rw [show n*(n-1) = 2*(n*a) by rw [show n-1 = 2*a by omega]; ring]; omega

theorem tri_succ (n : ℕ) : tri (n+1) = tri n + n := by
  have h := twice (n+1)
  rw [Nat.add_sub_cancel] at h
  have t : n*(n-1) + n = n*n := by
    cases n with
    | zero => rfl
    | succ k => rw [Nat.succ_sub_one]; ring
  nlinarith only [t, h, twice n]

theorem index {k : ℕ} (h : k < tri n) :
    ∃ i j : Fin n, i < j ∧ k = i.val + tri j.val := by
  induction n with
  | zero => simp [tri] at h
  | succ n ih =>
    rw [tri_succ] at h
    by_cases hk : k < tri n
    · obtain ⟨i,j,hij,e⟩ := ih hk
      exact ⟨i.castSucc,j.castSucc,by simpa using hij,e⟩
    · exact ⟨⟨k-tri n, by omega⟩,Fin.last n, by change k-tri n < n; omega,
        by change k = k-tri n + tri n; omega⟩

def leftCode (s i r : ℕ) := i*s^2 + r
def rightCode (s j t : ℕ) := tri j*s^2 + s*t

theorem split_slot {s k : ℕ} (hs : 0 < s) (hk : k < tri n*s^2) :
    ∃ i j : Fin n, i < j ∧ ∃ r t : ℕ, r < s ∧ t < s ∧
      k = leftCode s i.val r + rightCode s j.val t := by
  obtain ⟨i,j,hij,e⟩ := index ((Nat.div_lt_iff_lt_mul (by positivity : 0 < s^2)).mpr hk)
  let u := k % s^2
  have b : u < s^2 := Nat.mod_lt _ (by positivity)
  refine ⟨i,j,hij,u%s,u/s,Nat.mod_lt _ hs,(Nat.div_lt_iff_lt_mul hs).mpr ?_,?_⟩
  · simpa [pow_two] using b
  · have h : u + s^2 * (i.val + tri j.val) = k := by rw [← e]; exact Nat.mod_add_div _ _
    unfold leftCode rightCode
    linear_combination (norm := ring) -h - Nat.mod_add_div u s

end Thin

namespace Thin
variable {n Q : ℕ}
variable {rt : Routing n Q} {U : Shape n Q} {m : Ind Q → ℤ} {q C A : ℤ}
    {s : ℕ} {e : Ind Q → ℤ}

def project (e f : Ind Q → ℤ) : ℤ := ∑ i, e i * f i

theorem project_sum (he : ∀ i, weight m i ∣ e i) (hs : ∑ i, e i ≡ 1 [ZMOD period m])
    {f g : Ind Q → ℤ} {z : ℤ}
    (h : ∀ i, i ≠ root Q → f i + g i ≡ z [ZMOD m i]) :
    project e f + project e g ≡ z [ZMOD spanM m] := by
  have a : spanM m ∣ period m := weight_dvd _ _
  have aux (i) : e i * f i + e i * g i ≡ e i * z [ZMOD spanM m] := by
    rw [← mul_add]
    by_cases hi : i = root Q
    · subst i
      rw [Int.modEq_iff_dvd, ← mul_sub]
      exact dvd_mul_of_dvd_left (he _) _
    · have hd : spanM m ∣ e i * m i :=
        a.trans (by rw [← weight_mul m i]; exact mul_dvd_mul_right (he i) _)
      exact (Int.ModEq.mul_left' (c := e i) (h i hi)).of_dvd hd
  unfold project
  rw [← sum_add_distrib]
  apply (modSum univ _ _ (fun i _ => aux i)).trans
  rw [← sum_mul]
  simpa using (hs.of_dvd a).mul_right z

def shift (rt : Routing n Q) (s : ℕ) (v : Fin n × ℤ) (r : ℕ) : Ind Q → ℤ
  | (false,some a) =>
    match rt.tag v a with
    | some false => leftCode s v.1.val r
    | some true => rightCode s v.1.val r
    | none => 0
  | _ => 0

def word (rt : Routing n Q) (U : Shape n Q) (s : ℕ)
    (v : Fin n × ℤ) (r : ℕ) (x : Fin Q → ℤ) (i : Ind Q) :=
  readRow U v i (pad0 x) + shift rt s v r i

def mainSet (rt : Routing n Q) (U : Shape n Q) (s : ℕ) (e : Ind Q → ℤ) (q C : ℤ) :=
  ((rt.verts ×ˢ range s) ×ˢ
    (Fintype.piFinset fun _ : Fin Q => Icc (-C) (q+C))).image fun t =>
      (t.1.1.2,project e (word rt U s t.1.1 t.1.2 t.2))

theorem main_price (rt : Routing n Q) (U : Shape n Q) (s : ℕ) (e : Ind Q → ℤ) (q C : ℤ) :
    (mainSet rt U s e q C).card ≤ rt.verts.card * s * (q+2*C+1).toNat^Q := by
  apply card_image_le.trans
  simp [card_product, Fintype.card_piFinset, Int.card_Icc, show q+C+1- -C = q+2*C+1 by ring]

theorem point_in {v : Fin n × ℤ} (hv : v ∈ rt.verts) {r : ℕ} (hr : r < s)
    {x : Fin Q → ℤ} (hx : ∀ i, -C ≤ x i ∧ x i ≤ q+C) (U : Shape n Q) (e : Ind Q → ℤ) :
    (v.2,project e (word rt U s v r x)) ∈ mainSet rt U s e q C :=
  mem_image.mpr ⟨((v,r),x),mem_product.mpr ⟨mem_product.mpr ⟨hv,mem_range.mpr hr⟩,
    Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (hx i)⟩,rfl⟩

def Covered (T : Finset (ℤ × ℤ)) (Q P a z : ℤ) :=
  ∃ u ∈ T, ∃ v ∈ T, u.1 + v.1 ≡ a [ZMOD Q] ∧ u.2 + v.2 ≡ z [ZMOD P]

theorem Ready.good (p : Ready rt U m q C A)
    (he : ∀ i, weight m i ∣ e i) (es : ∑ i, e i ≡ 1 [ZMOD period m])
    (hs : 0 < s) (hsz : q+A ≤ (↑(tri n * s^2) : ℤ))
    (a : Fin Q) (ha : (a.val:ℤ) ∉ rt.bad) (z : ℤ) :
    Covered (mainSet rt U s e q C) Q (spanM m) a.val z := by
  let b := z % m (key a)
  have hb : 0 ≤ b := Int.emod_nonneg _ (p.mp _).ne'
  have hlt : b < ↑(tri n*s^2) := (Int.emod_lt_of_pos _ (p.mp _)).trans_le
    ((p.range _).2.trans hsz)
  obtain ⟨i,j,ij,r,t,hr,ht,eb⟩ := split_slot hs (show b.toNat < tri n*s^2 by omega)
  obtain ⟨x,y,hx,hy,_,sum,h⟩ := rt.routes a ha i j ij
  let v := (i,x)
  let w := (j,y)
  let f := shift rt s v r
  let g := shift rt s w t
  have fg : f (key a) + g (key a) = b := by
    have hcast := congrArg (fun k : ℕ => (k:ℤ)) eb
    simpa [f,g,v,w,key,shift,h.left,h.right,Int.toNat_of_nonneg hb] using hcast.symm
  let data := fun k => z - (f k + g k)
  have hz : data (key a) ≡ 0 [ZMOD m (key a)] := by
    change z - (f (key a) + g (key a)) ≡ 0 [ZMOD m (key a)]
    rw [fg]
    simpa [b] using (Int.ModEq.refl z (n := m (key a))).sub (Int.mod_modEq z (m (key a)))
  obtain ⟨u,l,hu,hl,eq⟩ := p.supply hx hy h data hz
  refine ⟨_,point_in hx hr hu U e,_,point_in hy ht hl U e,sum,project_sum he es ?_⟩
  intro k hk
  have eh := (eq k hk).add_right (f k + g k)
  dsimp only [data] at eh
  rw [sub_add_cancel] at eh
  rw [word,word,add_add_add_comm]
  exact eh

end Thin

namespace Thin
variable {n Q : ℕ}

theorem repair (B : ℕ) (hB : 0 < B) (E : Finset ℤ) :
    ∃ T : Finset (ℤ × ℤ), (T.card:ℝ) ≤ 2*Real.sqrt (E.card*B)+E.card+1 ∧
      ∀ a ∈ E, ∀ z : ℤ, Covered T Q B a z := by
  let L := Nat.sqrt (E.card*B) + 1
  let D := B/L+1
  let U := (range L).image (fun u : ℕ => ((0:ℤ),(u:ℤ)))
  let V := (E ×ˢ range D).image (fun p => (p.1,((L*p.2:ℕ):ℤ)))
  have lp : 0 < L := Nat.succ_pos _
  refine ⟨U ∪ V,?_,?_⟩
  · have su : U.card ≤ L := card_image_le.trans_eq (card_range _)
    have sv : V.card ≤ E.card*D := by
      apply card_image_le.trans
      rw [card_product,card_range]
    have h : E.card*(B/L) ≤ L-1 := by
      have x : E.card*B < L*L := by
        simpa only [L,pow_two] using Nat.lt_succ_sqrt (E.card*B)
      have hh := Nat.mul_le_mul_left E.card (Nat.div_mul_le_self B L)
      rw [← mul_assoc] at hh
      have h' := Nat.lt_of_mul_lt_mul_right (hh.trans_lt x)
      omega
    have ca : (U ∪ V).card ≤ 2*Nat.sqrt (E.card*B)+E.card+1 := by
      have := card_union_le U V
      rw [show D=B/L+1 by rfl, mul_add, mul_one] at sv
      unfold L at *
      omega
    have ss : (Nat.sqrt (E.card*B):ℝ) ≤ Real.sqrt ((E.card:ℝ)*B) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast Nat.sqrt_le' (E.card*B)
    have cb : ((U ∪ V).card:ℝ) ≤ 2*(Nat.sqrt (E.card*B):ℝ)+E.card+1 := by exact_mod_cast ca
    linarith
  intro a ha z
  let u := (z % (B:ℤ)).toNat
  have nn := Int.emod_nonneg z (by omega : (B:ℤ) ≠ 0)
  have sm := Int.emod_lt_of_pos z (by omega : (0:ℤ) < B)
  have ub : u ≤ B := by unfold u; omega
  have hu : (0,((u%L:ℕ):ℤ)) ∈ U := mem_image.mpr
    ⟨u%L,mem_range.mpr (Nat.mod_lt _ lp),rfl⟩
  have hd : u/L < D := Nat.lt_succ_of_le (Nat.div_le_div_right ub)
  have hv : (a,((L*(u/L):ℕ):ℤ)) ∈ V := mem_image.mpr
    ⟨(a,u/L),mem_product.mpr ⟨ha,mem_range.mpr hd⟩,rfl⟩
  refine ⟨_,mem_union_left _ hu,_,mem_union_right _ hv,by simp,?_⟩
  change ((u%L:ℕ):ℤ) + ((L*(u/L):ℕ):ℤ) ≡ z [ZMOD (B:ℤ)]
  rw [← Nat.cast_add, Nat.mod_add_div, show (u:ℤ) = z % B by unfold u; omega]
  exact Int.mod_modEq _ _

theorem combine_cover {T : Finset (ℤ × ℤ)} {B : ℕ} [NeZero (Q*B)] (hQ : 0 < Q)
    (mc : (B:ℤ) ≡ 1 [ZMOD (Q:ℤ)])
    (cov : ∀ a : Fin Q, ∀ z : ℤ, Covered T Q B a.val z) :
    ∃ S : Finset (ZMod (Q*B)), S + S = univ ∧ S.card ≤ T.card := by
  let f := fun p : ℤ × ℤ => (B:ℤ)*p.1+(Q:ℤ)*p.2
  let g := fun p => (↑(f p) : ZMod (Q*B))
  refine ⟨T.image g,eq_univ_of_forall ?_,card_image_le⟩
  intro x
  let z := (x.val:ℤ)
  let a : Fin Q := ⟨x.val % Q, Nat.mod_lt _ hQ⟩
  have az : (a.val:ℤ) ≡ z [ZMOD (Q:ℤ)] := by
    dsimp only [a,z]
    simp only [Int.natCast_emod]
    exact Int.mod_modEq _ _
  have dz : (B:ℤ)*z ≡ z [ZMOD (Q:ℤ)] := by simpa using mc.mul_right z
  obtain ⟨y,hy⟩ := Int.modEq_iff_dvd.mp dz
  obtain ⟨u,hu,v,hv,e1,e2⟩ := cov a y
  refine mem_add.mpr ⟨_,mem_image_of_mem g hu,_,mem_image_of_mem g hv,?_⟩
  have eq : f u + f v ≡ z [ZMOD ((↑(Q*B:ℕ)):ℤ)] := by
    rw [Nat.cast_mul]
    have h1 := Int.ModEq.mul_left' (c := (B:ℤ)) (e1.trans az)
    rw [mul_comm (B:ℤ) (Q:ℤ)] at h1
    have h := h1.add (Int.ModEq.mul_left' (c := (Q:ℤ)) e2)
    rw [show (B:ℤ)*z+Q*y = z by linarith only [hy]] at h
    unfold f
    rw [add_add_add_comm, ← mul_add, ← mul_add]
    exact h
  simpa [g,z] using (ZMod.intCast_eq_intCast_iff _ _ (Q*B)).mpr eq

theorem count {q : ℕ} [NeZero q] (S : Finset (ZMod q)) (h : S+S=univ) :
    2*q ≤ S.card*(S.card+1) := by
  have b (A : Finset (ZMod q)) : 2*(A+A).card ≤ A.card*(A.card+1) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      have sub : insert a A + insert a A ⊆
          (A + A) ∪ (insert a A).image (fun b => a + b) := by
        intro z hz
        obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
        rcases mem_insert.mp hx with e|h'
        · subst x; exact mem_union_right _ (mem_image_of_mem _ hy)
        rcases mem_insert.mp hy with e|k
        · subst y; exact mem_union_right _ (mem_image.mpr ⟨x,hx,add_comm ..⟩)
        exact mem_union_left _ (mem_add.mpr ⟨x,h',y,k,rfl⟩)
      have le := (card_le_card sub).trans
        ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
      rw [card_insert_of_notMem ha] at le ⊢
      nlinarith only [ih,le]
  simpa [h,ZMod.card] using b S

end Thin

namespace Thin
variable {n Q : ℕ}

def Family (rt : Routing n Q) (E u B : ℕ) : Prop :=
  let x := tri n*u^2
  x^(2*Q+1) ≤ B ∧ B ≤ (x+E)^(2*Q+1) ∧
  ∃ S : Finset (ZMod (Q*B)), (∀ y, y ∈ S+S) ∧
    (S.card:ℝ) ≤ (rt.verts.card:ℝ) * (u+1) * (x+(E:ℝ))^Q +
      (2*Real.sqrt (rt.bad.card*B) + rt.bad.card+1)

theorem tri_pos (hn : 3 ≤ n) : 0 < tri n := by
  have h := twice n
  have p : 0 < n * (n-1) := Nat.mul_pos (by omega) (by omega)
  omega

theorem family (rt : Routing n Q) (hn : 3 ≤ n) (hQ : 0 < Q) :
    ∃ D E : ℕ, 0 < D ∧ ∀ u : ℕ, E ≤ u → 0 < u → D ∣ u → ∃ B : ℕ, Family rt E u B := by
  obtain ⟨D,K,hd,get⟩ := prepare rt hQ
  refine ⟨D,K+1,hd,?_⟩
  intro u hu up du
  let x := tri n*u^2
  have hg := tri_pos hn
  have ux : u ≤ x := by
    have h : u^2 ≤ x := Nat.le_mul_of_pos_left _ hg
    exact le_trans (by nlinarith : u ≤ u^2) h
  have dx : D ∣ x := dvd_mul_of_dvd_right (dvd_pow du (by decide : 2 ≠ 0)) _
  have cong : (↑(x+1:ℕ):ℤ) ≡ 1 [ZMOD (D:ℤ)] := by
    have h : (x:ℤ) ≡ 0 [ZMOD (D:ℤ)] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast dx)
    simpa using h.add_right 1
  obtain ⟨U,m,C,A,p,_,hc,ha⟩ := get (x+1) (by omega) cong
  obtain ⟨e,he,es⟩ := selectors p.cop
  have cap : ↑(x+1:ℕ) + A ≤ (↑(tri n*(u+1)^2:ℕ):ℤ) := by
    have t : x + 1 + K ≤ tri n*(u+1)^2 := by
      have h := Nat.mul_le_mul_right u hg
      unfold x
      nlinarith
    omega
  let B := (spanM m).toNat
  have sp : 0 < spanM m := by unfold spanM weight; exact prod_pos (fun i _ => p.mp i)
  have bp : 0 < B := by unfold B; omega
  have bz : (B:ℤ) = spanM m := Int.toNat_of_nonneg sp.le
  have b1 : x^(2*Q+1) ≤ B := by
    have h := (pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ x)
      (show (x:ℤ) ≤ ↑(x+1:ℕ) by omega) (2*Q+1)).trans p.volume.1
    rw [← bz] at h
    exact_mod_cast h
  have b2 : B ≤ (x+(K+1))^(2*Q+1) := by
    have h := p.volume.2.trans (pow_le_pow_left₀
      (by have := p.nn; positivity) (show (↑(x+1:ℕ):ℤ)+A ≤ ↑(x+(K+1):ℕ) by omega) _)
    rw [← bz] at h
    exact_mod_cast h
  let T := mainSet rt U (u+1) e (x+1:ℕ) C
  obtain ⟨V,hV,fills⟩ := repair (Q := Q) B bp rt.bad
  have both : ∀ a : Fin Q, ∀ z : ℤ, Covered (T ∪ V) Q B a.val z := by
    intro a z
    by_cases h : (a.val:ℤ) ∈ rt.bad
    · obtain ⟨r,hr,t,ht,eq⟩ := fills _ h z
      exact ⟨r,mem_union_right _ hr,t,mem_union_right _ ht,eq⟩
    · rw [bz]
      obtain ⟨r,hr,t,ht,eq⟩ := p.good he es (Nat.succ_pos u) cap a h z
      exact ⟨r,mem_union_left _ hr,t,mem_union_left _ ht,eq⟩
  have mc : (B:ℤ) ≡ 1 [ZMOD (Q:ℤ)] := by rw [bz]; unfold spanM weight; exact prodOneMod _ _ p.mc
  have : NeZero (Q*B) := ⟨(Nat.mul_pos hQ bp).ne'⟩
  obtain ⟨S,hS,sz⟩ := combine_cover hQ mc both
  refine ⟨B,b1,b2,S,fun y => by rw [hS]; exact mem_univ _,?_⟩
  have cost : T.card ≤ rt.verts.card * (u+1) * (x+(K+1))^Q :=
    (main_price ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have h : (S.card:ℝ) ≤ (rt.verts.card:ℝ) * (u+1) * ((x:ℝ)+↑(K+1:ℕ))^Q + V.card := by
    exact_mod_cast sz.trans ((card_union_le ..).trans (Nat.add_le_add cost le_rfl))
  exact h.trans (add_le_add le_rfl hV)

end Thin

namespace Thin
variable {n Q : ℕ}

/-! Replacing the varying odd-dimensional volume by its leading term. -/

theorem expand_bound (Q : ℕ) {x E u g B : ℝ}
    (up : 1 ≤ u) (hg : 1 ≤ g) (e0 : 0 ≤ E) (eu : E ≤ u)
    (hx : x = g*u^2) (bb : B ≤ (x+E)^(2*Q+1)) :
    Real.sqrt B ≤ Real.sqrt g * (u+1) * (x+E)^Q := by
  have hu : 0 ≤ u := by linarith
  have gp : 0 ≤ g := by linarith
  have xp : 0 ≤ x := hx.symm ▸ (by positivity)
  have step : x+E ≤ g*(u+1)^2 := by
    rw [hx]
    nlinarith [mul_le_mul_of_nonneg_right hg hu]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,bb.trans ?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt gp,pow_add,pow_one,mul_comm ((x+E)^(2*Q)),
    mul_comm 2 Q,pow_mul]
  exact mul_le_mul_of_nonneg_right step (sq_nonneg _)

theorem budget_eventually (Q : ℕ) (g : ℕ) (hg : 1 ≤ g) (E : ℕ)
    {F H c : ℝ} (hf : 0 ≤ F) (hh : 0 ≤ H) (hc : F < c) :
    ∀ᶠ u : ℕ in atTop,
      F*((u:ℝ)+1)*((g:ℝ)*u^2+E)^Q + H < c*u*((g:ℝ)*u^2)^Q := by
  have lim (a : ℝ) : Tendsto (fun u : ℕ => a/(u:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have l := (((tendsto_const_nhds (x := F)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add (lim 1))).mul
      (((tendsto_const_nhds (x := (1:ℝ))).add (lim E)).pow Q)).add (lim H)
  have b := l.eventually_lt_const (show F*(1+0)*(1+0)^Q+0 < c by simpa)
  filter_upwards [b,eventually_ge_atTop 1] with u hu hp
  have up : 0 < (u:ℝ) := by exact_mod_cast hp
  let x := (g:ℝ)*u^2
  have ux : (u:ℝ) ≤ x := by
    have h1 : (1:ℝ) ≤ u := by exact_mod_cast hp
    have h2 : (1:ℝ) ≤ g := by exact_mod_cast hg
    unfold x
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (u:ℝ))]
  have xp : 0 < x := up.trans_le ux
  have fac : x+(E:ℝ) ≤ (1+(E:ℝ)/u)*x := by
    rw [add_mul, one_mul]
    exact add_le_add le_rfl ((div_mul_cancel₀ (E:ℝ) up.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left ux (by positivity)))
  have hpow : 1 ≤ x^Q := one_le_pow₀ ((show (1:ℝ) ≤ u by exact_mod_cast hp).trans ux)
  calc
    _ ≤ F*((u:ℝ)+1)*((1+(E:ℝ)/u)*x)^Q + H*x^Q :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) fac Q)
        (by positivity)) (le_mul_of_one_le_right hh hpow)
    _ = (F*(1+1/(u:ℝ))*(1+(E:ℝ)/u)^Q + H/u)*u*x^Q := by
      rw [mul_pow]; field_simp
    _ < c*u*x^Q := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hu up) (by positivity)

def price (rt : Routing n Q) :=
  (rt.verts.card:ℝ) + 2*Real.sqrt rt.bad.card * Real.sqrt (tri n)

theorem routing_price {c : ℝ} (hc : Real.sqrt 2 < c) :
    ∃ n L : ℕ, 3 ≤ n ∧ 0 < L ∧ ∃ rt : Routing n (L^2),
      price rt < c * L * Real.sqrt (tri n) := by
  have sr := Real.sqrt_nonneg 2
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 ((2*Real.sqrt 2+2)/(c-Real.sqrt 2)))
  obtain ⟨hk1,hk2⟩ := max_lt_iff.mp hk
  have kp : 0 < (k:ℝ) := by linarith
  have hn : 3 ≤ k+1 := by
    have : 2 < k := by exact_mod_cast hk1
    omega
  obtain ⟨L,hL,rt,bad,v⟩ := Routes.routing hn (k^2)
  refine ⟨k+1,L,hn,hL,rt,?_⟩
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  let g := Real.sqrt (tri (k+1))
  have gp : 0 < g := Real.sqrt_pos.2 (by exact_mod_cast tri_pos hn)
  have b : (k:ℝ) * Real.sqrt rt.bad.card ≤ L := by
    apply le_of_sq_le_sq _ lp.le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast bad
  have t : (k:ℝ) ≤ Real.sqrt 2 * g := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold g
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
    have e := twice (k+1)
    rw [Nat.add_sub_cancel] at e
    exact_mod_cast (show k^2 ≤ 2*tri (k+1) by nlinarith)
  have a : (rt.verts.card:ℝ) ≤ (k+1+1:ℝ)*L := by exact_mod_cast v
  have h := (div_lt_iff₀ (sub_pos.mpr hc)).mp hk2
  apply lt_of_mul_lt_mul_left _ kp.le
  change (k:ℝ) * (rt.verts.card + 2 * Real.sqrt rt.bad.card * g) < k*(c*L*g)
  calc
    _ ≤ (k+1+1:ℝ)*L*(Real.sqrt 2*g) + 2*L*g := by
      have h1 := mul_le_mul a t kp.le (by positivity)
      have h2 := mul_le_mul_of_nonneg_right b gp.le
      linarith only [h1,h2]
    _ < _ := by
      have h1 := mul_lt_mul_of_pos_right h (mul_pos lp gp)
      linarith only [h1]

end Thin

namespace Thin
variable {n Q : ℕ}

def Witness (c y : ℝ) :=
  ∃ q : ℕ+, ∃ S : Finset (ZMod q), S+S = Finset.univ ∧
    y ≤ Real.sqrt q ∧ (S.card:ℝ) < c*y

theorem scale {c : ℝ} (hc : Real.sqrt 2 < c) :
    ∃ a : ℝ, ∃ k : ℕ, 0 < a ∧ 0 < k ∧
      ∀ᶠ t : ℕ in atTop, Witness c (a*(t:ℝ)^k) := by
  obtain ⟨n,L,hn,hl,rt,low⟩ := routing_price hc
  let Q := L^2
  have hQ : 0 < L^2 := pow_pos hl _
  obtain ⟨D,E,hd,stage⟩ := family rt hn hQ
  let g := tri n
  have hg : 1 ≤ g := tri_pos hn
  have hgp : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hgp' : (0:ℝ) < g := by linarith
  let a := (L:ℝ) * Real.sqrt g * D * ((g:ℝ)*D^2)^Q
  have fin := budget_eventually Q g hg E (F := price rt) (H := (rt.bad.card:ℝ)+1)
    (by unfold price; positivity) (by positivity) low
  obtain ⟨N,hN⟩ := eventually_atTop.mp fin
  refine ⟨a,2*Q+1,by unfold a; positivity,Nat.succ_pos _,?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop E, eventually_gt_atTop 0]
    with t ht he tp
  let u := D*t
  have tu : t ≤ u := Nat.le_mul_of_pos_left _ hd
  have eu : E ≤ u := he.trans tu
  have up : 0 < u := tp.trans_le tu
  obtain ⟨B,bl,bu,S,cov,cost⟩ := stage u eu up (dvd_mul_right _ _)
  let x := g*u^2
  have xp : 0 < x := Nat.mul_pos hg (pow_pos up _)
  have bp : 0 < B := (pow_pos xp _).trans_le bl
  let q : ℕ+ := ⟨Q*B,Nat.mul_pos hQ bp⟩
  have iden : a * (t:ℝ)^(2*Q+1) = L * Real.sqrt g * (u:ℝ) * (x:ℝ)^Q := by
    dsimp only [a,x,u]
    push_cast
    rw [pow_add, pow_mul, pow_one, mul_pow (D:ℝ), mul_pow, mul_pow, mul_pow]
    ring
  rw [iden]
  refine ⟨q,S,eq_univ_of_forall cov,?_,?_⟩
  · apply Real.le_sqrt_of_sq_le
    change ((L:ℝ) * Real.sqrt g * (u:ℝ) * (x:ℝ)^Q)^2 ≤ ((↑(L^2*B:ℕ)):ℝ)
    have ex : (x:ℝ) = g*(u:ℝ)^2 := by simp [x]
    have lowB : (x:ℝ)^(2*Q+1) ≤ B := by exact_mod_cast bl
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hgp'.le]
    push_cast
    calc
      _ = (L:ℝ)^2 * (x:ℝ)^(2*Q+1) := by
        rw [pow_add, pow_one, mul_comm 2 Q, pow_mul, ex]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lowB (sq_nonneg _)
  · have ub : (B:ℝ) ≤ ((x:ℝ)+E)^(2*Q+1) := by exact_mod_cast bu
    have sr := expand_bound Q (by exact_mod_cast up : (1:ℝ) ≤ u) hgp
      (Nat.cast_nonneg E) (by exact_mod_cast eu) (by simp [x] : (x:ℝ) = g*(u:ℝ)^2) ub
    have bud := hN u (ht.trans tu)
    change price rt * ((u:ℝ)+1)*((g:ℝ)*u^2+E)^Q + (rt.bad.card+1:ℝ) <
      c*L*Real.sqrt g*u*((g:ℝ)*u^2)^Q at bud
    rw [← show (x:ℝ) = g*(u:ℝ)^2 by simp [x]] at bud
    apply lt_of_le_of_lt cost
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ rt.bad.card)]
    have err := mul_le_mul_of_nonneg_left sr (Real.sqrt_nonneg rt.bad.card)
    unfold price at bud
    change (rt.verts.card:ℝ)*((u:ℝ)+1)*((x:ℝ)+E)^Q +
      (2*(Real.sqrt rt.bad.card * Real.sqrt B)+rt.bad.card+1) <
        c*(L * Real.sqrt g * (u:ℝ) * (x:ℝ)^Q)
    change ((rt.verts.card:ℝ) + 2*Real.sqrt rt.bad.card * Real.sqrt g) *
      ((u:ℝ)+1)*((x:ℝ)+E)^Q + (rt.bad.card+1:ℝ) <
      c*L*Real.sqrt g*u*(x:ℝ)^Q at bud
    linarith only [bud,err]

end Thin

namespace Thin
variable {n Q : ℕ}

theorem growing {a : ℝ} {k : ℕ} (ha : 0 < a) (hk : 0 < k) :
    Tendsto (fun t : ℕ => a * (t:ℝ)^k) atTop atTop :=
  by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b/a)),
      eventually_ge_atTop 1] with t ht tp
    have p1 : (1:ℝ) ≤ t := by exact_mod_cast tp
    have pw : (t:ℝ) ≤ (t:ℝ)^k := (pow_one _).symm.le.trans (pow_le_pow_right₀ p1 hk)
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (le_trans ht pw)

theorem sharp_lower (q : ℕ+) (S : Finset (ZMod q)) (hs : S+S = univ) :
    Real.sqrt 2 * Real.sqrt q ≤ (S.card:ℝ)+1 := by
  apply le_of_sq_le_sq _ (by positivity)
  have nn : (0:ℝ) ≤ (q:ℕ) := by positivity
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt nn]
  have h : 2*((q:ℕ):ℝ) ≤ (S.card:ℝ)*(S.card+1) := by exact_mod_cast count S hs
  nlinarith [Nat.cast_nonneg (α := ℝ) S.card]

end Thin

namespace Green33
open Thin

/-- Ben Green, 100 Open Problems, Problem 33. -/
theorem green_33 :
    ∀ ε : ℝ, 0 < ε →
      ∃ᶠ q : ℕ+ in atTop,
        ∃ A : Finset (ZMod q),
          A + A = Finset.univ ∧
          |((A.card : ℝ) / Real.sqrt q - Real.sqrt 2)| < ε := by
  intro ε he
  obtain ⟨a,k,ha,hk,h⟩ := scale (lt_add_of_pos_right (Real.sqrt 2) he)
  rw [frequently_atTop]
  intro b
  obtain ⟨t,⟨q,S,hs,lo,hi⟩,big⟩ := (h.and
    ((growing ha hk).eventually (eventually_gt_atTop (max (Real.sqrt b) (1/ε))))).exists
  obtain ⟨qb,qe⟩ := max_lt_iff.mp (big.trans_le lo)
  have gt : ((b:ℕ):ℝ) < ((q:ℕ):ℝ) := lt_of_not_ge
    (fun h' => qb.not_ge (Real.sqrt_le_sqrt h'))
  have nb : (b:ℕ) ≤ (q:ℕ) := by exact_mod_cast gt.le
  have qp : 0 < Real.sqrt q := Real.sqrt_pos.2 (by exact_mod_cast q.property)
  have cpos := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg 2) he
  refine ⟨q,nb,S,hs,abs_lt.mpr ⟨?_,?_⟩⟩
  · have hh : 1 < Real.sqrt q*ε := (div_lt_iff₀ he).mp qe
    have aux : Real.sqrt 2 - ε < (S.card:ℝ) / Real.sqrt q := by
      apply (lt_div_iff₀ qp).mpr
      linarith only [hh,sharp_lower q S hs]
    linarith
  · have hh := (div_lt_iff₀ qp).mpr (hi.trans_le (mul_le_mul_of_nonneg_left lo cpos.le))
    linarith

end Green33

/-! ## 10. A common carry forced on short intervals -/

namespace Strict

def seg (m : ℕ) := Ico (0 : ℤ) (m:ℤ)
@[simp] theorem in_seg {z : ℤ} {m : ℕ} : z ∈ seg m ↔ 0 ≤ z ∧ z < (m:ℤ) := mem_Ico
@[simp] theorem seg_card (m : ℕ) : (seg m).card = m := by simp [seg]

variable {Q n : ℕ} {m : Ind Q → ℤ} {rt : Routing n Q}
  {U : Shape n Q} {q C A : ℤ}

abbrev row (a : Fin Q) : Ind Q := (false,some a)

def strip (m : Ind Q → ℤ) (a : Fin Q) : Finset ℤ :=
  let M := m (row a)
  let W := weight m (row a)
  (Icc (0:ℤ) (M / 64) ×ˢ Icc (0:ℤ) (W / 64)).image fun t =>
    (Q:ℤ)*(W*t.1) + M*(a.val+Q*t.2)

def short (m : Ind Q → ℤ) := univ.biUnion (strip m)

theorem mass (p : Prepared rt U m q C A) (large : 64 ≤ q) :
    1024*((short m).card:ℤ) ≤ full m := by
  have b (a : Fin Q) : 1024*((strip m a).card:ℤ) ≤ period m := by
    let M := m (row a)
    let W := weight m (row a)
    have hm : 64 ≤ M := large.trans (p.range _).1
    have hw : 64 ≤ W := by
      have hg : m (globalRow (Fin Q)) ∣ W := off_dvd m (by simp [row,globalRow])
      have pw : 0 < W := by
        unfold W weight
        exact prod_pos (fun i _ => lt_of_lt_of_le (by omega : 0 < q) (p.range i).1)
      exact (large.trans (p.range _).1).trans (Int.le_of_dvd pw hg)
    have h : (strip m a).card ≤ (Icc (0:ℤ) (M/64)).card * (Icc (0:ℤ) (W/64)).card :=
      card_image_le.trans_eq (card_product ..)
    rw [Int.card_Icc,Int.card_Icc] at h
    have he : W*M=period m := weight_mul ..
    have l : 32*((((M/64+1-0).toNat):ℤ)) ≤ M := by omega
    have r : 32*((((W/64+1-0).toNat):ℤ)) ≤ W := by omega
    have hc := Int.ofNat_le.mpr h
    rw [Int.natCast_mul] at hc
    linarith only [he,hc,mul_le_mul r l (by positivity) (by omega : 0 ≤ W)]
  have t := Int.ofNat_le.mpr (card_biUnion_le (s := univ) (t := strip m))
  rw [Nat.cast_sum] at t
  have s := sum_le_sum (s := univ) (fun a _ => b a)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℤ) ≤ 1024)).trans s

theorem in_short (p : Prepared rt U m q C A) {a : Fin Q} {z u : ℤ}
    (az : z % Q = a.val) (small : 64*z < full m)
    (un : 0 ≤ u) (uz : (Q:ℤ)*u ≤ z) (div : weight m (row a) ∣ u)
    (res : (Q:ℤ)*u ≡ z [ZMOD m (row a)]) : z ∈ short m := by
  let M := m (row a)
  let W := weight m (row a)
  have mp : 0 < M := lt_of_lt_of_le (by linarith [p.two]) (p.range _).1
  have wp : 0 < W := by
    unfold W weight
    exact prod_pos (fun i _ => lt_of_lt_of_le (by linarith [p.two]) (p.range i).1)
  have qp := p.pos
  obtain ⟨v,hv⟩ := div
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp res
  change u = W*v at hv
  change z-Q*u=M*t at ht
  have ta : t ≡ (a.val:ℤ) [ZMOD (Q:ℤ)] := by
    have e : M*t ≡ z [ZMOD (Q:ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨u,by linarith only [ht]⟩
    have k : M*t ≡ t [ZMOD (Q:ℤ)] := by simpa using (p.mc (row a)).mul_right t
    exact (k.symm.trans e).trans (by rw [← az]; exact (Int.mod_modEq _ _).symm)
  have e : t = a.val + Q*(t/Q) := by
    have et : t%(Q:ℤ) = a.val := by
      exact (show t%(Q:ℤ) = (a.val:ℤ)%Q from ta).trans
        (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a.isLt))
    rw [← et,Int.emod_add_mul_ediv]
  have tn : 0 ≤ t := nonneg_of_mul_nonneg_right (by linarith only [ht,uz] : 0 ≤ M*t) mp
  have vn : 0 ≤ v := nonneg_of_mul_nonneg_right (hv ▸ un : 0 ≤ W*v) wp
  have F : full m = (Q:ℤ)*(W*M) := by rw [show W*M=period m from weight_mul ..]; rfl
  have vv : 64*v < M := by
    apply lt_of_mul_lt_mul_left _ (mul_pos qp wp).le
    rw [F] at small
    rw [hv] at uz
    linarith only [uz,small]
  have tt : 64*(t/Q) < W := by
    apply lt_of_mul_lt_mul_left _ (mul_pos qp mp).le
    rw [F] at small
    have dt : (Q:ℤ)*(t/Q) ≤ t := by
      have := Int.emod_nonneg t qp.ne'
      linarith [Int.emod_add_mul_ediv t (Q:ℤ)]
    linarith only [mul_le_mul_of_nonneg_left dt mp.le,ht,small,mul_nonneg qp.le un]
  refine mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨(v,t/Q),mem_product.mpr
    ⟨mem_Icc.mpr ⟨vn,by change v ≤ M/64; omega⟩,
     mem_Icc.mpr ⟨Int.ediv_nonneg tn qp.le,by change t/Q ≤ W/64; omega⟩⟩,?_⟩⟩
  change (Q:ℤ)*(W*v)+M*(a.val+Q*(t/Q))=z
  rw [← hv,← e]; linarith only [ht]

end Strict


namespace Strict

section
variable {J : Type} [Fintype J] [DecidableEq J]
theorem specified {m e : J → ℤ} {a g : J} (hag : a ≠ g)
    (hp : 0 < period m) (he : ∀ i, weight m i ∣ e i)
    {Q z : ℤ} (hQ : 0 < Q) (hc : IsCoprime Q (period m))
    (hz : 0 ≤ z ∧ z < Q * period m) :
    ∃ u c : ℤ, (0 ≤ u ∧ u < period m) ∧ (c = 0 ∨ c = 1) ∧
      (0 ≤ z + Q * period m * c - Q * u ∧ z + Q * period m * c - Q * u < Q * period m) ∧
      Q*u ≡ e a * z [ZMOD period m] ∧ weight m a ∣ u ∧
      ∀ t b : ℤ, Q*t + b * weight m g = z + Q * period m * c →
        u ≡ e a * t [ZMOD period m] := by
  obtain ⟨inv, hinv⟩ := invMod hc
  let u := (inv * (e a * z)) % period m
  have hu : 0 ≤ u ∧ u < period m := ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  have hQu : Q * u ≡ e a * z [ZMOD period m] := by
    refine ((Int.mod_modEq _ _).mul_left Q).trans ?_
    simpa [mul_assoc] using hinv.mul_right (e a * z)
  let c : ℤ := if Q * u ≤ z then 0 else 1
  refine ⟨u,c,hu,by dsimp [c]; split <;> simp,?_,hQu,?_,?_⟩
  · have := mul_lt_mul_of_pos_left hu.2 hQ
    have := mul_nonneg hQ.le hu.1
    dsimp [c]
    split <;> simp only [mul_zero, mul_one] <;> omega
  · apply Int.modEq_zero_iff_dvd.mp
    apply ((Int.mod_modEq _ _).of_dvd (weight_dvd m a)).trans
    exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (he a) z) inv)
  · intro t b hb
    have hdiv : period m ∣ e a * weight m g := by
      rw [← weight_mul m a]
      exact mul_dvd_mul (he a) (off_dvd m hag)
    apply cancelMod hc
    refine hQu.trans (Int.modEq_iff_dvd.mpr ?_)
    rw [show Q * (e a * t) - e a * z =
        (e a * Q * c) * period m - b * (e a * weight m g) by linear_combination e a * hb]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdiv b)
theorem selector_one {m e : J → ℤ} (he : ∀ i, weight m i ∣ e i)
    (hs : ∑ i, e i ≡ 1 [ZMOD period m]) (j : J) : e j ≡ 1 [ZMOD m j] := by
  have div : m j ∣ period m := by rw [← weight_mul m j]; exact dvd_mul_left ..
  have aux : ∑ i, e i ≡ ∑ i : J, (if i = j then e j else 0) [ZMOD m j] := by
    apply modSum
    intro i _
    split
    · subst i; rfl
    · rename_i h
      exact Int.modEq_zero_iff_dvd.mpr ((off_dvd m (Ne.symm h)).trans (he i))
  simpa using aux.symm.trans (hs.of_dvd div)

end

variable {Q n : ℕ} {m : Ind Q → ℤ} {rt : Routing n Q}
  {U : Shape n Q} {q C A : ℤ}

theorem controlled (p : Prepared rt U m q C A) (lab : Fin n → ℤ)
    {z : ℤ} (hz₀ : 0 ≤ z) (hz₁ : z < full m) (hgood : z % (Q:ℤ) ∉ rt.bad) :
    ∃ c : ℤ, (c = 0 ∨ c = 1) ∧ (64*z < full m → z ∉ short m → c = 1) ∧
      ∀ i j : Fin n, i < j →
        DistSum (points rt lab U m q C) ((lab i + lab j + 4 + c)*full m + z) := by
  have lo := Int.emod_nonneg z p.pos.ne'
  have hi := Int.emod_lt_of_pos z p.pos
  let a : Fin Q := ⟨(z%Q).toNat, by omega⟩
  have ae : (a.val:ℤ) = z%Q := Int.toNat_of_nonneg lo
  have hab : (a.val:ℤ) ∉ rt.bad := ae ▸ hgood
  obtain ⟨e,he,hs⟩ := selectors p.cop
  have hQ : IsCoprime (Q:ℤ) (period m) :=
    (coprimeOfOne (prodOneMod _ _ p.mc)).symm
  obtain ⟨u,c,hu,hc,hc',qu,dv,hu'⟩ := specified (a := (false,some a)) (g := globalRow (Fin Q))
    (by simp [globalRow]) p.pp he p.pos hQ (z := z) ⟨hz₀,hz₁⟩
  refine ⟨c,hc,?_,?_⟩
  · intro sm out
    rcases hc with rfl | h
    · exfalso
      apply out
      have dp : m (row a) ∣ period m := by rw [← weight_mul m (row a)]; exact dvd_mul_left ..
      have res := (qu.of_dvd dp).trans ((selector_one he hs (row a)).mul_right z)
      apply in_short p ae.symm sm hu.1 _ dv (by simpa using res)
      simpa only [mul_zero,add_zero,sub_nonneg] using hc'.1
    · exact h
  intro i j ij
  obtain ⟨s,t,hv,hw,st,cong,link⟩ := rt.routes a hab i j ij
  have hst : s+t ≡ z [ZMOD (Q:ℤ)] := by
    rw [ae] at cong
    exact cong.trans (Int.mod_modEq _ _)
  obtain ⟨x,y,hx,hy,hxy⟩ := p.choose_inputs hv hw link he hs hu hc' hu' hst
  refine ⟨_,vert_mem hv hx lab U m,_,vert_mem hw hy lab U m,vert_ne hv hw st p.mc lab U x y,?_⟩
  simp only [vert]
  linear_combination hxy
end Strict

/-! ## 11. Safe labels and a last radix fitted to the desired order -/

namespace Strict

def guard (T : Finset ℤ) := insert 6 (insert 7 (insert 8 T))

structure Room (h : ℕ) (T : Finset ℤ) : Prop where
  large : 16 ≤ h
  three : 3 ≤ T.card
  safe : ∀ a ∈ T, 6 ≤ a ∧ a < (h:ℤ)-6

theorem guard_room {h : ℕ} (hh : 16 ≤ h) {T : Finset ℤ}
    (hs : ∀ a ∈ T, 6 ≤ a ∧ a < (h:ℤ)-6) : Room h (guard T) := by
  refine ⟨hh,?_,?_⟩
  · have hsub : ({6,7,8} : Finset ℤ) ⊆ guard T := by
      intro x hx
      simp only [guard,mem_insert,mem_singleton] at *
      tauto
    exact (show 3 ≤ ({6,7,8} : Finset ℤ).card by decide).trans (card_le_card hsub)
  · intro x hx
    simp only [guard,mem_insert] at hx
    rcases hx with rfl|rfl|rfl|h <;> first | omega | exact hs x h

theorem guard_le (T : Finset ℤ) : (guard T).card ≤ T.card+3 := by
  unfold guard
  have := card_insert_le (6:ℤ) (insert 7 (insert 8 T))
  have := card_insert_le (7:ℤ) (insert 8 T)
  have := card_insert_le (8:ℤ) T
  omega

theorem into_guard {T : Finset ℤ} : T ⊆ guard T := by
  intro x hx
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hx))

structure Step (T S : Finset ℤ) (F Q : ℕ) (bad cut : Finset ℤ) : Prop where
  big : 2048 ≤ F
  pos : 0 < Q
  few : 1024*cut.card ≤ F
  lift : ∀ z ∈ seg F, z % (Q:ℤ) ∉ bad →
    ∃ c : ℤ, (c=0 ∨ c=1) ∧ (64*z < F → z ∉ cut → c=1) ∧
      ∀ t, DistSum T t → DistSum S ((t+c)*F+z)

variable {T S : Finset ℤ} {h Q F n : ℕ} {m : Ind Q → ℤ}
   {rt : Routing n Q} {U : Shape n Q} {p C A : ℤ}

theorem translate {X : Finset ℤ} {x : ℤ} (hx : DistSum X x) (d : ℤ) :
    DistSum (guard (X.image (fun a => a+d))) (x+2*d) := by
  obtain ⟨u,hu,v,hv,e,rfl⟩ := hx
  exact ⟨_,into_guard (mem_image_of_mem _ hu),_,into_guard (mem_image_of_mem _ hv),
    fun h => e (add_right_cancel h), by ring⟩

theorem make_step (room : Room h T) (eq : T.card = n)
    (pr : Prepared rt U m p C A) (hp : 64 ≤ p)
    (fm : full m = F) (big : 2048 ≤ F) :
    ∃ S, Room (h*F) S ∧ Step T S F Q rt.bad (short m) ∧
      (∀ a ∈ S, a < (h:ℤ)*F-F) ∧
      S.card ≤ rt.verts.card * (p+2*C+1).toNat^(Q+1) + 3 := by
  let e : Fin n ≃ ↥T := (equivFinOfCardEq eq).symm
  let lab := fun i => (e i).val - 6
  let X := points rt lab U m p C
  let Y := X.image (fun a => a + 4*(F:ℤ))
  have hh := room.large
  have size : 16 ≤ h*F := hh.trans (Nat.le_mul_of_pos_right _ (by omega))
  have bounds (i) : 0 ≤ lab i ∧ lab i < (h:ℤ)-12 := by
    have := room.safe _ (e i).property
    unfold lab; omega
  refine ⟨guard Y,guard_room size ?_,⟨big,by exact_mod_cast pr.pos,?_,?_⟩,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨u,v⟩ := pr.inside bounds x hx
    rw [fm] at v
    rw [Nat.cast_mul]
    constructor <;> nlinarith
  · have hm := mass pr hp
    rw [fm] at hm
    exact_mod_cast hm
  · intro z hz good
    obtain ⟨c,hc,forced,cover⟩ := controlled pr lab (in_seg.mp hz).1
      (by rw [fm]; exact (in_seg.mp hz).2) good
    rw [fm] at forced cover
    refine ⟨c,hc,forced,?_⟩
    intro t ht
    obtain ⟨x,hx,y,hy,ne,xy⟩ := ht
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    obtain ⟨j,hj⟩ := e.surjective ⟨y,hy⟩
    have ij : i ≠ j := fun h => ne (by subst j; exact congrArg Subtype.val (hi.symm.trans hj))
    have both : DistSum X ((lab i+lab j+4+c)*F+z) := by
      rcases lt_or_gt_of_ne ij with a|a
      · exact cover i j a
      · rw [add_comm (lab i)]; exact cover j i a
    have k := translate both (4*(F:ℤ))
    have eq' : (lab i+lab j+4+c)*F+z + 2*(4*(F:ℤ)) = (t+c)*F+z := by
      unfold lab
      rw [hi,hj,← xy]
      dsimp; ring
    rw [eq'] at k
    exact k
  · intro a ha
    have lt : (8:ℤ) < (h:ℤ)*F-F := by
      have e := Nat.mul_le_mul_right F hh
      have v : (16:ℤ)*F ≤ (h:ℤ)*F := by exact_mod_cast e
      omega
    simp only [guard,mem_insert] at ha
    rcases ha with rfl|rfl|rfl|ha
    · omega
    · omega
    · exact lt
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      have v := (pr.inside bounds x hx).2
      rw [fm] at v
      linarith
  · exact (guard_le _).trans (Nat.add_le_add (card_image_le.trans (points_card ..)) le_rfl)

end Strict


namespace Strict

theorem grow_bound (k a b : ℕ) :
    ∀ᶠ p : ℕ in atTop, a*(p+b)^k < (a+1)*p^k := by
  have l : Tendsto (fun p : ℕ => (b:ℝ)/p) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have h := (tendsto_const_nhds (x := (a:ℝ))).mul
    (((tendsto_const_nhds (x := (1:ℝ))).add l).pow k)
  have gt : (a:ℝ)*(1+0)^k < a+1 := by simp
  filter_upwards [h.eventually_lt_const gt,eventually_gt_atTop 0] with p hp pp
  have pr : (0:ℝ) < p := by exact_mod_cast pp
  have e : (p:ℝ)+b = (1+(b:ℝ)/p)*p := by rw [add_mul,one_mul,div_mul_cancel₀ _ pr.ne']
  have aux : (a:ℝ)*(p+b:ℝ)^k < (a+1:ℝ)*p^k := by
    rw [e,mul_pow,← mul_assoc]
    exact mul_lt_mul_of_pos_right hp (by positivity)
  exact_mod_cast aux

theorem tune {h Q D k : ℕ} (hh : 0 < h) (hq : 0 < Q) (hd : 0 < D)
    (hk : 0 < k) (B J : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ p : ℕ, J ≤ p ∧ (p:ℤ) ≡ 1 [ZMOD (D:ℤ)] ∧
      N ≤ h*(Q*p^k) ∧ (h-1)*(Q*(p+B)^k) < N := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (grow_bound k (h-1) (D+B+2))
  filter_upwards [eventually_gt_atTop (h*(Q*(X+J)^k))] with N hn
  have ex : ∃ t : ℕ, N ≤ h*(Q*t^k) :=
    ⟨N,(Nat.le_self_pow hk.ne' _).trans ((Nat.le_mul_of_pos_left _ hq).trans
      (Nat.le_mul_of_pos_left _ hh))⟩
  have far : X+J < Nat.find ex := by
    apply (Nat.lt_find_iff ex _).mpr
    intro i hi e
    exact hn.not_ge (e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hi _))))
  let t := Nat.find ex - 1
  have t0 : t < Nat.find ex := by unfold t; omega
  have lo : h*(Q*t^k) < N := lt_of_not_ge (Nat.find_min ex t0)
  let p := D*(t/D)+D+1
  have lm : Nat.find ex ≤ p := by
    have := Nat.mod_add_div t D
    have := Nat.mod_lt t hd
    unfold p; omega
  have ub : p+B ≤ t+(D+B+2) := by have := Nat.mod_add_div t D; unfold p; omega
  refine ⟨p,by omega,?_,(Nat.find_spec ex).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lm _))),?_⟩
  · have dp : D ∣ D*(t/D)+D := dvd_add (dvd_mul_right _ _) (dvd_refl _)
    have e : (↑(D*(t/D)+D:ℕ):ℤ) ≡ 0 [ZMOD (D:ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast dp)
    have ea := e.add_right 1
    rw [zero_add] at ea
    unfold p
    rw [Nat.cast_add, Nat.cast_one]
    exact ea
  · have e := hX t (by omega)
    rw [Nat.sub_add_cancel hh] at e
    have a := (Nat.mul_le_mul_left (h-1) (Nat.pow_le_pow_left ub k)).trans_lt e
    have b := Nat.mul_lt_mul_of_pos_left a hq
    rw [mul_left_comm Q (h-1),mul_left_comm Q h] at b
    exact b.trans lo

structure Lifted (h H F Q : ℕ) (T S bad cut : Finset ℤ) : Prop where
  room : Room (h*F) S
  step : Step T S F Q bad cut
  dv : Q ∣ F
  tight : ∀ a ∈ S, a < (h:ℤ)*F-F
  budget : H*bad.card ≤ Q
  cost : (S.card:ℝ) ≤ (T.card+5:ℝ)*Real.sqrt F

theorem lift_all {h : ℕ} {T : Finset ℤ} (room : Room h T) (H : ℕ) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ᶠ N : ℕ in atTop,
      ∃ (F : ℕ) (S bad cut : Finset ℤ), N ≤ h*F ∧ (h-1)*F < N ∧ Lifted h H F Q T S bad cut := by
  have hh : 0 < h := by have := room.large; omega
  obtain ⟨L,hL,rt,bad,vs⟩ := Routes.routing room.three H
  let Q := L^2
  have hq : 0 < Q := pow_pos hL _
  obtain ⟨D,B,hd,get⟩ := get_prepared rt hq
  obtain ⟨K,hK⟩ := eventually_atTop.mp (grow_bound (Q+1) (T.card+1) B)
  refine ⟨Q,hq,?_⟩
  filter_upwards [tune hh hq hd (show 0 < 2*(Q+1) by omega) B (K+B+2048)] with N hN
  obtain ⟨u,hu,uc,lo,hi⟩ := hN
  obtain ⟨U,m,C,A,p,_,hc,ha⟩ := get u (by omega) uc
  let P := (period m).toNat
  have pz : (P:ℤ) = period m := Int.toNat_of_nonneg p.pp.le
  obtain ⟨b1,b2⟩ := boundsP p
  rw [← pz] at b1 b2
  have b : u^(2*(Q+1)) ≤ P := by exact_mod_cast b1
  have z : P ≤ (u+B)^(2*(Q+1)) := by
    exact_mod_cast b2.trans (pow_le_pow_left₀ (by have := p.nn; positivity)
      (show (u:ℤ)+A ≤ ↑(u+B:ℕ) by omega) _)
  let F := Q*P
  have med : 2048 ≤ F :=
    (show 2048 ≤ u by omega).trans ((Nat.le_self_pow (by omega : 2*(Q+1) ≠ 0) u).trans
      (b.trans (Nat.le_mul_of_pos_left _ hq)))
  have eq : full m = F := by
    change (Q:ℤ)*period m = (↑(Q*P:ℕ):ℤ)
    rw [Nat.cast_mul,pz]
  obtain ⟨S,s0,st,tight,sz⟩ := make_step room rfl p (by omega) eq med
  refine ⟨F,S,rt.bad,short m,lo.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)),
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z)).trans_lt hi,
    s0,st,dvd_mul_right _ _,tight,bad,?_⟩
  have small : S.card ≤ (T.card+2)*(L*u^(Q+1))+3 := by
    have a := hK u (by omega)
    have c : ((u:ℤ)+2*C+1).toNat ≤ u+B := by omega
    refine sz.trans (Nat.add_le_add ?_ le_rfl)
    calc
      _ ≤ (T.card+1)*L*(u+B)^(Q+1) := Nat.mul_le_mul vs (Nat.pow_le_pow_left c _)
      _ = L*((T.card+1)*(u+B)^(Q+1)) := by ring
      _ ≤ L*((T.card+1+1)*u^(Q+1)) := Nat.mul_le_mul_left _ a.le
      _ = _ := by ring
  have sb : (L*u^(Q+1):ℝ) ≤ Real.sqrt F := by
    apply Real.le_sqrt_of_sq_le
    have s : (L*u^(Q+1))^2 ≤ F := by
      rw [mul_pow,← pow_mul,mul_comm (Q+1) 2]
      exact Nat.mul_le_mul_left _ b
    exact_mod_cast s
  have one : (1:ℝ) ≤ Real.sqrt F :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (show 1 ≤ F by omega))
  apply le_trans (show (S.card:ℝ) ≤ (T.card+2:ℝ)*(L*u^(Q+1):ℝ)+3 by exact_mod_cast small)
  linarith only [one,mul_le_mul_of_nonneg_left sb (by positivity : (0:ℝ) ≤ T.card+2)]

end Strict

/-! ## 12. Synchronization of five neighboring sums -/

namespace Strict

def near (D : Finset ℤ) :=
  (D ×ˢ Icc (-2:ℤ) 2).image fun p => p.1-p.2

theorem near_card (D : Finset ℤ) : (near D).card ≤ 5*D.card := by
  apply card_image_le.trans
  rw [card_product, show (Icc (-2:ℤ) 2).card = 5 by decide, mul_comm]

theorem near_mem {D : Finset ℤ} {x y : ℤ} (h : x+y ∈ D) (hy : |y| ≤ 2) : x ∈ near D :=
  mem_image.mpr ⟨(x+y,y),mem_product.mpr ⟨h,mem_Icc.mpr (abs_le.mp hy)⟩,by simp⟩

def grid (D : Finset ℤ) (m k : ℕ) :=
  (D ×ˢ seg k).image fun t => t.1 + (m:ℤ)*t.2

theorem grid_card (D : Finset ℤ) (m k : ℕ) : (grid D m k).card ≤ D.card*k := by
  apply card_image_le.trans
  rw [card_product,seg_card]

theorem grid_mem {D : Finset ℤ} {k m : ℕ} (mp : 0 < m) {x : ℤ}
    (x0 : 0 ≤ x) (x1 : x < (m:ℤ)*k) (h : x%m ∈ D) : x ∈ grid D m k := by
  have p : (0:ℤ) < m := by exact_mod_cast mp
  refine mem_image.mpr ⟨(x%m,x/m),mem_product.mpr ⟨h,in_seg.mpr
    ⟨Int.ediv_nonneg x0 p.le,(Int.ediv_lt_iff_lt_mul p).mpr ?_⟩⟩,Int.emod_add_mul_ediv ..⟩
  rwa [mul_comm]

def ends (F : ℕ) : Finset ℤ := {0,1,(F:ℤ)-2,(F:ℤ)-1}

theorem ends_card (F : ℕ) : (ends F).card ≤ 4 := by
  unfold ends
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  exact (card_insert_le ..).trans (by simp)

theorem middle {F : ℕ} {z e : ℤ} (hz : z ∈ seg F) (h : z ∉ ends F)
    (he : |e| ≤ 2) : z+e ∈ seg F := by
  simp only [ends,mem_insert,mem_singleton] at h
  rw [abs_le] at he
  rw [in_seg] at hz ⊢
  omega

def faults (bad : Finset ℤ) (F Q : ℕ) := ends F ∪ near (grid bad Q (F/Q))

variable {F Q H h : ℕ} {T S bad cut : Finset ℤ}

theorem valid (st : Step T S F Q bad cut) (dv : Q ∣ F)
    {z e : ℤ} (hz : z ∈ seg F) (hf : z ∉ faults bad F Q) (he : |e| ≤ 2) :
    z+e ∈ seg F ∧ (z+e)%(Q:ℤ) ∉ bad := by
  have a := middle hz (fun ht => hf (mem_union_left _ ht)) he
  refine ⟨a,fun ht => hf (mem_union_right _ (near_mem ?_ he))⟩
  apply grid_mem st.pos (in_seg.mp a).1 _ ht
  rw [← Nat.cast_mul, Nat.mul_div_cancel' dv]
  exact (in_seg.mp a).2

theorem faults_card (l : Lifted h H F Q T S bad cut) (hf : H ≤ F) :
    H * (faults bad F Q).card ≤ 9 * F := by
  have a := (card_union_le (ends F) (near (grid bad Q (F/Q)))).trans
    (Nat.add_le_add (ends_card _) ((near_card _).trans (Nat.mul_le_mul_left _ (grid_card ..))))
  have bound := Nat.mul_le_mul_right (F/Q) l.budget
  rw [Nat.mul_div_cancel' l.dv] at bound
  unfold faults
  exact (Nat.mul_le_mul_left H a).trans (by linarith only [bound,hf])

def locks (cut : Finset ℤ) (F : ℕ) :=
  Ico (2:ℤ) ((F:ℤ)/64-2) \ near cut

theorem locks_card (st : Step T S F Q bad cut) :
    128*(seg F \ locks cut F).card ≤ 127*F := by
  have big := st.big
  have small := st.few
  have b := near_card cut
  have sub : locks cut F ⊆ seg F := by
    intro z hz
    have h := mem_Ico.mp (mem_sdiff.mp hz).1
    apply in_seg.mpr; omega
  rw [card_sdiff_of_subset sub,seg_card]
  have le := le_card_sdiff (near cut) (Ico (2:ℤ) ((F:ℤ)/64-2))
  rw [Int.card_Ico] at le
  unfold locks
  omega

theorem lock_good {z e : ℤ} (h : z ∈ locks cut F) (he : |e| ≤ 2) :
    64*(z+e) < F ∧ z+e ∉ cut := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  rw [mem_Ico] at a
  refine ⟨?_,fun k => b (near_mem k he)⟩
  rw [abs_le] at he
  omega

end Strict


namespace Strict

def Weak (h : ℕ) (T : Finset ℤ) (z : ℤ) :=
  ∀ e : ℤ, |e| ≤ 2 → ∃ j : ℤ, (j=0 ∨ j=1) ∧ DistSum T (z+e+j*h)

def Strong (h : ℕ) (T : Finset ℤ) (z : ℤ) :=
  ∃ j : ℤ, (j=0 ∨ j=1) ∧ ∀ e : ℤ, |e| ≤ 2 → DistSum T (z+e+j*h)

structure State (h : ℕ) (T U W : Finset ℤ) : Prop where
  room : Room h T
  weak : ∀ z ∈ seg h, z ∉ U → Weak h T z
  strong : ∀ z ∈ seg h, z ∉ W → Strong h T z

def blocks (F : ℕ) (A B : Finset ℤ) :=
  (A ×ˢ B).image fun p => (F:ℤ)*p.1+p.2

theorem blocks_le (F : ℕ) (A B : Finset ℤ) :
    (blocks F A B).card ≤ A.card*B.card := card_image_le.trans_eq (card_product ..)

variable {h H Q F : ℕ} {S T U W bad cut : Finset ℤ}

theorem split_base {x : ℤ} (fp : 0 < F) (hx : x ∈ seg (h*F)) :
    ∃ b ∈ seg h, ∃ z ∈ seg F, x=(F:ℤ)*b+z := by
  have p : (0:ℤ) < F := by exact_mod_cast fp
  rw [in_seg,Nat.cast_mul] at hx
  exact ⟨x/F,in_seg.mpr ⟨Int.ediv_nonneg hx.1 p.le,(Int.ediv_lt_iff_lt_mul p).mpr hx.2⟩,
    x%F,in_seg.mpr ⟨Int.emod_nonneg _ p.ne',Int.emod_lt_of_pos _ p⟩,
    (Int.mul_ediv_add_emod x F).symm⟩

theorem next (l : Lifted h H F Q T S bad cut) (st : State h T U W) (fh : H ≤ F) :
    ∃ U' W', State (h*F) S U' W' ∧
      H*U'.card ≤ H*U.card*F+9*(h*F) ∧
      128*W'.card ≤ 128*U'.card+127*W.card*F := by
  let R := faults bad F Q
  let G := locks cut F
  let U' := blocks F U (seg F) ∪ blocks F (seg h) R
  let W' := U' ∪ blocks F W (seg F \ G)
  have fp : 0 < F := lt_of_lt_of_le (by decide : 0 < 2048) l.step.big
  have split {x} (hx : x ∈ seg (h*F)) (hu : x ∉ U') :
      ∃ b ∈ seg h, ∃ z ∈ seg F, x=(F:ℤ)*b+z ∧ Weak h T b ∧ z ∉ R := by
    obtain ⟨b,hb,z,hz,rfl⟩ := split_base fp hx
    refine ⟨b,hb,z,hz,rfl,st.weak _ hb (fun bb => hu (mem_union_left _
      (mem_image.mpr ⟨(b,z),mem_product.mpr ⟨bb,hz⟩,rfl⟩))),?_⟩
    exact fun br => hu (mem_union_right _
      (mem_image.mpr ⟨(b,z),mem_product.mpr ⟨hb,br⟩,rfl⟩))
  have rise (b z e c j : ℤ) (supply : ∀ t, DistSum T t → DistSum S ((t+c)*F+(z+e)))
      (pair : DistSum T (b + -c + j*h)) :
      DistSum S ((F:ℤ)*b+z+e+j*↑(h*F:ℕ)) := by
    rw [show (F:ℤ)*b+z+e+j*↑(h*F:ℕ) = ((b + -c + j*h)+c)*F+(z+e) by
      push_cast; ring]
    exact supply _ pair
  refine ⟨U',W',⟨l.room,?_,?_⟩,?_,?_⟩
  · intro x hx hu e he
    obtain ⟨b,_,z,hz,rfl,weak,good⟩ := split hx hu
    obtain ⟨t,f⟩ := valid l.step l.dv hz good he
    obtain ⟨c,hc,_,pair⟩ := l.step.lift _ t f
    obtain ⟨j,hj,hp⟩ := weak (-c) (by rw [abs_le]; omega)
    exact ⟨j,hj,rise b z e c j pair hp⟩
  · intro x hx hw
    obtain ⟨b,hb,z,hz,rfl,weak,good⟩ := split hx (fun hu => hw (mem_union_left _ hu))
    by_cases lock : z ∈ G
    · obtain ⟨j,hj,hp⟩ := weak (-1) (by decide)
      refine ⟨j,hj,?_⟩
      intro e he
      obtain ⟨t,f⟩ := valid l.step l.dv hz good he
      obtain ⟨c,_,force,pair⟩ := l.step.lift _ t f
      obtain ⟨sm,out⟩ := lock_good lock he
      have eq := force sm out
      subst c
      exact rise b z e 1 j pair hp
    · have ok : b ∉ W := fun h => hw (mem_union_right _
        (mem_image.mpr ⟨(b,z),mem_product.mpr ⟨h,mem_sdiff.mpr ⟨hz,lock⟩⟩,rfl⟩))
      obtain ⟨j,hj,hp⟩ := st.strong _ hb ok
      refine ⟨j,hj,?_⟩
      intro e he
      obtain ⟨t,f⟩ := valid l.step l.dv hz good he
      obtain ⟨c,hc,_,pair⟩ := l.step.lift _ t f
      exact rise b z e c j pair (hp (-c) (by rw [abs_le]; omega))
  · have eq : U'.card ≤ U.card*F+h*R.card := by
      apply (card_union_le ..).trans
      simpa using Nat.add_le_add (blocks_le F U (seg F)) (blocks_le F (seg h) R)
    have f : H*R.card ≤ 9*F := faults_card l fh
    linarith only [Nat.mul_le_mul_left H eq,Nat.mul_le_mul_left h f]
  · have e : W'.card ≤ U'.card + W.card*(seg F \ G).card :=
      (card_union_le ..).trans (Nat.add_le_add le_rfl (blocks_le ..))
    have b : 128*(seg F \ G).card ≤ 127*F := locks_card l.step
    linarith only [e,Nat.mul_le_mul_left W.card b]

end Strict

/-! ## 13. Trimming and repeated enlargement -/

namespace Strict

theorem eventually_root {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∀ᶠ h : ℕ in atTop, c ≤ s * Real.sqrt h := by
  have f : Tendsto (fun h : ℕ => Real.sqrt h) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [f.eventually (eventually_ge_atTop (c/s))] with h hh
  rw [mul_comm]
  exact (div_le_iff₀ hs).mp hh

set_option maxHeartbeats 1200000 in
theorem seed {h : ℕ} [NeZero h] (hh : 16 ≤ h) (A : Finset (ZMod h)) (ha : A+A=univ) :
    ∃ T U, State h T U (seg h) ∧ U.card ≤ 4+65*A.card ∧ T.card ≤ A.card+3 := by
  let X := A.image fun a => (a.val:ℤ)
  have size : X.card ≤ A.card := card_image_le
  have inside : ∀ x ∈ X, x ∈ seg h := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact in_seg.mpr ⟨Int.natCast_nonneg _,by exact_mod_cast ZMod.val_lt a⟩
  let E := seg 6 ∪ Ico ((h:ℤ)-6) (h:ℤ)
  let T := guard (X \ E)
  have little : E.card ≤ 12 := by
    apply (card_union_le ..).trans
    rw [seg_card, Int.card_Ico]
    omega
  have room : Room h T := by
    apply guard_room hh
    intro x hx
    obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
    have b := in_seg.mp (inside _ hx)
    simp only [E,mem_union,in_seg,mem_Ico] at hb
    omega
  let D := X.image (fun x => (x+x)%(h:ℤ)) ∪
    (E ×ˢ X).image (fun p => (p.1+p.2)%(h:ℤ))
  have small : D.card ≤ 13*A.card := by
    apply (card_union_le ..).trans
    refine (Nat.add_le_add card_image_le card_image_le).trans ?_
    rw [card_product]
    linarith only [size,Nat.mul_le_mul_right X.card little]
  refine ⟨T,ends h ∪ near D,⟨room,?_,fun z hz hn => (hn hz).elim⟩,?_,
    (guard_le _).trans (Nat.add_le_add ((card_le_card sdiff_subset).trans size) le_rfl)⟩
  · intro z hz hu e he
    have hz' := in_seg.mp (middle hz (fun u => hu (mem_union_left _ u)) he)
    have good : z+e ∉ D := fun hd => hu (mem_union_right _ (near_mem hd he))
    have sum : ∃ x ∈ X, ∃ y ∈ X, (x+y)%(h:ℤ) = z+e := by
      obtain ⟨a,aa,b,bb,ab⟩ := mem_add.mp (show ((z+e:ℤ):ZMod h) ∈ A+A by rw [ha]; simp)
      refine ⟨_,mem_image_of_mem _ aa,_,mem_image_of_mem _ bb,?_⟩
      have eq : ((a.val:ℤ)+b.val) ≡ z+e [ZMOD (h:ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simpa only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] using
          (show (a:ZMod h)+b = ↑(z+e:ℤ) from ab)
      exact Eq.trans eq (Int.emod_eq_of_lt hz'.1 hz'.2)
    obtain ⟨x,hx,y,hy,eq⟩ := sum
    have ix := in_seg.mp (inside _ hx)
    have iy := in_seg.mp (inside _ hy)
    have p : (0:ℤ) < h := by omega
    let j := (x+y)/(h:ℤ)
    have j0 : 0 ≤ j := Int.ediv_nonneg (by omega) p.le
    have j1 : j < 2 := (Int.ediv_lt_iff_lt_mul p).mpr (by omega)
    refine ⟨j,by omega,x,into_guard (mem_sdiff.mpr ⟨hx,?_⟩),y,
      into_guard (mem_sdiff.mpr ⟨hy,?_⟩),?_,?_⟩
    · exact fun k => good (mem_union_right _
        (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨k,hy⟩,eq⟩))
    · exact fun k => good (mem_union_right _
        (mem_image.mpr ⟨(y,x),mem_product.mpr ⟨k,hx⟩,by dsimp; rwa [add_comm y]⟩))
    · rintro rfl
      exact good (mem_union_left _ (mem_image.mpr ⟨x,hx,eq⟩))
    · rw [← eq,mul_comm j]
      exact (Int.emod_add_mul_ediv ..).symm
  · exact (card_union_le ..).trans
      (Nat.add_le_add (ends_card _) ((near_card D).trans (by omega)))

end Strict


namespace Strict

def Rate (k : ℕ) : ℝ := (127/128:ℝ)^k

def Quality (k : ℕ) (ε : ℝ) (M : ℕ) :=
  ∃ h : ℕ, M ≤ h ∧ ∃ T U W, State h T U W ∧ (U.card:ℝ) ≤ ε*h ∧
    (W.card:ℝ) ≤ (Rate k+ε)*h ∧ (T.card:ℝ) ≤ (Real.sqrt 2+ε)*Real.sqrt h

theorem start {ε : ℝ} (he : 0 < ε) (M : ℕ) : Quality 0 ε M := by
  have hp : 0 < ε/2 := by positivity
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((eventually_root he (4+65*(Real.sqrt 2+ε/2))).and (eventually_root hp 3))
  obtain ⟨q,b,A,ha,good⟩ := frequently_atTop.mp (Green33.green_33 _ hp)
    ⟨M+K+16,by omega⟩
  let h := q.val
  have big : M+K+16 ≤ h := b
  have nn : (0:ℝ) ≤ h := by positivity
  have r : (1:ℝ) ≤ Real.sqrt h :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (show 1 ≤ h by omega))
  have sz : (A.card:ℝ) ≤ (Real.sqrt 2+ε/2)*Real.sqrt h := by
    have v : (A.card:ℝ)/Real.sqrt h - Real.sqrt 2 < ε/2 := (abs_lt.mp good).2
    exact (div_le_iff₀ (by linarith : 0 < Real.sqrt h)).mp (by linarith)
  obtain ⟨T,U,st,uc,tc⟩ := seed (h:=q.val) (by change 16 ≤ h; omega) A ha
  obtain ⟨u,v⟩ := hK h (by omega)
  refine ⟨h,by omega,T,U,seg h,st,?_,?_,?_⟩
  · have z := mul_le_mul_of_nonneg_right u (Real.sqrt_nonneg h)
    rw [mul_assoc,← sq,Real.sq_sqrt nn] at z
    have c : (U.card:ℝ) ≤ 4+65*A.card := by exact_mod_cast uc
    linarith only [c,z,r,sz]
  · rw [seg_card]
    simp only [Rate,pow_zero]
    linarith [mul_nonneg he.le nn]
  · have c : (T.card:ℝ) ≤ (A.card:ℝ)+3 := by exact_mod_cast tc
    linarith only [c,v,sz]


theorem budget {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∃ H : ℕ, 1 ≤ H ∧ x ≤ s*H := by
  obtain ⟨H,hH⟩ := exists_nat_gt (max 0 (x/s))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hH
  refine ⟨H,by exact_mod_cast (show 0 < H by exact_mod_cast h₁),?_⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ hs).mp h₂).le

set_option maxHeartbeats 800000 in
theorem induction_bound (k : ℕ) {ε : ℝ} (he : 0 < ε) (M : ℕ) : Quality k ε M := by
  induction k generalizing ε M with
  | zero => exact start he M
  | succ k ih =>
    have ep : 0 < ε/4 := by positivity
    obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_root ep 5)
    obtain ⟨h,hh,T,U,W,st,uc,wc,tc⟩ := ih ep (M+K)
    obtain ⟨H,hH,hb⟩ := budget ep 9
    obtain ⟨Q,_,lift⟩ := lift_all st.room H
    obtain ⟨N,⟨F,S,bad,cut,lo,_,l⟩,b⟩ := (lift.and (eventually_ge_atTop (h*H))).exists
    have hp : 0 < h := by have := st.room.large; omega
    have fh := Nat.le_of_mul_le_mul_left (b.trans lo) hp
    obtain ⟨V,X,st',v,x⟩ := Strict.next l st fh
    have vn : (H:ℝ)*V.card ≤ (H:ℝ)*U.card*F+9*(h*F:ℝ) := by exact_mod_cast v
    have xn : (128:ℝ)*X.card ≤ 128*(V.card:ℝ)+127*(W.card:ℝ)*F := by exact_mod_cast x
    have ph : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have pF : (0:ℝ) ≤ F := by positivity
    have zn : 0 ≤ ε*(h*F:ℝ) := by positivity
    have Vc : (V.card:ℝ) ≤ ε/2*(h*F:ℝ) := by
      apply le_of_mul_le_mul_left _ ph
      linarith only [vn,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left uc ph.le) pF,
        mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ h*F)]
    refine ⟨h*F,le_trans (show M ≤ h by omega) (Nat.le_mul_of_pos_right _ (by omega)),
      S,V,X,st',?_,?_,?_⟩
    · rw [Nat.cast_mul]
      linarith only [Vc,zn]
    · rw [Nat.cast_mul,Rate,pow_succ]
      unfold Rate at wc
      linarith only [xn,Vc,mul_le_mul_of_nonneg_right wc pF,zn]
    · rw [Nat.cast_mul,Real.sqrt_mul (by positivity),← mul_assoc]
      apply l.cost.trans
      exact mul_le_mul_of_nonneg_right
        (by linarith only [tc,hK h (by omega),show 0 ≤ ε*Real.sqrt h by positivity])
        (Real.sqrt_nonneg _)

theorem quality {ε : ℝ} (he : 0 < ε) (M : ℕ) :
    ∃ h : ℕ, M ≤ h ∧ ∃ T U W, State h T U W ∧
      (W.card:ℝ) ≤ ε*h ∧ (T.card:ℝ) ≤ (Real.sqrt 2+ε)*Real.sqrt h := by
  have ep : 0 < ε/2 := by positivity
  have converges := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 127/128) (by norm_num)
  obtain ⟨k,hk⟩ := (converges.eventually_lt_const ep).exists
  obtain ⟨h,hh,T,U,W,st,_,wc,tc⟩ := induction_bound k ep M
  have e : Rate k < ε/2 := hk
  exact ⟨h,hh,T,U,W,st,wc.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    tc.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))⟩

end Strict

/-! ## 14. Repairs with distinct summands -/

namespace Strict

variable {N : ℕ}

def Pair (A : Finset (ZMod N)) (x : ZMod N) :=
  ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a+b=x

def Full (A : Finset (ZMod N)) := ∀ x : ZMod N, Pair A x

theorem Pair.mono {A B : Finset (ZMod N)} {x} (p : Pair A x) (h : A ⊆ B) : Pair B x := by
  obtain ⟨a,ha,b,hb,d,rfl⟩ := p
  exact ⟨a,h ha,b,h hb,d,rfl⟩

theorem separate (hn : 3 ≤ N) (U V : Finset (ZMod N)) :
    ∃ A : Finset (ZMod N), A.card ≤ 2*(U.card+V.card) ∧
      ∀ a ∈ U, ∀ b ∈ V, Pair A (a+b) := by
  let P := U.image (fun x => x+1)
  let M := V.image (fun x => x-1)
  refine ⟨(U ∪ V) ∪ (P ∪ M),?_,?_⟩
  · have p : P.card ≤ U.card := card_image_le
    have m : M.card ≤ V.card := card_image_le
    linarith only [card_union_le (U ∪ V) (P ∪ M),card_union_le U V,card_union_le P M,p,m]
  intro a ha b hb
  by_cases d : a=b
  · subst b
    refine ⟨a+1,mem_union_right _ (mem_union_left _ (mem_image_of_mem _ ha)),
      a-1,mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hb)),?_,by ring⟩
    intro eq
    have z : ((2:ℕ):ZMod N) = 0 := by
      norm_num
      linear_combination eq
    have dv := (ZMod.natCast_eq_zero_iff 2 N).mp z
    have := Nat.le_of_dvd (by decide : 0 < 2) dv
    omega
  · exact ⟨a,mem_union_left _ (mem_union_left _ ha),b,
      mem_union_left _ (mem_union_right _ hb),d,rfl⟩

theorem patch (hn : 3 ≤ N) (E : Finset ℤ) (m B : ℕ) :
    ∃ A : Finset (ZMod N), (A.card:ℝ) ≤ 4*Real.sqrt (E.card*B)+2*(E.card+1:ℝ) ∧
      ∀ z ∈ grid E m B, Pair A (z : ZMod N) := by
  let L := Nat.sqrt (E.card*B) + 1
  let D := B/L+1
  let U := (range L).image (fun u : ℕ => (m:ZMod N)*u)
  let V := (E ×ˢ range D).image (fun p => (p.1:ZMod N)+(m:ZMod N)*↑(L*p.2:ℕ))
  have lp : 0 < L := Nat.succ_pos _
  obtain ⟨A,ac,cov⟩ := separate hn U V
  refine ⟨A,?_,?_⟩
  · have su : U.card ≤ L := card_image_le.trans_eq (card_range _)
    have sv : V.card ≤ E.card*D := by
      apply card_image_le.trans
      rw [card_product,card_range]
    have h : E.card*(B/L) ≤ L-1 := by
      have x : E.card*B < L*L := by
        simpa only [L,pow_two] using Nat.lt_succ_sqrt (E.card*B)
      have hh := Nat.mul_le_mul_left E.card (Nat.div_mul_le_self B L)
      rw [← mul_assoc] at hh
      have h' := Nat.lt_of_mul_lt_mul_right (hh.trans_lt x)
      omega
    have ca : A.card ≤ 4*Nat.sqrt (E.card*B)+2*(E.card+1) := by
      rw [show D=B/L+1 by rfl, mul_add, mul_one] at sv
      unfold L at *
      omega
    have ss : (Nat.sqrt (E.card*B):ℝ) ≤ Real.sqrt ((E.card:ℝ)*B) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast Nat.sqrt_le' (E.card*B)
    have cb : (A.card:ℝ) ≤ 4*(Nat.sqrt (E.card*B):ℝ)+2*(E.card+1:ℝ) := by exact_mod_cast ca
    linarith only [cb,ss]
  intro z hz
  obtain ⟨⟨a,x⟩,p,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hx⟩ := mem_product.mp p
  change x ∈ seg B at hx
  rw [in_seg] at hx
  let u := x.toNat
  have ub : u ≤ B := by unfold u; omega
  have hd : u/L < D := Nat.lt_succ_of_le (Nat.div_le_div_right ub)
  have hu : (m:ZMod N)*↑(u%L:ℕ) ∈ U :=
    mem_image.mpr ⟨u%L,mem_range.mpr (Nat.mod_lt _ lp),rfl⟩
  have hv : (a:ZMod N)+(m:ZMod N)*↑(L*(u/L):ℕ) ∈ V :=
    mem_image.mpr ⟨(a,u/L),mem_product.mpr ⟨ha,mem_range.mpr hd⟩,rfl⟩
  have ok := cov _ hu _ hv
  rw [← add_assoc,add_comm _ (a:ZMod N),add_assoc,← mul_add,← Nat.cast_add,
    Nat.mod_add_div] at ok
  change Pair A (↑(a+(m:ℤ)*x:ℤ))
  have xv : x=(u:ℤ) := (Int.toNat_of_nonneg hx.1).symm
  rw [xv,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  exact ok

end Strict

/-! ## 15. Passing to the prescribed modulus -/

namespace Strict

variable {N h H F Q : ℕ} {T S U W bad cut : Finset ℤ}

def starts (F : ℕ) (W : Finset ℤ) := W.image fun b => (F:ℤ)*b

def span (N Q : ℕ) := 2*(N/Q+1)

theorem gap (hh : 0 < h) (lo : N ≤ h*F) (hi : (h-1)*F < N) :
    0 ≤ (h:ℤ)*F-N ∧ (h:ℤ)*F-N < F := by
  have up : h*F < N+F := by
    have e := Nat.add_lt_add_right hi F
    rwa [← Nat.succ_mul,show (h-1).succ = h by omega] at e
  have a : (N:ℤ) ≤ (h:ℤ)*F := by exact_mod_cast lo
  have b : (h:ℤ)*F < (N:ℤ)+F := by exact_mod_cast up
  omega

theorem span_bound (N : ℕ) (qp : 0 < Q) (qn : Q ≤ N) :
    2*N ≤ Q*span N Q ∧ Q*span N Q ≤ 4*N := by
  have a := Nat.mod_add_div N Q
  have b := Nat.mod_lt N qp
  unfold span
  rw [mul_left_comm Q 2,mul_add,mul_one]
  omega

theorem choose_offset {t r j : ℤ} (ht : t ∈ seg F)
    (hr : 0 ≤ r ∧ r < F) (hj : j=0 ∨ j=1) :
    ∃ e : ℤ, (e=0 ∨ e= -1) ∧ ∃ z ∈ seg F, t-j*r = e*F+z := by
  rw [in_seg] at ht
  rcases hj with rfl|rfl
  · exact ⟨0,Or.inl rfl,t,in_seg.mpr ht,by ring⟩
  by_cases b : r ≤ t
  · exact ⟨0,Or.inl rfl,t-r,in_seg.mpr (by omega),by ring⟩
  · exact ⟨-1,Or.inr rfl,t-r+F,in_seg.mpr (by omega),by ring⟩

set_option maxHeartbeats 800000 in
theorem finish_block (l : Lifted h H F Q T S bad cut) (st : State h T U W)
    (lo : N ≤ h*F) (hi : (h-1)*F < N) (qn : Q ≤ N) {x : ℤ} (hx : x ∈ seg N) :
    ∃ y : ℤ, (y:ZMod N) = (x:ZMod N) ∧
      (DistSum S y ∨ y ∈ grid (starts F W) 1 F ∨ y ∈ grid bad Q (span N Q)) := by
  have fp : 0 < F := by have := l.step.big; omega
  have hh : 0 < h := by have := st.room.large; omega
  have r := gap hh lo hi
  have bx := in_seg.mp hx
  have hx' : x ∈ seg (h*F) :=
    in_seg.mpr ⟨bx.1,bx.2.trans_le (by exact_mod_cast lo)⟩
  obtain ⟨b,hb,t,ht,eq⟩ := split_base fp hx'
  by_cases w : b ∈ W
  · refine ⟨x,rfl,Or.inr (Or.inl ?_)⟩
    refine mem_image.mpr ⟨((F:ℤ)*b,t),mem_product.mpr ⟨mem_image_of_mem _ w,ht⟩,?_⟩
    simpa using eq.symm
  obtain ⟨j,hj,all⟩ := st.strong b hb w
  let y := x+j*N
  have ey : (y:ZMod N) = (x:ZMod N) := by simp [y]
  refine ⟨y,ey,?_⟩
  by_cases fault : y%(Q:ℤ) ∈ bad
  · have bound : 0 ≤ y ∧ y < 2*(N:ℤ) := by
      unfold y
      rcases hj with rfl|rfl <;> simp only [zero_mul,one_mul] <;> omega
    have ub : 2*(N:ℤ) ≤ (Q:ℤ)*span N Q := by
      exact_mod_cast (span_bound N l.step.pos qn).1
    exact Or.inr (Or.inr (grid_mem l.step.pos bound.1 (bound.2.trans_le ub) fault))
  obtain ⟨e,he,z,hz,off⟩ := choose_offset ht r hj
  have shape : y=(b+j*h+e)*F+z := by
    unfold y
    rw [eq]
    linear_combination off
  have eqm : z ≡ y [ZMOD (Q:ℤ)] := by
    rw [Int.modEq_iff_dvd,shape,add_sub_cancel_right]
    exact dvd_mul_of_dvd_right (by exact_mod_cast l.dv) _
  have regular : z%(Q:ℤ) ∉ bad := by
    change z%(Q:ℤ) = y%Q at eqm
    rwa [eqm]
  obtain ⟨c,hc,_,usePair⟩ := l.step.lift z hz regular
  have p := usePair _ (all (e-c) (by rw [abs_le]; omega))
  rw [show b+(e-c)+j*h+c=b+j*h+e by ring,← shape] at p
  exact Or.inl p

theorem mod_pair {y : ℤ} (p : DistSum S y) (inside : ∀ x ∈ S, x ∈ seg N) :
    Pair (S.image fun a : ℤ => (a:ZMod N)) (y:ZMod N) := by
  obtain ⟨a,ha,b,hb,ne,rfl⟩ := p
  obtain ⟨a₀,a₁⟩ := in_seg.mp (inside a ha)
  obtain ⟨b₀,b₁⟩ := in_seg.mp (inside b hb)
  refine ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,?_,(Int.cast_add ..).symm⟩
  intro eq
  have mod : a%(N:ℤ)=b%N := (ZMod.intCast_eq_intCast_iff a b N).mp eq
  rw [Int.emod_eq_of_lt a₀ a₁,Int.emod_eq_of_lt b₀ b₁] at mod
  exact ne mod

end Strict


namespace Strict

variable {N h H F Q : ℕ} {T S U W bad cut : Finset ℤ}

def price (d B : ℕ) := 4*Real.sqrt ((d:ℝ)*B)+2*((d:ℝ)+1)

theorem assemble (hn : 3 ≤ N) (l : Lifted h H F Q T S bad cut) (st : State h T U W)
    (lo : N ≤ h*F) (hi : (h-1)*F < N) (qn : Q ≤ N) :
    ∃ A : Finset (ZMod N), Full A ∧ (A.card:ℝ) ≤
      (T.card+5:ℝ)*Real.sqrt F + price W.card F + price bad.card (span N Q) := by
  have : NeZero N := ⟨by omega⟩
  have r := gap (show 0 < h by have := st.room.large; omega) lo hi
  have inside : ∀ a ∈ S, a ∈ seg N := by
    intro a ha
    have := l.tight a ha
    have := (l.room.safe a ha).1
    apply in_seg.mpr
    omega
  let X := S.image fun a : ℤ => (a : ZMod N)
  obtain ⟨B,sb,pb⟩ := patch hn (starts F W) 1 F
  obtain ⟨C,sc,pc⟩ := patch hn bad Q (span N Q)
  refine ⟨X ∪ B ∪ C,?_,?_⟩
  · intro a
    have x : (a.val:ℤ) ∈ seg N :=
      in_seg.mpr ⟨by positivity,by exact_mod_cast ZMod.val_lt a⟩
    obtain ⟨y,e,c⟩ := finish_block l st lo hi qn x
    rw [Int.cast_natCast,ZMod.natCast_zmod_val] at e
    rw [← e]
    rcases c with u|u|u
    · exact (mod_pair u inside).mono (subset_union_left.trans subset_union_left)
    · exact (pb _ u).mono (subset_union_right.trans subset_union_left)
    · exact (pc _ u).mono subset_union_right
  · have small : (starts F W).card ≤ W.card := card_image_le
    have ss : ((starts F W).card:ℝ) ≤ W.card := by exact_mod_cast small
    have bs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ss (Nat.cast_nonneg F))
    have a : (X ∪ B ∪ C).card ≤ S.card + B.card + C.card :=
      (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
        (Nat.add_le_add card_image_le le_rfl)) le_rfl)
    have ap : ((X ∪ B ∪ C).card:ℝ) ≤ (S.card:ℝ) + B.card + C.card := by exact_mod_cast a
    unfold price
    linarith only [ap,sb,sc,ss,bs,l.cost]

end Strict


namespace Strict

variable {N h H F Q d b R : ℕ} {s : ℝ} {T S bad cut : Finset ℤ}

theorem price_bound (hs : 0 < s) (dr : (d:ℝ) ≤ R) (db : (d:ℝ)*b ≤ s^2*N) :
    price d b ≤ 4*s*Real.sqrt N+2*((R:ℝ)+1) := by
  have p : Real.sqrt ((d:ℝ)*b) ≤ s*Real.sqrt N := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact db
  unfold price
  linarith only [dr,p]

theorem cost_bad (hs : 0 < s) (hH : 1 ≤ H) (bH : 4 ≤ s^2*H) (qn : Q ≤ N)
    (l : Lifted h H F Q T S bad cut) :
    price bad.card (span N Q) ≤ 4*s*Real.sqrt N+2*((Q:ℝ)+1) := by
  have dr : bad.card ≤ Q := (Nat.le_mul_of_pos_left _ hH).trans l.budget
  apply price_bound hs (by exact_mod_cast dr)
  have a := (Nat.mul_le_mul_right (span N Q) l.budget).trans (span_bound N l.step.pos qn).2
  have az : (H:ℝ)*bad.card*span N Q ≤ 4*(N:ℝ) := by exact_mod_cast a
  have hp : (0:ℝ) < H := by exact_mod_cast (show 0 < H from hH)
  apply le_of_mul_le_mul_left _ hp
  linarith only [az,mul_le_mul_of_nonneg_right bH (Nat.cast_nonneg N)]

theorem cost_blocks (hs : 0 < s) (sm : s ≤ 1) (db : (d:ℝ) ≤ s^2*h) (F : ℕ) :
    price d F ≤ 4*s*Real.sqrt (h*F:ℕ)+2*((h:ℝ)+1) := by
  apply price_bound hs
  · have ss : s^2 ≤ 1 := by nlinarith
    exact db.trans ((mul_le_mul_of_nonneg_right ss (Nat.cast_nonneg h)).trans_eq (one_mul _))
  · rw [Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right db (by positivity)

theorem compare_scale (hs : 0 < s) (sm : s ≤ 1) (large : 2 ≤ s*h)
    (hi : (h-1)*F < N) :
    Real.sqrt (h*F:ℕ) ≤ (1+s)*Real.sqrt N := by
  have hp : 1 ≤ h := by
    by_contra! he
    have : h = 0 := by omega
    norm_num [this] at large
  have r : (h:ℝ) ≤ (1+s)*↑(h-1:ℕ) := by
    rw [Nat.cast_sub hp,Nat.cast_one]
    linarith only [sm,large]
  have b : (↑(h-1:ℕ):ℝ)*F ≤ N := by exact_mod_cast hi.le
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [Nat.cast_mul,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (1+s)*↑(h-1:ℕ)*F := mul_le_mul_of_nonneg_right r (by positivity)
    _ ≤ (1+s)*N := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left b (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem total_cost (hs : 0 < s) (sm : s ≤ 1)
    (large : 2 ≤ s*h) (extra : 5 ≤ s * Real.sqrt h)
    (hH : 1 ≤ H) (bH : 4 ≤ s^2*H) (qn : Q ≤ N)
    (lo : 2*((h:ℝ)+1)+2*((Q:ℝ)+1) ≤ s*Real.sqrt N)
    (hi : (h-1)*F < N) (l : Lifted h H F Q T S bad cut)
    (db : (d:ℝ) ≤ s^2*h) (tc : (T.card:ℝ) ≤ (Real.sqrt 2+s^2)*Real.sqrt h) :
    (T.card+5:ℝ)*Real.sqrt F + price d F + price bad.card (span N Q)
      ≤ (Real.sqrt 2+19*s)*Real.sqrt N := by
  have ss : s^2 ≤ s := by nlinarith
  have sz : (T.card+5:ℝ)*Real.sqrt F ≤ (Real.sqrt 2+2*s)*Real.sqrt (h*F:ℕ) := by
    rw [Nat.cast_mul,Real.sqrt_mul (by positivity),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [tc,extra,mul_le_mul_of_nonneg_right ss (Real.sqrt_nonneg h)])
      (by positivity)
  have z := mul_le_mul_of_nonneg_left (compare_scale hs sm large hi)
    (by positivity : 0 ≤ Real.sqrt 2+6*s)
  have rt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have slack : (Real.sqrt 2+6*s)*(1+s)+5*s ≤ Real.sqrt 2+19*s := by
    linarith only [ss,mul_le_mul_of_nonneg_right rt hs.le]
  linarith only [sz,cost_blocks hs sm db F,cost_bad hs hH bH qn l,lo,z,
    mul_le_mul_of_nonneg_right slack (Real.sqrt_nonneg N)]

end Strict

/-! ## 16. Pair counts, the all-orders theorem and primes -/

namespace Strict

theorem pair_count {α β : Type*} [Fintype β] (f : α → α → β)
    (sym : ∀ x y, f x y = f y x) (A : Finset α)
    (cov : ∀ z, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ f x y = z) :
    2*Fintype.card β + A.card ≤ A.card^2 := by
  classical
  let I := fun B : Finset α => B.offDiag.image (fun p => f p.1 p.2)
  have b (B : Finset α) : 2*(I B).card + B.card ≤ B.card^2 := by
    induction B using Finset.induction_on with
    | empty => simp [I]
    | @insert a B ha ih =>
      have sub : I (insert a B) ⊆ I B ∪ B.image (f a) := by
        intro z hz
        obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hz
        obtain ⟨h₁,h₂,ne⟩ := mem_offDiag.mp hx
        change x ≠ y at ne
        rcases mem_insert.mp h₁ with e|xb
        · change x=a at e
          subst x
          exact mem_union_right _ (mem_image_of_mem _ ((mem_insert.mp h₂).resolve_left ne.symm))
        rcases mem_insert.mp h₂ with e|yb
        · change y=a at e
          subst y
          exact mem_union_right _ (mem_image.mpr ⟨x,xb,sym a x⟩)
        exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨xb,yb,ne⟩,rfl⟩)
      have le := (card_le_card sub).trans
        ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le))
      rw [card_insert_of_notMem ha]
      nlinarith only [ih,le]
  have eq : I A = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨a,ha,b,hb,d,e⟩ := cov z
    exact mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,d⟩,e⟩
  simpa only [eq,card_univ] using b A

theorem root_lower {n k : ℕ} (h : 2*n ≤ k^2) :
    Real.sqrt 2 * Real.sqrt n ≤ (k:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
  exact_mod_cast h

theorem lower {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (f : Full A) :
    2*N + A.card ≤ A.card^2 := by
  simpa only [ZMod.card] using pair_count (·+·) add_comm A f

end Strict


namespace Strict

/-- The size bound holds for every sufficiently large prescribed modulus. -/
theorem upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset (ZMod N), Full A ∧
      (A.card:ℝ) < (Real.sqrt 2+ε)*Real.sqrt N := by
  let s := min (ε/20) 1
  have hs : 0 < s := lt_min (by positivity) zero_lt_one
  have sm : s ≤ 1 := min_le_right ..
  have sh : 19*s < ε := by linarith only [he,show s ≤ ε/20 from min_le_left ..]
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_root hs 5)
  obtain ⟨J,_,hj⟩ := budget hs 2
  obtain ⟨h,hh,T,U,W,st,db,tc⟩ := quality (pow_pos hs 2) (K+J)
  have lh : 2 ≤ s*h := hj.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show J ≤ h by omega)) hs.le)
  obtain ⟨H,hH,bH⟩ := budget (pow_pos hs 2) 4
  obtain ⟨Q,_,lift⟩ := lift_all st.room H
  filter_upwards [lift,eventually_ge_atTop 3,eventually_ge_atTop Q,
    eventually_root hs (2*((h:ℝ)+1)+2*((Q:ℝ)+1))] with N c hn qn low
  obtain ⟨F,S,bad,cut,lo,hi,l⟩ := c
  obtain ⟨A,cov,sz⟩ := assemble hn l st lo hi qn
  have cost := total_cost hs sm lh (hK h (by omega)) hH bH qn low hi l db tc
  have pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < N by omega))
  exact ⟨A,cov,(sz.trans cost).trans_lt (mul_lt_mul_of_pos_right (by linarith only [sh]) pos)⟩

/-- Sharp strict two-bases in all large cyclic groups. -/
theorem all_orders :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∃ A : Finset (ZMod N),
        (∀ z : ZMod N, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x + y = z) ∧
        |(A.card : ℝ) / Real.sqrt N - Real.sqrt 2| < ε := by
  intro ε he
  filter_upwards [upper he,eventually_gt_atTop 0] with N a hn
  have : NeZero N := ⟨hn.ne'⟩
  obtain ⟨A,hA,sz⟩ := a
  have p := Real.sqrt_pos.mpr (show (0:ℝ) < N by exact_mod_cast hn)
  have lb := root_lower (show 2*N ≤ A.card^2 by have := lower hA; omega)
  exact ⟨A,hA,abs_lt.mpr ⟨by linarith only [he,(le_div_iff₀ p).mpr lb],
    by linarith only [(div_lt_iff₀ p).mpr sz]⟩⟩

end Strict
end
/-! # II. Difference bases of prescribed order -/
open Finset Filter
open scoped BigOperators Topology
noncomputable section

/-! ## 1. Integer marks and signed division -/

namespace CyclicBasis

/-- Integer marks whose differences meet every class. -/
def Full (m : ℕ) (A : Finset ℤ) : Prop :=
  ∀ x : ℤ, ∃ a ∈ A, ∃ b ∈ A, x ≡ a - b [ZMOD (m : ℤ)]

def box (m : ℕ) := Ico (0 : ℤ) (m : ℤ)

@[simp] lemma mem_box {m : ℕ} {x : ℤ} : x ∈ box m ↔ 0 ≤ x ∧ x < (m : ℤ) :=
  mem_Ico

@[simp] lemma card_box (m : ℕ) : (box m).card = m := by simp [box]

def joinMarks (m : ℕ) (A B : Finset ℤ) :=
  (A ×ˢ B).image (fun p => p.1 + (m : ℤ) * p.2)

lemma size_join (m) (A B) : (joinMarks m A B).card ≤ A.card * B.card :=
  card_image_le.trans_eq (card_product _ _)

lemma pair_join {A B : Finset ℤ} {x y : ℤ} (m : ℕ)
    (h : ∃ a ∈ A, ∃ b ∈ A, x = a-b) (j : ∃ a ∈ B, ∃ b ∈ B, y = a-b) :
    ∃ a ∈ joinMarks m A B, ∃ b ∈ joinMarks m A B, x + m*y = a-b := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  obtain ⟨c,hc,d,hd,rfl⟩ := j
  refine ⟨_,mem_image.mpr ⟨(a,c),mem_product.mpr ⟨ha,hc⟩,rfl⟩,
    _,mem_image.mpr ⟨(b,d),mem_product.mpr ⟨hb,hd⟩,rfl⟩, ?_⟩
  dsimp
  ring

structure Digit (m : ℕ) where
  pos : 0 < m
  A : Finset ℤ
  T : ℤ → ℤ
  step : ∀ x : ℤ, ∃ a ∈ A, ∃ b ∈ A, x - m*T x = a-b
  small : ∀ x, -(m : ℤ) < x - m*T x ∧ x - m*T x < m
  shift : ∀ x j, T (x + m*j) = T x + j

namespace Digit
variable {m : ℕ} (d : Digit m)

lemma stable {x y : ℤ} (h : |x-y| ≤ 2) : |d.T x - d.T y| ≤ 2 := by
  rw [abs_le] at *
  have hm : (0 : ℤ) < m := by exact_mod_cast d.pos
  obtain ⟨h1,h2⟩ := d.small x
  obtain ⟨h3,h4⟩ := d.small y
  constructor
  · apply le_of_mul_le_mul_left _ hm
    linarith
  · apply le_of_mul_le_mul_left _ hm
    linarith

lemma maps {a x : ℤ} (h : 0 ≤ x ∧ x ≤ m*a) : 0 ≤ d.T x ∧ d.T x ≤ a := by
  have hm : (0 : ℤ) < m := by exact_mod_cast d.pos
  obtain ⟨l,r⟩ := d.small x
  constructor
  · by_contra! bad
    have := mul_le_mul_of_nonneg_left (show d.T x ≤ -1 by omega) hm.le
    linarith
  · by_contra! bad
    have := mul_le_mul_of_nonneg_left (show a+1 ≤ d.T x by omega) hm.le
    linarith

def tower (d : Digit m) : ℕ → Finset ℤ
  | 0 => {0}
  | k+1 => joinMarks m d.A (tower d k)

lemma tower_size (k) : (d.tower k).card ≤ d.A.card ^ k := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    rw [tower, pow_succ']
    exact (size_join ..).trans (Nat.mul_le_mul_left _ ih)

lemma expand (k : ℕ) (x : ℤ) (h : d.T^[k] x = 0) :
    ∃ a ∈ d.tower k, ∃ b ∈ d.tower k, x = a-b := by
  induction k generalizing x with
  | zero => simp_all [tower]
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    simpa [tower] using pair_join m (d.step x) (ih _ h)

lemma shift_iter (k : ℕ) (x j : ℤ) :
    d.T^[k] (x + (m : ℤ)^k*j) = d.T^[k] x + j := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, Function.iterate_succ_apply,
      d.shift, ih, Function.iterate_succ_apply]

lemma last (k : ℕ) {z : ℤ} (hz : 0 ≤ z ∧ z ≤ (m : ℤ)^k) :
    0 ≤ d.T^[k] z ∧ d.T^[k] z ≤ 1 := by
  induction k generalizing z with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ'] at hz
    rw [Function.iterate_succ_apply]
    exact ih (d.maps hz)

end Digit
end CyclicBasis

/-! ## 2. Absorbing errors and changing the modulus -/

namespace CyclicBasis

namespace Digit
variable {m : ℕ} (d : Digit m)

def Locks (G : Finset ℤ) : Prop :=
  ∀ x y : ℤ, x % (m : ℤ) ∈ G → |y-x| ≤ 2 → d.T y = d.T x

theorem absorb (G : Finset ℤ) (lock : d.Locks G) (k : ℕ) :
    ∃ E : Finset ℤ, E.card ≤ ((box m \ G).card)^k ∧
    ∀ z : ℤ, z % ((m : ℤ)^k) ∉ E → ∀ x : ℤ, |x-z| ≤ 2 →
      d.T^[k] x = d.T^[k] z := by
  induction k with
  | zero => exact ⟨{0},by simp,by simp⟩
  | succ k ih =>
    obtain ⟨E,hE,he⟩ := ih
    let F := fun p : ℤ × ℤ =>
      (p.1 - m*d.T p.1 + m*p.2) % ((m : ℤ)^(k+1))
    refine ⟨((box m \ G) ×ˢ E).image F, card_image_le.trans ?_, ?_⟩
    · rw [card_product,pow_succ']
      exact Nat.mul_le_mul_left _ hE
    intro z hz x hx
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    by_cases hg : z % (m : ℤ) ∈ G
    · rw [lock _ _ hg hx]
    refine he (d.T z) (fun h => hz ?_) _ (d.stable hx)
    have hm : (0:ℤ) < m := by exact_mod_cast d.pos
    have hr : z % (m : ℤ) ∈ box m :=
      mem_box.mpr ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩
    refine mem_image.mpr ⟨(_, _),mem_product.mpr ⟨mem_sdiff.mpr ⟨hr,hg⟩, h⟩, ?_⟩
    have hs : d.T z = d.T (z % m) + z / m := by
      simpa only [Int.emod_add_mul_ediv] using d.shift (z % m) (z / m)
    dsimp [F]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    refine ⟨-(d.T z / (m:ℤ)^k), ?_⟩
    rw [Int.emod_def (d.T z),hs,Int.emod_def z]
    ring

theorem transfer {B : ℕ} (b : Digit B) (k : ℕ) (N : ℕ)
    (lo : (m:ℤ)^k*B - N < B) (hi : (N:ℤ) ≤ (m:ℤ)^k*B)
    (z t : ℤ) (hz : 0 ≤ z ∧ z < (m:ℤ)^k) (ht : t ∈ box B)
    (sync : ∀ x, |x-z| ≤ 2 → d.T^[k] x = d.T^[k] z) :
    ∃ a ∈ joinMarks B b.A (d.tower k), ∃ c ∈ joinMarks B b.A (d.tower k),
      t+B*z ≡ a-c [ZMOD (N:ℤ)] := by
  let R := (m:ℤ)^k*B - N
  have hr : 0 ≤ R := sub_nonneg.mpr hi
  obtain ⟨t0,t1⟩ := mem_box.mp ht
  have u := b.maps (a:=1) (x:=t) ⟨t0,by linarith⟩
  have v := b.maps (a:=2) (x:=t+R) ⟨by linarith,by unfold R; linarith⟩
  have hu := sync (b.T t+z) (by rw [abs_le]; omega)
  have hv := sync (b.T (t+R)+z) (by rw [abs_le]; omega)
  have hl := d.last k ⟨hz.1,hz.2.le⟩
  have key (x : ℤ) (hx : d.T^[k] (b.T x) = 0) :
      ∃ a ∈ joinMarks B b.A (d.tower k), ∃ c ∈ joinMarks B b.A (d.tower k), x = a-c := by
    simpa using pair_join B (b.step x) (d.expand k _ hx)
  by_cases h : d.T^[k] z = 0
  · obtain ⟨a,ha,c,hc,eq⟩ := key (t+B*z) (by rw [b.shift,hu,h])
    exact ⟨_,ha,_,hc,eq ▸ Int.ModEq.refl _⟩
  · have e : t+B*z-N = t+R + B*(z + (m:ℤ)^k*(-1)) := by unfold R; ring
    obtain ⟨a,ha,c,hc,eq⟩ := key (t+B*z-N) (by
      rw [e,b.shift,← add_assoc,d.shift_iter,hv]
      omega)
    refine ⟨_,ha,_,hc,Int.modEq_iff_dvd.mpr ⟨-1,?_⟩⟩
    linarith
end Digit
end CyclicBasis

/-! ## 3. Choosing a translate by averaging -/

namespace CyclicBasis

variable {m : ℕ}

def residue (m : ℕ) (x : ℤ) := x % (m:ℤ)

lemma in_box (hm : 0 < m) (x : ℤ) : residue m x ∈ box m := by
  have h : (0:ℤ) < m := by exact_mod_cast hm
  exact mem_box.mpr ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩

lemma perm_shift (_hm : 0 < m) (a : ℤ) :
    Set.InjOn (fun s => residue m (a+s)) ↑(box m) := by
  intro x hx y hy eq
  have he : x ≡ y [ZMOD (m:ℤ)] := Int.ModEq.add_left_cancel' a eq
  obtain ⟨l,u⟩ := mem_box.mp hx
  obtain ⟨l',u'⟩ := mem_box.mp hy
  change x % (m:ℤ) = y % (m:ℤ) at he
  rwa [Int.emod_eq_of_lt l u,Int.emod_eq_of_lt l' u'] at he

def safe (m : ℕ) (a : ℤ → ℤ) (s r : ℤ) : Prop :=
  ∀ e ∈ Icc (-2:ℤ) 2, r+e ≤ residue m (a (r+e)+s)

lemma rotation (hm : 256 ≤ m) (a : ℤ → ℤ) :
    ∃ (s : ℤ) (G : Finset ℤ), G ⊆ box m ∧ m ≤ 32*G.card ∧
      ∀ r ∈ G, 2 ≤ r ∧ r+2 < (m:ℤ) ∧ safe m a s r := by
  classical
  let R := Ico (2:ℤ) ((m:ℤ)/8-2)
  let S := box m
  let W := Icc (-2:ℤ) 2
  have nr : R.card = m/8-4 := by simp [R]; omega
  have ns : S.card = m := card_box m
  have nw : W.card = 5 := by decide
  have hpos : S.Nonempty := card_pos.mp (by omega)
  have row (r : ℤ) (hr : r ∈ R) :
      8 * (S.filter fun s => safe m a s r).card ≥ 3*m := by
    let bad (e : ℤ) := S.filter fun s => residue m (a (r+e)+s) < r+e
    have bound (e : ℤ) (he : e ∈ W) : (bad e).card ≤ m/8 := by
      rw [← card_box (m/8)]
      apply card_le_card_of_injOn (fun s => residue m (a (r+e)+s))
      · intro s hs
        have h := (mem_filter.mp hs).2
        have l := (mem_box.mp (in_box (show 0 < m by omega) (a (r+e)+s))).1
        have ha := mem_Ico.mp hr
        have hb := mem_Icc.mp he
        exact mem_box.mpr ⟨l, by change residue m (a (r+e)+s) < ((m/8:ℕ):ℤ); omega⟩
      · exact (perm_shift (by omega : 0 < m) _).mono (filter_subset _ _)
    have sub : S ⊆ (S.filter fun s => safe m a s r) ∪ W.biUnion bad := by
      intro s hs
      by_cases h : safe m a s r
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
      unfold safe at h
      push Not at h
      obtain ⟨e,he,h⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨hs,h⟩⟩)
    have h1 := (card_le_card sub).trans (card_union_le _ _)
    have h2 := (card_biUnion_le (s:=W) (t:=bad)).trans (sum_le_sum bound)
    rw [sum_const, smul_eq_mul,nw] at h2
    omega
  let G (s : ℤ) := R.filter fun r => safe m a s r
  have tot : ∑ s ∈ S, m ≤ ∑ s ∈ S, 32*(G s).card := by
    have h := sum_le_sum row
    simp only [sum_const,smul_eq_mul,← mul_sum] at h
    have he : (∑ s ∈ S, (G s).card) =
        ∑ r ∈ R, (S.filter fun s => safe m a s r).card := by
      simp only [G, card_filter]
      rw [sum_comm]
    rw [sum_const,smul_eq_mul,← mul_sum,he,ns]
    have rr : m ≤ 12*R.card := by omega
    nlinarith
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le hpos tot
  refine ⟨s,G s,?_,hs,?_⟩
  · intro x hx
    have h := mem_Ico.mp (mem_filter.mp hx).1
    exact mem_box.mpr (by omega)
  intro r hr
  obtain ⟨h,e⟩ := mem_filter.mp hr
  have := mem_Ico.mp h
  exact ⟨by omega,by omega,e⟩


lemma build_digit (hm : 256 ≤ m) {A : Finset ℤ} (ha : Full m A) :
    ∃ (d : Digit m) (G : Finset ℤ), d.A.card ≤ A.card ∧
      32*(box m \ G).card ≤ 31*m ∧ d.Locks G := by
  classical
  unfold Full at ha
  choose a ha b hb he using ha
  obtain ⟨s,G,sub,sz,safeG⟩ := rotation hm a
  have hp : (0:ℤ) < m := by omega
  let w := fun t => residue m (t+s)
  let f := fun r => w (a r) - w (b r)
  have hw (t) : w t ∈ box m := in_box (by omega) _
  have hw' (t) : w t ≡ t+s [ZMOD (m:ℤ)] := Int.emod_emod _ _
  have hf (r) : f r ≡ r [ZMOD (m:ℤ)] := by
    apply ((hw' (a r)).sub (hw' (b r))).trans
    simpa using (he r).symm
  let T := fun x => (x - f (x % (m:ℤ))) / (m:ℤ)
  have spec (x : ℤ) : x - (m:ℤ)*T x = f (x % (m:ℤ)) := by
    have h : f (x % (m:ℤ)) ≡ x [ZMOD (m:ℤ)] :=
      (hf _).trans (Int.emod_emod _ _)
    have := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp h)
    unfold T
    linarith
  have sh (x j : ℤ) : T (x+m*j) = T x+j := by
    have h := spec (x+m*j)
    rw [Int.add_mul_emod_self_left] at h
    apply mul_left_cancel₀ hp.ne'
    linarith [spec x]
  let d : Digit m := {
    pos := by omega
    A := A.image w
    T := T
    step := by
      intro x
      exact ⟨_,mem_image_of_mem _ (ha (x % m)),_,mem_image_of_mem _ (hb (x % m)),spec x⟩
    small := by
      intro x
      rw [spec]
      unfold f
      have := mem_box.mp (hw (a (x%m)))
      have := mem_box.mp (hw (b (x%m)))
      omega
    shift := sh }
  refine ⟨d,G,card_image_le,?_,?_⟩
  · rw [card_sdiff_of_subset sub,card_box]
    omega
  intro x y hx hy
  obtain ⟨l,u,h⟩ := safeG _ hx
  have zero (e : ℤ) (he : |e| ≤ 2) : T (x%m + e) = 0 := by
    rw [abs_le] at he
    let r := x%m + e
    have hr : 0 ≤ r ∧ r < (m:ℤ) := by unfold r; omega
    have hl : r ≤ w (a r) := h e (mem_Icc.mpr he)
    have hb' : w (a r)-r ≡ w (b r) [ZMOD (m:ℤ)] := by
      rw [Int.modEq_iff_dvd]
      convert Int.modEq_iff_dvd.mp (hf r) using 1
      unfold f
      ring
    have hu := mem_box.mp (hw (a r))
    have hv := mem_box.mp (hw (b r))
    change (w (a r)-r) % (m:ℤ) = w (b r) % m at hb'
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt hv.1 hv.2] at hb'
    have hh := spec r
    rw [Int.emod_eq_of_lt hr.1 hr.2] at hh
    unfold f at hh
    change T r = 0
    apply mul_left_cancel₀ hp.ne'
    linarith
  change T y = T x
  have h1 := sh (x%m+(y-x)) (x/m)
  have h2 := sh (x%m+0) (x/m)
  rw [zero _ hy, show x%m+(y-x)+m*(x/m) = y by linarith [Int.emod_add_mul_ediv x (m:ℤ)]] at h1
  rw [zero 0 (by norm_num),add_zero,Int.emod_add_mul_ediv] at h2
  exact h1.trans h2.symm

end CyclicBasis

/-! ## 4. Singer sets from the cubic finite field -/

namespace CyclicBasis

open Polynomial

def period (q : ℕ) := q^2+q+1

lemma period_pos (q) : 0 < period q := Nat.succ_pos _

/-- The equation for a trace-zero element after division by that element. -/
lemma trace_root {K : Type} [Field K] {q : ℕ} (hq : 2 ≤ q) {x : K} (hx : x ≠ 0)
    (h : x+x^q+(x^q)^q = 0) : 1+x^(q-1)+(x^(q-1))^(q+1) = 0 := by
  apply mul_right_cancel₀ hx
  rw [add_mul, add_mul, one_mul,zero_mul,← pow_succ,← pow_mul,← pow_succ,
    Nat.sub_add_cancel (by omega : 1 ≤ q),show (q-1)*(q+1)+1=q*q by
      have he : q-1+1=q := by omega
      nlinarith, pow_mul]
  exact h

lemma root_bound {K : Type} [Field K] [DecidableEq K] (w : Kˣ) {m q : ℕ}
    (hw : orderOf w = m) :
    ((range m).filter fun i =>
      (1 : K) + (w : K)^i + ((w : K)^i)^(q+1) = 0).card ≤ q+1 := by
  classical
  let P : K[X] := 1+X+X^(q+1)
  have hp : P ≠ 0 := by
    intro he
    have := congrArg (eval (0:K)) he
    simp [P] at this
  have deg : P.natDegree ≤ q+1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      simp
    · simp
  apply le_trans _ ((Multiset.toFinset_card_le P.roots).trans ((card_roots' P).trans deg))
  refine card_le_card_of_injOn (fun i => (w:K)^i) ?_ ?_
  · intro i hi
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hp]
    simpa [P] using (mem_filter.mp hi).2
  · intro i hi j hj e
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    have he : w^i = w^j := Units.ext (by simpa using e)
    rwa [pow_inj_mod,hw,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] at he

theorem singer (p k : ℕ) (hp : Nat.Prime p) (hk : 0 < k) :
    ∃ A : Finset ℤ, Full (period (p^k)) A ∧ A.card ≤ p^k+1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p (3*k)
  let q := p^k
  let m := period q
  have hm : 1 < m := by
    have : 0 < q := pow_pos hp.pos _
    unfold m period
    omega
  have hq : 2 ≤ q := hp.two_le.trans (Nat.le_self_pow hk.ne' p)
  have hK : Nat.card K = q^3 := by
    rw [GaloisField.card _ _ (by omega),Nat.mul_comm,pow_mul]
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=Kˣ)
  have ord : orderOf g = (q-1)*m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,hK]
    unfold m period
    have := Nat.sub_add_cancel (show 1 ≤ q by omega)
    have e : q^3 = (q-1)*(q^2+q+1)+1 := by
      have a := congrArg (fun x : ℕ => x*(q^2+q+1)) this
      nlinarith
    omega
  let w := g^(q-1)
  have hw : orderOf w = m := by
    have h : orderOf g ≠ 0 := by rw [ord]; exact (Nat.mul_pos (by omega) (by omega)).ne'
    have hd : m ∣ orderOf g := by rw [ord]; exact dvd_mul_left _ _
    simpa only [ord,Nat.mul_div_cancel _ (by omega : 0 < m)] using orderOf_pow_orderOf_div h hd
  let S := (range m).filter fun i =>
    (1:K)+(w:K)^i+((w:K)^i)^(q+1)=0
  let A := S.image (fun n : ℕ => (n:ℤ))
  have memA (j : ℕ) (h : (g:K)^j + ((g:K)^j)^q + (((g:K)^j)^q)^q = 0) :
      ((j % m : ℕ):ℤ) ∈ A := by
    have e : w^(j%m) = w^j := by rw [pow_inj_mod,hw,Nat.mod_mod]
    have v : (w:K)^(j%m) = ((g:K)^j)^(q-1) := by
      rw [← Units.val_pow_eq_pow_val,e]
      simp only [w,Units.val_pow_eq_pow_val,← pow_mul,mul_comm]
    refine mem_image.mpr ⟨j%m,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩,rfl⟩
    rw [v]
    exact trace_root hq (pow_ne_zero _ (Units.ne_zero _)) h
  let : Fintype K := Fintype.ofFinite K
  let F := iterateFrobenius K p k
  have F3 (x : K) : F (F (F x)) = x := by
    change ((x^q)^q)^q = x
    rw [← pow_mul,← pow_mul,show q*(q*q)=q^3 by ring,← hK,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have cover (d : ℕ) (ld : 0 < d) (ud : d < m) :
      ∃ a ∈ A, ∃ b ∈ A, (d:ℤ) ≡ a-b [ZMOD (m:ℤ)] := by
    let c : K := (g:K)^d
    have hc : F c ≠ c := by
      intro eq
      change c^q = c at eq
      have he : c^(q-1) = 1 := by
        apply mul_right_cancel₀ (show c ≠ 0 from pow_ne_zero _ (Units.ne_zero _))
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q),eq,one_mul]
      have hu : w^d = 1 := by
        apply Units.ext
        simp only [w,Units.val_pow_eq_pow_val,Units.val_one,← pow_mul]
        rw [mul_comm (q-1) d,pow_mul]
        exact he
      have := orderOf_dvd_iff_pow_eq_one.mpr hu
      rw [hw] at this
      exact (not_le_of_gt ud) (Nat.le_of_dvd ld this)
    let y := F c - F (F c)
    have hy : y ≠ 0 := sub_ne_zero.mpr (fun e => hc (F.injective e.symm))
    obtain ⟨j,hj⟩ : Units.mk0 y hy ∈ Submonoid.powers g := by
      rw [mem_powers_iff_mem_zpowers]
      apply hg
    have e : (g:K)^j = y := by simpa using congrArg Units.val hj
    have h1 : F (F y) + F y + y = 0 := by
      simp only [y,map_sub,F3]
      ring
    have h2 : c*y + F (c*y) + F (F (c*y)) = 0 := by
      simp only [y,map_mul,map_sub,F3]
      ring
    have a := memA (d+j) (by rw [pow_add,e]; exact h2)
    have b := memA j (by rw [e]; change y+F y+F (F y)=0; linear_combination h1)
    refine ⟨_,a,_,b,?_⟩
    rw [Int.natCast_emod,Int.natCast_emod,Int.natCast_add]
    have hleft : ((d:ℤ)+j)%m ≡ (d:ℤ)+j [ZMOD (m:ℤ)] := Int.emod_emod _ _
    have hright : (j:ℤ)%m ≡ j [ZMOD (m:ℤ)] := Int.emod_emod _ _
    simpa using (hleft.sub hright).symm
  refine ⟨A,?_,card_image_le.trans (root_bound w (q:=q) hw)⟩
  intro x
  let d := (x%(m:ℤ)).toNat
  have hp' : 0 < (m:ℤ) := by omega
  have ed : (d:ℤ) = x%m := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have hd : d < m := by have := Int.emod_lt_of_pos x hp'; omega
  have eq : x ≡ (d:ℤ) [ZMOD (m:ℤ)] := by rw [ed]; exact (Int.emod_emod _ _).symm
  by_cases h : d = 0
  · obtain ⟨a,ha,_⟩ := cover 1 (by decide) hm
    exact ⟨a,ha,a,ha,by simpa [h] using eq⟩
  obtain ⟨a,ha,b,hb,hc⟩ := cover d (by omega) hd
  exact ⟨_,ha,_,hb,eq.trans hc⟩
end CyclicBasis

/-! ## 5. Approximating every large scale -/

namespace CyclicBasis

def scale (a b : ℕ) : ℝ := 2^a*3^b

lemma scale_pos (a b : ℕ) : 0 < scale a b := by unfold scale; positivity

lemma uneven {i j : ℕ} (hij : i < j) (u v : ℕ) :
    scale i u ≠ scale j v := by
  unfold scale
  intro e
  have e' : 2^i*3^u = 2^j*3^v := by exact_mod_cast e
  rw [show j=i+(j-i) by omega, pow_add, mul_assoc] at e'
  have hh := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i) e'
  have h : 2 ∣ 3^u := by
    rw [hh]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j-i ≠ 0)) _
  have h3 := (by decide : Nat.Prime 2).dvd_of_dvd_pow h
  exact (by decide : ¬ 2 ∣ 3) h3

lemma ratio_close {c : ℝ} (hc : 1 < c) :
    ∃ a b i j, 1 < scale a b / scale i j ∧ scale a b / scale i j < c := by
  have cp : 0 < c := by linarith
  choose f hf using fun i : ℕ =>
    exists_nat_pow_near (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i))
      (by norm_num : (1:ℝ) < 3)
  let r (i : ℕ) := (2:ℝ)^i/3^f i
  have lo (i) : 1 ≤ r i := (one_le_div (by positivity)).mpr (hf i).1
  have hi (i) : r i < 3 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 3^f i)).mpr
    simpa [pow_succ'] using (hf i).2
  choose g hg using fun i => exists_nat_pow_near (lo i) hc
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3:ℝ) hc
  have maps : Set.MapsTo g ↑(range (n+1)) ↑(range n) := by
    intro i _
    exact mem_range.mpr ((pow_lt_pow_iff_right₀ hc).mp ((hg i).1.trans_lt ((hi i).trans hn)))
  obtain ⟨i,_,j,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by simp) maps
  have lt (a b : ℕ) (e : g a = g b) : scale a (f b) < c*scale b (f a) := by
    have hh : r a < c*r b := by
      apply (hg a).2.trans_le
      rw [e,pow_succ']
      exact mul_le_mul_of_nonneg_left (hg b).1 cp.le
    unfold r at hh
    rw [← mul_div_assoc] at hh
    have hh' := (div_lt_div_iff₀ (by positivity : 0 < (3:ℝ)^f a)
      (by positivity : 0 < (3:ℝ)^f b)).mp hh
    simpa only [scale,mul_assoc] using hh'
  have he : scale i (f j) ≠ scale j (f i) :=
    (lt_or_gt_of_ne ne).elim (fun h => uneven h _ _) (fun h => (uneven h _ _).symm)
  rcases lt_or_gt_of_ne he with h|h
  · exact ⟨j,f i,i,f j,(one_lt_div (scale_pos _ _)).mpr h,
      (div_lt_iff₀ (scale_pos _ _)).mpr (lt _ _ eq.symm)⟩
  · exact ⟨i,f j,j,f i,(one_lt_div (scale_pos _ _)).mpr h,
      (div_lt_iff₀ (scale_pos _ _)).mpr (lt _ _ eq)⟩

theorem dense_scale (K : ℕ) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ x : ℝ in atTop, ∃ a b, K ≤ a ∧ K ≤ b ∧ x ≤ scale a b ∧ scale a b ≤ c*x := by
  obtain ⟨a,b,i,j,l,u⟩ := ratio_close hc
  let r := scale a b / scale i j
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2:ℝ) l
  let z := scale K K * scale i j ^ n
  have zp : 0 < z := mul_pos (scale_pos ..) (pow_pos (scale_pos ..) _)
  filter_upwards [eventually_ge_atTop z] with x hx
  obtain ⟨h,lh,uh⟩ := exists_nat_pow_near ((one_le_div zp).mpr hx) (by norm_num : (1:ℝ) < 2)
  let y := (2:ℝ)^h*z
  have yp : 0 < y := mul_pos (by positivity) zp
  have low : y ≤ x := (le_div_iff₀ zp).mp lh
  have high : x < 2*y := by
    simpa only [pow_succ',mul_assoc,y] using (div_lt_iff₀ zp).mp uh
  obtain ⟨k,lk,uk⟩ := exists_nat_pow_near ((one_le_div yp).mpr low) l
  have kn : k+1 ≤ n := by
    have : r^k < r^n := lk.trans_lt (((div_lt_iff₀ yp).mpr high).trans hn)
    exact (pow_lt_pow_iff_right₀ l).mp this
  let t := k+1
  have e : scale (h+K+a*t+i*(n-t)) (K+b*t+j*(n-t)) = r^t*y := by
    have p := (pow_ne_zero t (scale_pos i j).ne')
    unfold r y z
    rw [div_pow,show n = t+(n-t) from (Nat.add_sub_of_le kn).symm,pow_add (scale i j) t (n-t)]
    rw [show t + (n-t) - t = n-t by omega]
    have eq : scale a b ^ t / scale i j ^ t *
        (2^h * (scale K K * (scale i j ^ t * scale i j ^ (n-t)))) =
        2^h * scale K K * scale a b ^ t * scale i j ^ (n-t) := by
      field_simp
    rw [eq]
    simp only [scale,pow_add,pow_mul,mul_pow]
    ring
  refine ⟨h+K+a*t+i*(n-t),K+b*t+j*(n-t),by omega,
    by omega, ?_,?_⟩
  · rw [e]
    exact ((div_lt_iff₀ yp).mp uk).le
  rw [e,show t=k+1 from rfl,pow_succ',mul_assoc]
  exact mul_le_mul u.le ((le_div_iff₀ yp).mp lk)
    (mul_pos (pow_pos (by linarith : 0 < r) _) yp).le (by linarith)
end CyclicBasis

/-! ## 6. Cyclic minimum and the finite repair bound -/

namespace CyclicBasis

/-- Minimum number of marks covering every cyclic displacement. -/
def delta (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset (ZMod n), A.card = k ∧
    ∀ x : ZMod n, ∃ a ∈ A, ∃ b ∈ A, x = a - b}

lemma lower {N : ℕ} (hn : 0 < N) : N ≤ delta N * delta N := by
  classical
  let : NeZero N := ⟨hn.ne'⟩
  have h : Set.Nonempty {k : ℕ | ∃ A : Finset (ZMod N), A.card = k ∧
      ∀ x : ZMod N, ∃ a ∈ A, ∃ b ∈ A, x = a - b} :=
    ⟨_,univ,rfl,fun x => ⟨x,mem_univ _,0,mem_univ _,(sub_zero _).symm⟩⟩
  obtain ⟨A,eq,ha⟩ := Nat.sInf_mem h
  have sub : (univ : Finset (ZMod N)) ⊆ (A ×ˢ A).image (fun p => p.1-p.2) := by
    intro x _
    obtain ⟨a,ha,b,hb,he⟩ := ha x
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he.symm⟩
  have he := (card_le_card sub).trans card_image_le
  rw [card_product,card_univ,ZMod.card,eq] at he
  exact he

lemma delta_le {N : ℕ} (hn : 0 < N) (A : Finset ℤ)
    (cov : ∀ d ∈ box N, ∃ a ∈ A, ∃ b ∈ A, d ≡ a-b [ZMOD (N:ℤ)]) :
    delta N ≤ A.card := by
  classical
  let : NeZero N := ⟨hn.ne'⟩
  let f : ℤ → ZMod N := fun x => x
  refine le_trans (b := (A.image f).card) (Nat.sInf_le ?_) card_image_le
  refine ⟨_,rfl,?_⟩
  intro x
  have h : (x.val:ℤ) ∈ box N := mem_box.mpr ⟨by positivity, by exact_mod_cast x.val_lt⟩
  obtain ⟨a,ha,b,hb,e⟩ := cov _ h
  refine ⟨_,mem_image_of_mem f ha,_,mem_image_of_mem f hb,?_⟩
  simpa [f] using (ZMod.intCast_eq_intCast_iff _ _ N).mpr e

lemma repair (B : ℕ) (E : Finset ℤ) :
    ∃ A : Finset ℤ, (A.card:ℝ) ≤ 2*Real.sqrt (E.card*B)+E.card+1 ∧
      ∀ z ∈ E, ∀ t ∈ box B, ∃ a ∈ A, ∃ b ∈ A, t+B*z = a-b := by
  let L := Nat.sqrt (E.card*B) + 1
  let Q := B/L+1
  let U := (box L).image (fun u => -u)
  let V := (E ×ˢ box Q).image (fun p => (B:ℤ)*p.1+L*p.2)
  have lp : 0 < L := Nat.succ_pos _
  refine ⟨U ∪ V,?_,?_⟩
  · have su : U.card ≤ L := card_image_le.trans_eq (card_box _)
    have sv : V.card ≤ E.card*Q := by
      apply card_image_le.trans
      rw [card_product,card_box]
    have h : E.card*(B/L) ≤ L-1 := by
      have x : E.card*B < L*L := by
        simpa only [L,pow_two] using Nat.lt_succ_sqrt (E.card*B)
      have hh := Nat.mul_le_mul_left E.card (Nat.div_mul_le_self B L)
      rw [← mul_assoc] at hh
      have h' := Nat.lt_of_mul_lt_mul_right (hh.trans_lt x)
      omega
    have ca : (U ∪ V).card ≤ 2*Nat.sqrt (E.card*B)+E.card+1 := by
      have := card_union_le U V
      rw [show Q=B/L+1 by rfl, mul_add, mul_one] at sv
      unfold L at *
      omega
    have ss : (Nat.sqrt (E.card*B):ℝ) ≤ Real.sqrt ((E.card:ℝ)*B) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast Nat.sqrt_le' (E.card*B)
    have cb : ((U ∪ V).card:ℝ) ≤ 2*(Nat.sqrt (E.card*B):ℝ)+E.card+1 := by exact_mod_cast ca
    linarith
  intro z hz t ht
  obtain ⟨l,u⟩ := mem_box.mp ht
  have l' : (0:ℤ) < L := by exact_mod_cast lp
  have hq : t/L ∈ box Q := by
    apply mem_box.mpr
    unfold Q
    rw [Int.natCast_add (B/L) 1, Int.natCast_one,Int.natCast_ediv B L]
    exact ⟨Int.ediv_nonneg l l'.le,by
      rw [Int.ediv_lt_iff_lt_mul l']
      have := Int.emod_lt_of_pos (B:ℤ) l'
      linarith [Int.emod_add_mul_ediv (B:ℤ) (L:ℤ)]⟩
  refine ⟨_,mem_union_right _ (mem_image.mpr ⟨(z,t/L),mem_product.mpr ⟨hz,hq⟩,rfl⟩),
    _,mem_union_left _ (mem_image_of_mem _ (in_box lp t)),?_⟩
  dsimp [residue]
  linarith [Int.emod_add_mul_ediv t (L:ℤ)]

theorem finite_bound {B m N : ℕ} (d : Digit m) (b : Digit B) (k : ℕ)
    (G : Finset ℤ) (lock : d.Locks G) (hn : 0 < N)
    (lo : (m:ℤ)^k*B - N < B) (hi : (N:ℤ) ≤ (m:ℤ)^k*B) :
    (delta N : ℝ) ≤ b.A.card * (d.A.card:ℝ)^k +
      (2*Real.sqrt ((((box m \ G).card:ℝ)^k)*B) + ((box m \ G).card:ℝ)^k + 1) := by
  obtain ⟨E,hE,he⟩ := d.absorb G lock k
  obtain ⟨A,sz,cov⟩ := repair B E
  let U := joinMarks B b.A (d.tower k)
  have us : U.card ≤ b.A.card*d.A.card^k :=
    (size_join ..).trans (Nat.mul_le_mul_left _ (d.tower_size k))
  have h : delta N ≤ (U ∪ A).card := by
    apply delta_le hn
    intro x hx
    obtain ⟨h0,h1⟩ := mem_box.mp hx
    have bp : (0:ℤ) < B := by exact_mod_cast b.pos
    have hz : 0 ≤ x/B ∧ x/B < (m:ℤ)^k :=
      ⟨Int.ediv_nonneg h0 bp.le,(Int.ediv_lt_iff_lt_mul bp).mpr (h1.trans_le hi)⟩
    have e := Int.emod_add_mul_ediv x (B:ℤ)
    by_cases hj : x/B ∈ E
    · obtain ⟨a,ha,c,hc,hac⟩ := cov _ hj _ (in_box b.pos x)
      exact ⟨_,mem_union_right _ ha,_,mem_union_right _ hc,
        congrArg (fun y => y%(N:ℤ)) (e.symm.trans hac)⟩
    have hsync := he (x/B) (by rw [Int.emod_eq_of_lt hz.1 hz.2]; exact hj)
    obtain ⟨a,ha,c,hc,hac⟩ := d.transfer b k N lo hi _ _ hz (in_box b.pos x) hsync
    exact ⟨_,mem_union_left _ ha,_,mem_union_left _ hc,(show x ≡ residue B x + B*(x/B) [ZMOD (N:ℤ)] from congrArg (fun y => y%(N:ℤ)) e.symm).trans hac⟩
  have hr : (E.card:ℝ) ≤ ((box m \ G).card:ℝ)^k := by exact_mod_cast hE
  have h' : (delta N:ℝ) ≤ b.A.card * (d.A.card:ℝ)^k + (A.card:ℝ) := by
    exact_mod_cast h.trans ((card_union_le _ _).trans (Nat.add_le_add us le_rfl))
  refine h'.trans (add_le_add le_rfl (sz.trans ?_))
  gcongr
end CyclicBasis

/-! ## 7. Choosing the two digit sizes -/

namespace CyclicBasis


lemma Full.join {m n : ℕ} {A B : Finset ℤ} (a : Full m A) (b : Full n B) :
    Full (m*n) (joinMarks m A B) := by
  intro x
  obtain ⟨u,hu,v,hv,h⟩ := a x
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp h.symm
  obtain ⟨r,hr,s,hs,e⟩ := b t
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp e.symm
  obtain ⟨i,hi,j,hj,eq⟩ := pair_join m
    (show ∃ a ∈ A, ∃ c ∈ A, u-v = a-c from ⟨_,hu,_,hv,rfl⟩)
    (show ∃ a ∈ B, ∃ c ∈ B, r-s = a-c from ⟨_,hr,_,hs,rfl⟩)
  refine ⟨i,hi,j,hj,Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨w,?_⟩)⟩
  rw [Int.natCast_mul,← eq]
  linear_combination ht + (m:ℤ)*hw

lemma seed_size (q : ℕ) : (q:ℝ) ≤ Real.sqrt (period q) ∧
    Real.sqrt (period q) ≤ (q:ℝ)+1 := by
  have he : (period q:ℝ) = (q:ℝ)^2+q+1 := by simp [period]
  rw [he]
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith [(Nat.cast_nonneg (α:=ℝ) q)])
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith [(Nat.cast_nonneg (α:=ℝ) q)]⟩

lemma threshold {c : ℝ} (hc : 1 < c) :
    ∃ K : ℕ, 0 < K ∧ ∀ p a : ℕ, 2 ≤ p → K ≤ a →
      256 ≤ period (p^a) ∧ (p:ℝ)^a+1 ≤ c*(p:ℝ)^a := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max 256 (1/(c-1))) (by norm_num : (1:ℝ)<2)
  refine ⟨k+1,by omega,?_⟩
  intro p a hp ha
  have hh := hk.trans_le ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show k ≤ a by omega)).trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp : (2:ℝ) ≤ p) a))
  obtain ⟨l,u⟩ := max_lt_iff.mp hh
  have ho : 256 < p^a := by exact_mod_cast l
  exact ⟨by unfold period; omega,by linarith [(div_lt_iff₀ (by linarith : 0 < c-1)).mp u]⟩

theorem bottom {c : ℝ} (hc : 1 < c) :
    ∀ᶠ x : ℝ in atTop, ∃ (B : ℕ) (b : Digit B), x ≤ Real.sqrt B ∧
      Real.sqrt B ≤ c^3*x ∧ (b.A.card:ℝ) ≤ c^3*x := by
  obtain ⟨K,hk,h⟩ := threshold hc
  filter_upwards [dense_scale K hc] with x hx
  obtain ⟨i,j,hi,hj,lo,up⟩ := hx
  obtain ⟨A,ha,sa⟩ := singer 2 i (by decide) (by omega)
  obtain ⟨B,hb,sb⟩ := singer 3 j (by decide) (by omega)
  obtain ⟨l1,u1⟩ := h 2 i le_rfl hi
  obtain ⟨l2,u2⟩ := h 3 j (by decide) hj
  norm_num at u1 u2
  have large : 256 ≤ period (2^i) * period (3^j) :=
    l1.trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨b,_,hs,_,_⟩ := build_digit large (ha.join hb)
  have e : (((2:ℕ)^i+1:ℕ):ℝ)*(((3:ℕ)^j+1:ℕ):ℝ) ≤ c^3*x := by
    push_cast
    calc
      _ ≤ c*2^i * (c*3^j) := mul_le_mul u1 u2 (by positivity) (mul_nonneg (by linarith) (by positivity))
      _ = c^2 * scale i j := by unfold scale; ring
      _ ≤ c^2 * (c*x) := mul_le_mul_of_nonneg_left up (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨l,r⟩ := seed_size (2^i)
  obtain ⟨l',r'⟩ := seed_size (3^j)
  refine ⟨_,b,?_,?_,?_⟩
  · rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
    apply lo.trans
    unfold scale
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using mul_le_mul l l' (by positivity) (by positivity)
  · rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
    refine le_trans ?_ e
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul r r' (by positivity) (by positivity)
  · apply le_trans _ e
    exact_mod_cast hs.trans ((size_join ..).trans (Nat.mul_le_mul sa sb))

lemma near_one {f : ℝ → ℝ} {y : ℝ} (hf : ContinuousAt f 1) (hy : f 1 < y) :
    ∃ t, 1 < t ∧ f t < y := by
  have h : ∀ᶠ t in 𝓝[>] (1:ℝ), f t < y :=
    (hf.eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds
  have u : ∀ᶠ t in 𝓝[>] (1:ℝ), 1 < t := self_mem_nhdsWithin
  exact (u.and h).exists

theorem top_digit {s : ℝ} (hs : 0 < s) :
    ∃ (m k : ℕ) (d : Digit m) (G : Finset ℤ), d.Locks G ∧
      (d.A.card:ℝ)^k + 2*Real.sqrt (((box m \ G).card:ℝ)^k) ≤
        (1+3*s)*Real.sqrt ((m^k:ℕ):ℝ) := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < s^2 by positivity)
    (by norm_num : (31:ℝ)/32 < 1)
  obtain ⟨t,ht,tu⟩ := near_one (f:=fun t => t^k) (y:=1+s)
    (by fun_prop) (by simp [hs])
  obtain ⟨K,lk,h⟩ := threshold ht
  obtain ⟨lm,um⟩ := h 2 K le_rfl le_rfl
  obtain ⟨A,ha,sa⟩ := singer 2 K (by decide) lk
  let m := period (2^K)
  obtain ⟨d,G,sd,sg,lock⟩ := build_digit lm ha
  refine ⟨m,k,d,G,lock,?_⟩
  have price : (d.A.card:ℝ) ≤ t * Real.sqrt m := by
    have hA : (d.A.card:ℝ) ≤ ((2:ℕ):ℝ)^K + 1 := by exact_mod_cast sd.trans sa
    exact hA.trans (um.trans (mul_le_mul_of_nonneg_left
      (by simpa using (seed_size (2^K)).1) (by linarith)))
  have main : (d.A.card:ℝ)^k ≤ (1+s)*Real.sqrt ((m^k:ℕ):ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) price k).trans
    have sq : Real.sqrt ((m:ℝ)^k) = (Real.sqrt m)^k := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),← pow_mul,
        Nat.mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity)]
    rw [mul_pow,Nat.cast_pow,sq]
    exact mul_le_mul_of_nonneg_right tu.le (by positivity)
  have aux : ((box m \ G).card:ℝ) ≤ 31/32*m := by
    have gg : 32*(((box m \ G).card):ℝ) ≤ 31*(m:ℝ) := by exact_mod_cast sg
    linarith
  have err : Real.sqrt (((box m \ G).card:ℝ)^k) ≤ s*Real.sqrt ((m^k:ℕ):ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity),Nat.cast_pow]
    apply (pow_le_pow_left₀ (by positivity) aux k).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hk.le (by positivity)
  linarith
end CyclicBasis

/-! ## 8. The asymptotic formula -/

namespace CyclicBasis

lemma fit {M B N : ℕ} {t : ℝ} (hm : 1 ≤ M) (hn : 0 < N)
    (ht : ((M:ℝ)-1)*t^6 < M)
    (hl : Real.sqrt N / Real.sqrt M ≤ Real.sqrt B)
    (hu : Real.sqrt B ≤ t^3 * (Real.sqrt N / Real.sqrt M)) :
    (M:ℤ)*B-N < B ∧ (N:ℤ) ≤ (M:ℤ)*B := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast hm
  have ms : 0 < Real.sqrt M := by positivity
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have hl' := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((div_le_iff₀ ms).mp hl) 2
  rw [mul_pow,Real.sq_sqrt np.le,Real.sq_sqrt mp.le, Real.sq_sqrt (by positivity)] at hl'
  rw [← mul_div_assoc] at hu
  have hu' := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ ms).mp hu) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt np.le,Real.sq_sqrt mp.le,
    Real.sq_sqrt (by positivity),← pow_mul] at hu'
  have h : ((M:ℝ)-1)*B < N := by
    apply lt_of_mul_lt_mul_right _ mp.le
    have h1 : 0 ≤ (M:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hm)
    calc
      _ = ((M:ℝ)-1)*(B*M) := by ring
      _ ≤ ((M:ℝ)-1)*(t^6*N) := mul_le_mul_of_nonneg_left hu' h1
      _ = ((M:ℝ)-1)*t^6*N := by ring
      _ < M*N := mul_lt_mul_of_pos_right ht np
      _ = _ := by ring
  have hr : (M:ℝ)*B-N < B ∧ (N:ℝ) ≤ (M:ℝ)*B := ⟨by linarith,by linarith⟩
  exact_mod_cast hr

lemma sqrt_large : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem upper (c : ℝ) (hc : 1 < c) :
    ∀ᶠ N : ℕ in atTop, (delta N:ℝ)/Real.sqrt N < c := by
  let s := (c-1)/4
  have hs : 0 < s := by unfold s; linarith
  obtain ⟨m,k,d,G,lock,price⟩ := top_digit hs
  let M := m^k
  have hm : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ d.pos.ne')
  have mp : 0 < (M:ℝ) := by exact_mod_cast hm
  have ms : 0 < Real.sqrt M := by positivity
  let H := ((box m \ G).card:ℝ)^k
  have hp : 0 ≤ H := by unfold H; positivity
  let f := fun t : ℝ => max ((1+3*s)*t^3-c) (((M:ℝ)-1)*t^6-M)
  have hf : ContinuousAt f 1 := by unfold f; fun_prop
  obtain ⟨t,ht,th⟩ := near_one (y:=0) hf (by
    unfold f s
    simp only [one_pow,mul_one,max_lt_iff]
    constructor <;> linarith)
  obtain ⟨ta,tb⟩ := max_lt_iff.mp th
  have tp : 0 < t := by linarith
  have gap : 0 < c-(1+3*s)*t^3 := by linarith
  have growing : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)/Real.sqrt M) atTop atTop :=
    sqrt_large.atTop_div_const ms
  filter_upwards [eventually_gt_atTop 0, growing.eventually (bottom ht),
    sqrt_large.eventually (eventually_gt_atTop ((H+1)/(c-(1+3*s)*t^3)))] with N hn seeds hn'
  obtain ⟨B,b,l,u,sz⟩ := seeds
  have hm' : ((M:ℝ)-1)*t^6 < M := by linarith
  obtain ⟨lo,hi⟩ := fit hm hn hm' l u
  unfold M at lo hi
  rw [Int.natCast_pow] at lo hi
  have h := finite_bound d b k G lock hn lo hi
  rw [Real.sqrt_mul hp] at h
  apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt N)).mpr
  let x := t^3 * (Real.sqrt N / Real.sqrt M)
  have hx : 0 ≤ x := by unfold x; positivity
  have hprice : (d.A.card:ℝ)^k + 2*Real.sqrt H ≤ (1+3*s)*Real.sqrt M := price
  calc
    (delta N:ℝ) ≤ b.A.card * (d.A.card:ℝ)^k +
        (2*(Real.sqrt H*Real.sqrt B) + H + 1) := h
    _ ≤ x * (d.A.card:ℝ)^k + (2*(Real.sqrt H*x)+H+1) := by
      have h1 := mul_le_mul_of_nonneg_right sz (show 0 ≤ (d.A.card:ℝ)^k by positivity)
      have h2 := mul_le_mul_of_nonneg_left u (Real.sqrt_nonneg H)
      unfold x
      linarith
    _ = ((d.A.card:ℝ)^k + 2*Real.sqrt H)*x + (H+1) := by ring
    _ ≤ (1+3*s)*Real.sqrt M*x + (H+1) :=
      add_le_add (mul_le_mul_of_nonneg_right hprice hx) le_rfl
    _ = (1+3*s)*t^3*Real.sqrt N + (H+1) := by
      unfold x
      field_simp
    _ < c*Real.sqrt N := by linarith [(div_lt_iff₀ gap).mp hn']

/-- Banakh and Gavrylkiv, Problem 4.20. -/
theorem problem420 :
    Tendsto (fun N : ℕ => (delta N:ℝ) / Real.sqrt N) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,upper⟩
  intro a ha
  filter_upwards [eventually_gt_atTop 0] with N hn
  have h : Real.sqrt N ≤ (delta N:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [pow_two]
    exact_mod_cast lower hn
  exact ha.trans_le ((one_le_div (by positivity : 0 < Real.sqrt N)).mpr h)
end CyclicBasis
end
/-! # III. Ordered pairs, energy and a finite inequality -/

open Finset Filter
open scoped BigOperators Topology
noncomputable section

namespace MeanPeak

universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G]

/-- Ordered sums with the diagonal included. -/
def sigma (A : Finset G) (t : G) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1+p.2 = t)).card

/-- Ordered differences with the diagonal included. -/
def diff (A : Finset G) (t : G) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1-p.2 = t)).card

def diag (A : Finset G) (t : G) : ℕ :=
  (A.filter (fun x => x+x=t)).card

def Basis (A : Finset G) := ∀ t : G, 1 ≤ sigma A t

def Bound (A : Finset G) (C : ℕ) := ∀ t : G, sigma A t ≤ C

theorem cover_iff (A : Finset G) :
    Basis A ↔ ∀ t : G, ∃ x ∈ A, ∃ y ∈ A, x+y=t := by
  constructor
  · intro h t
    obtain ⟨⟨x,y⟩,hxy⟩ := card_pos.mp (h t)
    obtain ⟨h1,h2⟩ := mem_filter.mp hxy
    exact ⟨x,(mem_product.mp h1).1,y,(mem_product.mp h1).2,h2⟩
  · intro h t
    obtain ⟨x,hx,y,hy,e⟩ := h t
    exact card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,e⟩⟩

theorem first_count (A : Finset G) (t : G) :
    sigma A t = (A.filter fun x => t-x ∈ A).card := by
  refine card_bij' (fun p _ => p.1) (fun x _ => (x,t-x)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨h1,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h1
    change x+y=t at he
    exact mem_filter.mpr ⟨hx,by simpa [← he] using hy⟩
  · intro x h
    exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp h),add_sub_cancel ..⟩
  · rintro ⟨x,y⟩ h
    have e : x+y=t := (mem_filter.mp h).2
    simp [← e]
  · intros; rfl

theorem diff_zero (A : Finset G) : diff A 0 = A.card := by
  refine card_bij' (fun p _ => p.1) (fun x _ => (x,x)) ?_ ?_ ?_ ?_
  · intro p h
    exact (mem_product.mp (mem_filter.mp h).1).1
  · intro x hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,sub_self x⟩
  · rintro ⟨x,y⟩ h
    have e : x=y := sub_eq_zero.mp (mem_filter.mp h).2
    exact Prod.ext rfl e
  · intros; rfl

theorem two_or_diag {A : Finset G} (ha : Basis A) (t : G) :
    2 ≤ sigma A t ∨ 1 ≤ diag A t := by
  obtain ⟨x,hx,y,hy,e⟩ := (cover_iff A).mp ha t
  by_cases h : x = y
  · subst y
    exact Or.inr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩⟩)
  · left
    exact one_lt_card.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,e⟩,
      (y,x),mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,(add_comm y x).trans e⟩,
      fun he => h (congrArg Prod.fst he)⟩

variable [Fintype G]

theorem totals (A : Finset G) :
    (∑ t, sigma A t) = A.card^2 ∧ (∑ t, diff A t) = A.card^2 ∧
    (∑ t, diag A t) = A.card := by
  have total {ι : Type u} (B : Finset ι) (f : ι → G) :
      (∑ t, (B.filter fun z => f z = t).card) = B.card :=
    (card_eq_sum_card_fiberwise (f := f) (s := B) (t := univ) (fun _ _ => mem_univ _)).symm
  unfold sigma diff diag
  rw [total (A ×ˢ A) (fun p => p.1+p.2),total (A ×ˢ A) (fun p => p.1-p.2),
    total A (fun x => x+x),card_product,pow_two]
  exact ⟨rfl,rfl,rfl⟩

theorem pair_bound {A : Finset G} (ha : Basis A) :
    2 * Fintype.card G ≤ A.card^2 + A.card := by
  have h : ∀ t, 2 ≤ sigma A t + diag A t := by
    intro t
    have hu := ha t
    rcases two_or_diag ha t with h|h <;> omega
  have H := sum_le_sum (s := univ) (fun t _ => h t)
  rw [sum_const,card_univ,smul_eq_mul,mul_comm,sum_add_distrib,(totals A).1,(totals A).2.2] at H
  exact H

omit [AddCommGroup G] in
theorem collision {ι : Type*} (S : Finset ι) (f : ι → G) :
    (∑ t, (S.filter fun i => f i = t).card^2) =
      ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card := by
  let P := (S ×ˢ S).filter (fun p => f p.1 = f p.2)
  rw [show ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card =
      ∑ t, (P.filter fun p => f p.1 = t).card from
    card_eq_sum_card_fiberwise (s := P) (t := univ) (f := fun p => f p.1) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro t _
  rw [pow_two, ← card_product]
  congr 1
  ext p
  simp only [P,mem_product,mem_filter]
  constructor
  · exact fun ⟨⟨ha,hx⟩,hb,hy⟩ => ⟨⟨⟨ha,hb⟩,hx.trans hy.symm⟩,hx⟩
  · exact fun ⟨⟨⟨ha,hb⟩,e⟩,hx⟩ => ⟨⟨ha,hx⟩,hb,e.symm.trans hx⟩

theorem energy (A : Finset G) : (∑ t, sigma A t^2) = ∑ t, diff A t^2 := by
  unfold sigma diff
  rw [collision (A ×ˢ A) (fun p => p.1+p.2),collision (A ×ˢ A) (fun p => p.1-p.2)]
  let swap (x : (G × G) × G × G) := ((x.1.1,x.2.1),(x.2.2,x.1.2))
  let back (x : (G × G) × G × G) := ((x.1.1,x.2.2),(x.1.2,x.2.1))
  refine card_bij' (fun p _ => swap p) (fun p _ => back p) ?_ ?_ (by intros; rfl) (by intros; rfl)
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [swap,mem_product,mem_filter] at h ⊢
    obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩,e⟩ := h
    exact ⟨⟨⟨ha,hc⟩,hd,hb⟩,sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm c d))⟩
  · rintro ⟨⟨a,c⟩,d,b⟩ h
    simp only [back,mem_product,mem_filter] at h ⊢
    obtain ⟨⟨⟨ha,hc⟩,hd,hb⟩,e⟩ := h
    exact ⟨⟨⟨ha,hb⟩,hc,hd⟩,(sub_eq_sub_iff_add_eq_add.mp e).trans (add_comm d c)⟩

end MeanPeak
end


open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace MeanPeak

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {A : Finset G} {C : ℕ}

theorem sum_upper (ha : Basis A) (hc : Bound A C) :
    (∑ t, sigma A t^2) + (2*C)*Fintype.card G + A.card ≤
      (C+2)*A.card^2 + C*A.card := by
  have cp : 1 ≤ C := (ha 0).trans (hc 0)
  have h : ∀ t : G, sigma A t^2 + 2*C + diag A t ≤
      (C+2)*sigma A t + C * diag A t := by
    intro t
    have hu := ha t
    have hb := hc t
    by_cases hh : 2 ≤ sigma A t
    · nlinarith [Nat.mul_le_mul_right (diag A t) cp]
    have dh := (two_or_diag ha t).resolve_left hh
    rw [show sigma A t = 1 by omega]
    nlinarith
  have H := Finset.sum_le_sum (s := univ) (fun t _ => h t)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← Finset.mul_sum,
    (totals A).1,(totals A).2.2] at H
  nlinarith only [H]

/-- A tangent bound with the zero difference retained exactly. -/
theorem diff_lower (A : Finset G) (s : ℕ) :
    (2*s+1)*A.card^2 + A.card^2 + s*(s+1) ≤
    (∑ t, diff A t^2) + s*(s+1)*Fintype.card G + (2*s+1)*A.card := by
  have h : ∀ t : G,
      (2*s+1)*diff A t + (if t = 0 then A.card^2 + s*(s+1) else 0) ≤
      diff A t^2 + s*(s+1) + (if t = 0 then (2*s+1)*A.card else 0) := by
    intro t
    split_ifs with ht
    · rw [ht,diff_zero]
      omega
    rcases le_or_gt (diff A t) s with h|h
    · nlinarith
    · nlinarith [show s+1 ≤ diff A t from h]
  have H := sum_le_sum (s := univ) (fun t _ => h t)
  simp only [sum_add_distrib, sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    smul_eq_mul,← Finset.mul_sum,(totals A).2.1] at H
  nlinarith only [H]

theorem trade (ha : Basis A) (hc : Bound A C) (s : ℕ) :
    (2*s)*A.card^2 + 2*C*Fintype.card G + s*(s+1) ≤
      C*A.card^2 + s*(s+1)*Fintype.card G + (C+2*s)*A.card := by
  have hu := sum_upper ha hc
  rw [energy] at hu
  nlinarith only [hu,diff_lower A s]

/-- A bound uniform in the cap, including caps that grow with the order. -/
theorem gap (ha : Basis A) (hc : Bound A C) :
    (2*C+2)*Fintype.card G + 6 ≤ C*A.card^2 + (C+8)*A.card := by
  nlinarith only [trade ha hc 2,pair_bound ha]

end MeanPeak
end

/-! # IV. A three-parabola basis and a cyclic transfer -/
namespace LogBoundCore
/-- A translated parabola intersects a nonconstant parametrized line at most twice. -/
theorem line_branch {K : Type*} [Field K] (Z : Finset K) (x y dx dy c shift : K)
    (hc : c ≠ 0) (dir : dx ≠ 0 ∨ dy ≠ 0)
    (onCurve : ∀ t ∈ Z, y + dy*t = c*(x+dx*t)^2 + shift) : Z.card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp h
  have slope {u v : K} (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v) :
      dy = c*dx*(2*x + dx*(u+v)) := by
    have prod : (u-v) * (dy-c*dx*(2*x+dx*(u+v))) = 0 := by
      linear_combination onCurve u hu - onCurve v hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hne))
  have one := slope hu hv huv
  have two := slope hu hw huw
  rcases eq_or_ne dx 0 with hd|hd
  · exact (dir.resolve_left (by simp [hd])) (by simpa [hd] using one)
  · have bad : c * dx^2 * (v-w) = 0 := by linear_combination two - one
    exact (mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hd)) (sub_ne_zero.mpr hvw)) bad

end LogBoundCore
namespace LogBound

open Finset
open scoped BigOperators
noncomputable section

/-- The first summand determines the second in an ordered representation. -/
def summands {A : Type*} [AddCommGroup A] [DecidableEq A]
    (s t : Finset A) (v : A) : Finset A := s.filter (fun a ↦ v - a ∈ t)

def reps {A : Type*} [AddCommGroup A] [DecidableEq A]
    (s t : Finset A) (v : A) : ℕ := (summands s t v).card

@[simp] theorem mem_summands {A : Type*} [AddCommGroup A] [DecidableEq A]
    {s t : Finset A} {v a : A} : a ∈ summands s t v ↔ a ∈ s ∧ v - a ∈ t :=
  Finset.mem_filter

/-- Count points by their image. Each image value in b accounts for at most k points. -/
theorem card_le_of_fibers {A B : Type*} [DecidableEq B]
    (s : Finset A) (b : Finset B) (f : A → B) (k : ℕ)
    (maps : ∀ a ∈ s, f a ∈ b)
    (bound : ∀ z ∈ b, (s.filter fun a ↦ f a = z).card ≤ k) : s.card ≤ b.card * k := by
  classical
  calc
    s.card = ∑ z ∈ b, (s.filter fun a ↦ f a = z).card := by
      exact Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _z ∈ b, k := Finset.sum_le_sum bound
    _ = _ := by simp

end
end LogBound
namespace LogBound

open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Moving through a square class avoids any specified set of fewer than |K|/2 values. -/
private theorem avoid_sq_class (a : K) (ha : a ≠ 0) (bad : Finset K)
    (h : 2 * bad.card < Fintype.card K) : ∃ x : K, a*x^2 ∉ bad := by
  by_contra! hn
  have hh := card_le_of_fibers (univ : Finset K) bad (fun x ↦ a*x^2) 2
    (fun x _ ↦ hn x) (fun z _ ↦ by
      apply LogBoundCore.line_branch _ 0 z 1 0 a 0 ha (Or.inl one_ne_zero)
      intro t ht
      simpa using (mem_filter.mp ht).2.symm)
  simp only [card_univ] at hh
  omega

/-- The two square classes, including zero in the first alternative. -/
private theorem square_or_scaled (a : K) (ha : ¬ IsSquare a) (w : K) :
    (∃ t : K, w = t^2) ∨ ∃ t : K, w = a*t^2 := by
  by_cases hw : IsSquare w
  · obtain ⟨t, ht⟩ := hw
    exact Or.inl ⟨t, by simpa [pow_two] using ht⟩
  have a0 : a ≠ 0 := fun h ↦ ha (h ▸ IsSquare.zero)
  have w0 : w ≠ 0 := fun h ↦ hw (h ▸ IsSquare.zero)
  have hm : quadraticChar K (w/a) = 1 := by
    have h := congrArg (quadraticChar K) (div_mul_cancel₀ w a0)
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr ha,
      quadraticChar_neg_one_iff_not_isSquare.mpr hw] at h
    linarith
  obtain ⟨t,ht⟩ := (quadraticChar_one_iff_isSquare (div_ne_zero w0 a0)).mp hm
  exact Or.inr ⟨t, by rw [div_eq_iff a0] at ht; rw [ht]; ring⟩

def planeRow (s : Finset K) (k : K) : Finset (K × K) :=
  univ.filter (fun z ↦ ∃ a ∈ s, z.2 = a*z.1^2+k)

@[simp] theorem mem_planeRow {s : Finset K} {k : K} {z : K × K} :
    z ∈ planeRow s k ↔ ∃ a ∈ s, z.2 = a*z.1^2+k := by simp [planeRow]

/-- These properties are shared by all translates of the three-parabola row. -/
structure RowBasis (s : Finset K) : Prop where
  small : s.card ≤ 3
  nonzero : ∀ a ∈ s, a ≠ 0
  pair_ne : ∀ a ∈ s, ∀ b ∈ s, a+b ≠ 0
  covers : ∀ h y : K, ∃ a ∈ s, ∃ b ∈ s, ∃ x : K, a*x^2+b*(h-x)^2 = y

/-- Construction of the three slopes in §3, also for arbitrary vertical translates. -/
theorem three_parabolas (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ s : Finset (ZMod p), RowBasis s := by
  let K := ZMod p
  have nz (n : ℕ) (hn : 0 < n) (hn' : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    have hh := congrArg ZMod.val h
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hn'] at hh
    omega
  have h2 : (2 : K) ≠ 0 := nz 2 (by decide) (by omega)
  have h3 : (3 : K) ≠ 0 := nz 3 (by decide) (by omega)
  have hc : ringChar K ≠ 2 := by change ringChar (ZMod p) ≠ 2; rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := K) hc
  have a0 : a ≠ 0 := fun h ↦ ha (h ▸ IsSquare.zero)
  let bad : Finset K := {0, -1, -3, -1/3}
  have badcard : bad.card ≤ 4 := by
    dsimp [bad]
    apply (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    apply (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    apply (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  obtain ⟨x, hx⟩ := avoid_sq_class a a0 bad (by change 2*bad.card < Fintype.card (ZMod p); rw [ZMod.card]; omega)
  let w := a*x^2
  change w ∉ bad at hx
  simp [bad] at hx
  obtain ⟨w0, wm1, wm3, wmthird⟩ := hx
  have ns : ¬IsSquare w := by
    have x0 : x ≠ 0 := fun h ↦ w0 (by simp [w,h])
    have hh : quadraticChar K w = -1 := by
      simp [w, map_mul, quadraticChar_sq_one' x0, quadraticChar_neg_one_iff_not_isSquare.mpr ha]
    exact quadraticChar_neg_one_iff_not_isSquare.mp hh
  let A := 1+w
  have A0 : A ≠ 0 := by dsimp [A]; exact fun h ↦ wm1 (by linear_combination h)
  let q := 2*w/A
  have q0 : q ≠ 0 := div_ne_zero (mul_ne_zero h2 w0) A0
  have oneq : 1+q ≠ 0 := by
    intro h
    apply wmthird
    dsimp [q] at h
    have hc := (eq_div_iff A0).mp (show -_ = 2*w/A from neg_eq_of_add_eq_zero_right h)
    clear h
    have h := congrArg Neg.neg hc
    simp only [← add_eq_zero_iff_eq_neg] at h
    apply (eq_div_iff h3).mpr
    dsimp [A] at h
    linear_combination h
  have wq : w+q ≠ 0 := by
    intro h
    apply wm3
    dsimp [q] at h
    have hc := (eq_div_iff A0).mp (show -_ = 2*w/A from neg_eq_of_add_eq_zero_right h)
    clear h
    have h := congrArg Neg.neg hc
    simp only [← add_eq_zero_iff_eq_neg] at h
    apply add_eq_zero_iff_eq_neg.mp
    apply (mul_eq_zero.mp (_ : w * (w+3) = 0)).resolve_left w0
    dsimp [A] at h
    linear_combination h
  refine ⟨{1,w,q}, ?_⟩
  constructor
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  · simp [w0, q0]
  · have ww : w+w ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 w0
    have qq : q+q ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 q0
    have oo : (1:K)+1 ≠ 0 := by norm_num; exact h2
    have ow : 1+w ≠ 0 := A0
    simp [oo, ow, oneq, wq, ww, qq, add_comm w 1, add_comm q 1, add_comm q w]
  · intro h y
    let m := w*h^2/A
    rcases square_or_scaled w ns ((y-m)/A) with ⟨t,ht⟩ | ⟨t,ht⟩
    · refine ⟨1, by simp, w, by simp, w*h/A+t, ?_⟩
      rw [div_eq_iff A0] at ht
      have hy : y = m+t^2*A := by linear_combination ht
      rw [hy]
      dsimp [m,A]
      field_simp [show 1+w ≠ 0 from A0]
      ring
    · refine ⟨q, by simp, q, by simp, h/2+A*t/2, ?_⟩
      rw [div_eq_iff A0] at ht
      have hy : y = m+w*t^2*A := by linear_combination ht
      rw [hy]
      dsimp [m,q,A]
      field_simp [h2, show 1+w ≠ 0 from A0]
      ring

/-- Each ordered pair of branches contributes at most two first summands. -/
theorem row_reps (s : Finset K) (hs : RowBasis s) (l r : K) (v : K × K) :
    1 ≤ reps (planeRow s l) (planeRow s r) v ∧
    reps (planeRow s l) (planeRow s r) v ≤ 18 := by
  classical
  obtain ⟨h,y⟩ := v
  let S := summands (planeRow s l) (planeRow s r) (h,y)
  constructor
  · obtain ⟨a,ha,b,hb,x,hx⟩ := hs.covers h (y-l-r)
    apply Finset.card_pos.mpr
    refine ⟨(x,a*x^2+l), mem_summands.mpr ⟨mem_planeRow.mpr ⟨a,ha,rfl⟩, ?_⟩⟩
    exact mem_planeRow.mpr ⟨b,hb,by change y-(a*x^2+l)=b*(h-x)^2+r; linear_combination -hx⟩
  · let roots (a b : K) := univ.filter (fun x : K ↦ a*x^2+b*(h-x)^2 = y-l-r)
    let points (ab : K × K) := (roots ab.1 ab.2).image (fun x ↦ (x,ab.1*x^2+l))
    have sub : S ⊆ (s ×ˢ s).biUnion points := by
      rintro ⟨x,z⟩ hz
      obtain ⟨hz1,hz2⟩ := mem_summands.mp hz
      obtain ⟨a,ha,ha'⟩ := mem_planeRow.mp hz1
      obtain ⟨b,hb,hb'⟩ := mem_planeRow.mp hz2
      change z = a*x^2+l at ha'
      change y-z = b*(h-x)^2+r at hb'
      exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,
        mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _, by change a*x^2+b*(h-x)^2 = y-l-r; linear_combination -ha' - hb'⟩,Prod.ext rfl ha'.symm⟩⟩
    have cap (ab : K × K) (hab : ab ∈ s ×ˢ s) : (points ab).card ≤ 2 := by
      apply Finset.card_image_le.trans
      obtain ⟨a,b⟩ := ab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      apply LogBoundCore.line_branch _ 0 (y-l-r-b*h^2) 1 (2*b*h) (a+b) 0
        (hs.pair_ne _ ha _ hb) (Or.inl one_ne_zero)
      intro t ht
      linear_combination -(mem_filter.mp ht).2
    change S.card ≤ 18
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ab ∈ s ×ˢ s, 2 := sum_le_sum cap
      _ ≤ 18 := by simp only [sum_const, card_product, nsmul_eq_mul]; nlinarith [hs.small, Nat.mul_self_le_mul_self hs.small]

end
end LogBound

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace MeanPeak.Window
variable {p m : ℕ} [NeZero p] [NeZero m]

def pt (p n i : ℕ) : ZMod p × ZMod p := (n, ((n/p : ℕ) : ZMod p)+i)

def code (z : ZMod p × ZMod p) (i r : ℕ) : ℕ :=
  z.1.val + p*((z.2-i).val + p*r)

omit [NeZero p] in
theorem dec (x i : ℕ) :
    code (pt p x i) i (x/p/p) = x := by
  simp only [code,pt,add_sub_cancel_right,ZMod.val_natCast]
  rw [Nat.mod_add_div,Nat.mod_add_div]

theorem enc (z : ZMod p × ZMod p) (i r : ℕ) :
    pt p (code z i r) i = z := by
  have pp := NeZero.pos p
  simp only [code,pt,Nat.add_mul_div_left _ _ pp,Nat.div_eq_of_lt z.1.val_lt,zero_add,
    Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_mul,add_zero,
    sub_add_cancel]

theorem range_code (z : ZMod p × ZMod p) (i r : ℕ) :
    p*p*r ≤ code z i r ∧ code z i r < p*p*(r+1) := by
  have hv := Nat.mul_le_mul_left p (show (z.2-i).val+1 ≤ p from (z.2-i).val_lt)
  unfold code
  constructor
  · nlinarith only [Nat.zero_le z.1.val,Nat.zero_le (p*(z.2-i).val)]
  · nlinarith only [hv,z.1.val_lt]

theorem carry (p : ℕ) [NeZero p] (x y : ℕ) :
    ∃ q ∈ range 2, x/p + y/p + q = (x+y)/p := by
  rw [Nat.add_div (NeZero.pos p)]
  split <;> exact ⟨_,mem_range.mpr (by decide),rfl⟩

def marks (m : ℕ) [NeZero m] (S : Finset (ZMod p × ZMod p)) :
    Finset (ZMod m) :=
  univ.filter (fun x => ∃ i ∈ range 2, pt p x.val i ∈ S)

omit [NeZero p] in
theorem mem_marks {S : Finset (ZMod p × ZMod p)} {x : ZMod m} :
    x ∈ marks m S ↔ ∃ i ∈ range 2, pt p x.val i ∈ S := by
  simp [marks]

theorem cover (S : Finset (ZMod p × ZMod p)) (ha : Basis S) (h : 2*(p*p) ≤ m) :
    Basis (marks m S) := by
  apply (cover_iff _).mpr
  intro t
  let n := if t.val < p*p then t.val+m else t.val
  let r := if t.val < p*p then 1 else 0
  obtain ⟨z,hz,w,hw,e⟩ := (cover_iff _).mp ha (pt p n 0)
  let x := code z 0 r
  let y := n-x
  have g : p*p*r ≤ x ∧ x < p*p*(r+1) := range_code z _ _
  have hn := t.val_lt
  have bounds : x < m ∧ y < m ∧ x+y=n ∧ (n:ZMod m)=t := by
    dsimp only [y,n,r] at g ⊢
    split_ifs at g ⊢ <;> simp only [Nat.cast_add,ZMod.natCast_self,ZMod.natCast_zmod_val,
      add_zero,mul_zero,mul_one,zero_add] at g ⊢ <;> refine ⟨?_,?_,?_,trivial⟩ <;> omega
  obtain ⟨xl,yl,hn',ht⟩ := bounds
  obtain ⟨q,hq,hc⟩ := carry p x y
  rw [hn'] at hc
  have hs : pt p x 0 + pt p y q = pt p n 0 := by
    apply Prod.ext
    · simpa only [pt,Prod.fst_add,Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod p) hn'
    · simp only [pt,Prod.snd_add,Nat.cast_zero,add_zero,← add_assoc,← Nat.cast_add,hc]
  rw [show pt p x 0 = z from enc z 0 r,e.symm] at hs
  have ew := add_left_cancel hs
  refine ⟨x,mem_marks.mpr ⟨0,by decide,?_⟩,y,mem_marks.mpr ⟨q,hq,?_⟩,?_⟩
  · rw [ZMod.val_cast_of_lt xl,show pt p x 0 = z from enc z 0 r]
    exact hz
  · rwa [ZMod.val_cast_of_lt yl,ew]
  · rwa [← Nat.cast_add,hn']

end MeanPeak.Window
end

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace MeanPeak.Window
variable {p m : ℕ} [NeZero p] [NeZero m]

theorem wrap (x y t : ZMod m) (h : x+y=t) :
    ∃ l ∈ range 2, x.val+y.val = t.val+m*l := by
  have he : (x.val+y.val)%m=t.val := by rw [← ZMod.val_add,h]
  rw [← he]
  refine ⟨(x.val+y.val)/m,mem_range.mpr ?_,(Nat.mod_add_div _ _).symm⟩
  exact (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by have := x.val_lt; have := y.val_lt; omega)

/-- Two choices of wrap, two vertical shifts for the first digit, and
three values of the difference between the other shift and the carry. -/
theorem upper {C L : ℕ} (S : Finset (ZMod p × ZMod p))
    (hc : Bound S C) (hm : m ≤ L*(p*p)) : Bound (marks m S) (12*L*C) := by
  intro t
  rw [first_count]
  let labels := range 2 ×ˢ range 2 ×ˢ range 3 ×ˢ range L
  let points (a : ℕ × ℕ × ℕ × ℕ) :=
    let n := t.val+m*a.1
    let target : ZMod p × ZMod p :=
      (n,((n/p:ℕ):ZMod p)+a.2.1+a.2.2.1-1)
    ((S.filter fun z => target-z ∈ S).image (fun z => (code z a.2.1 a.2.2.2 : ZMod m)))
  have hle (a) (_ha : a ∈ labels) : (points a).card ≤ C := by
    dsimp only [points]
    apply card_image_le.trans
    rw [← first_count]
    exact hc _
  have incl : (marks m S).filter (fun x => t-x ∈ marks m S) ⊆ labels.biUnion points := by
    intro x hx
    let y := t-x
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    have hy' : y ∈ marks m S := hy
    obtain ⟨i,hi,hx⟩ := mem_marks.mp hx
    obtain ⟨j,hj,hy⟩ := mem_marks.mp hy'
    obtain ⟨l,hl,he⟩ := wrap x y t (add_sub_cancel ..)
    obtain ⟨q,hq,hc'⟩ := carry p x.val y.val
    rw [he] at hc'
    have hj' := mem_range.mp hj
    have hq' := mem_range.mp hq
    let b := j+1-q
    have hb : b ∈ range 3 := mem_range.mpr (by dsimp [b]; omega)
    let r := x.val/p/p
    have hr : r ∈ range L := by
      apply mem_range.mpr
      rw [show r = x.val / (p*p) from Nat.div_div_eq_div_mul ..]
      exact (Nat.div_lt_iff_lt_mul (by have := NeZero.pos p; positivity)).mpr
        (x.val_lt.trans_le hm)
    let n := t.val+m*l
    let target : ZMod p × ZMod p := (n,((n/p:ℕ):ZMod p)+i+b-1)
    have e : pt p x.val i + pt p y.val j = target := by
      apply Prod.ext
      · simpa only [target,pt,n,Prod.fst_add,Nat.cast_add] using
          congrArg (Nat.cast : ℕ → ZMod p) he
      · have hq1 : ((x.val/p:ℕ):ZMod p)+((y.val/p:ℕ):ZMod p)+q = ((n/p:ℕ) : ZMod p) := by
          rw [← Nat.cast_add,← Nat.cast_add,hc']
        have hb1 : (b:ZMod p)+q = (j:ZMod p)+1 := by
          rw [← Nat.cast_add,show b+q=j+1 by dsimp [b]; omega,Nat.cast_add,Nat.cast_one]
        simp only [pt,Prod.snd_add,target]
        linear_combination hq1 - hb1
    refine mem_biUnion.mpr ⟨(l,i,b,r),mem_product.mpr ⟨hl,
      mem_product.mpr ⟨hi,mem_product.mpr ⟨hb,hr⟩⟩⟩,?_⟩
    apply mem_image.mpr
    refine ⟨pt p x.val i,mem_filter.mpr ⟨hx,?_⟩,?_⟩
    · change target - pt p x.val i ∈ S
      rw [← e,add_sub_cancel_left]
      exact hy
    · change (code (pt p x.val i) i (x.val/p/p) : ZMod m) = x
      rw [dec,ZMod.natCast_zmod_val]
  refine (card_le_card incl).trans ((card_biUnion_le_card_mul _ _ _ hle).trans ?_)
  simp only [labels,card_product,card_range]
  exact le_of_eq (by ring)

theorem cap : ∀ᶠ m : ℕ in atTop, ∃ A : Finset (ZMod m), Basis A ∧ Bound A 1728 := by
  filter_upwards [eventually_ge_atTop 800] with m hm
  let b := Nat.sqrt (m/2)
  have lb : 20 ≤ b := Nat.le_sqrt.mpr (by omega)
  obtain ⟨p,pp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (b/2) (by omega)
  let : Fact p.Prime := ⟨pp⟩
  let : NeZero m := ⟨by omega⟩
  obtain ⟨s,hs⟩ := LogBound.three_parabolas p (by omega)
  let S := LogBound.planeRow s 0
  have row (v : ZMod p × ZMod p) : 1 ≤ sigma S v ∧ sigma S v ≤ 18 := by
    rw [first_count]
    exact LogBound.row_reps s hs 0 0 v
  have h1 : 2*(p*p) ≤ m := by
    have h : p ≤ b := by omega
    have h2 := Nat.le_sqrt.mp (show p ≤ (m/2).sqrt from h)
    omega
  have h2 : m ≤ 8*(p*p) := by
    have h := Nat.sqrt_lt.mp (show Nat.sqrt (m/2) < 2*p by change b < 2*p; omega)
    nlinarith [show m ≤ 2*(m/2)+1 by omega]
  exact ⟨marks m S,cover S (fun v => (row v).1) h1,upper S (C:=18) (fun v => (row v).2) h2⟩

end MeanPeak.Window
end

/-! # V. Extremal parameters and the conjectures -/

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace MeanPeak

/-- The smallest cardinality among all additive bases. -/
def minSize (m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset (ZMod m), Basis A ∧ A.card = k}

/-- The smallest ordered representation cap among all additive bases. -/
def R (m : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ A : Finset (ZMod m), Basis A ∧ Bound A c}

/-- The smallest size among the bases with optimal cap. -/
def K (m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset (ZMod m), Basis A ∧ Bound A (R m) ∧ A.card = k}

def ell (m : ℕ) : ℝ := (minSize m : ℝ)^2 / m
def g (m : ℕ) : ℝ := (CyclicBasis.delta m : ℝ)^2 / m

variable {m : ℕ} {A : Finset (ZMod m)} {c : ℕ}

theorem min_le (ha : Basis A) : minSize m ≤ A.card :=
  Nat.sInf_le ⟨A,ha,rfl⟩

theorem R_le (ha : Basis A) (hc : Bound A c) : R m ≤ c :=
  Nat.sInf_le ⟨A,ha,hc⟩

theorem K_le (ha : Basis A) (hb : Bound A (R m)) : K m ≤ A.card :=
  Nat.sInf_le ⟨A,ha,hb,rfl⟩

theorem bound_mono (hc : Bound A c) {d : ℕ} (hd : c ≤ d) : Bound A d :=
  fun t => (hc t).trans hd

variable (m) [NeZero m]

theorem full_group : Basis (univ : Finset (ZMod m)) := by
  rw [cover_iff]
  exact fun t => ⟨t,mem_univ _,0,mem_univ _,add_zero t⟩

theorem min_attained : ∃ A : Finset (ZMod m), Basis A ∧ A.card = minSize m := by
  change minSize m ∈ {k : ℕ | ∃ A : Finset (ZMod m), Basis A ∧ A.card = k}
  exact Nat.sInf_mem ⟨_,univ,full_group m,rfl⟩

theorem R_attained : ∃ A : Finset (ZMod m), Basis A ∧ Bound A (R m) := by
  change R m ∈ {c : ℕ | ∃ A : Finset (ZMod m), Basis A ∧ Bound A c}
  refine Nat.sInf_mem ⟨m,univ,full_group m,fun t => ?_⟩
  rw [first_count]
  exact (card_filter_le _ _).trans_eq ((card_univ).trans (ZMod.card m))

theorem K_attained : ∃ A : Finset (ZMod m), Basis A ∧ Bound A (R m) ∧ A.card = K m := by
  obtain ⟨B,hb,hc⟩ := R_attained m
  change K m ∈ {k : ℕ | ∃ A : Finset (ZMod m), Basis A ∧ Bound A (R m) ∧ A.card = k}
  exact Nat.sInf_mem ⟨_,B,hb,hc,rfl⟩

theorem min_lower : 2*m ≤ (minSize m)^2 + minSize m := by
  obtain ⟨A,ha,hk⟩ := min_attained m
  simpa only [ZMod.card,hk] using pair_bound ha

/-- The formula for the minimum is proved from the ordered-pair counts. -/
theorem ell_isLeast : IsLeast
    {x : ℝ | ∃ A : Finset (ZMod m), Basis A ∧
      x = ((∑ t, sigma A t : ℕ) : ℝ) / (m:ℝ)} (ell m) := by
  constructor
  · obtain ⟨A,ha,hk⟩ := min_attained m
    refine ⟨A,ha,?_⟩
    rw [(totals A).1,hk,Nat.cast_pow]; rfl
  · rintro x ⟨A,ha,rfl⟩
    rw [(totals A).1,Nat.cast_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast min_le ha) _) (by positivity)

theorem g_isLeast : IsLeast
    {x : ℝ | ∃ A : Finset (ZMod m),
      (∀ t : ZMod m, ∃ a ∈ A, ∃ b ∈ A, t = a - b) ∧
      x = ((∑ t, diff A t : ℕ) : ℝ) / (m:ℝ)} (g m) := by
  have ne : Set.Nonempty {k : ℕ | ∃ A : Finset (ZMod m), A.card = k ∧
      ∀ t : ZMod m, ∃ a ∈ A, ∃ b ∈ A, t = a - b} :=
    ⟨_,univ,rfl,fun t => ⟨t,mem_univ _,0,mem_univ _,(sub_zero _).symm⟩⟩
  constructor
  · obtain ⟨A,hk,ha⟩ := Nat.sInf_mem ne
    refine ⟨A,ha,?_⟩
    rw [(totals A).2.1,hk,Nat.cast_pow]; rfl
  · rintro x ⟨A,ha,rfl⟩
    have h : CyclicBasis.delta m ≤ A.card := Nat.sInf_le ⟨A,rfl,ha⟩
    rw [(totals A).2.1,Nat.cast_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _) (by positivity)

end MeanPeak
end


open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace MeanPeak

theorem size_limit :
    Tendsto (fun m : ℕ => (minSize m:ℝ) / Real.sqrt m) atTop (𝓝 (Real.sqrt 2)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have ht : Tendsto (fun m : ℕ => (1:ℝ) / Real.sqrt m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually_lt_const (sub_pos.mpr ha),eventually_gt_atTop 0] with m h hm
    let : NeZero m := ⟨hm.ne'⟩
    have hp : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    have b : 2*m ≤ (minSize m + 1)^2 := by nlinarith [min_lower m]
    have l := Strict.root_lower b
    rw [Nat.cast_add,Nat.cast_one] at l
    exact (lt_div_iff₀ hp).mpr (by linarith only [l,(div_lt_iff₀ hp).mp h])
  · intro b hb
    filter_upwards [Strict.upper (sub_pos.mpr hb),eventually_gt_atTop 0] with m a hm
    obtain ⟨A,ha,hs⟩ := a
    have cov : Basis A := by
      apply (cover_iff A).mpr
      intro t
      obtain ⟨x,hx,y,hy,_,e⟩ := ha t
      exact ⟨x,hx,y,hy,e⟩
    have ml : (minSize m:ℝ) ≤ A.card := by exact_mod_cast min_le cov
    have hp : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    exact (div_lt_iff₀ hp).mpr (by linarith only [ml,hs])

theorem ell_limit : Tendsto ell atTop (𝓝 2) := by
  have h := size_limit.pow 2
  simp only [div_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2),
    Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) _)] at h
  exact h

theorem diff_limit : Tendsto g atTop (𝓝 1) := by
  have h := CyclicBasis.problem420.pow 2
  simp only [div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) _)] at h
  exact h

/-- Ding–Zhao, arXiv:2307.12311v6, Conjecture 3.3, in the negative. -/
theorem not_DZ33 : ¬ 3 ≤ liminf ell atTop := by
  rw [ell_limit.liminf_eq]
  norm_num

theorem small (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, C*(minSize m)^2 < (2*C+1)*m := by
  have h : Tendsto (fun m : ℕ => (C:ℝ)*ell m) atTop (𝓝 ((C:ℝ)*2)) :=
    tendsto_const_nhds.mul ell_limit
  filter_upwards [h.eventually_lt_const (show (C:ℝ)*2 < 2*C+1 by linarith),
    eventually_gt_atTop 0] with m e hm
  unfold ell at e
  rw [← mul_div_assoc,div_lt_iff₀ (by exact_mod_cast hm : (0:ℝ)<m)] at e
  exact_mod_cast e

end MeanPeak
end

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace MeanPeak

/-- Every fixed representation cap imposes a nonvanishing loss in the mean. -/
theorem separation {m C : ℕ} (hp : 0 < C) (hm : 3*(C+8)^2 ≤ m)
    {A : Finset (ZMod m)} (ha : Basis A) (hc : Bound A C) :
    (2*C+1)*m < C*A.card^2 := by
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm
  let : NeZero m := ⟨mp.ne'⟩
  have g := gap ha hc
  rw [ZMod.card] at g
  by_contra! e
  have s : A.card^2 ≤ 3*m := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [e,Nat.mul_le_mul_right m hp]
  have h : (C+8)*A.card ≤ m := by
    have w : ((C+8)*A.card)^2 ≤ m^2 := by
      rw [mul_pow]
      nlinarith only [Nat.mul_le_mul_left ((C+8)^2) s,Nat.mul_le_mul_right m hm]
    nlinarith only [w]
  nlinarith only [g,e,h]

theorem near_peak (C : ℕ) (hp : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ A : Finset (ZMod m), Basis A →
      C*A.card^2 ≤ (2*C+1)*m → ∃ t, C < sigma A t := by
  filter_upwards [eventually_ge_atTop (3*(C+8)^2)] with m hm
  intro A ha h
  by_contra! e
  exact (separation hp hm ha e).not_ge h

/-- The largest representation count of every minimum-size basis tends to infinity. -/
theorem optimal_peak (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ A : Finset (ZMod m), Basis A →
      A.card = minSize m → ∃ t, C < sigma A t := by
  filter_upwards [small (C+1),near_peak (C+1) (Nat.succ_pos C)] with m e h
  intro A ha hk
  obtain ⟨t,ht⟩ := h A ha (by rw [hk]; exact e.le)
  exact ⟨t,(Nat.lt_succ_self C).trans ht⟩

/-- A constructive bound sufficing for the separation theorem. -/
theorem R_bounded : ∀ᶠ m : ℕ in atTop, R m ≤ 1728 := by
  filter_upwards [Window.cap] with m e
  obtain ⟨A,hA,hc⟩ := e
  exact R_le hA hc

theorem quantitative : ∀ᶠ m : ℕ in atTop,
    1728 * (minSize m)^2 < 3457*m ∧ 3457*m < 1728 * (K m)^2 := by
  filter_upwards [small 1728,R_bounded,eventually_ge_atTop (3*(1728+8)^2)] with m s r b
  let : NeZero m := ⟨by omega⟩
  obtain ⟨A,ha,hc,hk⟩ := K_attained m
  refine ⟨s,?_⟩
  rw [← hk]
  exact separation (by decide : 0 < 1728) b ha (bound_mono hc r)

theorem strict_card : ∀ᶠ m : ℕ in atTop, minSize m < K m := by
  filter_upwards [quantitative] with m e
  nlinarith only [e.1,e.2]

/-- Ding–Zhao, arXiv:2307.12311v6, Conjecture 3.5, with the strict reverse
of the proposed equality at every sufficiently large order. -/
theorem strict_mean : ∀ᶠ m : ℕ in atTop, (m:ℝ)*ell m < (K m : ℝ)^2 := by
  filter_upwards [strict_card,eventually_gt_atTop 0] with m h hm
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  rw [ell,mul_div_cancel₀ _ hp.ne']
  exact_mod_cast Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)

theorem not_DZ35 : ¬ (∀ᶠ m : ℕ in atTop, (K m:ℝ)^2 = (m:ℝ)*ell m) := by
  intro e
  obtain ⟨m,he,h⟩ := (e.and strict_mean).exists
  exact h.ne he.symm

theorem disjoint_optimizers : ∀ᶠ m : ℕ in atTop, ∀ A : Finset (ZMod m), Basis A →
    A.card = minSize m → ∃ t, R m < sigma A t := by
  filter_upwards [R_bounded,optimal_peak 1728] with m r h
  intro A ha hk
  obtain ⟨t,ht⟩ := h A ha hk
  exact ⟨t,r.trans_lt ht⟩

end MeanPeak
end

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace MeanPeak
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] {A : Finset G}

/-- Seven ordered pairs cannot all be off the diagonal. -/
theorem seven_diag (A : Finset G) (t : G) (h : sigma A t = 7) : 1 ≤ diag A t := by
  by_contra! hd
  let i := Fintype.equivFin G
  let P := (A ×ˢ A).filter (fun p => p.1+p.2 = t)
  let lt (p : G × G) := i p.1 < i p.2
  have flip (p : G × G) (hp : p ∈ P) : p.swap ∈ P ∧ (lt p.swap ↔ ¬lt p) := by
    obtain ⟨x,y⟩ := p
    obtain ⟨hxy,e⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    change x+y=t at e
    have d : i x ≠ i y := by
      intro eq
      have eq' := i.injective eq
      subst y
      exact hd.not_ge (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩⟩)
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,(add_comm y x).trans e⟩,
      show i y < i x ↔ ¬i x < i y by omega⟩
  classical
  have eq : (P.filter lt).card = (P.filter (fun p => ¬lt p)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_
      (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _)
    · intro p hp
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      obtain ⟨hs,hiff⟩ := flip p hp
      exact mem_filter.mpr ⟨hs,fun h => hiff.mp h hl⟩
    · intro p hp
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      obtain ⟨hs,hiff⟩ := flip p hp
      exact mem_filter.mpr ⟨hs,hiff.mpr hl⟩
  have e := card_filter_add_card_filter_not (s:=P) lt
  change P.card = 7 at h
  omega

def high (A : Finset G) := univ.filter (fun t => 8 ≤ sigma A t)
def four (A : Finset G) := univ.filter (fun t => sigma A t = 4)

theorem local_loss {C : ℕ} (ha : Basis A) (hc : Bound A C) (t : G) :
    sigma A t ^ 2 + 12 + (if sigma A t = 4 then 4 else 0) ≤
    8*sigma A t + 5*diag A t + (if 8 ≤ sigma A t then (C-2)*(C-6) else 0) := by
  have u := ha t
  have w := hc t
  by_cases hx : 8 ≤ sigma A t
  · rw [if_pos hx,if_neg (show sigma A t ≠ 4 by omega)]
    have e : (C-2)*(C-6)+8*C = C^2+12 := by
      have he : C = (C-6)+6 := by omega
      rw [show C-2 = (C-6)+4 by omega]
      nlinarith
    nlinarith
  rw [if_neg hx]
  by_cases hf : sigma A t = 4
  · rw [if_pos hf,hf]; omega
  rw [if_neg hf]
  rcases two_or_diag ha t with b|b
  · by_cases h : sigma A t = 7
    · have := seven_diag A t h; rw [h]; omega
    · have l : sigma A t ≤ 6 := by omega
      nlinarith
  · by_cases h : sigma A t = 1
    · rw [h]; omega
    · nlinarith [show 2 ≤ sigma A t by omega,show sigma A t ≤ 7 by omega]

/-- Any shortfall from the proposed constant forces many residues of high multiplicity. -/
theorem loss {C : ℕ} (ha : Basis A) (hc : Bound A C) :
    6*Fintype.card G + 6 + 4*(four A).card ≤
      2*A.card^2 + 10*A.card + (C-2)*(C-6)*(high A).card := by
  have hu := Finset.sum_le_sum (s:=univ) (fun t _ => local_loss ha hc t)
  simp only [sum_add_distrib,← Finset.sum_filter,sum_const,card_univ,smul_eq_mul,
    ← Finset.mul_sum,(totals A).1,(totals A).2.2,energy] at hu
  unfold four high
  nlinarith only [hu,diff_lower A 2]

/-- Necessary condition for violations of Ding–Zhao 3.4 by a fixed margin.
The bound applies to every basis attaining the least possible peak. -/
theorem obstruction (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ [_h : NeZero m], ∀ A : Finset (ZMod m),
    Basis A → Bound A (R m) → (A.card:ℝ)^2 ≤ (3-δ)*m →
      δ*m + 4*(four A).card ≤ (1726:ℝ)*1722*(high A).card := by
  obtain ⟨M,hM⟩ := exists_nat_gt (300/δ^2)
  filter_upwards [eventually_ge_atTop M,R_bounded] with m h hm
  intro hn A ha hc hk
  have mp := (show (0:ℝ) ≤ m from Nat.cast_nonneg _)
  have l : (300:ℝ) < (m:ℝ)*δ^2 :=
    (div_lt_iff₀ (by positivity : 0 < δ^2)).mp
      (hM.trans_le (show (M:ℝ) ≤ m by exact_mod_cast h))
  have u : (A.card:ℝ)^2 ≤ 3*m := by nlinarith [mul_nonneg hd.le mp]
  have b : (10:ℝ)*A.card ≤ δ*m := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [u,mul_le_mul_of_nonneg_right l.le mp]
  have hx := loss ha (bound_mono hc hm)
  rw [ZMod.card] at hx
  have hx' : (6:ℝ)*m + 6 + 4*(four A).card ≤
      2*(A.card:ℝ)^2 + 10*A.card + 1726*1722*(high A).card := by
    exact_mod_cast hx
  linarith only [hk,b,hx']

end MeanPeak

end
open Finset Filter
open scoped Topology
theorem solution :
    let σ (m : ℕ) (A : Finset (ZMod m)) (t : ZMod m) :=
      ((A ×ˢ A).filter (fun p => p.1 + p.2 = t)).card
    let covers (m : ℕ) (A : Finset (ZMod m)) := ∀ t, 1 ≤ σ m A t
    let bound (m : ℕ) (A : Finset (ZMod m)) (c : ℕ) := ∀ t, σ m A t ≤ c
    let b (m : ℕ) := sInf {k : ℕ | ∃ A : Finset (ZMod m), covers m A ∧ A.card = k}
    let ell (m : ℕ) := (b m : ℝ)^2 / m
    let R (m : ℕ) := sInf {c : ℕ | ∃ A : Finset (ZMod m), covers m A ∧ bound m A c}
    let K (m : ℕ) := sInf {k : ℕ | ∃ A : Finset (ZMod m),
      covers m A ∧ bound m A (R m) ∧ A.card = k}
    Tendsto ell atTop (𝓝 2) ∧ (∀ᶠ m : ℕ in atTop, (m : ℝ) * ell m < (K m : ℝ)^2) := by
  exact ⟨MeanPeak.ell_limit, MeanPeak.strict_mean⟩

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
