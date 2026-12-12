-- Prove2me | solution 1 for SymBoolFunc.central_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:50.45567+00:00
-- url     : https://prove2.me/submissions/9486ad0c-7a3f-4770-99bc-0e1b1a8dbd8e

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison
import Theorems.hex_01.hex_47.Thm_SymBoolFunc_exists_rationalCentralBlock

section

namespace SymBoolFunc

open Filter

theorem rpow_cube {a : ℝ} (ha : 0 ≤ a) (p : ℝ) : (a ^ (p / 3)) ^ 3 = a ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- `Λ_*² n ℓ² ≤ r³`, i.e. `r ≥ Λ_*^{2/3} n^{1/3} ℓ^{2/3}` in cubed form. -/
theorem deficitScale_cube_ge {Λs : ℝ} (hΛ : 0 ≤ Λs) (n : ℕ) :
    Λs ^ 2 * n * ellOf n ^ 2 ≤ (deficitScale Λs n : ℝ) ^ 3 := by
  have hℓ : 0 ≤ ellOf n := by linarith [ellOf_gt_one n]
  set x := Λs ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * ellOf n ^ (2 / 3 : ℝ) with hx
  have hx3 : x ^ 3 = Λs ^ 2 * n * ellOf n ^ 2 := by
    rw [hx, mul_pow, mul_pow, rpow_cube hΛ 2, rpow_cube (by positivity) 1, rpow_cube hℓ 2]
    simp [Real.rpow_one]
  rw [← hx3]
  exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil x) 3

end SymBoolFunc

end

section

namespace SymBoolFunc

open Matrix Polynomial

variable {K : Type*} [Field K]

/-- The monic recurrence with coefficient vector `c`, at position `k`. -/
def RecurrenceAt (x : ℕ → K) {d : ℕ} (c : Fin d → K) (k : ℕ) : Prop :=
  (∑ j : Fin d, x (k + j.val) * c j) = x (k + d)

/-- A finite recurrence on the half-open interval `[s,e)`. -/
def RecurrenceOn (x : ℕ → K) {d : ℕ} (c : Fin d → K) (s e : ℕ) : Prop :=
  ∀ k, s ≤ k → k + d < e → RecurrenceAt x c k

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix

variable {K : Type*} [Field K]

/-- The monic characteristic polynomial for the convention `x(k+d) = Σ x(k+j)c_j`. -/
noncomputable def recurrencePolynomial {d : ℕ} (c : Fin d → K) : K[X] :=
  X ^ d - ∑ j : Fin d, C (c j) * X ^ j.val

theorem degree_recurrencePolynomial {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).degree = d := by
  have h := degree_sum_fin_lt c
  unfold recurrencePolynomial
  rw [degree_sub_eq_left_of_degree_lt (by simpa only [degree_X_pow] using h), degree_X_pow]

theorem natDegree_recurrencePolynomial {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).natDegree = d :=
  natDegree_eq_of_degree_eq_some (degree_recurrencePolynomial c)

theorem monic_recurrencePolynomial {d : ℕ} (c : Fin d → K) : (recurrencePolynomial c).Monic :=
  (monic_X_pow d).sub_of_left (by simpa only [degree_X_pow] using degree_sum_fin_lt c)

theorem coeff_recurrencePolynomial_lt {d : ℕ} (c : Fin d → K) (j : Fin d) :
    (recurrencePolynomial c).coeff j.val = -c j := by
  classical
  simp [recurrencePolynomial, finsetSum_coeff, C_mul_X_pow_eq_monomial,
    coeff_monomial, Fin.val_inj, Nat.ne_of_lt j.isLt]

theorem coeff_recurrencePolynomial_top {d : ℕ} (c : Fin d → K) :
    (recurrencePolynomial c).coeff d = 1 := by
  have h : (recurrencePolynomial c).coeff (recurrencePolynomial c).natDegree = 1 := by
    rw [coeff_natDegree]
    exact (monic_recurrencePolynomial c).leadingCoeff
  simpa only [natDegree_recurrencePolynomial] using h

/-- Every monic polynomial has the coefficient convention used for finite recurrences. -/
theorem recurrencePolynomial_of_monic (P : K[X]) (hP : P.Monic) :
    recurrencePolynomial (fun j : Fin P.natDegree ↦ -P.coeff j.val) = P := by
  ext j
  by_cases hj : j < P.natDegree
  · simpa only [neg_neg] using
      coeff_recurrencePolynomial_lt (fun i : Fin P.natDegree ↦ -P.coeff i.val) ⟨j, hj⟩
  · by_cases he : j = P.natDegree
    · subst j
      rw [coeff_recurrencePolynomial_top, coeff_natDegree, hP.leadingCoeff]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_recurrencePolynomial]; omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]

theorem recurrenceValue_eq_sum {d : ℕ} (x : ℕ → K) (P : K[X]) (k : ℕ)
    (hP : P.degree < d) : recurrenceValue x P k = ∑ j : Fin d, x (k + j.val) * P.coeff j.val :=
  (Polynomial.sum_fin (fun j a ↦ x (k + j) * a) (fun _ ↦ mul_zero _) hP).symm

theorem recurrenceValue_recurrencePolynomial {d : ℕ} (x : ℕ → K) (c : Fin d → K) (k : ℕ) :
    recurrenceValue x (recurrencePolynomial c) k =
      x (k + d) - ∑ j : Fin d, x (k + j.val) * c j := by
  have hdeg : (recurrencePolynomial c).degree < (d + 1 : ℕ) := by
    rw [degree_recurrencePolynomial]
    exact_mod_cast Nat.lt_succ_self d
  rw [recurrenceValue_eq_sum (d := d + 1) x _ k hdeg, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, coeff_recurrencePolynomial_lt,
    coeff_recurrencePolynomial_top, mul_neg, mul_one, Finset.sum_neg_distrib]
  ring

theorem recurrenceOn_of_polynomialRecurrenceOn {d s e : ℕ} (x : ℕ → K) (c : Fin d → K)
    (hc : PolynomialRecurrenceOn x (recurrencePolynomial c) s e) : RecurrenceOn x c s e := by
  intro k hsk hke
  have h := hc k hsk (by simpa only [natDegree_recurrencePolynomial] using hke)
  rw [recurrenceValue_recurrencePolynomial] at h
  exact (sub_eq_zero.mp h).symm

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {R : Type*} [CommRing R]

theorem recurrenceState_add_one {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) :
    recurrenceState c h0 v (k + 1) = recurrenceTupleEquiv c h0 (recurrenceState c h0 v k) := by
  simp only [recurrenceState, add_comm k (1 : ℤ), zpow_add, zpow_one, Equiv.Perm.mul_apply]

/-- Reading the first coordinate after `j` shifts reads coordinate `j` of the old state. -/
theorem recurrenceState_coordinate {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) (j : Fin (d + 1)) :
    recurrenceState c h0 v (k + j.val) 0 = recurrenceState c h0 v k j := by
  induction j using Fin.induction generalizing k with
  | zero => simp
  | @succ j ih =>
    have he : k + (j.succ.val : ℤ) = (k + 1) + (j.castSucc.val : ℤ) := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [he, ih, recurrenceState_add_one, recurrenceTupleEquiv_castSucc]

/-- The coefficient-vector recurrence at every integer position. -/
def TwoSidedRecurrence {d : ℕ} (y : ℤ → R) (c : Fin d → R) : Prop :=
  ∀ k : ℤ, (∑ j : Fin d, y (k + j.val) * c j) = y (k + d)

/-- The two-sided extension supplied by the reversible shift. -/
noncomputable def recurrenceExtension {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (k : ℤ) : R :=
  recurrenceState c h0 v k 0

theorem recurrenceExtension_initial {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) (j : Fin (d + 1)) :
    recurrenceExtension c h0 v j.val = v j := by
  simpa only [recurrenceExtension, zero_add, recurrenceState_zero] using
    recurrenceState_coordinate c h0 v 0 j

theorem recurrenceExtension_recurrence {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) :
    TwoSidedRecurrence (recurrenceExtension c h0 v) c := by
  intro k
  simp only [recurrenceExtension, recurrenceState_coordinate]
  rw [← recurrenceTupleEquiv_last c h0, ← recurrenceState_add_one,
    ← recurrenceState_coordinate c h0 v (k + 1) (Fin.last d)]
  congr 1
  simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
  ring

/-- The state associated with any solution follows the same reversible shift. -/
theorem TwoSidedRecurrence.state_add_one {d : ℕ} {y : ℤ → R} {c : Fin (d + 1) → R}
    (hy : TwoSidedRecurrence y c) (h0 : IsUnit (c 0)) (k : ℤ) :
    (fun j : Fin (d + 1) ↦ y (k + 1 + j.val)) =
      recurrenceTupleEquiv c h0 (fun j ↦ y (k + j.val)) := by
  ext j
  cases j using Fin.lastCases with
  | last =>
    rw [recurrenceTupleEquiv_last, hy k]
    congr 1
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring
  | cast j =>
    rw [recurrenceTupleEquiv_castSucc]
    congr 1
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring

/-- Consecutive initial values determine every positive and negative index. -/
theorem TwoSidedRecurrence.eq_of_initial {d : ℕ} {y z : ℤ → R}
    {c : Fin (d + 1) → R} (hy : TwoSidedRecurrence y c) (hz : TwoSidedRecurrence z c)
    (h0 : IsUnit (c 0)) (hinit : ∀ j : Fin (d + 1), y j.val = z j.val) : y = z := by
  have hstate (k : ℤ) : (fun j : Fin (d + 1) ↦ y (k + j.val)) =
      (fun j : Fin (d + 1) ↦ z (k + j.val)) := by
    induction k using Int.induction_on with
    | zero => simpa only [zero_add] using funext hinit
    | succ k ih => rw [hy.state_add_one h0, hz.state_add_one h0, ih]
    | pred k ih =>
      apply (recurrenceTupleEquiv c h0).injective
      rw [← hy.state_add_one h0, ← hz.state_add_one h0]
      simpa only [sub_add_cancel] using ih
  ext k
  simpa using congrFun (hstate k) 0

theorem exists_unique_twoSidedRecurrence {d : ℕ} (c : Fin (d + 1) → R)
    (h0 : IsUnit (c 0)) (v : Fin (d + 1) → R) :
    ∃! y : ℤ → R, TwoSidedRecurrence y c ∧ ∀ j : Fin (d + 1), y j.val = v j := by
  refine ⟨recurrenceExtension c h0 v,
    ⟨recurrenceExtension_recurrence c h0 v, recurrenceExtension_initial c h0 v⟩, ?_⟩
  intro y hy
  exact hy.1.eq_of_initial (recurrenceExtension_recurrence c h0 v) h0
    (fun j ↦ (hy.2 j).trans (recurrenceExtension_initial c h0 v j).symm)

/-- The actual monic polynomial and the solved coefficient-vector convention agree. -/
theorem twoSidedPolynomialRecurrence_iff {y : ℤ → R} {P : R[X]} (hP : P.Monic) :
    TwoSidedPolynomialRecurrence y P ↔
      TwoSidedRecurrence y (fun j : Fin P.natDegree ↦ -P.coeff j.val) := by
  have hsum (k : ℤ) : P.sum (fun j a ↦ y (k + j) * a) =
      (∑ j : Fin P.natDegree, y (k + j.val) * P.coeff j.val) + y (k + P.natDegree) := by
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _)
      (show P.degree < (P.natDegree + 1 : ℕ) from
        degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)),
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, coeff_natDegree, hP.leadingCoeff, mul_one]
  simp only [TwoSidedPolynomialRecurrence, TwoSidedRecurrence, hsum, mul_neg,
    Finset.sum_neg_distrib]
  exact forall_congr' (fun _ ↦ by constructor <;> intro h <;> linear_combination -h)

/-- A monic polynomial with unit constant coefficient has a unique two-sided
solution for arbitrary consecutive initial data over its coefficient ring. -/
theorem exists_unique_twoSidedPolynomialRecurrence (P : R[X]) (hP : P.Monic)
    (hdegree : 0 < P.natDegree) (hzero : IsUnit (P.coeff 0)) (v : Fin P.natDegree → R) :
    ∃! y : ℤ → R, TwoSidedPolynomialRecurrence y P ∧
      ∀ j : Fin P.natDegree, y j.val = v j := by
  generalize hd : P.natDegree = d at v ⊢
  cases d with
  | zero => omega
  | succ d =>
    let c : Fin (d + 1) → R := fun j ↦ -P.coeff j.val
    have h0 : IsUnit (c 0) := hzero.neg
    have hiff (y : ℤ → R) : TwoSidedPolynomialRecurrence y P ↔ TwoSidedRecurrence y c := by
      have h := twoSidedPolynomialRecurrence_iff (y := y) hP
      rw [hd] at h
      exact h
    simpa only [hiff] using exists_unique_twoSidedRecurrence c h0 v

/-- A polynomial solution matching the initial state matches the entire finite word. -/
theorem TwoSidedPolynomialRecurrence.agrees_on {K : Type*} [Field K]
    {P : K[X]} (hP : P.Monic) {y : ℤ → K} (hy : TwoSidedPolynomialRecurrence y P)
    (x : ℕ → K) {L : ℕ} (hrec : PolynomialRecurrenceOn x P 0 L)
    (hinit : ∀ k < P.natDegree, y k = x k) : ∀ k < L, y k = x k := by
  let c : Fin P.natDegree → K := fun j ↦ -P.coeff j.val
  have hx : RecurrenceOn x c 0 L := by
    apply recurrenceOn_of_polynomialRecurrenceOn
    rwa [recurrencePolynomial_of_monic P hP]
  have hyr : TwoSidedRecurrence y c := (twoSidedPolynomialRecurrence_iff hP).mp hy
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hkd : k < P.natDegree
    · exact hinit k hkd
    let m := k - P.natDegree
    have hmk : m + P.natDegree = k := by dsimp [m]; omega
    have he := hyr (m : ℤ)
    simp only [← Nat.cast_add, hmk] at he
    rw [← he]
    calc
      _ = ∑ j : Fin P.natDegree, x (m + j.val) * c j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [ih (m + j.val) (by omega) (by omega)]
      _ = x k := by rw [hx m (by omega) (by omega), hmk]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- A polynomial of degree below `d` annihilating `y` vanishes if some `d × d` Hankel matrix of
`y` is nonsingular. -/
theorem eq_zero_of_twoSidedHankel_det_ne_zero {y : ℤ → K} {R : K[X]} {k : ℤ} {d : ℕ}
    (hdet : (twoSidedHankel y k d).det ≠ 0) (hR : TwoSidedPolynomialRecurrence y R)
    (hRd : R.degree < d) : R = 0 := by
  classical
  let g : Fin d → K := fun j ↦ R.coeff j.val
  have hg : (twoSidedHankel y k d).mulVec g = 0 := by
    funext i
    have h := hR (k + i)
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + i + j) * a) (fun _ ↦ mul_zero _) hRd] at h
    simp only [Matrix.mulVec, dotProduct, twoSidedHankel, Matrix.of_apply, Pi.zero_apply, g]
    rw [← h]
  have hg0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hg
  ext j
  by_cases hj : j < d
  · have := congrFun hg0 ⟨j, hj⟩
    simpa [g] using this
  · rw [coeff_eq_zero_of_degree_lt (hRd.trans_le (by exact_mod_cast not_lt.mp hj)),
      coeff_zero]

/-- A monic polynomial satisfied by `y` is its minimal polynomial if some Hankel matrix of
size `deg P` is nonsingular. -/
theorem isMinimalPolynomial_of_twoSidedHankel {y : ℤ → K} {P : K[X]} (hP : P.Monic)
    (hy : TwoSidedPolynomialRecurrence y P) (k : ℤ)
    (hdet : (twoSidedHankel y k P.natDegree).det ≠ 0) : IsMinimalPolynomial y P := by
  refine ⟨hP, hy, fun Q hQ ↦ ?_⟩
  have hRrec : TwoSidedPolynomialRecurrence y (Q %ₘ P) := by
    have hsplit := modByMonic_add_div Q P
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ ⊢
    have hP' := twoSidedPolynomialRecurrence_iff_aeval.mp hy
    rw [← hsplit, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply] at hQ
    have hcomm : aeval sequenceShift P (aeval sequenceShift (Q /ₘ P) y) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hP',
        map_zero]
    rw [hcomm, add_zero] at hQ
    exact hQ
  have hR0 := eq_zero_of_twoSidedHankel_det_ne_zero hdet hRrec
    ((degree_modByMonic_lt Q hP).trans_le degree_le_natDegree)
  exact (modByMonic_eq_zero_iff_dvd hP).mp hR0

end SymBoolFunc

end

section

namespace SymBoolFunc

theorem arcDeterminantSize_le {W ε : ℝ} (hW : 1 ≤ 8 * W) :
    (arcDeterminantSize W ε : ℝ) ≤ 5 + 32 / ε ^ 2 * Real.log (8 * W) := by
  have hx : 0 ≤ 32 / ε ^ 2 * Real.log (8 * W) := by
    exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (Real.log_nonneg hW)
  have h := Nat.ceil_lt_add_one hx
  dsimp only [arcDeterminantSize]
  push_cast
  linarith

/-- A single logarithmic budget suffices for the decay condition at the ceiling size. -/
theorem arcDeterminantSize_decay {W ε R κ : ℝ} (hW : 1 ≤ 8 * W)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hbudget : 15 + 96 * Real.log (8 * W) ≤ κ * ε * R) :
    3 * ε * arcDeterminantSize W ε ≤ κ * R := by
  have hD := arcDeterminantSize_le (ε := ε) hW
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hmul := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 3 * ε ^ 2)
  have heq : 3 * ε ^ 2 * (5 + 32 / ε ^ 2 * Real.log (8 * W)) =
      15 * ε ^ 2 + 96 * Real.log (8 * W) := by field_simp; ring
  rw [heq] at hmul
  have hs : ε ^ 2 ≤ 1 := by nlinarith
  apply (mul_le_mul_iff_left₀ hε0).mp
  nlinarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Filter

theorem centralDegreeConstant_pos : 0 < centralDegreeConstant := by
  unfold centralDegreeConstant
  positivity

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

/-- Theorem `thm:central-recurrence`, with `c₁ = e^{-3/2}/32` and `C_d = 4 C`. -/
theorem central_recurrence__sol :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ S : Standing Λs n, Nonempty (CentralData S) := by
  have hκ : 0 < flatteningDecay * Real.exp (-(3 / 2 : ℝ)) := by unfold flatteningDecay; positivity
  have hc1 : 0 < cOne := by unfold cOne; positivity
  filter_upwards [eventually_ge_atTop
    (max 1 (max (495 / (flatteningDecay * Real.exp (-(3 / 2 : ℝ)))) (2 * CDeg / cOne)))]
    with Λs hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛ2 : 495 / (flatteningDecay * Real.exp (-(3 / 2 : ℝ))) ≤ Λs :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hΛ
  have hΛ3 : 2 * CDeg / cOne ≤ Λs := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hΛ
  filter_upwards [eventually_scale_comparison hΛ1, eventually_ge_atTop 8] with n hsc hn8
  obtain ⟨hM2, hM3R, hn4, hΛlo, hΛhi, hreq⟩ := hsc
  intro S
  set r := deficitScale Λs n with hr
  set M := scaleM Λs n with hM
  set ℓ := ellOf n with hℓ
  have hℓ1 : 1 < ℓ := ellOf_gt_one n
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hr0R : (0 : ℝ) < r := by
    rw [hreq]; have : (0 : ℝ) < scaleLam Λs n := by linarith
    positivity
  have hr0 : 0 < r := by exact_mod_cast hr0R
  have hdef := S.deficit_ge
  have hrn : r ≤ n := hdef.trans (Nat.sub_le _ _)
  have hrnR : (r : ℝ) ≤ n := by exact_mod_cast hrn
  -- the decay condition
  have hε0 : 0 < smallArcRadius n r := by unfold smallArcRadius; positivity
  have hε1 : smallArcRadius n r ≤ 1 := by
    unfold smallArcRadius
    have h1 : Real.sqrt ((r : ℝ) / n) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact (div_le_one (by linarith)).mpr hrnR
    have h2 : Real.exp (-(3 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith [Real.exp_pos (-(3 / 2 : ℝ)), Real.sqrt_nonneg ((r : ℝ) / n)]
  have hεr : Real.exp (-(3 / 2 : ℝ)) * Λs * ℓ ≤ smallArcRadius n r * r := by
    unfold smallArcRadius
    have hcube := deficitScale_cube_ge (by linarith : (0 : ℝ) ≤ Λs) n
    rw [← hℓ, ← hr] at hcube
    have hsq : (Λs * ℓ) ^ 2 ≤ (Real.sqrt ((r : ℝ) / n) * r) ^ 2 := by
      have e : (Real.sqrt ((r : ℝ) / n) * r) ^ 2 = (r : ℝ) ^ 3 / n := by
        rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]; field_simp
      rw [e, le_div_iff₀ (by linarith)]
      linarith
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
    nlinarith [Real.exp_pos (-(3 / 2 : ℝ))]
  have hlog32 : Real.log (8 * (4 * (n + 1 : ℝ))) ≤ 5 * ℓ := by
    rw [hℓ, ellOf, ← Real.log_rpow (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) (by linarith : (4 : ℝ) ≤ n + 3) 4]
  have hdecay : 3 * smallArcRadius n r * centralDeterminantSize n r ≤ flatteningDecay * r := by
    apply arcDeterminantSize_decay (by nlinarith) hε0 hε1
    have h1 : 495 ≤ flatteningDecay * Real.exp (-(3 / 2 : ℝ)) * Λs := by
      rwa [div_le_iff₀ hκ, mul_comm] at hΛ2
    have h2 : 15 + 96 * Real.log (8 * (4 * (n + 1 : ℝ))) ≤ 495 * ℓ := by nlinarith
    calc 15 + 96 * Real.log (8 * (4 * (n + 1 : ℝ))) ≤ 495 * ℓ := h2
      _ ≤ flatteningDecay * Real.exp (-(3 / 2 : ℝ)) * Λs * ℓ := by gcongr
      _ = flatteningDecay * (Real.exp (-(3 / 2 : ℝ)) * Λs * ℓ) := by ring
      _ ≤ flatteningDecay * (smallArcRadius n r * r) := by
          gcongr; unfold flatteningDecay; positivity
      _ = _ := by ring
  obtain ⟨B⟩ := exists_rationalCentralBlock S.nonconstant hn8 hr0 hdef hdecay
  set d := B.polynomial.natDegree with hd
  have hd1 : 0 < d := B.degree_pos
  -- the degree bound in the scale of the standing assumptions
  have hdeg : (d : ℝ) ≤ CDeg * (M : ℝ) ^ 2 * ℓ := by
    have h1 := B.degree_bound
    have hlogn : Real.log n ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
    have hnr : (n : ℝ) / r ≤ 4 * (M : ℝ) ^ 2 := by
      rw [div_le_iff₀ hr0R]
      have : (M : ℝ) ^ 3 * scaleR Λs n = (M : ℝ) ^ 2 * r := by
        rw [show scaleR Λs n = r / M from rfl]; field_simp
      nlinarith
    have hC : 0 ≤ centralDegreeConstant := centralDegreeConstant_pos.le
    calc (d : ℝ) ≤ centralDegreeConstant * ((n : ℝ) / r) * Real.log n := h1
      _ ≤ centralDegreeConstant * (4 * (M : ℝ) ^ 2) * ℓ := by gcongr
      _ = CDeg * (M : ℝ) ^ 2 * ℓ := by unfold CDeg; ring
  -- the block length
  have hlen : uZero Λs n ≤ B.length := by
    refine le_trans ?_ B.length_lower
    unfold uZero cOne
    have hMr : (M : ℝ) ^ 2 * scaleR Λs n ≤ Real.sqrt ((n : ℝ) * r) := by
      have e : (M : ℝ) ^ 2 * scaleR Λs n = M * r := by
        rw [show scaleR Λs n = r / M from rfl]; field_simp
      rw [e]
      apply Real.le_sqrt_of_sq_le
      have : (M : ℝ) ^ 3 * scaleR Λs n = (M : ℝ) ^ 2 * r := by
        rw [show scaleR Λs n = r / M from rfl]; field_simp
      nlinarith
    have := mul_le_mul_of_nonneg_left hMr (by positivity : (0 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ)) / 32)
    linarith
  have h2d : 2 * d ≤ B.length := by
    have hΛd : 2 * CDeg ≤ cOne * Λs := by rw [div_le_iff₀ hc1] at hΛ3; linarith
    have hu : uZero Λs n = cOne * scaleLam Λs n * (M : ℝ) ^ 2 * ℓ := by
      unfold uZero
      rw [show scaleR Λs n = scaleLam Λs n * ℓ by
        rw [show scaleLam Λs n = scaleR Λs n / ℓ from rfl]; field_simp]
      ring
    have h1 : (2 * d : ℝ) ≤ uZero Λs n := by
      rw [hu]
      have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ 2 * ℓ := by positivity
      calc (2 * d : ℝ) ≤ 2 * (CDeg * (M : ℝ) ^ 2 * ℓ) := by linarith
        _ = 2 * CDeg * ((M : ℝ) ^ 2 * ℓ) := by ring
        _ ≤ cOne * Λs * ((M : ℝ) ^ 2 * ℓ) := by gcongr
        _ ≤ cOne * scaleLam Λs n * ((M : ℝ) ^ 2 * ℓ) := by gcongr
        _ = _ := by ring
    exact_mod_cast h1.trans hlen
  -- the two-sided extension
  have hunit : IsUnit (B.polynomial.coeff 0) := isUnit_iff_ne_zero.mpr B.regular
  obtain ⟨z, ⟨hz, hzinit⟩, _⟩ := exists_unique_twoSidedPolynomialRecurrence B.polynomial
    B.monic hd1 hunit (fun j ↦ B.word j.val)
  have hagree := hz.agrees_on B.monic B.word B.recurrence (fun k hk ↦ hzinit ⟨k, hk⟩)
  let y : ℤ → ℚ := fun k ↦ z (k - B.start)
  have hy : TwoSidedPolynomialRecurrence y B.polynomial := by
    intro k
    have := hz (k - B.start)
    simpa only [y, sub_add_eq_add_sub] using this
  have hhank : twoSidedHankel y B.start d = hankel B.word 0 d := by
    ext i j
    simp only [twoSidedHankel, hankel, Matrix.of_apply, y, zero_add]
    rw [show (B.start : ℤ) + i.val + j.val - B.start = ((i.val + j.val : ℕ) : ℤ) by push_cast; ring]
    exact hagree _ (by omega)
  have hmin : IsMinimalPolynomial y B.polynomial := by
    apply isMinimalPolynomial_of_twoSidedHankel B.monic hy B.start
    rw [hhank]; exact B.nonsingular
  refine ⟨{
    y := y
    P := B.polynomial
    minimal := hmin
    degree_pos := hd1
    degree_le := hdeg
    start := B.start
    len := B.length
    centered := B.centered
    len_ge := hlen
    agree := ?_ }⟩
  intro k hk1 hk2
  obtain ⟨hkn, hword⟩ := B.profile_agreement (k - B.start) (by omega)
  have hyk : y k = B.word (k - B.start) := by
    simp only [y]
    rw [show (k : ℤ) - B.start = ((k - B.start : ℕ) : ℤ) by push_cast [Nat.cast_sub hk1]; ring]
    exact hagree _ (by omega)
  rw [hyk, hword]
  have hkn' : k < n + 1 := by omega
  simp only [Standing.Z, signWord, signProfile]
  have hk' : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ).toNat ≤ n := ⟨by omega, by simp; omega⟩
  simp only [hk', and_self, dite_true]
  rw [show (⟨B.start + (k - B.start), hkn⟩ : Fin (n + 1)) = ⟨(k : ℤ).toNat, by simp; omega⟩ by
    ext; simp; omega]
  cases h : S.F ⟨(k : ℤ).toNat, _⟩ <;> norm_num [boolValue, h]

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.central_recurrence__sol := @SymBoolFunc.central_recurrence__sol
