-- Prove2me | solution 1 for KrennGu.krennGu_monochromatic_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T20:28:10.111927+00:00
-- url     : https://prove2.me/submissions/4c66d2dd-0511-4695-86a1-dfad61b9771b

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem

open scoped BigOperators
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KrennGu

section MvPolyHelpers

variable {σ F : Type*} [Field F] [DecidableEq σ]

/-- Setting variable `a` to `0` and leaving all other variables unchanged. -/
noncomputable def killVar (a : σ) : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  MvPolynomial.aeval (fun s => if s = a then (0 : MvPolynomial σ F) else MvPolynomial.X s)

lemma killVar_X (a s : σ) :
    killVar (F := F) a (MvPolynomial.X s) = if s = a then 0 else MvPolynomial.X s := by
  simp [killVar]

lemma killVar_monomial (a : σ) (m : σ →₀ ℕ) (c : F) :
    killVar (F := F) a (MvPolynomial.monomial m c) =
      if m a = 0 then MvPolynomial.monomial m c else 0 := by
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : killVar (F := F) a (MvPolynomial.C c) = MvPolynomial.C c := by
    simp [killVar]
  rw [hC, Finsupp.prod, map_prod]
  by_cases hma : m a = 0
  · simp only [hma, ↓reduceIte]
    have hprod : ∏ s ∈ m.support, killVar (F := F) a ((MvPolynomial.X s) ^ m s) =
        ∏ s ∈ m.support, (MvPolynomial.X s : MvPolynomial σ F) ^ m s := by
      apply Finset.prod_congr rfl; intro s hs
      have hsa : s ≠ a := fun h => by subst h; exact Finsupp.mem_support_iff.mp hs hma
      rw [map_pow, killVar_X, if_neg hsa]
    rw [hprod]
  · simp only [hma, ↓reduceIte]
    have hmem : a ∈ m.support := Finsupp.mem_support_iff.mpr hma
    have hzero : killVar (F := F) a ((MvPolynomial.X a) ^ m a) = 0 := by
      rw [map_pow, killVar_X, if_pos rfl, zero_pow hma]
    rw [Finset.prod_eq_zero hmem hzero, mul_zero]

/-- `X a ∣ p` iff `killVar a p = 0`. -/
lemma dvd_X_iff_killVar_eq_zero (a : σ) (p : MvPolynomial σ F) :
    MvPolynomial.X a ∣ p ↔ killVar (F := F) a p = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul, killVar_X, if_pos rfl, zero_mul]
  · intro hk
    -- Every m ∈ p.support must have m a ≠ 0
    have hsupp : ∀ m ∈ p.support, m a ≠ 0 := by
      intro m hm hma
      have hcoeff : MvPolynomial.coeff m (killVar (F := F) a p) = MvPolynomial.coeff m p := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum, MvPolynomial.coeff_sum]
        have : ∀ d ∈ p.support,
            MvPolynomial.coeff m (killVar (F := F) a (MvPolynomial.monomial d (MvPolynomial.coeff d p))) =
            if d = m then MvPolynomial.coeff m p else 0 := by
          intro d _
          rw [killVar_monomial]
          by_cases hd1 : d a = 0
          · rw [if_pos hd1, MvPolynomial.coeff_monomial]
            by_cases hdm : d = m
            · subst hdm; simp
            · simp [hdm]
          · rw [if_neg hd1, MvPolynomial.coeff_zero]
            have hdm : d ≠ m := fun h => hd1 (h ▸ hma)
            rw [if_neg hdm]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' p.support m, if_pos hm]
      rw [hk, MvPolynomial.coeff_zero] at hcoeff
      exact MvPolynomial.mem_support_iff.mp hm hcoeff.symm
    -- Factor out X a from each term of p.as_sum
    refine ⟨∑ m ∈ p.support, MvPolynomial.monomial (m - Finsupp.single a 1) (MvPolynomial.coeff m p), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [p.as_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    apply congrArg (fun d => MvPolynomial.monomial d (MvPolynomial.coeff m p))
    ext s
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hs : a = s
    · subst hs; rw [if_pos rfl]; have := hsupp m hm; omega
    · rw [if_neg hs]; omega

/-- `X a ∣ p` iff every monomial in `p.support` has positive exponent in `a`. -/
lemma dvd_X_iff_support (a : σ) (p : MvPolynomial σ F) :
    MvPolynomial.X a ∣ p ↔ ∀ m ∈ p.support, 1 ≤ m a := by
  constructor
  · rintro ⟨q, rfl⟩ m hm
    have h := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul'] at h
    by_contra hlt
    have h0 : m a = 0 := by omega
    have hns : ¬ (Finsupp.single a 1 ≤ m) := by
      intro hle
      have := hle a
      simp [h0] at this
    rw [if_neg hns] at h
    exact h rfl
  · intro hall
    rw [dvd_X_iff_killVar_eq_zero]
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro m hm
    rw [killVar_monomial, if_neg (by have := hall m hm; omega)]

/-- `X a` is prime in `MvPolynomial σ F` (without needing UFD!). -/
lemma X_dvd_mul (a : σ) (p q : MvPolynomial σ F) :
    MvPolynomial.X a ∣ p * q → MvPolynomial.X a ∣ p ∨ MvPolynomial.X a ∣ q := by
  rw [dvd_X_iff_killVar_eq_zero, dvd_X_iff_killVar_eq_zero, dvd_X_iff_killVar_eq_zero, map_mul]
  exact mul_eq_zero.mp

/-- Every divisor of a nonzero monomial in `MvPolynomial σ F` (with `LinearOrder σ`) is a monomial! -/
lemma dvd_monomial_eq_monomial [LinearOrder σ] {p q : MvPolynomial σ F} {d : σ →₀ ℕ} {c : F}
    (hc : c ≠ 0) (hpq : p * q = MvPolynomial.monomial d c) :
    ∃ (a : F) (m : σ →₀ ℕ), p = MvPolynomial.monomial m a ∧ a ≠ 0 ∧ m ≤ d := by
  classical
  have hp0 : p ≠ 0 := by
    intro h; rw [h, zero_mul] at hpq
    exact hc (by simpa using congrArg (MvPolynomial.coeff d) hpq.symm)
  have hq0 : q ≠ 0 := by
    intro h; rw [h, mul_zero] at hpq
    exact hc (by simpa using congrArg (MvPolynomial.coeff d) hpq.symm)
  have hps : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
  have hqs : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq0
  -- Compare min and max in Lex (σ →₀ ℕ)
  let e : (σ →₀ ℕ) ≃ Lex (σ →₀ ℕ) := toLex
  let pL := p.support.image e
  let qL := q.support.image e
  have hpL : pL.Nonempty := hps.image e
  have hqL : qL.Nonempty := hqs.image e
  let mMin := e.symm (pL.min' hpL)
  let mMax := e.symm (pL.max' hpL)
  let nMin := e.symm (qL.min' hqL)
  let nMax := e.symm (qL.max' hqL)
  have hmMin_mem : mMin ∈ p.support := by
    rcases Finset.mem_image.mp (Finset.min'_mem pL hpL) with ⟨m, hm, hme⟩
    have : m = mMin := by simp [mMin, ← hme]
    rwa [← this]
  have hmMax_mem : mMax ∈ p.support := by
    rcases Finset.mem_image.mp (Finset.max'_mem pL hpL) with ⟨m, hm, hme⟩
    have : m = mMax := by simp [mMax, ← hme]
    rwa [← this]
  have hnMin_mem : nMin ∈ q.support := by
    rcases Finset.mem_image.mp (Finset.min'_mem qL hqL) with ⟨n, hn, hne⟩
    have : n = nMin := by simp [nMin, ← hne]
    rwa [← this]
  have hnMax_mem : nMax ∈ q.support := by
    rcases Finset.mem_image.mp (Finset.max'_mem qL hqL) with ⟨n, hn, hne⟩
    have : n = nMax := by simp [nMax, ← hne]
    rwa [← this]
  -- Coefficient of mMin + nMin in p * q is coeff mMin p * coeff nMin q ≠ 0
  have hmin_in : mMin + nMin ∈ (p * q).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
    have huniq : ∀ x ∈ Finset.antidiagonal (mMin + nMin),
        MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q =
        if x = (mMin, nMin) then MvPolynomial.coeff mMin p * MvPolynomial.coeff nMin q else 0 := by
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      split_ifs with heq
      · subst heq; rfl
      · by_contra hnz
        have hx1 : x.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
        have hx2 : x.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
        have hle1 : e mMin ≤ e x.1 := by
          simpa [mMin] using Finset.min'_le pL (e x.1) (Finset.mem_image_of_mem e hx1)
        have hle2 : e nMin ≤ e x.2 := by
          simpa [nMin] using Finset.min'_le qL (e x.2) (Finset.mem_image_of_mem e hx2)
        have hsum : e mMin + e nMin = e x.1 + e x.2 := by
          change toLex (mMin + nMin) = toLex (x.1 + x.2)
          rw [hx]
        have h1eq : e mMin = e x.1 := le_antisymm hle1 (by
          by_contra hlt
          have hlt' : e mMin < e x.1 := lt_of_le_of_ne hle1 (fun h => hlt h.symm.le)
          exact ne_of_lt (add_lt_add_of_lt_of_le hlt' hle2) hsum)
        have h2eq : e nMin = e x.2 := by
          have : e nMin + e mMin = e x.2 + e x.1 := by rw [add_comm, hsum, add_comm]
          rw [h1eq] at this
          exact add_right_cancel this
        exact heq (Prod.ext (e.injective h1eq.symm) (e.injective h2eq.symm))
    rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq']
    have hmem_ad : (mMin, nMin) ∈ Finset.antidiagonal (mMin + nMin) := Finset.mem_antidiagonal.mpr rfl
    rw [if_pos hmem_ad]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmMin_mem) (MvPolynomial.mem_support_iff.mp hnMin_mem)
  have hmax_in : mMax + nMax ∈ (p * q).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
    have huniq : ∀ x ∈ Finset.antidiagonal (mMax + nMax),
        MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q =
        if x = (mMax, nMax) then MvPolynomial.coeff mMax p * MvPolynomial.coeff nMax q else 0 := by
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      split_ifs with heq
      · subst heq; rfl
      · by_contra hnz
        have hx1 : x.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
        have hx2 : x.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
        have hle1 : e x.1 ≤ e mMax := by
          simpa [mMax] using Finset.le_max' pL (e x.1) (Finset.mem_image_of_mem e hx1)
        have hle2 : e x.2 ≤ e nMax := by
          simpa [nMax] using Finset.le_max' qL (e x.2) (Finset.mem_image_of_mem e hx2)
        have hsum : e x.1 + e x.2 = e mMax + e nMax := by
          change toLex (x.1 + x.2) = toLex (mMax + nMax)
          rw [hx]
        have h1eq : e x.1 = e mMax := le_antisymm hle1 (by
          by_contra hlt
          have hlt' : e x.1 < e mMax := lt_of_le_of_ne hle1 (fun h => hlt h.symm.le)
          exact ne_of_lt (add_lt_add_of_lt_of_le hlt' hle2) hsum)
        have h2eq : e x.2 = e nMax := by
          have : e x.2 + e x.1 = e nMax + e mMax := by rw [add_comm, hsum, add_comm]
          rw [h1eq] at this
          exact add_right_cancel this
        exact heq (Prod.ext (e.injective h1eq) (e.injective h2eq))
    rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq']
    have hmem_ad : (mMax, nMax) ∈ Finset.antidiagonal (mMax + nMax) := Finset.mem_antidiagonal.mpr rfl
    rw [if_pos hmem_ad]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmMax_mem) (MvPolynomial.mem_support_iff.mp hnMax_mem)
  -- Since (p * q).support = {d}, both mMin + nMin = d and mMax + nMax = d!
  rw [hpq, MvPolynomial.support_monomial, if_neg hc, Finset.mem_singleton] at hmin_in hmax_in
  have hle_m : e mMin ≤ e mMax := by
    simpa [mMin, mMax] using Finset.min'_le pL (pL.max' hpL) (Finset.max'_mem pL hpL)
  have hle_n : e nMin ≤ e nMax := by
    simpa [nMin, nMax] using Finset.min'_le qL (qL.max' hqL) (Finset.max'_mem qL hqL)
  have hmeq : mMin = mMax := by
    apply e.injective
    apply le_antisymm hle_m
    by_contra hlt
    have hlt' : e mMin < e mMax := lt_of_le_of_ne hle_m (fun h => hlt h.symm.le)
    have hsum : e mMin + e nMin = e mMax + e nMax := by
      change toLex (mMin + nMin) = toLex (mMax + nMax)
      rw [hmin_in, hmax_in]
    exact ne_of_lt (add_lt_add_of_lt_of_le hlt' hle_n) hsum
  -- Therefore p.support = {mMin}!
  have hsupp_eq : p.support = {mMin} := by
    ext m
    simp only [Finset.mem_singleton]
    constructor
    · intro hm
      have h1 : e mMin ≤ e m := by
        simpa [mMin] using Finset.min'_le pL (e m) (Finset.mem_image_of_mem e hm)
      have h2 : e m ≤ e mMin := by
        rw [hmeq]
        simpa [mMax] using Finset.le_max' pL (e m) (Finset.mem_image_of_mem e hm)
      exact e.injective (le_antisymm h2 h1)
    · rintro rfl; exact hmMin_mem
  refine ⟨MvPolynomial.coeff mMin p, mMin, ?_, MvPolynomial.mem_support_iff.mp hmMin_mem, ?_⟩
  · conv_lhs => rw [p.as_sum, hsupp_eq, Finset.sum_singleton]
  · rw [← hmin_in]; exact le_self_add

end MvPolyHelpers

end KrennGu

namespace KrennGu

section AbstractCramerRigidity

variable {F : Type*} [Field F] {m : ℕ}

/-- Variable index `(t, j) : Fin m × Fin m` representing `λ_t(j)`. -/
abbrev VarIdx (m : ℕ) := Fin m × Fin m

/-- Linear order on `Fin m × Fin m` via `p ↦ p.1.val * m + p.2.val` for `dvd_monomial_eq_monomial`. -/
local instance : LinearOrder (VarIdx m) :=
  LinearOrder.lift' (fun p : Fin m × Fin m => p.1.val * m + p.2.val) (by
    intro a b hab
    dsimp only at hab
    have ha := a.2.isLt; have hb := b.2.isLt
    have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
    have h1 : a.1.val = b.1.val := by
      have hdiv := congrArg (· / m) hab
      rw [add_comm (a.1.val * m), add_comm (b.1.val * m),
          Nat.add_mul_div_right _ _ hm0, Nat.add_mul_div_right _ _ hm0,
          Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, zero_add, zero_add] at hdiv
      exact hdiv
    have h2 : a.2.val = b.2.val := by rw [h1] at hab; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- Polynomial ring `R = F[λ_t(j)]`. -/
abbrev PolyR (F : Type*) [Field F] (m : ℕ) := MvPolynomial (VarIdx m) F

/-- The `m × m` matrix `B(λ)` with `B j s = ∑ a, W s j a * X (s, a)`. -/
noncomputable def BMatrix (W : Fin m → Matrix (Fin m) (Fin m) F) :
    Matrix (Fin m) (Fin m) (PolyR F m) :=
  fun j s => ∑ a : Fin m, C (W s j a) * X (s, a)

/-- Support condition: `p` does not mention row `s`, and is homogeneous of degree `≤ 1` (or `= 1`) in each row `t ≠ s`. -/
def RowIndep (s : Fin m) (p : PolyR F m) : Prop :=
  ∀ d ∈ p.support, ∀ j : Fin m, d (s, j) = 0

def RowDegLeOne (s : Fin m) (p : PolyR F m) : Prop :=
  ∀ d ∈ p.support, ∀ t : Fin m, t ≠ s → (∑ j : Fin m, d (t, j)) ≤ 1

def RowDegEqOne (s : Fin m) (p : PolyR F m) : Prop :=
  ∀ d ∈ p.support, ∀ t : Fin m, t ≠ s → (∑ j : Fin m, d (t, j)) = 1

/-- Evaluation morphism setting `X (s, k) ↦ if k = j then 1 else 0` and leaving all other rows `t ≠ s` unchanged. -/
noncomputable def evalRowBasis (s j : Fin m) : PolyR F m →ₐ[F] PolyR F m :=
  MvPolynomial.aeval (fun p : VarIdx m =>
    if p.1 = s then (if p.2 = j then (1 : PolyR F m) else 0) else X p)

lemma evalRowBasis_of_RowIndep {s j : Fin m} {p : PolyR F m} (hp : RowIndep s p) :
    evalRowBasis (F := F) s j p = p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : evalRowBasis (F := F) s j (C (coeff d p)) = C (coeff d p) := by simp [evalRowBasis]
  rw [hC, Finsupp.prod, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  rw [map_pow]
  have hqs : q.1 ≠ s := by
    intro h
    have h0 := hp d hd q.2
    have hq0 : d q ≠ 0 := Finsupp.mem_support_iff.mp hq
    have : q = (s, q.2) := Prod.ext h rfl
    rw [this] at hq0
    exact hq0 h0
  simp [evalRowBasis, hqs]

lemma evalRowBasis_X_same (s j k : Fin m) :
    evalRowBasis (F := F) s j (X (s, k)) = if k = j then 1 else 0 := by
  simp [evalRowBasis]

/-- Extracting the coefficient of `X (s, j)` from `∑ k, p k * X (s, k) = 0` when each `p k` is independent of row `s`. -/
lemma coeff_extract_row {s : Fin m} {p : Fin m → PolyR F m}
    (hind : ∀ k, RowIndep s (p k))
    (hsum : ∑ k : Fin m, p k * X (s, k) = 0) :
    ∀ j : Fin m, p j = 0 := by
  intro j
  have h := congrArg (evalRowBasis (F := F) s j) hsum
  rw [map_zero, map_sum] at h
  have hterm : ∀ k : Fin m, evalRowBasis (F := F) s j (p k * X (s, k)) = if k = j then p j else 0 := by
    intro k
    rw [map_mul, evalRowBasis_of_RowIndep (hind k), evalRowBasis_X_same]
    split_ifs with hkj
    · subst hkj; rw [mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)] at h
  exact h

/-- Helper: `RowIndep` is closed under `0`, `+`, `-`, `*`, `C`, `X (t, _)` for `t ≠ s`, and finite sums/products. -/
lemma rowIndep_zero (s : Fin m) : RowIndep (F := F) s 0 := by
  intro d hd; simp at hd

lemma rowIndep_add {s : Fin m} {p q : PolyR F m} (hp : RowIndep s p) (hq : RowIndep s q) :
    RowIndep s (p + q) := by
  intro d hd j
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact hp d h j
  · exact hq d h j

lemma rowIndep_neg {s : Fin m} {p : PolyR F m} (hp : RowIndep s p) : RowIndep s (-p) := by
  intro d hd j
  rw [MvPolynomial.support_neg] at hd
  exact hp d hd j

lemma rowIndep_mul {s : Fin m} {p q : PolyR F m} (hp : RowIndep s p) (hq : RowIndep s q) :
    RowIndep s (p * q) := by
  intro d hd j
  have h := MvPolynomial.support_mul p q hd
  rcases Finset.mem_add.mp h with ⟨d1, hd1, d2, hd2, rfl⟩
  simp [hp d1 hd1 j, hq d2 hd2 j]

lemma rowIndep_C (s : Fin m) (c : F) : RowIndep (F := F) s (C c) := by
  classical
  intro d hd j
  have h := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_C] at h
  by_cases h0 : 0 = d
  · subst h0; simp
  · rw [if_neg h0] at h; exact (h rfl).elim

lemma rowIndep_X {s t : Fin m} (hts : t ≠ s) (a : Fin m) : RowIndep (F := F) s (X (t, a)) := by
  intro d hd j
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  subst hd
  simp [Finsupp.single_apply, hts]

lemma rowIndep_sum {ι : Type*} {s : Fin m} (S : Finset ι) (f : ι → PolyR F m)
    (hf : ∀ i ∈ S, RowIndep s (f i)) : RowIndep s (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rowIndep_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact rowIndep_add (hf a (Finset.mem_insert_self a S))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma rowIndep_prod {ι : Type*} {s : Fin m} (S : Finset ι) (f : ι → PolyR F m)
    (hf : ∀ i ∈ S, RowIndep s (f i)) : RowIndep s (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using rowIndep_C (F := F) s 1
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact rowIndep_mul (hf a (Finset.mem_insert_self a S))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma rowIndep_BMatrix (W : Fin m → Matrix (Fin m) (Fin m) F) {s t : Fin m} (hts : t ≠ s) (j : Fin m) :
    RowIndep s (BMatrix W j t) :=
  rowIndep_sum Finset.univ _ (fun a _ => rowIndep_mul (rowIndep_C s _) (rowIndep_X hts a))

/-- Evaluation of `p` at all-basis vector `λ_t = e_k` for all `t`. -/
noncomputable def evalAllBasis (k : Fin m) : PolyR F m →ₐ[F] F :=
  MvPolynomial.aeval (fun p : VarIdx m => if p.2 = k then (1 : F) else 0)

lemma evalAllBasis_X (k t j : Fin m) :
    evalAllBasis (F := F) k (X (t, j)) = if j = k then 1 else 0 := by
  simp [evalAllBasis]

lemma evalAllBasis_prod_erase (hm : 2 ≤ m) (s j k : Fin m) :
    evalAllBasis (F := F) k (∏ t ∈ Finset.univ.erase s, (X (t, j) : PolyR F m)) =
      if j = k then 1 else 0 := by
  rw [map_prod]
  by_cases hjk : j = k
  · subst hjk; simp [evalAllBasis]
  · simp only [hjk, ↓reduceIte]
    have hne : (Finset.univ.erase s : Finset (Fin m)).Nonempty := by
      have hc : (Finset.univ.erase s : Finset (Fin m)).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨t, ht⟩ := hne
    exact Finset.prod_eq_zero ht (by simp [evalAllBasis, hjk])

/-! ### Step 1: Non-degeneracy (`(BMatrix W).det ≠ 0`) -/

lemma BMatrix_det_ne_zero (W : Fin m → Matrix (Fin m) (Fin m) F)
    (α : Fin m → PolyR F m)
    (hsys : ∀ j : Fin m, ∑ s : Fin m, BMatrix W j s * α s = ∏ t : Fin m, X (t, j)) :
    (BMatrix W).det ≠ 0 := by
  classical
  intro hdet
  let R := PolyR F m
  let K := FractionRing R
  let fRK : R →+* K := algebraMap R K
  let BK : Matrix (Fin m) (Fin m) K := (BMatrix W).map fRK
  have hBK_det : BK.det = 0 := by
    change (fRK.mapMatrix (BMatrix W)).det = 0
    rw [← RingHom.map_det fRK (BMatrix W), hdet, map_zero]
  -- Choose a maximal subset S ⊆ Finset.univ of linearly independent columns of BK
  let P : Finset (Fin m) → Prop := fun S =>
    LinearIndependent K (fun s : S => fun j : Fin m => BK j s.1)
  have hP_empty : P ∅ := linearIndependent_empty_type
  have hfilt_ne : (Finset.univ.filter P).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_empty⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card hfilt_ne
  have hS_li : P S := (Finset.mem_filter.mp hS_mem).2
  have hS_ne_univ : S ≠ Finset.univ := by
    intro huniv
    have hli_all : LinearIndependent K (fun s : Fin m => fun j : Fin m => BK j s) := by
      rw [huniv] at hS_li
      exact hS_li.comp (fun s : Fin m => (⟨s, Finset.mem_univ s⟩ : (Finset.univ : Finset (Fin m))))
        (fun _ _ h => congrArg Subtype.val h)
    have hinj : Function.Injective BK.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hlin : ∑ s : Fin m, v s • (fun j : Fin m => BK j s) = 0 := by
        ext j
        have hj := congrFun (LinearMap.mem_ker.mp hv) j
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_comm] using hj
      exact funext (Fintype.linearIndependent_iff.mp hli_all v hlin)
    have hsurj : Function.Surjective BK.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
    -- Build right inverse of BK from surjectivity of mulVecLin
    have hinv : ∃ C : Matrix (Fin m) (Fin m) K, BK * C = 1 := by
      have hex : ∀ j : Fin m, ∃ v : Fin m → K, BK.mulVec v = Pi.single j 1 := fun j => hsurj (Pi.single j 1)
      choose cols hcols using hex
      refine ⟨Matrix.of (fun i j => cols j i), ?_⟩
      ext i j
      have hj := congrFun (hcols j) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using hj
    obtain ⟨C, hC⟩ := hinv
    have hdet1 : BK.det * C.det = 1 := by rw [← Matrix.det_mul, hC, Matrix.det_one]
    rw [hBK_det, zero_mul] at hdet1
    exact zero_ne_one hdet1
  -- Pick excluded column s₀ ∉ S
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin m, s₀ ∉ S := by
    by_contra hall
    push Not at hall
    exact hS_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
  -- Subring R_sub of polynomials without row s₀
  let σ_sub := {p : VarIdx m // p.1 ≠ s₀}
  let R_sub := MvPolynomial σ_sub F
  let K_sub := FractionRing R_sub
  let ι_R : R_sub →ₐ[F] R := MvPolynomial.rename Subtype.val
  have hι_R_inj : Function.Injective ι_R := MvPolynomial.rename_injective Subtype.val Subtype.val_injective
  have hB_sub : ∀ (j : Fin m) (s : S), ∃ b : R_sub, ι_R b = BMatrix W j s.1 := by
    intro j s
    have hne : s.1 ≠ s₀ := fun h => hs₀ (h ▸ s.2)
    refine ⟨∑ a : Fin m, C (W s.1 j a) * X ⟨(s.1, a), hne⟩, ?_⟩
    dsimp only [ι_R, BMatrix]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  choose B_sub hB_sub_eq using hB_sub
  -- Linear map L : (Fin m → K_sub) →ₗ[K_sub] (S → K_sub)
  let fSub : R_sub →+* K_sub := algebraMap R_sub K_sub
  let L : (Fin m → K_sub) →ₗ[K_sub] (S → K_sub) :=
    { toFun := fun u s => ∑ j : Fin m, u j * fSub (B_sub j s)
      map_add' := fun u v => by ext s; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by ext s; simp [mul_assoc, ← Finset.mul_sum] }
  have hcard_lt : S.card < m := by
    have h1 : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hS_ne_univ
    simpa [Fintype.card_fin] using Finset.card_lt_card h1
  have hfr_lt : Module.finrank K_sub (S → K_sub) < Module.finrank K_sub (Fin m → K_sub) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin]
    exact hcard_lt
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hu_ker : L u = 0 := LinearMap.mem_ker.mp hu_mem
  -- Clear denominators of u : Fin m → K_sub to get nonzero v : Fin m → R_sub
  have hfrac : ∀ j : Fin m, ∃ (num : R_sub) (den : nonZeroDivisors R_sub),
      u j = IsLocalization.mk' K_sub num den := by
    intro j
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R_sub) (u j)
    exact ⟨num, den, h.symm⟩
  choose num den hfrac_eq using hfrac
  let D_all : R_sub := ∏ j : Fin m, (den j).1
  have hD_ne : D_all ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => nonZeroDivisors.ne_zero (den j).2)
  let v : Fin m → R_sub := fun j => num j * ∏ k ∈ Finset.univ.erase j, (den k).1
  have hv_rel : ∀ j : Fin m, fSub (v j) = fSub D_all * u j := by
    intro j
    rw [hfrac_eq j]
    have hD_eq : D_all = (den j).1 * ∏ k ∈ Finset.univ.erase j, (den k).1 :=
      (Finset.mul_prod_erase Finset.univ (fun k => (den k).1) (Finset.mem_univ j)).symm
    have hcancel : fSub (den j).1 * IsLocalization.mk' K_sub (num j) (den j) = fSub (num j) :=
      IsLocalization.mk'_spec' K_sub (num j) (den j)
    dsimp only [v]
    rw [hD_eq, map_mul, map_mul, mul_comm (fSub (den j).1), mul_assoc, hcancel, mul_comm]
  have hv_ne : ∃ j : Fin m, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu_ne
    ext j
    have h1 := hv_rel j
    rw [hall j, map_zero] at h1
    have hD_K : fSub D_all ≠ 0 :=
      (map_ne_zero_iff fSub (IsFractionRing.injective R_sub K_sub)).mpr hD_ne
    exact (mul_eq_zero.mp h1.symm).resolve_left hD_K
  -- Show ∑ j, ι_R (v j) * BMatrix W j s = 0 for all s ∈ S
  have hv_orth_S : ∀ s : S, ∑ j : Fin m, ι_R (v j) * BMatrix W j s.1 = 0 := by
    intro s
    have h0 : ∑ j : Fin m, v j * B_sub j s = 0 := by
      apply IsFractionRing.injective R_sub K_sub
      rw [map_zero, map_sum]
      have h1 : ∑ j : Fin m, fSub (v j * B_sub j s) = fSub D_all * (L u s) := by
        dsimp [L]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [map_mul, hv_rel j, mul_assoc]
      rw [h1, hu_ker, Pi.zero_apply, mul_zero]
    have h2 := congrArg ι_R h0
    rw [map_zero, map_sum] at h2
    simpa only [map_mul, hB_sub_eq] using h2
  -- By maximality of S, every column of BK is in the K-span of columns in S, so v^T * B = 0 for ALL columns!
  have hv_orth_all : ∀ s : Fin m, ∑ j : Fin m, ι_R (v j) * BMatrix W j s = 0 := by
    intro s
    apply IsFractionRing.injective R K
    rw [map_zero, map_sum]
    have hmem_span : (fun j : Fin m => BK j s) ∈ Submodule.span K (Set.range (fun t : S => fun j : Fin m => BK j t.1)) := by
      by_cases hs : s ∈ S
      · exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
      · by_contra hnot
        -- Then insert s S would be linearly independent, contradicting maximality of S!
        have hli_ins : P (insert s S) := by
          dsimp only [P]
          rw [Fintype.linearIndependent_iff]
          intro c hc
          let s_mem : (insert s S : Finset (Fin m)) := ⟨s, Finset.mem_insert_self s S⟩
          have hsplit : c s_mem • (fun j => BK j s) +
              ∑ t : S, c ⟨t.1, Finset.mem_insert_of_mem t.2⟩ • (fun j => BK j t.1) = 0 := by
            rw [← hc]
            have h1 : ∑ x : (insert s S : Finset (Fin m)), c x • (fun j => BK j x.1) =
                ∑ x ∈ insert s S, (if h : x ∈ insert s S then c ⟨x, h⟩ • (fun j => BK j x) else 0) := by
              rw [← Finset.sum_attach (insert s S)]
              apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [h1, Finset.sum_insert hs, dif_pos (Finset.mem_insert_self s S)]
            congr 1
            rw [← Finset.sum_attach S]
            apply Finset.sum_congr rfl; intro t _; simp [Finset.mem_insert_of_mem t.2]
          have hcs0 : c s_mem = 0 := by
            by_contra hnz
            apply hnot
            have hcomb : (fun j => BK j s) =
                ∑ t : S, (-(c s_mem)⁻¹ * c ⟨t.1, Finset.mem_insert_of_mem t.2⟩) • (fun j => BK j t.1) := by
              ext j
              have hj := congrFun hsplit j
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply] at hj ⊢
              have h1 : c s_mem * BK j s = -(∑ t : S, c ⟨t.1, Finset.mem_insert_of_mem t.2⟩ * BK j t.1) :=
                eq_neg_of_add_eq_zero_left hj
              calc
                BK j s = (c s_mem)⁻¹ * (c s_mem * BK j s) := by rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
                _ = (c s_mem)⁻¹ * (-(∑ t : S, c ⟨t.1, Finset.mem_insert_of_mem t.2⟩ * BK j t.1)) := by rw [h1]
                _ = ∑ t : S, (-(c s_mem)⁻¹ * c ⟨t.1, Finset.mem_insert_of_mem t.2⟩) * BK j t.1 := by
                    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
                    apply Finset.sum_congr rfl; intro t _; ring
            rw [hcomb]
            exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))
          rw [hcs0, zero_smul, zero_add] at hsplit
          have hrest := Fintype.linearIndependent_iff.mp hS_li
            (fun t : S => c ⟨t.1, Finset.mem_insert_of_mem t.2⟩) hsplit
          intro x
          rcases Finset.mem_insert.mp x.2 with hx | hx
          · have : x = s_mem := Subtype.ext hx
            rw [this, hcs0]
          · exact hrest ⟨x.1, hx⟩
        have hle := hS_max (insert s S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli_ins⟩)
        rw [Finset.card_insert_of_notMem hs] at hle
        omega
    -- Express col s as linear combination of cols in S
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem_span
    rcases hmem_span with ⟨c, hc⟩
    have hcol : ∀ j : Fin m, BK j s = ∑ t ∈ c.support, c t * BK j t.1 := by
      intro j
      have hj := congrFun hc j
      simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj.symm
    have hrew : ∑ j : Fin m, fRK (ι_R (v j)) * BK j s =
        ∑ t ∈ c.support, c t * (∑ j : Fin m, fRK (ι_R (v j)) * BK j t.1) := by
      have h1 : ∑ j : Fin m, fRK (ι_R (v j)) * BK j s =
          ∑ j : Fin m, ∑ t ∈ c.support, fRK (ι_R (v j)) * (c t * BK j t.1) := by
        apply Finset.sum_congr rfl; intro j _
        rw [hcol j, Finset.mul_sum]
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have hgoal : ∑ j : Fin m, fRK (ι_R (v j) * BMatrix W j s) = ∑ j : Fin m, fRK (ι_R (v j)) * BK j s := by
      apply Finset.sum_congr rfl; intro j _
      exact map_mul fRK (ι_R (v j)) (BMatrix W j s)
    rw [hgoal, hrew]
    apply Finset.sum_eq_zero; intro t _
    have ht0 : ∑ j : Fin m, fRK (ι_R (v j)) * BK j t.1 = 0 := by
      have h1 := congrArg fRK (hv_orth_S t)
      rw [map_zero, map_sum] at h1
      rw [← h1]
      apply Finset.sum_congr rfl; intro j _
      exact (map_mul fRK (ι_R (v j)) (BMatrix W j t.1)).symm
    rw [ht0, mul_zero]
  -- Left-multiply hsys by ι_R (v j) and sum over j:
  have hhad : ∑ j : Fin m, (ι_R (v j) * ∏ t ∈ Finset.univ.erase s₀, (X (t, j) : R)) * X (s₀, j) = 0 := by
    have h1 : ∑ j : Fin m, ι_R (v j) * (∏ t : Fin m, (X (t, j) : R)) = 0 := by
      calc
        ∑ j : Fin m, ι_R (v j) * (∏ t : Fin m, (X (t, j) : R))
            = ∑ j : Fin m, ι_R (v j) * (∑ s : Fin m, BMatrix W j s * α s) := by
                apply Finset.sum_congr rfl; intro j _; rw [hsys j]
        _ = ∑ s : Fin m, (∑ j : Fin m, ι_R (v j) * BMatrix W j s) * α s := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro s _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by
              apply Finset.sum_eq_zero; intro s _
              rw [hv_orth_all s, zero_mul]
    rw [← h1]
    apply Finset.sum_congr rfl; intro j _
    have hp := (Finset.mul_prod_erase Finset.univ (fun t : Fin m => (X (t, j) : R)) (Finset.mem_univ s₀)).symm
    rw [hp]; ring
  -- Each ι_R (v j) * ∏ t ≠ s₀, X (t, j) is independent of row s₀!
  have hind_rename : ∀ p : R_sub, RowIndep s₀ (ι_R p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : ι_R (C a) = C a := MvPolynomial.rename_C Subtype.val a
      rw [this]; exact rowIndep_C s₀ a
    | add p q hp hq =>
      rw [map_add]; exact rowIndep_add hp hq
    | mul_X p a hp =>
      rw [map_mul]
      have hX : ι_R (X a) = X a.1 := MvPolynomial.rename_X Subtype.val a
      rw [hX]
      exact rowIndep_mul hp (rowIndep_X a.2 a.1.2)
  have hind_v : ∀ j : Fin m, RowIndep s₀ (ι_R (v j)) := fun j => hind_rename (v j)
  have hind_all : ∀ j : Fin m, RowIndep s₀ (ι_R (v j) * ∏ t ∈ Finset.univ.erase s₀, (X (t, j) : R)) :=
    fun j => rowIndep_mul (hind_v j)
      (rowIndep_prod _ _ (fun t ht => rowIndep_X (Finset.ne_of_mem_erase ht) j))
  have hall_zero := coeff_extract_row hind_all hhad
  obtain ⟨j0, hj0⟩ := hv_ne
  have hprod_ne : (∏ t ∈ Finset.univ.erase s₀, (X (t, j0) : R)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun t _ => MvPolynomial.X_ne_zero _)
  have hι0 : ι_R (v j0) = 0 := (mul_eq_zero.mp (hall_zero j0)).resolve_right hprod_ne
  exact hj0 (hι_R_inj (by rw [hι0, map_zero]))

end AbstractCramerRigidity

end KrennGu

namespace KrennGu

section AbstractCramerRigiditySteps2to5

variable {F : Type*} [Field F] {m : ℕ}

local instance : LinearOrder (VarIdx m) :=
  LinearOrder.lift' (fun p : Fin m × Fin m => p.1.val * m + p.2.val) (by
    intro a b hab
    dsimp only at hab
    have ha := a.2.isLt; have hb := b.2.isLt
    have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
    have h1 : a.1.val = b.1.val := by
      have hdiv := congrArg (· / m) hab
      rw [add_comm (a.1.val * m), add_comm (b.1.val * m),
          Nat.add_mul_div_right _ _ hm0, Nat.add_mul_div_right _ _ hm0,
          Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, zero_add, zero_add] at hdiv
      exact hdiv
    have h2 : a.2.val = b.2.val := by rw [h1] at hab; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- Monomial exponent `∑ t ∈ univ.erase s, single (t, j) 1`. -/
noncomputable def eraseMono (s j : Fin m) : VarIdx m →₀ ℕ :=
  ∑ t ∈ Finset.univ.erase s, Finsupp.single (t, j) 1

lemma prod_X_erase_eq_monomial (s j : Fin m) :
    (∏ t ∈ Finset.univ.erase s, (X (t, j) : PolyR F m)) = MvPolynomial.monomial (eraseMono s j) 1 := by
  classical
  have h : ∀ S : Finset (Fin m),
      (∏ t ∈ S, (X (t, j) : PolyR F m)) = MvPolynomial.monomial (∑ t ∈ S, Finsupp.single (t, j) 1) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  exact h (Finset.univ.erase s)

/-- `RowDegLeOne` helpers. -/
lemma rowDegLeOne_zero (s : Fin m) : RowDegLeOne (F := F) s 0 := by
  intro d hd; simp at hd

lemma rowDegLeOne_add {s : Fin m} {p q : PolyR F m} (hp : RowDegLeOne s p) (hq : RowDegLeOne s q) :
    RowDegLeOne s (p + q) := by
  intro d hd t hts
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact hp d h t hts
  · exact hq d h t hts

lemma rowDegLeOne_C_mul {s : Fin m} (c : F) {p : PolyR F m} (hp : RowDegLeOne s p) :
    RowDegLeOne s (C c * p) := by
  intro d hd t hts
  have h := MvPolynomial.support_mul (C c) p hd
  rcases Finset.mem_add.mp h with ⟨d1, hd1, d2, hd2, rfl⟩
  have hd10 : d1 = 0 := by
    classical
    have h1 := MvPolynomial.mem_support_iff.mp hd1
    rw [MvPolynomial.coeff_C] at h1
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h1; exact h1 rfl
  subst hd10; simpa using hp d2 hd2 t hts

lemma rowDegLeOne_sum {ι : Type*} {s : Fin m} (S : Finset ι) (f : ι → PolyR F m)
    (hf : ∀ i ∈ S, RowDegLeOne s (f i)) : RowDegLeOne s (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rowDegLeOne_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact rowDegLeOne_add (hf a (Finset.mem_insert_self a S))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Adjugate entries of `BMatrix W` are `RowIndep s` and `RowDegLeOne s`. -/
lemma adjugate_BMatrix_rowIndep_and_deg (W : Fin m → Matrix (Fin m) (Fin m) F) (s j : Fin m) :
    RowIndep s ((BMatrix W).adjugate s j) ∧ RowDegLeOne s ((BMatrix W).adjugate s j) := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      RowIndep s ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin m, (BMatrix W).updateRow j (Pi.single s 1) (σ i) i) ∧
      RowDegLeOne s ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin m, (BMatrix W).updateRow j (Pi.single s 1) (σ i) i) := by
    intro σ
    have hsmul : ∀ (z : ℤ) (p : PolyR F m),
        (RowIndep s p → RowIndep s (z • p)) ∧ (RowDegLeOne s p → RowDegLeOne s (z • p)) := by
      intro z p
      rw [← Int.cast_smul_eq_zsmul F z p, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      exact ⟨fun hp => rowIndep_mul (rowIndep_C s _) hp, fun hp => rowDegLeOne_C_mul _ hp⟩
    -- Check if σ s = j; if not, the product is 0!
    by_cases hσ : σ s = j
    · -- Product over i : Fin m equals ∏ i ∈ univ.erase s, BMatrix W (σ i) i
      have hprod_eq : (∏ i : Fin m, (BMatrix W).updateRow j (Pi.single s 1) (σ i) i) =
          ∏ i ∈ Finset.univ.erase s, BMatrix W (σ i) i := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
        have hs1 : (BMatrix W).updateRow j (Pi.single s 1) (σ s) s = 1 := by
          rw [hσ, Matrix.updateRow_self, Pi.single_eq_same]
        rw [hs1, one_mul]
        apply Finset.prod_congr rfl; intro i hi
        have hne : σ i ≠ j := fun h => (Finset.ne_of_mem_erase hi) (σ.injective (h.trans hσ.symm))
        rw [Matrix.updateRow_ne hne]
      rw [hprod_eq]
      refine ⟨(hsmul _ _).1 (rowIndep_prod _ _ (fun i hi => rowIndep_BMatrix W (Finset.ne_of_mem_erase hi) (σ i))),
              (hsmul _ _).2 ?_⟩
      -- Every monomial d in ∏ i ∈ univ.erase s, BMatrix W (σ i) i has degree 1 in each row i ≠ s!
      have hdeg_prod : ∀ S : Finset (Fin m),
          ∀ d ∈ (∏ i ∈ S, BMatrix W (σ i) i).support,
            ∀ t : Fin m, (∑ a : Fin m, d (t, a)) = if t ∈ S then 1 else 0 := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro d hd t
          simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte] at hd ⊢
          have hd0 : d = 0 := by
            have h1 := MvPolynomial.mem_support_iff.mp hd
            rw [← MvPolynomial.C_1, MvPolynomial.coeff_C] at h1
            by_contra hne; rw [if_neg (Ne.symm hne)] at h1; exact h1 rfl
          subst hd0; simp
        | insert r S hr ih =>
          intro d hd t
          rw [Finset.prod_insert hr] at hd
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd) with ⟨d1, hd1, d2, hd2, rfl⟩
          -- d1 ∈ (BMatrix W (σ r) r).support has ∑ a, d1 (t, a) = if t = r then 1 else 0
          have hd1_deg : (∑ a : Fin m, d1 (t, a)) = if t = r then 1 else 0 := by
            have hsupp : d1 ∈ (∑ a : Fin m, C (W r (σ r) a) * X (r, a)).support := hd1
            -- Find some a with d1 ∈ (C _ * X (r, a)).support
            have hex : ∃ a : Fin m, d1 = Finsupp.single (r, a) 1 := by
              by_contra hno
              push Not at hno
              have h0 : MvPolynomial.coeff d1 (∑ a : Fin m, C (W r (σ r) a) * X (r, a)) = 0 := by
                rw [MvPolynomial.coeff_sum]
                apply Finset.sum_eq_zero; intro a _
                rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', if_neg (Ne.symm (hno a)), mul_zero]
              exact MvPolynomial.mem_support_iff.mp hsupp h0
            rcases hex with ⟨a, rfl⟩
            by_cases htr : t = r
            · subst htr
              rw [if_pos rfl]
              have : ∀ b : Fin m, (Finsupp.single (t, a) 1 : VarIdx m →₀ ℕ) (t, b) = if b = a then 1 else 0 := by
                intro b; simp [Finsupp.single_apply, eq_comm]
              simp_rw [this]; simp
            · rw [if_neg htr]
              apply Finset.sum_eq_zero; intro b _
              simp [Finsupp.single_apply, Ne.symm htr]
          have hd2_deg := ih d2 hd2 t
          simp only [Finsupp.add_apply, Finset.sum_add_distrib, hd1_deg, hd2_deg, Finset.mem_insert]
          by_cases htr : t = r
          · subst htr; simp [hr]
          · simp [htr]
      intro d hd t hts
      have := hdeg_prod (Finset.univ.erase s) d hd t
      rw [if_pos (Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩)] at this
      omega
    · -- σ s ≠ j, so let i₀ = σ.symm j ≠ s; then factor i₀ is 0!
      have hprod0 : (∏ i : Fin m, (BMatrix W).updateRow j (Pi.single s 1) (σ i) i) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm j))
        have hne : σ.symm j ≠ s := fun h => hσ (by rw [← h, Equiv.apply_symm_apply])
        rw [Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
      rw [hprod0, smul_zero]
      exact ⟨rowIndep_zero s, rowDegLeOne_zero s⟩
  exact ⟨rowIndep_sum Finset.univ _ (fun σ _ => (hterm σ).1),
         rowDegLeOne_sum Finset.univ _ (fun σ _ => (hterm σ).2)⟩

/-- If `p` is `RowIndep s`, `RowDegLeOne s`, and divisible by `X (t, j)` for all `t ≠ s`,
then `p = C γ * ∏ t ∈ univ.erase s, X (t, j)` for a constant `γ : F`. -/
lemma eq_C_mul_prod_of_dvd_all {s j : Fin m} {p : PolyR F m}
    (hind : RowIndep s p) (hdeg : RowDegLeOne s p)
    (hdvd : ∀ t ∈ Finset.univ.erase s, MvPolynomial.X (t, j) ∣ p) :
    ∃ γ : F, p = C γ * ∏ t ∈ Finset.univ.erase s, X (t, j) := by
  classical
  refine ⟨MvPolynomial.coeff (eraseMono s j) p, ?_⟩
  rw [prod_X_erase_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  ext d
  rw [MvPolynomial.coeff_monomial]
  by_cases hd : d = eraseMono s j
  · subst hd; simp
  · rw [if_neg (Ne.symm hd)]
    by_contra hnz
    have hmem : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hnz
    apply hd
    ext ⟨t, a⟩
    dsimp [eraseMono]
    rw [Finsupp.finset_sum_apply]
    by_cases hts : t = s
    · subst hts
      rw [hind d hmem a]
      symm; apply Finset.sum_eq_zero; intro r hr
      have hrs : r ≠ t := Finset.ne_of_mem_erase hr
      simp [Finsupp.single_apply, hrs]
    · have ht_mem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩
      have hge1 : 1 ≤ d (t, j) := (dvd_X_iff_support (t, j) p).mp (hdvd t ht_mem) d hmem
      have hle1 : (∑ b : Fin m, d (t, b)) ≤ 1 := hdeg d hmem t hts
      have hsum_ge : d (t, j) ≤ ∑ b : Fin m, d (t, b) :=
        Finset.single_le_sum (f := fun b => d (t, b)) (fun b _ => Nat.zero_le _) (Finset.mem_univ j)
      have hdj1 : d (t, j) = 1 := by omega
      have hother0 : ∀ b : Fin m, b ≠ j → d (t, b) = 0 := by
        intro b hbj
        have h2 : d (t, j) + d (t, b) ≤ ∑ c : Fin m, d (t, c) := by
          have := Finset.add_le_sum (fun c _ => Nat.zero_le (d (t, c)))
            (Finset.mem_univ j) (Finset.mem_univ b) hbj.symm
          exact this
        omega
      have hrhs : ∑ r ∈ Finset.univ.erase s, (Finsupp.single (r, j) 1 : VarIdx m →₀ ℕ) (t, a) =
          if a = j then 1 else 0 := by
        by_cases haj : a = j
        · subst haj
          rw [if_pos rfl]
          have : ∀ r ∈ Finset.univ.erase s,
              (Finsupp.single (r, a) 1 : VarIdx m →₀ ℕ) (t, a) = if r = t then 1 else 0 := by
            intro r _; simp [Finsupp.single_apply]
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' _ t, if_pos ht_mem]
        · rw [if_neg haj]
          apply Finset.sum_eq_zero; intro r _
          simp [Finsupp.single_apply, Ne.symm haj]
      rw [hrhs]
      by_cases haj : a = j
      · subst haj; simp [hdj1]
      · simp [haj, hother0 a haj]

/-- **Main Abstract Rigidity Theorem (Steps 1–5 of `PROOF_D_GE_N_MINUS_1.md`)**:
For any `m ≥ 3` and any field `F`, if `B(λ) α(λ) = ⊙ λ` with each `α s` independent of row `s`
and homogeneous of degree `1` in each row `t ≠ s`, then there is a bijection `j_of : Fin m ≃ Fin m`
such that `W s j a = 0` unless `j = j_of s ∧ a = j_of s`, and `W s (j_of s) (j_of s) ≠ 0`. -/
theorem abstract_cramer_rigidity (hm : 3 ≤ m)
    (W : Fin m → Matrix (Fin m) (Fin m) F)
    (α : Fin m → PolyR F m)
    (hα_ind : ∀ s, RowIndep s (α s))
    (hα_deg : ∀ s, RowDegEqOne s (α s))
    (hsys : ∀ j : Fin m, ∑ s : Fin m, BMatrix W j s * α s = ∏ t : Fin m, X (t, j)) :
    ∃ (j_of : Fin m ≃ Fin m) (C_of : Fin m → F),
      (∀ s, C_of s ≠ 0) ∧
      (∀ s, α s = C (C_of s) * ∏ t ∈ Finset.univ.erase s, X (t, j_of s)) ∧
      (∀ s j a, W s j a ≠ 0 → j = j_of s ∧ a = j_of s) ∧
      (∀ s, W s (j_of s) (j_of s) ≠ 0) := by
  classical
  -- Step 1: det B ≠ 0
  have hdet_ne : (BMatrix W).det ≠ 0 := BMatrix_det_ne_zero W α hsys
  let c : Fin m → Fin m → PolyR F m := fun s j => (BMatrix W).adjugate s j
  have hc_prop : ∀ s j, RowIndep s (c s j) ∧ RowDegLeOne s (c s j) :=
    fun s j => adjugate_BMatrix_rowIndep_and_deg W s j
  -- Step 2: Cramer's Rule identity (2)
  have hcramer : ∀ s j : Fin m,
      c s j * (∏ t ∈ Finset.univ.erase s, X (t, j)) = α s * (∑ i : Fin m, C (W s i j) * c s i) := by
    intro s
    -- Multiply hsys by c s i and sum over i:
    have hmul : ∑ i : Fin m, c s i * (∏ t : Fin m, (X (t, i) : PolyR F m)) = (BMatrix W).det * α s := by
      calc
        ∑ i : Fin m, c s i * (∏ t : Fin m, (X (t, i) : PolyR F m))
            = ∑ i : Fin m, c s i * (∑ s' : Fin m, BMatrix W i s' * α s') := by
                apply Finset.sum_congr rfl; intro i _; rw [hsys i]
        _ = ∑ s' : Fin m, (∑ i : Fin m, c s i * BMatrix W i s') * α s' := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro s' _
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
        _ = ∑ s' : Fin m, (if s = s' then (BMatrix W).det else 0) * α s' := by
              apply Finset.sum_congr rfl; intro s' _
              have hadj := congrFun (congrFun (Matrix.adjugate_mul (BMatrix W)) s) s'
              simpa [c, Matrix.mul_apply, Matrix.one_apply] using congrArg (· * α s') hadj
        _ = (BMatrix W).det * α s := by
              simp [Finset.sum_ite_eq]
    have hdet_exp : (BMatrix W).det = ∑ a : Fin m, (∑ i : Fin m, C (W s i a) * c s i) * X (s, a) := by
      have hadj := congrFun (congrFun (Matrix.adjugate_mul (BMatrix W)) s) s
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at hadj
      rw [← hadj]
      simp only [BMatrix, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; dsimp [c]; ring
    have hdiff : ∑ a : Fin m,
        (c s a * (∏ t ∈ Finset.univ.erase s, X (t, a)) - α s * (∑ i : Fin m, C (W s i a) * c s i)) * X (s, a) = 0 := by
      have h1 : ∑ a : Fin m, (c s a * (∏ t ∈ Finset.univ.erase s, X (t, a))) * X (s, a) =
          ∑ i : Fin m, c s i * (∏ t : Fin m, (X (t, i) : PolyR F m)) := by
        apply Finset.sum_congr rfl; intro a _
        rw [mul_assoc, mul_comm (∏ t ∈ Finset.univ.erase s, _),
            Finset.mul_prod_erase Finset.univ (fun t : Fin m => (X (t, a) : PolyR F m)) (Finset.mem_univ s)]
      have h2 : ∑ a : Fin m, (α s * (∑ i : Fin m, C (W s i a) * c s i)) * X (s, a) =
          (BMatrix W).det * α s := by
        rw [hdet_exp, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _; ring
      simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2, hmul, sub_self]
    have hind : ∀ a : Fin m,
        RowIndep s (c s a * (∏ t ∈ Finset.univ.erase s, X (t, a)) - α s * (∑ i : Fin m, C (W s i a) * c s i)) := by
      intro a
      rw [sub_eq_add_neg]
      exact rowIndep_add
        (rowIndep_mul (hc_prop s a).1 (rowIndep_prod _ _ (fun t ht => rowIndep_X (Finset.ne_of_mem_erase ht) a)))
        (rowIndep_neg (rowIndep_mul (hα_ind s)
          (rowIndep_sum Finset.univ _ (fun i _ => rowIndep_mul (rowIndep_C s _) (hc_prop s i).1))))
    intro j
    exact sub_eq_zero.mp (coeff_extract_row hind hdiff j)
  -- Helper: c s is not identically zero (since det B ≠ 0)
  have hc_ne : ∀ s : Fin m, ∃ j : Fin m, c s j ≠ 0 := by
    intro s
    by_contra hall
    push Not at hall
    have hadj := congrFun (congrFun (Matrix.adjugate_mul (BMatrix W)) s) s
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at hadj
    have h0 : ∑ i : Fin m, c s i * BMatrix W i s = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hall i, zero_mul])
    exact hdet_ne (hadj.symm.trans h0)
  -- Step 3: Claim A (if no X (t, j) divides α s, then c s j = C γ * α s and (W^T c)_j = C γ * ∏ X (t, j))
  have hClaimA : ∀ (s j : Fin m),
      (∀ t ∈ Finset.univ.erase s, ¬ MvPolynomial.X (t, j) ∣ α s) →
      ∃ γ : F, c s j = C γ * α s ∧
        (∑ i : Fin m, C (W s i j) * c s i) = C γ * ∏ t ∈ Finset.univ.erase s, X (t, j) := by
    intro s j hndvd
    have hdvd_sum : ∀ t ∈ Finset.univ.erase s, MvPolynomial.X (t, j) ∣ (∑ i : Fin m, C (W s i j) * c s i) := by
      intro t ht
      have hdiv_lhs : MvPolynomial.X (t, j) ∣ c s j * ∏ r ∈ Finset.univ.erase s, X (r, j) :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r => (X (r, j) : PolyR F m)) ht) _
      rw [hcramer s j] at hdiv_lhs
      exact (X_dvd_mul (t, j) _ _ hdiv_lhs).resolve_left (hndvd t ht)
    have hind_sum : RowIndep s (∑ i : Fin m, C (W s i j) * c s i) :=
      rowIndep_sum Finset.univ _ (fun i _ => rowIndep_mul (rowIndep_C s _) (hc_prop s i).1)
    have hdeg_sum : RowDegLeOne s (∑ i : Fin m, C (W s i j) * c s i) :=
      rowDegLeOne_sum Finset.univ _ (fun i _ => rowDegLeOne_C_mul _ (hc_prop s i).2)
    obtain ⟨γ, hγ⟩ := eq_C_mul_prod_of_dvd_all hind_sum hdeg_sum hdvd_sum
    refine ⟨γ, ?_, hγ⟩
    have hcr := hcramer s j
    rw [hγ] at hcr
    have hprod_ne : (∏ t ∈ Finset.univ.erase s, (X (t, j) : PolyR F m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun t _ => MvPolynomial.X_ne_zero _)
    have hcr' : (c s j - C γ * α s) * ∏ t ∈ Finset.univ.erase s, X (t, j) = 0 := by
      rw [sub_mul, hcr]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcr').resolve_right hprod_ne)
  -- Step 3: Claim B (for every s, ∃ j, ∃ t ≠ s, X (t, j) ∣ α s)
  have hClaimB : ∀ s : Fin m, ∃ j : Fin m, ∃ t ∈ Finset.univ.erase s, MvPolynomial.X (t, j) ∣ α s := by
    intro s
    by_contra hno
    push Not at hno
    have hA : ∀ j : Fin m, ∃ γ : F, c s j = C γ * α s ∧
        (∑ i : Fin m, C (W s i j) * c s i) = C γ * ∏ t ∈ Finset.univ.erase s, X (t, j) :=
      fun j => hClaimA s j (hno j)
    choose γ hγ_c hγ_sum using hA
    obtain ⟨j0, hj0⟩ := hc_ne s
    have hγ0 : γ j0 ≠ 0 := by
      intro h0; rw [hγ_c j0, h0, map_zero, zero_mul] at hj0; exact hj0 rfl
    have h1 := hγ_sum j0
    simp_rw [hγ_c] at h1
    have h2 : ∑ i : Fin m, C (W s i j0) * (C (γ i) * α s) = C (∑ i : Fin m, W s i j0 * γ i) * α s := by
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; rw [map_mul, mul_assoc]
    rw [h2] at h1
    -- Pick any t0 ∈ univ.erase s (exists since m ≥ 3)
    have hne_er : (Finset.univ.erase s : Finset (Fin m)).Nonempty := by
      have hc : (Finset.univ.erase s : Finset (Fin m)).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨t0, ht0⟩ := hne_er
    have hdiv : MvPolynomial.X (t0, j0) ∣ C (∑ i : Fin m, W s i j0 * γ i) * α s := by
      rw [h1]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t => (X (t, j0) : PolyR F m)) ht0) _
    have hsum_ne : (∑ i : Fin m, W s i j0 * γ i) ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at h1
      have hprod_ne : (∏ t ∈ Finset.univ.erase s, (X (t, j0) : PolyR F m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun t _ => MvPolynomial.X_ne_zero _)
      have hC_ne : (C (γ j0) : PolyR F m) ≠ 0 := fun h => hγ0 (MvPolynomial.C_eq_zero.mp h)
      exact mul_ne_zero hC_ne hprod_ne h1.symm
    rcases X_dvd_mul (t0, j0) _ _ hdiv with hCdiv | hαdiv
    · have h0 := (dvd_X_iff_killVar_eq_zero (t0, j0) _).mp hCdiv
      simp only [killVar, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at h0
      exact hsum_ne (MvPolynomial.C_eq_zero.mp h0)
    · exact hno j0 t0 ht0 hαdiv
  choose j_fn t_fn ht_mem ht_dvd using hClaimB
  -- Pigeonhole: evalAllBasis k (α s) = 0 for all k ≠ j_fn s!
  have heval_zero : ∀ s k : Fin m, k ≠ j_fn s → evalAllBasis (F := F) k (α s) = 0 := by
    intro s k hk
    rcases ht_dvd s with ⟨q, hq⟩
    rw [hq, map_mul, evalAllBasis_X, if_neg hk.symm, zero_mul]
  -- Evaluate hsys k at evalAllBasis k: ∑ s, W s k k * evalAllBasis k (α s) = 1
  have heval_sys : ∀ k : Fin m, ∑ s : Fin m, W s k k * evalAllBasis (F := F) k (α s) = 1 := by
    intro k
    have h := congrArg (evalAllBasis (F := F) k) (hsys k)
    rw [map_sum, map_prod] at h
    have hrhs : ∏ t : Fin m, evalAllBasis (F := F) k (X (t, k)) = 1 := by
      simp [evalAllBasis_X]
    rw [hrhs] at h
    rw [← h]
    apply Finset.sum_congr rfl; intro s _
    rw [map_mul]
    congr 1
    dsimp [BMatrix]
    rw [map_sum]
    have hterm : ∀ a : Fin m, evalAllBasis (F := F) k (C (W s k a) * X (s, a)) = if a = k then W s k k else 0 := by
      intro a
      rw [map_mul, evalAllBasis_X]
      have hC : evalAllBasis (F := F) k (C (W s k a)) = W s k a := by simp [evalAllBasis]
      rw [hC]
      split_ifs with hak
      · subst hak; rw [mul_one]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]
  -- Hence j_fn is surjective, therefore bijective!
  have hj_surj : Function.Surjective j_fn := by
    intro k
    by_contra hno
    push Not at hno
    have h0 := heval_sys k
    have hsum0 : ∑ s : Fin m, W s k k * evalAllBasis (F := F) k (α s) = 0 :=
      Finset.sum_eq_zero (fun s _ => by rw [heval_zero s k (Ne.symm (hno s)), mul_zero])
    rw [hsum0] at h0
    exact zero_ne_one h0
  have hj_bij : Function.Bijective j_fn := ⟨Finite.injective_iff_surjective.mpr hj_surj, hj_surj⟩
  let j_of : Fin m ≃ Fin m := Equiv.ofBijective j_fn hj_bij
  -- Also evalAllBasis (j_of s) (α s) ≠ 0 for every s!
  have heval_ne : ∀ s : Fin m, evalAllBasis (F := F) (j_of s) (α s) ≠ 0 := by
    intro s h0
    have hsys_s := heval_sys (j_of s)
    have hsum0 : ∑ s' : Fin m, W s' (j_of s) (j_of s) * evalAllBasis (F := F) (j_of s) (α s') = 0 := by
      apply Finset.sum_eq_zero; intro s' _
      by_cases hss' : s' = s
      · subst hss'; rw [h0, mul_zero]
      · have hne : j_of s ≠ j_fn s' := fun h => hss' (j_of.injective h.symm)
        rw [heval_zero s' (j_of s) hne, mul_zero]
    rw [hsum0] at hsys_s
    exact zero_ne_one hsys_s
  -- Hence for all j ≠ j_of s, no X (t, j) divides α s!
  have hndvd_other : ∀ s j : Fin m, j ≠ j_of s → ∀ t ∈ Finset.univ.erase s, ¬ MvPolynomial.X (t, j) ∣ α s := by
    intro s j hj t _ hdvd
    rcases hdvd with ⟨q, hq⟩
    have h0 := congrArg (evalAllBasis (F := F) (j_of s)) hq
    rw [map_mul, evalAllBasis_X, if_neg hj, zero_mul] at h0
    exact heval_ne s h0
  -- Step 4: Claim C (monomial collapse of α s)
  have hClaimC : ∀ s : Fin m, ∃ C0 : F, C0 ≠ 0 ∧ α s = C C0 * ∏ t ∈ Finset.univ.erase s, X (t, j_of s) := by
    intro s
    have hA_other : ∀ j : Fin m, j ≠ j_of s → ∃ γ : F, c s j = C γ * α s ∧
        (∑ i : Fin m, C (W s i j) * c s i) = C γ * ∏ t ∈ Finset.univ.erase s, X (t, j) :=
      fun j hj => hClaimA s j (hndvd_other s j hj)
    by_cases hall0 : ∀ j : Fin m, j ≠ j_of s → c s j = 0
    · -- Case 1: c s j = 0 for all j ≠ j_of s
      have hcjs_ne : c s (j_of s) ≠ 0 := by
        obtain ⟨j0, hj0⟩ := hc_ne s
        by_cases h : j0 = j_of s
        · rwa [← h]
        · exact absurd (hall0 j0 h) hj0
      have hcr := hcramer s (j_of s)
      have hsum_eq : ∑ i : Fin m, C (W s i (j_of s)) * c s i = C (W s (j_of s) (j_of s)) * c s (j_of s) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j_of s))]
        have hrest : ∑ i ∈ Finset.univ.erase (j_of s), C (W s i (j_of s)) * c s i = 0 :=
          Finset.sum_eq_zero (fun i hi => by rw [hall0 i (Finset.ne_of_mem_erase hi), mul_zero])
        rw [hrest, add_zero]
      rw [hsum_eq] at hcr
      have hW_ne : W s (j_of s) (j_of s) ≠ 0 := by
        intro h0
        rw [h0, map_zero, zero_mul, mul_zero] at hcr
        have hprod_ne : (∏ t ∈ Finset.univ.erase s, (X (t, j_of s) : PolyR F m)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun t _ => MvPolynomial.X_ne_zero _)
        exact mul_ne_zero hcjs_ne hprod_ne hcr
      refine ⟨(W s (j_of s) (j_of s))⁻¹, inv_ne_zero hW_ne, ?_⟩
      have hcr' : (α s - C (W s (j_of s) (j_of s))⁻¹ * ∏ t ∈ Finset.univ.erase s, X (t, j_of s)) *
          (C (W s (j_of s) (j_of s)) * c s (j_of s)) = 0 := by
        rw [sub_mul, ← hcr]
        have hinv : C (W s (j_of s) (j_of s))⁻¹ * C (W s (j_of s) (j_of s)) = (1 : PolyR F m) := by
          rw [← map_mul, inv_mul_cancel₀ hW_ne, map_one]
        calc
          c s (j_of s) * ∏ t ∈ Finset.univ.erase s, X (t, j_of s) -
              C (W s (j_of s) (j_of s))⁻¹ * (∏ t ∈ Finset.univ.erase s, X (t, j_of s)) *
                (C (W s (j_of s) (j_of s)) * c s (j_of s))
              = c s (j_of s) * ∏ t ∈ Finset.univ.erase s, X (t, j_of s) -
                (C (W s (j_of s) (j_of s))⁻¹ * C (W s (j_of s) (j_of s))) *
                (c s (j_of s) * ∏ t ∈ Finset.univ.erase s, X (t, j_of s)) := by ring
          _ = 0 := by rw [hinv, one_mul, sub_self]
      have hfac_ne : C (W s (j_of s) (j_of s)) * c s (j_of s) ≠ 0 :=
        mul_ne_zero (fun h => hW_ne (MvPolynomial.C_eq_zero.mp h)) hcjs_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcr').resolve_right hfac_ne)
    · -- Case 2: ∃ j0 ≠ j_of s with c s j0 ≠ 0 (hence γ j0 ≠ 0)
      push Not at hall0
      obtain ⟨j0, hj0_ne, hcj0_ne⟩ := hall0
      -- Define γ_all : Fin m → F for all i ≠ j_of s
      have hγ_ex : ∀ i : Fin m, ∃ g : F, i ≠ j_of s → c s i = C g * α s ∧
          (∑ r : Fin m, C (W s r i) * c s r) = C g * ∏ t ∈ Finset.univ.erase s, X (t, i) := by
        intro i
        by_cases hi : i = j_of s
        · exact ⟨0, fun h => (h hi).elim⟩
        · obtain ⟨g, hg⟩ := hA_other i hi; exact ⟨g, fun _ => hg⟩
      choose γ hγ_prop using hγ_ex
      have hγ0_ne : γ j0 ≠ 0 := by
        intro h0
        have := (hγ_prop j0 hj0_ne).1
        rw [h0, map_zero, zero_mul] at this
        exact hcj0_ne this
      -- Expand (W^T c)_{j0} = C (γ j0) * ∏ X (t, j0)
      let β : F := ∑ i ∈ Finset.univ.erase (j_of s), W s i j0 * γ i
      have hsplit : C β * α s + C (W s (j_of s) j0) * c s (j_of s) =
          C (γ j0) * ∏ t ∈ Finset.univ.erase s, X (t, j0) := by
        rw [← (hγ_prop j0 hj0_ne).2, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j_of s)), add_comm]
        congr 1
        dsimp [β]
        rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i hi
        rw [(hγ_prop i (Finset.ne_of_mem_erase hi)).1, map_mul, mul_assoc]
      -- Evaluate hsplit at evalAllBasis j0 to see W s (j_of s) j0 ≠ 0!
      have hW_ne : W s (j_of s) j0 ≠ 0 := by
        intro h0
        have hev := congrArg (evalAllBasis (F := F) j0) hsplit
        rw [h0, map_zero, zero_mul, add_zero, map_mul, map_mul] at hev
        rw [heval_zero s j0 hj0_ne, mul_zero, evalAllBasis_prod_erase (by omega) s j0 j0, if_pos rfl, mul_one] at hev
        have hC : evalAllBasis (F := F) j0 (C (γ j0)) = γ j0 := by simp [evalAllBasis]
        rw [hC] at hev
        exact hγ0_ne hev.symm
      -- Multiply hcramer s (j_of s) by C (W s (j_of s) j0) and substitute hsplit!
      have hmon_eq : α s * (C (W s (j_of s) j0) * (∑ i : Fin m, C (W s i (j_of s)) * c s i) +
          C β * ∏ t ∈ Finset.univ.erase s, X (t, j_of s)) =
          MvPolynomial.monomial (eraseMono s j0 + eraseMono s (j_of s)) (γ j0) := by
        have hcr := hcramer s (j_of s)
        have h1 : C (W s (j_of s) j0) * c s (j_of s) =
            C (γ j0) * (∏ t ∈ Finset.univ.erase s, X (t, j0)) - C β * α s := eq_sub_of_add_eq' hsplit
        have h2 : (C (W s (j_of s) j0) * c s (j_of s)) * ∏ t ∈ Finset.univ.erase s, X (t, j_of s) =
            α s * (C (W s (j_of s) j0) * (∑ i : Fin m, C (W s i (j_of s)) * c s i)) := by
          calc
            (C (W s (j_of s) j0) * c s (j_of s)) * ∏ t ∈ Finset.univ.erase s, X (t, j_of s)
                = C (W s (j_of s) j0) * (c s (j_of s) * ∏ t ∈ Finset.univ.erase s, X (t, j_of s)) := by ring
            _ = C (W s (j_of s) j0) * (α s * (∑ i : Fin m, C (W s i (j_of s)) * c s i)) := by rw [hcr]
            _ = α s * (C (W s (j_of s) j0) * (∑ i : Fin m, C (W s i (j_of s)) * c s i)) := by ring
        rw [h1, sub_mul] at h2
        have h3 : α s * (C (W s (j_of s) j0) * (∑ i : Fin m, C (W s i (j_of s)) * c s i) +
            C β * ∏ t ∈ Finset.univ.erase s, X (t, j_of s)) =
            C (γ j0) * (∏ t ∈ Finset.univ.erase s, X (t, j0)) * ∏ t ∈ Finset.univ.erase s, X (t, j_of s) := by
          rw [mul_add, ← h2]; ring
        rw [h3, prod_X_erase_eq_monomial, prod_X_erase_eq_monomial, mul_assoc,
            MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one]
      -- By dvd_monomial_eq_monomial, α s is a single monomial C0 * monomial d 1 with d ≤ eraseMono s j0 + eraseMono s (j_of s)!
      obtain ⟨C0, d, hα_mon, hC0_ne, hd_le⟩ := dvd_monomial_eq_monomial hγ0_ne hmon_eq
      -- Since evalAllBasis (j_of s) (α s) ≠ 0, d can only have support at color j_of s!
      have hd_eq : d = eraseMono s (j_of s) := by
        have hd_mem : d ∈ (α s).support := by
          rw [hα_mon, MvPolynomial.support_monomial, if_neg hC0_ne]; exact Finset.mem_singleton_self d
        -- First show d (t, a) = 0 for all a ≠ j_of s (since evalAllBasis (j_of s) (α s) ≠ 0)
        have hd_col : ∀ t a : Fin m, a ≠ j_of s → d (t, a) = 0 := by
          intro t a ha
          by_contra hnz
          have h1 : evalAllBasis (F := F) (j_of s) (α s) = 0 := by
            rw [hα_mon, MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
            have hmem_s : (t, a) ∈ d.support := Finsupp.mem_support_iff.mpr hnz
            have hz : evalAllBasis (F := F) (j_of s) ((X (t, a) : PolyR F m) ^ d (t, a)) = 0 := by
              rw [map_pow, evalAllBasis_X, if_neg ha, zero_pow hnz]
            rw [Finset.prod_eq_zero hmem_s hz, mul_zero]
          exact heval_ne s h1
        ext ⟨t, a⟩
        dsimp [eraseMono]
        rw [Finsupp.finset_sum_apply]
        by_cases hts : t = s
        · subst t
          rw [hα_ind s d hd_mem a]
          symm; apply Finset.sum_eq_zero; intro r hr
          simp [Finsupp.single_apply, Finset.ne_of_mem_erase hr]
        · have ht_er : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩
          have hdeg1 : (∑ b : Fin m, d (t, b)) = 1 := hα_deg s d hd_mem t hts
          have hsum_single : (∑ b : Fin m, d (t, b)) = d (t, j_of s) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j_of s))]
            have : ∑ b ∈ Finset.univ.erase (j_of s), d (t, b) = 0 :=
              Finset.sum_eq_zero (fun b hb => hd_col t b (Finset.ne_of_mem_erase hb))
            rw [this, add_zero]
          have hd1 : d (t, j_of s) = 1 := by omega
          by_cases haj : a = j_of s
          · rw [haj, hd1]
            symm
            have : ∀ r ∈ Finset.univ.erase s,
                (Finsupp.single (r, j_of s) 1 : VarIdx m →₀ ℕ) (t, j_of s) = if r = t then 1 else 0 := by
              intro r _; simp [Finsupp.single_apply]
            rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' _ t, if_pos ht_er]
          · rw [hd_col t a haj]
            symm; apply Finset.sum_eq_zero; intro r _
            simp [Finsupp.single_apply, Ne.symm haj]
      refine ⟨C0, hC0_ne, ?_⟩
      rw [hα_mon, hd_eq, prod_X_erase_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  choose C_of hC_ne hα_eq using hClaimC
  -- Step 5: Monochromatic rigidity of W s j a by comparing monomial coefficients in hsys!
  refine ⟨j_of, C_of, hC_ne, hα_eq, ?_, ?_⟩
  · intro s j a hW_ne
    -- Consider monomial M_sa = single (s, a) 1 + eraseMono s (j_of s)
    let M_sa : VarIdx m →₀ ℕ := Finsupp.single (s, a) 1 + eraseMono s (j_of s)
    -- Coefficient of M_sa in term s' of hsys j:
    have hcoeff_s' : ∀ s' : Fin m,
        MvPolynomial.coeff M_sa (BMatrix W j s' * α s') =
          if s' = s then C_of s * W s j a else 0 := by
      intro s'
      rw [hα_eq s', prod_X_erase_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
      dsimp [BMatrix]
      rw [Finset.sum_mul, MvPolynomial.coeff_sum]
      by_cases hss' : s' = s
      · subst s'
        rw [if_pos rfl]
        have hterm : ∀ b : Fin m,
            MvPolynomial.coeff M_sa (C (W s j b) * X (s, b) * MvPolynomial.monomial (eraseMono s (j_of s)) (C_of s)) =
              if b = a then C_of s * W s j a else 0 := by
          intro b
          rw [mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
              MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
          by_cases hba : b = a
          · subst hba; rw [if_pos rfl, if_pos rfl]; ring
          · rw [if_neg hba]
            have hne_m : Finsupp.single (s, b) 1 + eraseMono s (j_of s) ≠ M_sa := by
              intro heq
              have := congrArg (fun f : VarIdx m →₀ ℕ => f (s, b)) heq
              dsimp [M_sa, eraseMono] at this
              simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_apply] at this
              have h0 : ∑ t ∈ Finset.univ.erase s, (if (t, j_of s) = (s, b) then (1 : ℕ) else 0) = 0 :=
                Finset.sum_eq_zero (fun t ht => by
                  have hts : t ≠ s := Finset.ne_of_mem_erase ht
                  simp [hts])
              have h1 : (if (s, a) = (s, b) then (1 : ℕ) else 0) = 0 := by
                rw [if_neg (fun h => hba (congrArg Prod.snd h).symm)]
              simp [h0, h1] at this
              exact hba this.symm
            rw [if_neg hne_m]
        rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]
      · rw [if_neg hss']
        apply Finset.sum_eq_zero; intro b _
        rw [mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
            MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        have hne_m : Finsupp.single (s', b) 1 + eraseMono s' (j_of s') ≠ M_sa := by
          -- Pick t0 ∈ Finset.univ \ {s, s'} (exists since m ≥ 3!)
          have hcard : (Finset.univ \ ({s, s'} : Finset (Fin m))).card ≥ 1 := by
            have h1 : ({s, s'} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
            have h2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) {s, s'}
            have h3 : (Finset.univ ∩ ({s, s'} : Finset (Fin m))).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_right).trans h1
            rw [Finset.card_univ, Fintype.card_fin] at h2
            omega
          obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({s, s'} : Finset (Fin m))).card)
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ht0
          have ht0_s : t0 ≠ s := fun h => ht0.2 (Or.inl h)
          have ht0_s' : t0 ≠ s' := fun h => ht0.2 (Or.inr h)
          intro heq
          have := congrArg (fun f : VarIdx m →₀ ℕ => f (t0, j_of s)) heq
          dsimp [M_sa, eraseMono] at this
          simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_apply] at this
          have hjj : j_of s' ≠ j_of s := fun h => hss' (j_of.injective h)
          have hl1 : (if (s', b) = (t0, j_of s) then (1 : ℕ) else 0) = 0 :=
            if_neg (fun h => ht0_s' (congrArg Prod.fst h).symm)
          have hl2 : ∑ t ∈ Finset.univ.erase s', (if (t, j_of s') = (t0, j_of s) then (1 : ℕ) else 0) = 0 :=
            Finset.sum_eq_zero (fun t _ => if_neg (fun h => hjj (congrArg Prod.snd h)))
          have hr1 : (if (s, a) = (t0, j_of s) then (1 : ℕ) else 0) = 0 :=
            if_neg (fun h => ht0_s (congrArg Prod.fst h).symm)
          have hr2 : ∑ t ∈ Finset.univ.erase s, (if (t, j_of s) = (t0, j_of s) then (1 : ℕ) else 0) = 1 := by
            have : ∀ t ∈ Finset.univ.erase s,
                (if (t, j_of s) = (t0, j_of s) then (1 : ℕ) else 0) = if t = t0 then 1 else 0 := by
              intro t _; simp
            rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' _ t0,
                if_pos (Finset.mem_erase.mpr ⟨ht0_s, Finset.mem_univ t0⟩)]
          omega
        rw [if_neg hne_m]
    have hcoeff_lhs : MvPolynomial.coeff M_sa (∑ s' : Fin m, BMatrix W j s' * α s') = C_of s * W s j a := by
      rw [MvPolynomial.coeff_sum, Finset.sum_congr rfl (fun s' _ => hcoeff_s' s'),
          Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]
    rw [hsys j] at hcoeff_lhs
    -- RHS is monomial (∑ t, single (t, j) 1) 1!
    have hrhs_mon : (∏ t : Fin m, (X (t, j) : PolyR F m)) =
        MvPolynomial.monomial (∑ t : Fin m, Finsupp.single (t, j) 1) 1 := by
      have h : ∀ S : Finset (Fin m),
          (∏ t ∈ S, (X (t, j) : PolyR F m)) = MvPolynomial.monomial (∑ t ∈ S, Finsupp.single (t, j) 1) 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert r S hr ih =>
          rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      exact h Finset.univ
    rw [hrhs_mon, MvPolynomial.coeff_monomial] at hcoeff_lhs
    by_cases heq : (∑ t : Fin m, Finsupp.single (t, j) 1) = M_sa
    · -- Pick t0 ≠ s to get j = j_of s, then check (s, a) to get a = j!
      have hne_er : (Finset.univ.erase s : Finset (Fin m)).Nonempty := by
        have hc : (Finset.univ.erase s : Finset (Fin m)).card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
        exact Finset.card_pos.mp (by omega)
      obtain ⟨t0, ht0⟩ := hne_er
      have ht0_ne : t0 ≠ s := Finset.ne_of_mem_erase ht0
      have hj_eq : j = j_of s := by
        by_contra hne
        have h1 := congrArg (fun f : VarIdx m →₀ ℕ => f (t0, j)) heq
        dsimp [M_sa, eraseMono] at h1
        simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_apply] at h1
        have hl : ∑ t : Fin m, (if (t, j) = (t0, j) then (1 : ℕ) else 0) = 1 := by
          have : ∀ t : Fin m, (if (t, j) = (t0, j) then (1 : ℕ) else 0) = if t = t0 then 1 else 0 := by
            intro t; simp
          simp_rw [this]; simp
        have hr1 : (if (s, a) = (t0, j) then (1 : ℕ) else 0) = 0 :=
          if_neg (fun h => ht0_ne (congrArg Prod.fst h).symm)
        have hr2 : ∑ t ∈ Finset.univ.erase s, (if (t, j_of s) = (t0, j) then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero (fun t _ => if_neg (fun h => hne (congrArg Prod.snd h).symm))
        omega
      have ha_eq : a = j_of s := by
        by_contra hne
        have h1 := congrArg (fun f : VarIdx m →₀ ℕ => f (s, a)) heq
        dsimp [M_sa, eraseMono] at h1
        simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_apply] at h1
        have hl : ∑ t : Fin m, (if (t, j) = (s, a) then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero (fun t _ => if_neg (fun h => hne (by rw [← hj_eq]; exact (congrArg Prod.snd h).symm)))
        rw [hl] at h1
        simp only [↓reduceIte] at h1
        omega
      exact ⟨hj_eq, ha_eq⟩
    · rw [if_neg heq] at hcoeff_lhs
      exact absurd hcoeff_lhs.symm (mul_ne_zero (hC_ne s) hW_ne)
  · -- Finally, W s (j_of s) (j_of s) ≠ 0 follows from heval_sys (j_of s)!
    intro s h0
    have hsys_s := heval_sys (j_of s)
    have hsum0 : ∑ s' : Fin m, W s' (j_of s) (j_of s) * evalAllBasis (F := F) (j_of s) (α s') = 0 := by
      apply Finset.sum_eq_zero; intro s' _
      by_cases hss' : s' = s
      · subst hss'; rw [h0, zero_mul]
      · have hne : j_of s ≠ j_fn s' := fun h => hss' (j_of.injective h.symm)
        rw [heval_zero s' (j_of s) hne, mul_zero]
    rw [hsum0] at hsys_s
    exact zero_ne_one hsys_s

end AbstractCramerRigiditySteps2to5

end KrennGu

namespace KrennGu

section PmSumPerm

variable {α : Type*} [CommRing α] {N D : ℕ} (W : WeightsN N D α) (ι : Fin N → Fin D)

/-- `pmSumListAux` depends only on `L` when `n = L.length`. -/
lemma pmSumList_nil : pmSumList W ι [] = 1 := rfl

lemma pmSumList_cons_cons (v : Fin N) (vs : List (Fin N)) (h : vs ≠ []) :
    pmSumList W ι (v :: vs) =
      (vs.map (fun u => W (mkEdge v u (ι v) (ι u)) * pmSumList W ι (vs.erase u))).sum := by
  cases vs with
  | nil => exact absurd rfl h
  | cons w ws =>
    dsimp [pmSumList, pmSumListAux]
    congr 1
    apply List.map_congr_left
    intro u hu
    congr 1
    have hlen : (List.erase (w :: ws) u).length = ws.length := by
      rw [List.length_erase_of_mem hu]; simp
    rw [← hlen]

/-- Helper: if `L₁ ~ L₂` are `Nodup` lists, `pmSumList W ι L₁ = pmSumList W ι L₂`. -/
lemma pmSumList_perm : ∀ (n : ℕ) (L₁ L₂ : List (Fin N)),
    L₁.length = n → L₁.Nodup → L₁.Perm L₂ → pmSumList W ι L₁ = pmSumList W ι L₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L₁ L₂ hlen hnd hperm
    have hlen₂ : L₂.length = n := hperm.length_eq.symm.trans hlen
    have hnd₂ : L₂.Nodup := hperm.nodup_iff.mp hnd
    match L₁, L₂ with
    | [], [] => rfl
    | [], _ :: _ => exact absurd hperm.length_eq (by simp)
    | _ :: _, [] => exact absurd hperm.length_eq (by simp)
    | [a], [b] => rfl
    | [a], _ :: _ :: _ => exact absurd hperm.length_eq (by simp)
    | _ :: _ :: _, [b] => exact absurd hperm.length_eq (by simp)
    | a :: b :: L₁', c :: d :: L₂' =>
      -- Use List.Perm.induction_on? Easier: handle two cases: a = c, or a ∈ d :: L₂'!
      by_cases hac : a = c
      · subst hac
        have hperm_tail : (b :: L₁').Perm (d :: L₂') := hperm.cons_inv
        have hnd_tail : (b :: L₁').Nodup := (List.nodup_cons.mp hnd).2
        rw [pmSumList_cons_cons W ι a (b :: L₁') (List.cons_ne_nil _ _),
            pmSumList_cons_cons W ι a (d :: L₂') (List.cons_ne_nil _ _)]
        have hmap_perm : ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((b :: L₁').erase u))).Perm
            ((d :: L₂').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((d :: L₂').erase u))) := by
          have h1 : ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((b :: L₁').erase u))) =
              ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((d :: L₂').erase u))) := by
            apply List.map_congr_left
            intro u hu
            congr 1
            have hlt : ((b :: L₁').erase u).length < n := by
              rw [List.length_erase_of_mem hu]; simp only [List.length_cons] at hlen ⊢; omega
            exact ih _ hlt _ _ rfl (hnd_tail.erase u) (hperm_tail.erase u)
          rw [h1]
          exact hperm_tail.map _
        exact hmap_perm.sum_eq
      · -- a ≠ c: first reduce L₂ = c :: d :: L₂' to c :: a :: L₃, and L₁ = a :: b :: L₁' to a :: c :: L₃!
        have ha_in : a ∈ d :: L₂' := by
          have := hperm.subset (List.mem_cons_self)
          rcases List.mem_cons.mp this with rfl | h
          · exact absurd rfl hac
          · exact h
        have hc_in : c ∈ b :: L₁' := by
          have := hperm.symm.subset (List.mem_cons_self)
          rcases List.mem_cons.mp this with h | h
          · exact absurd h.symm hac
          · exact h
        let L₃ := (b :: L₁').erase c
        have hperm_1 : (a :: b :: L₁').Perm (a :: c :: L₃) :=
          (List.perm_cons_erase hc_in).cons a
        have hperm_2 : (c :: d :: L₂').Perm (c :: a :: L₃) := by
          have h1 : (a :: c :: L₃).Perm (c :: a :: L₃) := List.Perm.swap c a L₃
          exact (hperm.symm.trans hperm_1).trans h1
        -- Reduce both sides to (a :: c :: L₃) and (c :: a :: L₃) using the same-head case!
        have hsame1 : pmSumList W ι (a :: b :: L₁') = pmSumList W ι (a :: c :: L₃) := by
          have hperm_tail : (b :: L₁').Perm (c :: L₃) := hperm_1.cons_inv
          have hnd_tail : (b :: L₁').Nodup := (List.nodup_cons.mp hnd).2
          rw [pmSumList_cons_cons W ι a (b :: L₁') (List.cons_ne_nil _ _),
              pmSumList_cons_cons W ι a (c :: L₃) (List.cons_ne_nil _ _)]
          have h1 : ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((b :: L₁').erase u))) =
              ((b :: L₁').map (fun u => W (mkEdge a u (ι a) (ι u)) * pmSumList W ι ((c :: L₃).erase u))) := by
            apply List.map_congr_left; intro u hu; congr 1
            have hlt : ((b :: L₁').erase u).length < n := by
              rw [List.length_erase_of_mem hu]; simp only [List.length_cons] at hlen ⊢; omega
            exact ih _ hlt _ _ rfl (hnd_tail.erase u) (hperm_tail.erase u)
          rw [h1]; exact (hperm_tail.map _).sum_eq
        have hsame2 : pmSumList W ι (c :: d :: L₂') = pmSumList W ι (c :: a :: L₃) := by
          have hperm_tail : (d :: L₂').Perm (a :: L₃) := hperm_2.cons_inv
          have hnd_tail : (d :: L₂').Nodup := (List.nodup_cons.mp hnd₂).2
          rw [pmSumList_cons_cons W ι c (d :: L₂') (List.cons_ne_nil _ _),
              pmSumList_cons_cons W ι c (a :: L₃) (List.cons_ne_nil _ _)]
          have h1 : ((d :: L₂').map (fun u => W (mkEdge c u (ι c) (ι u)) * pmSumList W ι ((d :: L₂').erase u))) =
              ((d :: L₂').map (fun u => W (mkEdge c u (ι c) (ι u)) * pmSumList W ι ((a :: L₃).erase u))) := by
            apply List.map_congr_left; intro u hu; congr 1
            have hlt : ((d :: L₂').erase u).length < n := by
              rw [List.length_erase_of_mem hu]; simp only [List.length_cons] at hlen₂ ⊢; omega
            exact ih _ hlt _ _ rfl (hnd_tail.erase u) (hperm_tail.erase u)
          rw [h1]; exact (hperm_tail.map _).sum_eq
        rw [hsame1, hsame2]
        -- Now prove the adjacent swap: pmSumList W ι (a :: c :: L₃) = pmSumList W ι (c :: a :: L₃)!
        have hnd_ac : (a :: c :: L₃).Nodup := hperm_1.nodup_iff.mp hnd
        have ha_not_L₃ : a ∉ L₃ := fun h => (List.nodup_cons.mp hnd_ac).1 (List.mem_cons_of_mem c h)
        have hc_not_L₃ : c ∉ L₃ := (List.nodup_cons.mp (List.nodup_cons.mp hnd_ac).2).1
        have hnd_L₃ : L₃.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_ac).2).2
        have hlen_L₃ : L₃.length + 2 = n := by
          have := hperm_1.length_eq.symm.trans hlen; simpa using this
        rw [pmSumList_cons_cons W ι a (c :: L₃) (List.cons_ne_nil _ _),
            pmSumList_cons_cons W ι c (a :: L₃) (List.cons_ne_nil _ _)]
        simp only [List.map_cons, List.sum_cons, List.erase_cons_head]
        rw [mkEdge_symm a c (ι a) (ι c) hac]
        congr 1
        -- Remaining sums over u ∈ L₃:
        -- LHS: ∑ u ∈ L₃, W(a, u) * pmSumList (c :: L₃.erase u)
        -- RHS: ∑ u ∈ L₃, W(c, u) * pmSumList (a :: L₃.erase u)
        cases hL₃_eq : L₃ with
        | nil => simp
        | cons x xs =>
          -- Expand both sides as double sums over (u, v) ∈ L₃ with u ≠ v!
          have hexp : ∀ (p q : Fin N), p ≠ q → p ∉ L₃ → q ∉ L₃ →
              (L₃.map (fun u => W (mkEdge p u (ι p) (ι u)) * pmSumList W ι ((q :: L₃).erase u))).sum =
              (L₃.map (fun u => (L₃.map (fun v =>
                if v = u then 0 else W (mkEdge p u (ι p) (ι u)) * W (mkEdge q v (ι q) (ι v)) *
                  pmSumList W ι ((L₃.erase u).erase v))).sum)).sum := by
            intro p q hpq hpL hqL
            congr 1
            apply List.map_congr_left; intro u hu
            have huq : u ≠ q := fun h => hqL (h ▸ hu)
            have her : (q :: L₃).erase u = q :: L₃.erase u := by
              rw [List.erase_cons_tail (by simp [huq.symm])]
            rw [her]
            cases hLu : L₃.erase u with
            | nil =>
              -- L₃ = [u], so pmSumList [q] = 0 and RHS inner sum is 0!
              have hpm0 : pmSumList W ι [q] = 0 := rfl
              rw [hpm0, mul_zero]
              symm; apply List.sum_eq_zero; intro y hy
              rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
              have hvu : v = u := by
                by_contra hne
                have : v ∈ L₃.erase u := (List.mem_erase_of_ne hne).mpr hv
                rw [hLu] at this; exact List.not_mem_nil this
              simp [hvu]
            | cons y ys =>
              rw [pmSumList_cons_cons W ι q (y :: ys) (List.cons_ne_nil _ _), ← hLu]
              -- Turn W(p,u) * ∑_{v ∈ L₃.erase u} W(q,v) * pmSumList ((L₃.erase u).erase v)
              -- into ∑_{v ∈ L₃} if v = u then 0 else ...
              have hmul_sum : ∀ (c0 : α) (M : List α), c0 * M.sum = (M.map (c0 * ·)).sum := by
                intro c0 M; induction M with | nil => simp | cons z zs ihM => simp [mul_add, ihM]
              rw [hmul_sum, List.map_map]
              have hperm_u : L₃.Perm (u :: L₃.erase u) := List.perm_cons_erase hu
              have hsum_eq := (hperm_u.map (fun v =>
                if v = u then (0 : α) else W (mkEdge p u (ι p) (ι u)) * W (mkEdge q v (ι q) (ι v)) *
                  pmSumList W ι ((L₃.erase u).erase v))).sum_eq
              rw [hsum_eq, List.map_cons, if_pos rfl, List.sum_cons, zero_add]
              congr 1
              apply List.map_congr_left; intro v hv
              have hvu : v ≠ u := fun h => by
                have hnd_u : (u :: L₃.erase u).Nodup := hperm_u.nodup_iff.mp hnd_L₃
                exact (List.nodup_cons.mp hnd_u).1 (h ▸ hv)
              rw [if_neg hvu]; dsimp [Function.comp_apply]; ring
          rw [← hL₃_eq]
          rw [hexp a c hac ha_not_L₃ hc_not_L₃, hexp c a (Ne.symm hac) hc_not_L₃ ha_not_L₃]
          -- Swap double List.sum over L₃!
          have hswap : ∀ (M : List (Fin N)) (f : Fin N → Fin N → α),
              (M.map (fun u => (M.map (fun v => f u v)).sum)).sum =
              (M.map (fun v => (M.map (fun u => f u v)).sum)).sum := by
            intro M f
            have hadd : ∀ (A B : List α), A.length = B.length →
                (List.zipWith (· + ·) A B).sum = A.sum + B.sum := by
              intro A B; induction A generalizing B with
              | nil => intro h; cases B <;> simp_all
              | cons x xs ihA =>
                intro h; cases B with
                | nil => simp at h
                | cons y ys => simp [ihA ys (by simpa using h)]; ring
            have hgen : ∀ (M1 M2 : List (Fin N)),
                (M1.map (fun u => (M2.map (fun v => f u v)).sum)).sum =
                (M2.map (fun v => (M1.map (fun u => f u v)).sum)).sum := by
              intro M1 M2
              induction M1 with
              | nil =>
                simp only [List.map_nil, List.sum_nil]
                symm; apply List.sum_eq_zero; intro x hx
                rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
              | cons u us ih1 =>
                simp only [List.map_cons, List.sum_cons, ih1]
                have hzip : M2.map (fun v => f u v + (us.map (fun u' => f u' v)).sum) =
                    List.zipWith (· + ·) (M2.map (fun v => f u v))
                      (M2.map (fun v => (us.map (fun u' => f u' v)).sum)) := by
                  induction M2 with | nil => rfl | cons v vs ih2 => simp [ih2]
                rw [hzip, hadd _ _ (by simp)]
            exact hgen M M
          rw [hswap L₃]
          congr 1; apply List.map_congr_left; intro v hv
          congr 1; apply List.map_congr_left; intro u hu
          by_cases hvu : v = u
          · subst hvu; simp
          · rw [if_neg hvu, if_neg (Ne.symm hvu)]
            have hperm_er : ((L₃.erase u).erase v).Perm ((L₃.erase v).erase u) := by
              have h1 : (u :: v :: (L₃.erase u).erase v).Perm L₃ := by
                have hv_in : v ∈ L₃.erase u := (List.mem_erase_of_ne hvu).mpr hv
                exact ((List.perm_cons_erase hv_in).symm.cons u).trans (List.perm_cons_erase hu).symm
              have h2 : (v :: u :: (L₃.erase v).erase u).Perm L₃ := by
                have hu_in : u ∈ L₃.erase v := (List.mem_erase_of_ne (Ne.symm hvu)).mpr hu
                exact ((List.perm_cons_erase hu_in).symm.cons v).trans (List.perm_cons_erase hv).symm
              have h3 : (u :: v :: (L₃.erase u).erase v).Perm (u :: v :: (L₃.erase v).erase u) :=
                (h1.trans h2.symm).trans (List.Perm.swap u v _)
              exact h3.cons_inv.cons_inv
            have hlt : ((L₃.erase u).erase v).length < n := by
              have hv_in : v ∈ L₃.erase u := (List.mem_erase_of_ne hvu).mpr hv
              rw [List.length_erase_of_mem hv_in, List.length_erase_of_mem hu]; omega
            rw [ih _ hlt _ _ rfl ((hnd_L₃.erase u).erase v) hperm_er]
            ring

end PmSumPerm

end KrennGu

open KrennGu in
theorem solution {F : Type*} [Field F] {N : ℕ} (hN : 4 ≤ N) (hEven : Even N)
    (W : WeightsN N (N - 1) F) (hW : EqSystemN N (N - 1) W) :
    ∃ c : Fin N → Fin N → Fin (N - 1),
      (∀ u v : Fin N, u ≠ v → ∀ a b : Fin (N - 1), W (mkEdge u v a b) ≠ 0 → a = c u v ∧ b = c u v) ∧
      (∀ u v : Fin N, u ≠ v → W (mkEdge u v (c u v) (c u v)) ≠ 0) ∧
      (∀ u v1 v2 : Fin N, v1 ≠ u → v2 ≠ u → c u v1 = c u v2 → v1 = v2) := by
  classical
  let m := N - 1
  have hm : 3 ≤ m := by omega
  have hN_eq : m + 1 = N := by omega
  haveI : NeZero m := ⟨by omega⟩
  let embOf (v0 : Fin N) : Fin m → Fin N := fun s => ((v0.cast hN_eq.symm).succAbove s).cast hN_eq
  have hemb_ne : ∀ (v0 : Fin N) (s : Fin m), embOf v0 s ≠ v0 := by
    intro v0 s h
    have h1 : (v0.cast hN_eq.symm).succAbove s = v0.cast hN_eq.symm := by
      apply Fin.ext; simpa [embOf] using congrArg Fin.val h
    exact Fin.succAbove_ne (v0.cast hN_eq.symm) s h1
  have hemb_inj : ∀ v0 : Fin N, Function.Injective (embOf v0) := by
    intro v0 s1 s2 h
    have h1 : (v0.cast hN_eq.symm).succAbove s1 = (v0.cast hN_eq.symm).succAbove s2 := by
      apply Fin.ext; simpa [embOf] using congrArg Fin.val h
    exact Fin.succAbove_right_injective h1
  -- Fix any root vertex v0 : Fin N and apply abstract_cramer_rigidity with m = N - 1 ≥ 3!
  have hper_v0 : ∀ v0 : Fin N, ∃ j_of : Fin m ≃ Fin m,
      (∀ (s : Fin m) (j a : Fin m),
        W (mkEdge v0 (embOf v0 s) j a) ≠ 0 → j = j_of s ∧ a = j_of s) ∧
      (∀ s : Fin m,
        W (mkEdge v0 (embOf v0 s) (j_of s) (j_of s)) ≠ 0) := by
    intro v0
    let emb : Fin m → Fin N := embOf v0
    let L_rest : List (Fin N) := (List.finRange m).map emb
    have hL_perm : (List.finRange N).Perm (v0 :: L_rest) := by
      have hnd1 : (List.finRange N).Nodup := List.nodup_finRange N
      have hnd2 : (v0 :: L_rest).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, (List.nodup_finRange m).map (hemb_inj v0)⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨s, _, hs⟩
        exact hemb_ne v0 s hs
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro v
      simp only [L_rest, List.mem_finRange, List.mem_cons, List.mem_map, true_and, true_iff]
      by_cases hv : v = v0
      · exact Or.inl hv
      · right
        have hv' : v.cast hN_eq.symm ≠ v0.cast hN_eq.symm := fun h => hv (by
          apply Fin.ext; simpa using congrArg Fin.val h)
        obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hv'
        refine ⟨s, ?_⟩
        apply Fin.ext; simpa [emb, embOf] using congrArg Fin.val hs
    -- Build coloring extension extend v0 j f : Fin N → Fin m
    let extCol (j : Fin m) (f : Fin m → Fin m) : Fin N → Fin m := fun v =>
      if hv : v = v0 then j
      else f (Classical.choose (Fin.exists_succAbove_eq (show v.cast hN_eq.symm ≠ v0.cast hN_eq.symm from
        fun h => hv (by apply Fin.ext; simpa using congrArg Fin.val h))))
    have hext_v0 : ∀ j f, extCol j f v0 = j := fun j f => dif_pos rfl
    have hext_emb : ∀ j f s, extCol j f (emb s) = f s := by
      intro j f s
      dsimp [extCol]
      rw [dif_neg (hemb_ne v0 s)]
      congr 1
      have hspec := Classical.choose_spec (Fin.exists_succAbove_eq
        (show (emb s).cast hN_eq.symm ≠ v0.cast hN_eq.symm from fun h => hemb_ne v0 s (by
          apply Fin.ext; simpa using congrArg Fin.val h)))
      have hemb_c : (emb s).cast hN_eq.symm = (v0.cast hN_eq.symm).succAbove s := by
        apply Fin.ext; simp [emb, embOf]
      exact Fin.succAbove_right_injective (hspec.trans hemb_c)
    -- Note: pmSumList W ι L depends only on ι restricted to L!
    have hpm_congr : ∀ (L : List (Fin N)) (ι₁ ι₂ : Fin N → Fin m),
        (∀ v ∈ L, ι₁ v = ι₂ v) → pmSumList W ι₁ L = pmSumList W ι₂ L := by
      intro L
      have haux : ∀ (k : ℕ) (L : List (Fin N)) (ι₁ ι₂ : Fin N → Fin m),
          L.length = k → (∀ v ∈ L, ι₁ v = ι₂ v) → pmSumListAux W ι₁ k L = pmSumListAux W ι₂ k L := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          intro L ι₁ ι₂ hlen hcong
          match k, L with
          | 0, _ => rfl
          | 1, _ => rfl
          | _ + 2, [] => rfl
          | _ + 2, [_] => rfl
          | k' + 2, v :: vs =>
            cases vs with
            | nil => rfl
            | cons w ws =>
              simp only [pmSumListAux]
              congr 1
              apply List.map_congr_left; intro u hu
              rw [hcong v List.mem_cons_self, hcong u (List.mem_cons_of_mem v hu)]
              congr 1
              have hlt : k' < k' + 2 := by omega
              have hlen_er : ((w :: ws).erase u).length = k' := by
                rw [List.length_erase_of_mem hu]; simp only [List.length_cons] at hlen ⊢; omega
              exact ihk k' hlt ((w :: ws).erase u) ι₁ ι₂ hlen_er
                (fun z hz => hcong z (List.mem_cons_of_mem v (List.mem_of_mem_erase hz)))
      exact fun ι₁ ι₂ h => haux L.length L ι₁ ι₂ rfl h
    -- Define W_mat : Fin m → Matrix (Fin m) (Fin m) F and α : Fin m → PolyR F m
    let W_mat : Fin m → Matrix (Fin m) (Fin m) F := fun s j a => W (mkEdge v0 (emb s) j a)
    let α : Fin m → PolyR F m := fun s =>
      ∑ f : {t : Fin m // t ≠ s} → Fin m,
        C (pmSumList W (extCol 0 (fun t => if h : t = s then 0 else f ⟨t, h⟩)) (L_rest.erase (emb s))) *
          ∏ t ∈ Finset.univ.erase s, X (t, if h : t = s then 0 else f ⟨t, h⟩)
    -- Check hα_ind and hα_deg!
    have hα_ind : ∀ s, RowIndep s (α s) := by
      intro s
      exact rowIndep_sum Finset.univ _ (fun f _ => rowIndep_mul (rowIndep_C s _)
        (rowIndep_prod _ _ (fun t ht => rowIndep_X (Finset.ne_of_mem_erase ht) _)))
    have hα_deg : ∀ s, RowDegEqOne s (α s) := by
      intro s d hd t hts
      -- d must be in the support of some summand f!
      have hex : ∃ f : {t : Fin m // t ≠ s} → Fin m,
          d ∈ (C (pmSumList W (extCol 0 (fun r => if h : r = s then 0 else f ⟨r, h⟩)) (L_rest.erase (emb s))) *
            ∏ r ∈ Finset.univ.erase s, (X (r, if h : r = s then 0 else f ⟨r, h⟩) : PolyR F m)).support := by
        by_contra hno
        push Not at hno
        have h0 : MvPolynomial.coeff d (α s) = 0 := by
          dsimp [α]; rw [MvPolynomial.coeff_sum]
          exact Finset.sum_eq_zero (fun f _ => MvPolynomial.notMem_support_iff.mp (hno f))
        exact MvPolynomial.mem_support_iff.mp hd h0
      rcases hex with ⟨f, hf⟩
      let g : Fin m → Fin m := fun r => if h : r = s then 0 else f ⟨r, h⟩
      have hprod_mon : (∏ r ∈ Finset.univ.erase s, (X (r, g r) : PolyR F m)) =
          MvPolynomial.monomial (∑ r ∈ Finset.univ.erase s, Finsupp.single (r, g r) 1) 1 := by
        have h : ∀ S : Finset (Fin m),
            (∏ r ∈ S, (X (r, g r) : PolyR F m)) = MvPolynomial.monomial (∑ r ∈ S, Finsupp.single (r, g r) 1) 1 := by
          intro S; induction S using Finset.induction_on with
          | empty => simp [MvPolynomial.monomial_zero']
          | insert r S hr ih =>
            rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        exact h (Finset.univ.erase s)
      rw [hprod_mon, MvPolynomial.C_mul_monomial, mul_one] at hf
      have hd_eq : d = ∑ r ∈ Finset.univ.erase s, Finsupp.single (r, g r) 1 := by
        have h1 := MvPolynomial.mem_support_iff.mp hf
        rw [MvPolynomial.coeff_monomial] at h1
        by_contra hne; rw [if_neg (Ne.symm hne)] at h1; exact h1 rfl
      rw [hd_eq]
      have ht_mem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩
      have hval : ∀ a : Fin m, (∑ r ∈ Finset.univ.erase s, (Finsupp.single (r, g r) 1 : VarIdx m →₀ ℕ)) (t, a) =
          if a = g t then 1 else 0 := by
        intro a
        rw [Finsupp.finsetSum_apply]
        have : ∀ r ∈ Finset.univ.erase s,
            (Finsupp.single (r, g r) 1 : VarIdx m →₀ ℕ) (t, a) = if r = t ∧ g r = a then 1 else 0 := by
          intro r _; simp [Finsupp.single_apply, Prod.ext_iff]
        rw [Finset.sum_congr rfl this]
        by_cases ha : a = g t
        · subst ha; rw [if_pos rfl]
          have : ∀ r ∈ Finset.univ.erase s, (if r = t ∧ g r = g t then (1 : ℕ) else 0) = if r = t then 1 else 0 := by
            intro r _; by_cases hrt : r = t <;> simp [hrt]
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' _ t, if_pos ht_mem]
        · rw [if_neg ha]
          apply Finset.sum_eq_zero; intro r _
          by_cases hrt : r = t
          · subst hrt; simp [Ne.symm ha]
          · simp [hrt]
      simp_rw [hval]; simp
    -- Verify hsys : ∀ j, ∑ s, BMatrix W_mat j s * α s = ∏ t, X (t, j)
    have hsys : ∀ j : Fin m, ∑ s : Fin m, BMatrix W_mat j s * α s = ∏ t : Fin m, X (t, j) := by
      intro j
      -- Both sides equal ∑ f : Fin m → Fin m, C (pmSumN N m W (extCol j f)) * ∏ t, X (t, f t)!
      have hrhs : ∑ f : Fin m → Fin m, C (pmSumN N m W (extCol j f)) * ∏ t : Fin m, (X (t, f t) : PolyR F m) =
          ∏ t : Fin m, X (t, j) := by
        have hterm : ∀ f : Fin m → Fin m,
            C (pmSumN N m W (extCol j f)) * ∏ t : Fin m, (X (t, f t) : PolyR F m) =
              if f = fun _ => j then ∏ t : Fin m, (X (t, j) : PolyR F m) else 0 := by
          intro f
          rw [hW (extCol j f)]
          by_cases hfj : f = fun _ => j
          · subst hfj
            have hall : allEqual (extCol j (fun _ => j)) := by
              intro u v
              have hu : extCol j (fun _ => j) u = j := by dsimp [extCol]; simp
              have hv : extCol j (fun _ => j) v = j := by dsimp [extCol]; simp
              rw [hu, hv]
            simp [hall]
          · have hnot : ¬ allEqual (extCol j f) := by
              intro hall
              apply hfj; funext s
              have := hall (emb s) v0
              rw [hext_emb, hext_v0] at this; exact this
            simp [hnot, hfj]
        rw [Finset.sum_congr rfl (fun f _ => hterm f), Finset.sum_ite_eq' Finset.univ (fun _ => j),
            if_pos (Finset.mem_univ _)]
      rw [← hrhs]
      -- Expand pmSumN N m W (extCol j f) via hL_perm!
      have hpm_exp : ∀ f : Fin m → Fin m,
          pmSumN N m W (extCol j f) =
            ∑ s : Fin m, W_mat s j (f s) * pmSumList W (extCol j f) (L_rest.erase (emb s)) := by
        intro f
        dsimp [pmSumN]
        rw [pmSumList_perm W (extCol j f) N (List.finRange N) (v0 :: L_rest)
              (List.length_finRange) (List.nodup_finRange N) hL_perm]
        have hL_ne : L_rest ≠ [] := by
          intro h0
          have := congrArg List.length h0
          simp [L_rest] at this; omega
        rw [pmSumList_cons_cons W (extCol j f) v0 L_rest hL_ne]
        dsimp [L_rest]
        rw [List.map_map]
        have hsum_fin : ∀ g : Fin m → F, ((List.finRange m).map g).sum = ∑ s : Fin m, g s :=
          fun g => (Fin.sum_univ_def g).symm
        rw [hsum_fin]
        apply Finset.sum_congr rfl; intro s _
        dsimp [Function.comp_apply, W_mat]
        rw [hext_v0, hext_emb]
      -- Now match ∑ s, BMatrix W_mat j s * α s with ∑ f, C (pmSumN ...) * ∏ t, X (t, f t)
      have hlhs : ∑ f : Fin m → Fin m, C (pmSumN N m W (extCol j f)) * ∏ t : Fin m, (X (t, f t) : PolyR F m) =
          ∑ s : Fin m, ∑ f : Fin m → Fin m,
            C (W_mat s j (f s) * pmSumList W (extCol j f) (L_rest.erase (emb s))) *
              ∏ t : Fin m, (X (t, f t) : PolyR F m) := by
        simp_rw [hpm_exp, map_sum, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hlhs]
      apply Finset.sum_congr rfl; intro s _
      -- Biject f : Fin m → Fin m with (a : Fin m) × (f' : {t // t ≠ s} → Fin m)
      let eSplit : (Fin m × ({t : Fin m // t ≠ s} → Fin m)) ≃ (Fin m → Fin m) :=
        { toFun := fun p t => if h : t = s then p.1 else p.2 ⟨t, h⟩
          invFun := fun f => (f s, fun t => f t.1)
          left_inv := fun ⟨a, f'⟩ => by
            ext
            · simp
            · rename_i t; simp [t.2]
          right_inv := fun f => by
            funext t; by_cases h : t = s <;> simp [h] }
      rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
      dsimp [BMatrix, α]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro f' _
      have hf_s : eSplit (a, f') s = a := by simp [eSplit]
      have hpm_eq : pmSumList W (extCol j (eSplit (a, f'))) (L_rest.erase (emb s)) =
          pmSumList W (extCol 0 (fun t => if h : t = s then 0 else f' ⟨t, h⟩)) (L_rest.erase (emb s)) := by
        apply hpm_congr; intro v hv
        have hv_ne : v ≠ emb s := by
          have hnd_L : L_rest.Nodup := (List.nodup_finRange m).map (hemb_inj v0)
          exact ((hnd_L.mem_erase_iff).mp hv).1
        have hv_in : v ∈ L_rest := List.mem_of_mem_erase hv
        rcases List.mem_map.mp hv_in with ⟨t, _, rfl⟩
        have hts : t ≠ s := fun h => hv_ne (congrArg emb h)
        rw [hext_emb j (eSplit (a, f')) t, hext_emb 0 (fun r => if h : r = s then 0 else f' ⟨r, h⟩) t]
        simp [eSplit, hts]
      have hprod_eq : (∏ t : Fin m, (X (t, eSplit (a, f') t) : PolyR F m)) =
          X (s, a) * ∏ t ∈ Finset.univ.erase s, X (t, if h : t = s then 0 else f' ⟨t, h⟩) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), hf_s]
        congr 1; apply Finset.prod_congr rfl; intro t ht
        simp [eSplit, Finset.ne_of_mem_erase ht]
      rw [hf_s, hpm_eq, hprod_eq, map_mul]; ring
    -- Apply abstract_cramer_rigidity!
    obtain ⟨j_of, _, _, _, hrigid, hnz⟩ := abstract_cramer_rigidity hm W_mat α hα_ind hα_deg hsys
    exact ⟨j_of, hrigid, hnz⟩
  choose j_of hj_rigid hj_nz using hper_v0
  -- Define c u v for u ≠ v using the unique s with embOf u s = v!
  let c : Fin N → Fin N → Fin m := fun u v =>
    if h : v = u then 0
    else j_of u (Classical.choose (Fin.exists_succAbove_eq
      (show v.cast hN_eq.symm ≠ u.cast hN_eq.symm from fun h' => h (by apply Fin.ext; simpa using congrArg Fin.val h'))))
  have hc_emb : ∀ (u : Fin N) (s : Fin m), c u (embOf u s) = j_of u s := by
    intro u s
    dsimp [c]; rw [dif_neg (hemb_ne u s)]
    congr 1
    have hspec := Classical.choose_spec (Fin.exists_succAbove_eq
      (show (embOf u s).cast hN_eq.symm ≠ u.cast hN_eq.symm from fun h => hemb_ne u s (by
        apply Fin.ext; simpa using congrArg Fin.val h)))
    have hemb_c : (embOf u s).cast hN_eq.symm = (u.cast hN_eq.symm).succAbove s := by
      apply Fin.ext; simp [embOf]
    exact Fin.succAbove_right_injective (hspec.trans hemb_c)
  have hex_emb : ∀ (u v : Fin N), v ≠ u → ∃ s : Fin m, embOf u s = v := by
    intro u v hvu
    have hv' : v.cast hN_eq.symm ≠ u.cast hN_eq.symm := fun h => hvu (by apply Fin.ext; simpa using congrArg Fin.val h)
    obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hv'
    exact ⟨s, by apply Fin.ext; simpa [embOf] using congrArg Fin.val hs⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro u v huv a b hne
    obtain ⟨s, hs⟩ := hex_emb u v huv.symm
    rw [← hs] at hne ⊢
    rw [hc_emb u s]
    exact hj_rigid u s a b hne
  · intro u v huv
    obtain ⟨s, hs⟩ := hex_emb u v huv.symm
    rw [← hs, hc_emb u s]
    exact hj_nz u s
  · intro u v1 v2 hv1 hv2 heq
    obtain ⟨s1, hs1⟩ := hex_emb u v1 hv1
    obtain ⟨s2, hs2⟩ := hex_emb u v2 hv2
    rw [← hs1, ← hs2, hc_emb u s1, hc_emb u s2] at heq
    have hs_eq : s1 = s2 := (j_of u).injective heq
    rw [← hs1, ← hs2, hs_eq]
