-- Prove2me | solution 1 for MagicSquares.TypeP.lorch_lemma_4_1_v3
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T15:17:23.364366+00:00
-- url     : https://prove2.me/submissions/99bdfe03-d913-4cf9-a43e-bf7c2f8b27ab

import Definitions.hex_af.hex_20.Def_LorchLinear_v3

set_option autoImplicit false

/-!
# Lorch Lemma 4.1 for the v3 definitions: `det LorchM ≠ 0` and naturalness

This is the accepted v1 proof ported to `Def_LorchLinear_v3`.  Only the two
correction columns changed in v3, so only `vFirst` / `vLast` change here: the
first support is `k + 3 ≤ r` with sign exponent `r - k`, the last is
`r ≤ k ∧ k + 3 ≤ 2 r` with sign exponent `2 r - k`.  Both give `vFirst = 0` at
`k = r - 1` and `vLast = 0` at `k = 2 r - 1`, which is all the kernel argument
uses; the digit bookkeeping and the generic naturalness proof are unchanged.

The work has three independent parts:

* digit bookkeeping: `symVal` is `Nat.ofDigits` of the digit list, hence bounded and
  injective; base-`p` digits of a number below `p ^ m` reassemble it (`locVec_inj`);
* for *any* matrix `M` with `M.det ≠ 0`, the square `linSq r M` is natural;
* `LorchM r` is nonsingular: `LorchM = L̃ · T` with `T` unipotent, `L̃ = Lfull - w uᵀ`,
  and `Lfull *ᵥ y = (uᵀ y) • w` forces `y = 0` by a suffix-sum telescoping.
-/

namespace MagicSquares
namespace TypeP

open Finset

variable {p r : ℕ} [Fact p.Prime]

lemma prime_one_lt (p : ℕ) [Fact p.Prime] : 1 < p := (Fact.out : p.Prime).one_lt

/-! ## Part 1: base-`p` digits -/

/-- `symVal` is `Nat.ofDigits` of the digit list, least significant digit first. -/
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

/-- Every digit vector reassembles to a number below `p ^ m`. -/
theorem symVal_lt (m : ℕ) (d : Fin m → ZMod p) : symVal (p := p) m d < p ^ m := by
  rw [symVal_eq_ofDigits]
  have h := Nat.ofDigits_lt_base_pow_length (b := p)
    (l := List.ofFn fun k : Fin m => (d k).val) (prime_one_lt p) (by
      intro x hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      exact ZMod.val_lt (d k))
  simpa using h

/-- Digit vectors are determined by the number they reassemble. -/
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

/-- Splitting a number into its low `m` base-`p` digits and its high part. -/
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

/-- Digits of a number below `p ^ m` reassemble it. -/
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

/-- The location vector of two locations below `p ^ r` determines the location. -/
theorem locVec_inj {i j i' j' : ℕ} (hi : i < p ^ r) (hj : j < p ^ r)
    (hi' : i' < p ^ r) (hj' : j' < p ^ r)
    (h : locVec (p := p) r i j = locVec (p := p) r i' j') : i = i' ∧ j = j' := by
  have hdig : ∀ s : Fin r, (i / p ^ (s : ℕ)) % p = (i' / p ^ (s : ℕ)) % p := by
    intro s
    have hlt : (Fin.rev s).val < r := (Fin.rev s).isLt
    have h2r : (Fin.rev s).val < 2 * r := by omega
    have hcoord := congrFun h (⟨(Fin.rev s).val, h2r⟩ : Fin (2 * r))
    simp only [locVec, hlt, if_true] at hcoord
    have hexp : r - 1 - (Fin.rev s).val = (s : ℕ) := by
      rw [Fin.val_rev]
      omega
    rw [hexp] at hcoord
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp hcoord
  have hdig' : ∀ s : Fin r, (j / p ^ (s : ℕ)) % p = (j' / p ^ (s : ℕ)) % p := by
    intro s
    have hlt : (Fin.rev s).val < r := (Fin.rev s).isLt
    have h2r : r + (Fin.rev s).val < 2 * r := by omega
    have hcoord := congrFun h (⟨r + (Fin.rev s).val, h2r⟩ : Fin (2 * r))
    simp only [locVec, Nat.not_lt.mpr (by omega : r ≤ r + (Fin.rev s).val), if_false] at hcoord
    have hsub : r + (Fin.rev s).val - r = (Fin.rev s).val := by omega
    rw [hsub] at hcoord
    have hexp : r - 1 - (Fin.rev s).val = (s : ℕ) := by
      rw [Fin.val_rev]
      omega
    rw [hexp] at hcoord
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp hcoord
  have key : ∀ x : ℕ, x < p ^ r →
      (∑ s : Fin r, ((x / p ^ (s : ℕ)) % p) * p ^ (s : ℕ)) = x := by
    intro x hx
    have h2 := digit_sum_add (p := p) r x
    rw [Nat.div_eq_of_lt hx, Nat.mul_zero, Nat.add_zero] at h2
    exact h2
  constructor
  · rw [← key i hi, ← key i' hi']
    exact Finset.sum_congr rfl (fun s _ => by rw [hdig s])
  · rw [← key j hj, ← key j' hj']
    exact Finset.sum_congr rfl (fun s _ => by rw [hdig' s])

/-! ## Part 2: `linSq` of an invertible matrix is natural -/

theorem isNaturalSq_linSq {M : Matrix (Fin (2 * r)) (Fin (2 * r)) (ZMod p)} (hM : M.det ≠ 0) :
    IsNaturalSq (linSq r M) := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ (Nat.Prime.ne_zero (Fact.out : p.Prime))⟩
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  constructor
  · intro q
    obtain ⟨i, j⟩ := q
    have hlt := symVal_lt (p := p) (2 * r) (Matrix.mulVec M⁻¹ (locVec (p := p) r i.val j.val))
    have hpow : (p ^ r) ^ 2 = p ^ (2 * r) := by
      rw [← pow_mul, Nat.mul_comm]
    rw [hpow]
    exact hlt
  · intro q q' h
    obtain ⟨⟨i, j⟩, ⟨i', j'⟩⟩ := q, q'
    have hinj : Function.Injective (symVal (p := p) (2 * r)) := symVal_inj (2 * r)
    have h2 : Matrix.mulVec M⁻¹ (locVec (p := p) r i.val j.val) =
        Matrix.mulVec M⁻¹ (locVec (p := p) r i'.val j'.val) := hinj h
    have h3 : locVec (p := p) r i.val j.val = locVec (p := p) r i'.val j'.val := by
      have hc := congrArg (fun v => Matrix.mulVec M v) h2
      simpa [Matrix.mulVec_mulVec, hMM] using hc
    obtain ⟨hij, hjj⟩ := locVec_inj i.isLt j.isLt i'.isLt j'.isLt h3
    rw [Fin.ext hij, Fin.ext hjj]

/-! ## Part 3: nonsingularity of `LorchM` -/

/-- Coefficients of the first correction column, as a vector: the v3 support
`k + 3 ≤ r`, with sign exponent `r - k`. -/
noncomputable def vFirst (r : ℕ) : Fin (2 * r) → ZMod p :=
  fun k => if k.val + 3 ≤ r then (-1 : ZMod p) ^ (r - k.val) else 0

/-- Coefficients of the last correction column, as a vector: the v3 support
`r ≤ k ∧ k + 3 ≤ 2 r`, with sign exponent `2 r - k`. -/
noncomputable def vLast (r : ℕ) : Fin (2 * r) → ZMod p :=
  fun k => if r ≤ k.val ∧ k.val + 3 ≤ 2 * r then (-1 : ZMod p) ^ (2 * r - k.val) else 0

/-- The unipotent matrix of the two elementary column operations defining `LorchM`. -/
noncomputable def Tmat (r : ℕ) : Matrix (Fin (2 * r)) (Fin (2 * r)) (ZMod p) :=
  fun k j => (if k = j then 1 else 0) + (if j.val = r - 1 then vFirst (p := p) r k else 0) +
    (if j.val = 2 * r - 1 then vLast (p := p) r k else 0)

/-- The first correction sum is the matrix–vector product with `vFirst`. -/
theorem sum_mul_vFirst (i : Fin (2 * r)) :
    (∑ k : Fin (2 * r), (Ltilde r i k : ZMod p) * vFirst (p := p) r k) =
      corrFirst (p := p) r i := by
  rw [corrFirst]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [vFirst]
  by_cases hk : k.val + 3 ≤ r
  · rw [if_pos hk, if_pos hk, mul_comm]
  · rw [if_neg hk, if_neg hk, mul_zero]

/-- The last correction sum is the matrix–vector product with `vLast`. -/
theorem sum_mul_vLast (i : Fin (2 * r)) :
    (∑ k : Fin (2 * r), (Ltilde r i k : ZMod p) * vLast (p := p) r k) =
      corrLast (p := p) r i := by
  rw [corrLast]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [vLast]
  by_cases hk : r ≤ k.val ∧ k.val + 3 ≤ 2 * r
  · rw [if_pos hk, if_pos hk, mul_comm]
  · rw [if_neg hk, if_neg hk, mul_zero]

/-- A sum of a conditionally constant family. -/
theorem sum_ite_const {M : Type*} [AddCommMonoid M] {ι : Type*} [Fintype ι]
    (c : Prop) [Decidable c] (f : ι → M) :
    (∑ i, if c then f i else 0) = if c then ∑ i, f i else 0 := by
  by_cases hc : c <;> simp [hc]

/-- `LorchM` is `L̃` followed by the two elementary column operations. -/
theorem LorchM_eq_mul :
    LorchM (p := p) r = (Ltilde r).map (Int.cast : ℤ → ZMod p) * Tmat (p := p) r := by
  ext i j
  have hstep : ∀ k : Fin (2 * r), ((Ltilde r).map (Int.cast : ℤ → ZMod p)) i k *
      Tmat (p := p) r k j =
      (if k = j then (Ltilde r i k : ZMod p) else 0) +
        (if j.val = r - 1 then (Ltilde r i k : ZMod p) * vFirst (p := p) r k else 0) +
        (if j.val = 2 * r - 1 then (Ltilde r i k : ZMod p) * vLast (p := p) r k else 0) := by
    intro k
    rw [Matrix.map_apply, Tmat]
    by_cases h1 : k = j
    · rw [h1]
      simp only [eq_self_iff_true, if_true]
      split_ifs <;> ring
    · simp only [h1, if_false, zero_add]
      split_ifs <;> ring
  have hs1 : (∑ k : Fin (2 * r), (if k = j then (Ltilde r i k : ZMod p) else (0 : ZMod p))) =
      (Ltilde r i j : ZMod p) := by
    rw [Finset.sum_ite_eq']
    simp
  have hs2 : (∑ k : Fin (2 * r),
        (if j.val = r - 1 then (Ltilde r i k : ZMod p) * vFirst (p := p) r k else (0 : ZMod p))) =
      (if j.val = r - 1 then corrFirst (p := p) r i else 0) := by
    rw [sum_ite_const (M := ZMod p)]
    by_cases h : j.val = r - 1
    · simp only [if_pos h, sum_mul_vFirst]
    · simp only [if_neg h]
  have hs3 : (∑ k : Fin (2 * r),
        (if j.val = 2 * r - 1 then (Ltilde r i k : ZMod p) * vLast (p := p) r k else (0 : ZMod p))) =
      (if j.val = 2 * r - 1 then corrLast (p := p) r i else 0) := by
    rw [sum_ite_const (M := ZMod p)]
    by_cases h : j.val = 2 * r - 1
    · simp only [if_pos h, sum_mul_vLast]
    · simp only [if_neg h]
  simp only [LorchM, Matrix.mul_apply]
  rw [Finset.sum_congr rfl (fun k _ => hstep k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    hs1, hs2, hs3]

/-- The all-ones vector of the two special rows of `L̃`. -/
noncomputable def wvec (r : ℕ) : Fin (2 * r) → ZMod p :=
  fun i => if i.val = 0 ∨ i.val = r then 1 else 0

/-- Extension of a vector on `Fin (2 * r)` to all natural numbers by zero. -/
noncomputable def Zext (y : Fin (2 * r) → ZMod p) (m : ℕ) : ZMod p :=
  if h : m < 2 * r then y ⟨m, h⟩ else 0

theorem Zext_of_lt {y : Fin (2 * r) → ZMod p} {m : ℕ} (h : m < 2 * r) :
    Zext y m = y ⟨m, h⟩ := by
  simp only [Zext, dif_pos h]

theorem Ltilde_cast (i j : Fin (2 * r)) :
    ((Ltilde r i j : ℤ) : ZMod p) =
      ((Lfull r i j : ℕ) : ZMod p) - (wvec (p := p) r i) := by
  by_cases h : i.val = 0 ∨ i.val = r <;> simp [Ltilde, wvec, h]

/-- `L̃` acts as `Lfull` minus a multiple of the two special rows. -/
theorem Ltilde_mulVec (y : Fin (2 * r) → ZMod p) :
    Matrix.mulVec ((Ltilde r).map (Int.cast : ℤ → ZMod p)) y =
      Matrix.mulVec ((Lfull r).map (Nat.cast : ℕ → ZMod p)) y -
        (∑ j, y j) • wvec (p := p) r := by
  ext i
  have hterm : ∀ j : Fin (2 * r), ((Ltilde r i j : ℤ) : ZMod p) * y j =
      ((Lfull r i j : ℕ) : ZMod p) * y j - wvec (p := p) r i * y j := by
    intro j
    rw [Ltilde_cast]
    ring
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.map_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- A sum of the terms of a sequence above a threshold, reindexed from zero. -/
theorem sum_range_ite_ge {M : Type*} [AddCommMonoid M] {n a : ℕ} (ha : a ≤ n) (f : ℕ → M) :
    (∑ j ∈ range n, (if a ≤ j then f j else 0)) = ∑ j ∈ range (n - a), f (a + j) := by
  have hn : n = a + (n - a) := (Nat.add_sub_cancel' ha).symm
  conv_lhs => rw [hn]
  rw [Finset.sum_range_add]
  have hz : (∑ i ∈ range a, (if a ≤ i then f i else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hlt : ¬ (a ≤ i) := by have := Finset.mem_range.mp hi; omega
    simp [hlt]
  rw [hz, zero_add]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Nat.le_add_right]

/-- The suffix-sum certificate: a family of prescribed suffix sums pins down a vector. -/
theorem suffix_cert {W : ℕ → ZMod p} {c : ZMod p} (hr : 2 ≤ r)
    (h : ∀ i : ℕ, i < r →
      (∑ j ∈ range r, (if r - 1 - i ≤ j then W j else (0 : ZMod p))) = if i = 0 then c else 0) :
    W (r - 1) = c ∧ W (r - 2) = -c ∧ (∀ m : ℕ, m + 3 ≤ r → W m = 0) ∧
      (∑ j ∈ range r, W j) = 0 := by
  have hS : ∀ i : ℕ, i < r →
      (∑ j ∈ range (i + 1), W (j + (r - 1 - i))) = if i = 0 then c else 0 := by
    intro i hi
    have e1 : r - (r - 1 - i) = i + 1 := by omega
    rw [← h i hi, sum_range_ite_ge (a := r - 1 - i) (by omega) W, e1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [add_comm]
  have hSzero : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ r - 1 →
      (∑ j ∈ range (i + 1), W (j + (r - 1 - i))) = 0 := by
    intro i hi1 hi2
    have := hS i (by omega)
    simpa [show i ≠ 0 from by omega] using this
  have hSzero' : ∀ i : ℕ, 1 ≤ i → i + 2 ≤ r →
      (∑ j ∈ range (i + 2), W (j + (r - 2 - i))) = 0 := by
    intro i hi1 hi2
    have h1 := hS (i + 1) (by omega)
    rw [if_neg (by omega : ¬ (i + 1 = 0))] at h1
    rw [show i + 1 + 1 = i + 2 from by omega,
      show r - 1 - (i + 1) = r - 2 - i from by omega] at h1
    exact h1
  have hstep : ∀ i : ℕ, i + 2 ≤ r →
      (∑ j ∈ range (i + 2), W (j + (r - 2 - i))) =
        (∑ j ∈ range (i + 1), W (j + (r - 1 - i))) + W (r - 2 - i) := by
    intro i hi
    rw [show i + 2 = (i + 1) + 1 from rfl, Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 1
      omega
    · simp
  have h0' : W (r - 1) = c := by
    have h := hS 0 (by omega)
    rw [if_pos rfl, Finset.sum_range_one] at h
    simpa using h
  have h1' : W (r - 2) = -c := by
    have h := hS 1 (by omega)
    rw [if_neg (by omega : ¬ (1 : ℕ) = 0), Finset.sum_range_succ, Finset.sum_range_one] at h
    have e1 : r - 1 - 1 = r - 2 := by omega
    rw [e1] at h
    have e2 : 1 + (r - 2) = r - 1 := by omega
    rw [e2, h0', Nat.zero_add] at h
    linear_combination h
  have hmid : ∀ m : ℕ, m + 3 ≤ r → W m = 0 := by
    intro m hm
    have hAG : 1 ≤ r - 2 - m := by omega
    have hST := hstep (r - 2 - m) (by omega)
    rw [hSzero' (r - 2 - m) hAG (by omega), hSzero (r - 2 - m) hAG (by omega)] at hST
    have e1 : r - 2 - (r - 2 - m) = m := by omega
    rw [e1, zero_add] at hST
    exact hST.symm
  have hsum : (∑ j ∈ range r, W j) = 0 := by
    have hz : (∑ j ∈ range (r - 2), W j) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have := Finset.mem_range.mp hj
      exact hmid j (by omega)
    rw [show r = (r - 1) + 1 from by omega, Finset.sum_range_succ, h0',
      show r - 1 = (r - 2) + 1 from by omega, Finset.sum_range_succ, h1', hz]
    ring
  exact ⟨h0', h1', hmid, hsum⟩

/-- Split-ring a range sum of length `2 r` into its two halves. -/
theorem sum_range_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ j ∈ range (2 * r), f j) = (∑ j ∈ range r, f j) + ∑ j ∈ range r, f (r + j) := by
  rw [show 2 * r = r + r from by ring, Finset.sum_range_add]

/-- Entries of the rows above the diagonal staircase in `Lfull`. -/
theorem Lfull_apply_first (i : Fin r) {i2 : Fin (2 * r)} (hi : i2.val = i.val) (j : Fin (2 * r)) :
    (Lfull r i2 j : ℕ) = if 2 * r - i.val - 1 ≤ j.val then 1 else 0 := by
  by_cases hc : 2 * r - i.val - 1 ≤ j.val
  · have hcond : (i2.val < r ∧ r ≤ j.val ∧ i2.val + (j.val - r) + 2 > r) ∨
        (r ≤ i2.val ∧ j.val < r ∧ (i2.val - r) + j.val + 2 > r) := by
      left
      exact ⟨by omega, by omega, by omega⟩
    rw [Lfull, if_pos hcond, if_pos hc]
  · have hcond : ¬ ((i2.val < r ∧ r ≤ j.val ∧ i2.val + (j.val - r) + 2 > r) ∨
        (r ≤ i2.val ∧ j.val < r ∧ (i2.val - r) + j.val + 2 > r)) := by
      rintro (⟨-, hj, h⟩ | ⟨_, -, -⟩) <;> omega
    rw [Lfull, if_neg hcond, if_neg hc]

/-- Entries of the rows below the diagonal staircase in `Lfull`. -/
theorem Lfull_apply_second (i : Fin r) {i2 : Fin (2 * r)} (hi : i2.val = r + i.val)
    (j : Fin (2 * r)) :
    (Lfull r i2 j : ℕ) = if (j.val < r ∧ r - i.val - 1 ≤ j.val) then 1 else 0 := by
  by_cases hc : j.val < r ∧ r - i.val - 1 ≤ j.val
  · have hcond : (i2.val < r ∧ r ≤ j.val ∧ i2.val + (j.val - r) + 2 > r) ∨
        (r ≤ i2.val ∧ j.val < r ∧ (i2.val - r) + j.val + 2 > r) := by
      right
      exact ⟨by omega, hc.1, by omega⟩
    rw [Lfull, if_pos hcond, if_pos hc]
  · have hcond : ¬ ((i2.val < r ∧ r ≤ j.val ∧ i2.val + (j.val - r) + 2 > r) ∨
        (r ≤ i2.val ∧ j.val < r ∧ (i2.val - r) + j.val + 2 > r)) := by
      rintro (⟨h, -, -⟩ | ⟨-, hj, h⟩) <;> omega
    rw [Lfull, if_neg hcond, if_neg hc]

/-- The two families of suffix sums read off from `Lfull`. -/
theorem Lfull_row_sums (hr : 2 ≤ r) {y : Fin (2 * r) → ZMod p} {c : ZMod p}
    (hfull : Matrix.mulVec ((Lfull r).map (Nat.cast : ℕ → ZMod p)) y = c • wvec (p := p) r) :
    (∀ i : Fin r, (∑ j' ∈ range r, (if r - 1 - i.val ≤ j' then Zext y (r + j')
        else (0 : ZMod p))) = if i.val = 0 then c else 0) ∧
    (∀ i : Fin r, (∑ j' ∈ range r, (if r - 1 - i.val ≤ j' then Zext y j'
        else (0 : ZMod p))) = if i.val = 0 then c else 0) := by
  have hrow : ∀ (i2 : Fin (2 * r)) (i : Fin r), (i2.val = i.val ∨ i2.val = r + i.val) →
      (Matrix.mulVec ((Lfull r).map (Nat.cast : ℕ → ZMod p)) y) i2 =
        ((if i.val = 0 then c else 0) : ZMod p) := by
    intro i2 i hi
    rw [hfull]
    simp only [Pi.smul_apply, smul_eq_mul, wvec]
    rcases hi with hi | hi
    · rw [hi]
      have h1 : ¬ (i.val = r) := by omega
      by_cases h0 : i.val = 0 <;> simp [h0, h1]
    · rw [hi]
      have h1 : ¬ (r + i.val = 0) := by omega
      by_cases h0 : i.val = 0
      · simp [h0]
      · have h2 : ¬ (r + i.val = r) := by omega
        simp [h0, h2]
  constructor
  · intro i
    have h := hrow ⟨i.val, by omega⟩ i (Or.inl rfl)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h
    rw [← h]
    have step1 : (∑ j : Fin (2 * r), ((Lfull r ⟨i.val, by omega⟩ j : ℕ) : ZMod p) * y j) =
        ∑ j : Fin (2 * r),
          (if h : (j : ℕ) < 2 * r then
            ((Lfull r ⟨i.val, by omega⟩ ⟨(j : ℕ), h⟩ : ℕ) : ZMod p) * y ⟨(j : ℕ), h⟩ else 0) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [dif_pos j.isLt]
    rw [step1, Fin.sum_univ_eq_sum_range
      (fun m => if h : m < 2 * r then
        ((Lfull r ⟨i.val, by omega⟩ ⟨m, h⟩ : ℕ) : ZMod p) * y ⟨m, h⟩ else 0) (2 * r)]
    have step3 : ∀ m : ℕ, (if h : m < 2 * r then
        ((Lfull r ⟨i.val, by omega⟩ ⟨m, h⟩ : ℕ) : ZMod p) * y ⟨m, h⟩ else 0) =
        (if 2 * r - i.val - 1 ≤ m then Zext y m else (0 : ZMod p)) := by
      intro m
      by_cases hm : m < 2 * r
      · rw [dif_pos hm, Lfull_apply_first i rfl ⟨m, hm⟩, Zext_of_lt hm]
        by_cases hc : 2 * r - i.val - 1 ≤ m <;> simp [hc]
      · rw [dif_neg hm]
        have hx : 2 * r - i.val - 1 ≤ m := by omega
        have hZ : Zext y m = 0 := by simp only [Zext, dif_neg hm]
        simp [hx, hZ]
    rw [Finset.sum_congr rfl (fun m _ => step3 m), sum_range_two]
    have hz : (∑ j ∈ range r, (if 2 * r - i.val - 1 ≤ j then Zext y j else (0 : ZMod p))) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hj' : j < r := Finset.mem_range.mp hj
      have hc : ¬ (2 * r - i.val - 1 ≤ j) := by omega
      simp [hc]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have key : (2 * r - i.val - 1 ≤ r + j) ↔ (r - 1 - i.val ≤ j) := by omega
    by_cases hc : r - 1 - i.val ≤ j
    · rw [if_pos hc, if_pos (key.mpr hc)]
    · rw [if_neg hc, if_neg (fun hh => hc (key.mp hh))]
  · intro i
    have h := hrow ⟨r + i.val, by omega⟩ i (Or.inr rfl)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h
    rw [← h]
    have step1 : (∑ j : Fin (2 * r), ((Lfull r ⟨r + i.val, by omega⟩ j : ℕ) : ZMod p) * y j) =
        ∑ j : Fin (2 * r),
          (if h : (j : ℕ) < 2 * r then
            ((Lfull r ⟨r + i.val, by omega⟩ ⟨(j : ℕ), h⟩ : ℕ) : ZMod p) * y ⟨(j : ℕ), h⟩ else 0) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [dif_pos j.isLt]
    rw [step1, Fin.sum_univ_eq_sum_range
      (fun m => if h : m < 2 * r then
        ((Lfull r ⟨r + i.val, by omega⟩ ⟨m, h⟩ : ℕ) : ZMod p) * y ⟨m, h⟩ else 0) (2 * r)]
    have step3 : ∀ m : ℕ, (if h : m < 2 * r then
        ((Lfull r ⟨r + i.val, by omega⟩ ⟨m, h⟩ : ℕ) : ZMod p) * y ⟨m, h⟩ else 0) =
        (if (m < r ∧ r - i.val - 1 ≤ m) then Zext y m else (0 : ZMod p)) := by
      intro m
      by_cases hm : m < 2 * r
      · rw [dif_pos hm, Lfull_apply_second i rfl ⟨m, hm⟩, Zext_of_lt hm]
        by_cases hc : (m < r ∧ r - i.val - 1 ≤ m) <;> simp [hc]
      · rw [dif_neg hm]
        have hc : ¬ (m < r ∧ r - i.val - 1 ≤ m) := by omega
        simp [hc, Zext, hm]
    rw [Finset.sum_congr rfl (fun m _ => step3 m), sum_range_two]
    have hz : (∑ j ∈ range r, (if (r + j < r ∧ r - i.val - 1 ≤ r + j) then Zext y (r + j)
        else (0 : ZMod p))) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hc : ¬ (r + j < r) := by omega
      simp [hc]
    have htop : (∑ j ∈ range r, (if (j < r ∧ r - i.val - 1 ≤ j) then Zext y j
        else (0 : ZMod p))) =
        ∑ j ∈ range r, (if r - 1 - i.val ≤ j then Zext y j else (0 : ZMod p)) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j < r := Finset.mem_range.mp hj
      have e : r - i.val - 1 = r - 1 - i.val := by omega
      simp only [hj', true_and, e]
    rw [htop, hz, add_zero]

/-- A sum selecting a single index by its value. -/
theorem sum_ite_fin_val {M : Type*} [AddCommMonoid M] {n : ℕ} (a : ℕ) (ha : a < n)
    (f : Fin n → M) :
    (∑ j : Fin n, (if j.val = a then f j else 0)) = f ⟨a, ha⟩ := by
  have hstep : ∀ j : Fin n, (if j.val = a then f j else 0) =
      (if j = (⟨a, ha⟩ : Fin n) then f j else 0) := by
    intro j
    by_cases h : j = ⟨a, ha⟩
    · simp [h]
    · have h' : j.val ≠ a := by
        intro hh
        exact h (Fin.ext hh)
      simp [h, h']
  rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_ite_eq']
  simp

/-- The action of the unipotent matrix `Tmat`. -/
theorem Tmat_mulVec (x : Fin (2 * r) → ZMod p) (k : Fin (2 * r)) (hr : 2 ≤ r) :
    (Matrix.mulVec (Tmat (p := p) r) x) k =
      x k + vFirst (p := p) r k * x ⟨r - 1, by omega⟩ +
        vLast (p := p) r k * x ⟨2 * r - 1, by omega⟩ := by
  have h1 : (∑ j : Fin (2 * r), (if k = j then (1 : ZMod p) else 0) * x j) = x k := by
    have hstep : ∀ j : Fin (2 * r), (if k = j then (1 : ZMod p) else 0) * x j =
        (if j = k then x j else 0) := by
      intro j
      by_cases h : j = k
      · simp [h]
      · have h' : k ≠ j := fun hh => h hh.symm
        simp [h, h']
    rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_ite_eq']
    simp
  have h2 : (∑ j : Fin (2 * r),
      (if j.val = r - 1 then vFirst (p := p) r k else (0 : ZMod p)) * x j) =
      vFirst (p := p) r k * x ⟨r - 1, by omega⟩ := by
    have hstep : ∀ j : Fin (2 * r),
        (if j.val = r - 1 then vFirst (p := p) r k else (0 : ZMod p)) * x j =
        (if j.val = r - 1 then vFirst (p := p) r k * x j else (0 : ZMod p)) := by
      intro j
      by_cases h : j.val = r - 1 <;> simp [h]
    rw [Finset.sum_congr rfl (fun j _ => hstep j),
      sum_ite_fin_val (r - 1) (n := 2 * r) (by omega) (fun j => vFirst (p := p) r k * x j)]
  have h3 : (∑ j : Fin (2 * r),
      (if j.val = 2 * r - 1 then vLast (p := p) r k else (0 : ZMod p)) * x j) =
      vLast (p := p) r k * x ⟨2 * r - 1, by omega⟩ := by
    have hstep : ∀ j : Fin (2 * r),
        (if j.val = 2 * r - 1 then vLast (p := p) r k else (0 : ZMod p)) * x j =
        (if j.val = 2 * r - 1 then vLast (p := p) r k * x j else (0 : ZMod p)) := by
      intro j
      by_cases h : j.val = 2 * r - 1 <;> simp [h]
    rw [Finset.sum_congr rfl (fun j _ => hstep j),
      sum_ite_fin_val (2 * r - 1) (n := 2 * r) (by omega) (fun j => vLast (p := p) r k * x j)]
  have hsplit : ∀ j : Fin (2 * r), (((if k = j then (1 : ZMod p) else 0) +
      (if j.val = r - 1 then vFirst (p := p) r k else 0) +
      (if j.val = 2 * r - 1 then vLast (p := p) r k else 0)) * x j) =
      (if k = j then (1 : ZMod p) else 0) * x j +
        (if j.val = r - 1 then vFirst (p := p) r k else 0) * x j +
        (if j.val = 2 * r - 1 then vLast (p := p) r k else 0) * x j := by
    intro j
    ring
  simp only [Matrix.mulVec, dotProduct, Tmat]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
    Finset.sum_add_distrib, h1, h2, h3]

/-- `LorchM` has trivial kernel. -/
theorem LorchM_kernel (hr : 2 ≤ r) {x : Fin (2 * r) → ZMod p}
    (hx : Matrix.mulVec (LorchM (p := p) r) x = 0) : x = 0 := by
  set y : Fin (2 * r) → ZMod p := Matrix.mulVec (Tmat (p := p) r) x with hy
  have hL : Matrix.mulVec ((Ltilde r).map (Int.cast : ℤ → ZMod p)) y = 0 := by
    rw [hy, Matrix.mulVec_mulVec, ← LorchM_eq_mul]
    exact hx
  have hfull : Matrix.mulVec ((Lfull r).map (Nat.cast : ℕ → ZMod p)) y =
      (∑ j, y j) • wvec (p := p) r := by
    have h := Ltilde_mulVec (p := p) (r := r) y
    rw [hL] at h
    exact sub_eq_zero.mp h.symm
  obtain ⟨hfam1, hfam2⟩ := Lfull_row_sums (p := p) hr hfull
  have cert1 := suffix_cert (p := p) (r := r) hr (W := fun m => Zext y (r + m))
    (c := ∑ j, y j) (fun i hi => hfam1 ⟨i, hi⟩)
  obtain ⟨A1, B1, C1, D1⟩ := cert1
  have cert2 := suffix_cert (p := p) (r := r) hr (W := fun m => Zext y m)
    (c := ∑ j, y j) (fun i hi => hfam2 ⟨i, hi⟩)
  obtain ⟨A2, B2, C2, D2⟩ := cert2
  have E1 : Zext y (2 * r - 1) = ∑ j, y j := by
    rw [show r + (r - 1) = 2 * r - 1 from by omega] at A1
    exact A1
  have E2 : Zext y (2 * r - 2) = -(∑ j, y j) := by
    rw [show r + (r - 2) = 2 * r - 2 from by omega] at B1
    exact B1
  have hc0 : (∑ j : Fin (2 * r), y j) = 0 := by
    have h1 : (∑ j : Fin (2 * r), y j) = ∑ j : Fin (2 * r), Zext y (j : ℕ) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Zext_of_lt j.isLt]
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => Zext y j) (2 * r), sum_range_two, D2, D1,
      add_zero]
  have hZ : ∀ m : ℕ, m < 2 * r → Zext y m = 0 := by
    intro m hm
    by_cases h1 : m + 3 ≤ r
    · exact C2 m h1
    by_cases h2 : r ≤ m
    · by_cases h3 : m + 3 ≤ 2 * r
      · have h4 := C1 (m - r) (by omega)
        rwa [Nat.add_sub_cancel' h2] at h4
      · have hm' : m = 2 * r - 2 ∨ m = 2 * r - 1 := by omega
        rcases hm' with h | h
        · simp [h, E2, hc0]
        · simp [h, E1, hc0]
    · have hm' : m = r - 2 ∨ m = r - 1 := by omega
      rcases hm' with h | h
      · simp [h, B2, hc0]
      · simp [h, A2, hc0]
  have hy0 : y = 0 := by
    funext i
    have h := hZ i.val i.isLt
    rw [Zext_of_lt i.isLt] at h
    simpa using h
  have hTx : Matrix.mulVec (Tmat (p := p) r) x = 0 := by
    rw [← hy]
    exact hy0
  have hx1 : x ⟨r - 1, by omega⟩ = 0 := by
    have h := Tmat_mulVec (p := p) (r := r) x ⟨r - 1, by omega⟩ hr
    rw [hTx] at h
    simp only [Pi.zero_apply, vFirst, vLast] at h
    have e1 : ¬ ((⟨r - 1, by omega⟩ : Fin (2 * r)).val + 3 ≤ r) := by
      simp only [Fin.val_mk]; omega
    have e2 : ¬ (r ≤ (⟨r - 1, by omega⟩ : Fin (2 * r)).val ∧
        (⟨r - 1, by omega⟩ : Fin (2 * r)).val + 3 ≤ 2 * r) := by
      simp only [Fin.val_mk]; omega
    simp only [e1, e2, if_false, zero_mul, add_zero] at h
    exact h.symm
  have hx2 : x ⟨2 * r - 1, by omega⟩ = 0 := by
    have h := Tmat_mulVec (p := p) (r := r) x ⟨2 * r - 1, by omega⟩ hr
    rw [hTx] at h
    have e1 : ¬ ((⟨2 * r - 1, by omega⟩ : Fin (2 * r)).val + 3 ≤ r) := by
      simp only [Fin.val_mk]; omega
    have e2 : ¬ (r ≤ (⟨2 * r - 1, by omega⟩ : Fin (2 * r)).val ∧
        (⟨2 * r - 1, by omega⟩ : Fin (2 * r)).val + 3 ≤ 2 * r) := by
      simp only [Fin.val_mk]; omega
    simp only [vFirst, vLast, e1, e2, if_false, zero_mul, add_zero] at h
    exact h.symm
  funext k
  have h := Tmat_mulVec (p := p) (r := r) x k hr
  rw [hTx] at h
  rw [hx1, hx2, mul_zero, mul_zero, add_zero, add_zero] at h
  exact h.symm

/-- `LorchM` is nonsingular. -/
theorem LorchM_det_ne_zero (hr : 2 ≤ r) : (LorchM (p := p) r).det ≠ 0 := by
  have hinj : Function.Injective (Matrix.mulVec (LorchM (p := p) r)) := by
    intro x x' h
    have hsub : Matrix.mulVec (LorchM (p := p) r) (x - x') = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    have h0 := LorchM_kernel (p := p) hr hsub
    exact sub_eq_zero.mp h0
  have hu : IsUnit (LorchM (p := p) r) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hud : IsUnit (LorchM (p := p) r).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  exact isUnit_iff_ne_zero.mp hud

end TypeP
end MagicSquares

open MagicSquares MagicSquares.TypeP

/-- Lorch's Lemma 4.1 for the v3 definitions: `M` is nonsingular and the constructed
square of order `p ^ r` is natural.  The statement is exactly
`Theorems/Lemma_4_1_v3.lean`'s `lorch_lemma_4_1_v3`. -/
theorem solution {p r : ℕ} [Fact p.Prime] (hr : 2 ≤ r) :
    (LorchM (p := p) r).det ≠ 0 ∧
      IsNaturalSq (linSq r (LorchM (p := p) r)) :=
  ⟨LorchM_det_ne_zero hr, isNaturalSq_linSq (LorchM_det_ne_zero hr)⟩

#print axioms solution
