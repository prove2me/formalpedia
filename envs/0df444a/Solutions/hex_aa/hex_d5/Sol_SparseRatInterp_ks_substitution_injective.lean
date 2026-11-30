-- Prove2me | solution 1 for SparseRatInterp.ks_substitution_injective
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T13:39:16.794973+00:00
-- url     : https://prove2.me/submissions/f734b8f7-614b-4e4b-82a8-f82c3ea0cec0

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

section -- SparseGeneratorSpecialize


open MvPolynomial
open scoped BigOperators

namespace SparseRatInterp

/-- Fix the KS interpolation node and set the selector variable to one,
leaving only the power parameter as a univariate indeterminate. -/
noncomputable def ksLine {F : Type*} [Field F] {m : ℕ}
    (α : Fin m → F) (j : Fin m) : Fin 4 → Polynomial F :=
  ![Polynomial.X, Polynomial.C (α j), 0, 1]

theorem ksGen_aeval_line {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β : Fin n → F) (hα : Function.Injective α)
    (j : Fin m) (k : Fin n) :
    MvPolynomial.aeval (ksLine α j) (ksGen n m q α β k) =
      Polynomial.X ^ (((j : ℕ) + 1) ^ ((k : ℕ) + 1) % q) := by
  classical
  have hnode (i : Fin m) :
      MvPolynomial.aeval (ksLine α j)
        (Polynomial.aeval (X 1 : MvPolynomial (Fin 4) F) (Lagrange.basis Finset.univ α i)) =
        if i = j then 1 else 0 := by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (Polynomial.C (α j)) (Lagrange.basis Finset.univ α i) = _
    rw [← Polynomial.algebraMap_eq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    by_cases hij : i = j
    · subst i
      rw [Lagrange.eval_basis_self hα.injOn (Finset.mem_univ j), map_one, if_pos rfl]
    · rw [Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), map_zero, if_neg hij]
  have hzero : ksLine α j 0 = Polynomial.X := rfl
  have hthree : ksLine α j 3 = 1 := rfl
  unfold ksGen
  simp only [map_sum, map_mul, map_add, map_sub, map_one, map_pow,
    MvPolynomial.aeval_X, hthree, sub_self, mul_zero, add_zero, mul_one, hzero, hnode]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [if_neg hi, zero_mul]
  · simp

/-- Setting the Shpilka–Volkovich power variable to zero recovers the
four-seed Klivans–Spielman generator. -/
noncomputable def dropSV {F : Type*} [Field F] (j : Fin 6) : MvPolynomial (Fin 4) F :=
  if hj : (j : ℕ) < 4 then X ⟨j.val, hj⟩ else 0

theorem gen_aeval_dropSV {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β γ : Fin n → F) (k : Fin n) :
    MvPolynomial.aeval (dropSV : Fin 6 → MvPolynomial (Fin 4) F) (gen n m q α β γ k) =
      ksGen n m q α β k := by
  have he : (dropSV : Fin 6 → MvPolynomial (Fin 4) F) ∘
      Fin.castLE (by norm_num : 4 ≤ 6) = X := by
    funext i
    change (if h : (i : ℕ) < 4 then X ⟨i.val, h⟩ else 0) = X i
    rw [dif_pos i.isLt]
  have h4 : (dropSV (F := F) 4 : MvPolynomial (Fin 4) F) = 0 := rfl
  unfold gen
  rw [map_add, MvPolynomial.aeval_rename, he, MvPolynomial.aeval_X_left_apply]
  simp only [svGen, map_mul, MvPolynomial.aeval_X, h4, mul_zero, add_zero]

theorem bind_gen_ne_zero_of_bind_ksGen_ne_zero {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β γ : Fin n → F) (f : MvPolynomial (Fin n) F)
    (hf : bind₁ (ksGen n m q α β) f ≠ 0) :
    bind₁ (gen n m q α β γ) f ≠ 0 := by
  intro hz
  apply hf
  have hv := congrArg (MvPolynomial.aeval (dropSV : Fin 6 → MvPolynomial (Fin 4) F)) hz
  rw [map_zero, MvPolynomial.aeval_bind₁] at hv
  simpa only [gen_aeval_dropSV, MvPolynomial.bind₁] using hv

end SparseRatInterp

#print axioms SparseRatInterp.ksGen_aeval_line
#print axioms SparseRatInterp.gen_aeval_dropSV
#print axioms SparseRatInterp.bind_gen_ne_zero_of_bind_ksGen_ne_zero

end

section -- SparsePowerProbe


open MvPolynomial
open scoped BigOperators

namespace SparseRatInterp

/-- A monomial goes to its ordinary weighted degree under a power substitution. -/
theorem monomial_aeval_power {F : Type*} [Field F] {n : ℕ} (w : Fin n → ℕ)
    (a : Fin n →₀ ℕ) (c : F) :
    MvPolynomial.aeval (fun k => (Polynomial.X : Polynomial F) ^ w k) (monomial a c) =
      Polynomial.C c * Polynomial.X ^ (∑ k : Fin n, a k * w k) := by
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro k _
  rw [← pow_mul, Nat.mul_comm]

/-- Separating the exponents of one support suffices to detect that polynomial. -/
theorem power_probe_ne_zero {F : Type*} [Field F] {n : ℕ} (w : Fin n → ℕ)
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0)
    (hsep : Set.InjOn (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * w k)
      (f.support : Set (Fin n →₀ ℕ))) :
    MvPolynomial.aeval (fun k => (Polynomial.X : Polynomial F) ^ w k) f ≠ 0 := by
  classical
  let e (a : Fin n →₀ ℕ) := ∑ k : Fin n, a k * w k
  let P := MvPolynomial.aeval (fun k => (Polynomial.X : Polynomial F) ^ w k) f
  have hP : P = ∑ a ∈ f.support, Polynomial.C (f.coeff a) * Polynomial.X ^ e a := by
    unfold P
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => monomial_aeval_power w a (f.coeff a)
  obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr hf
  have hcoeff : P.coeff (e a) = f.coeff a := by
    rw [hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro b hb hba
      have hab : e a ≠ e b := fun h => hba ((hsep ha hb h).symm)
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hab]
    · exact fun h => (h ha).elim
  intro hz
  have hzero : P = 0 := hz
  exact (MvPolynomial.mem_support_iff.mp ha) (by simpa only [hzero, Polynomial.coeff_zero] using hcoeff.symm)

theorem bind_ksGen_ne_zero_of_separating_line {F : Type*} [Field F] {n m q : ℕ}
    (α : Fin m → F) (β : Fin n → F) (hα : Function.Injective α)
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) (j : Fin m)
    (hsep : Set.InjOn
      (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * (((j : ℕ) + 1) ^ ((k : ℕ) + 1) % q))
      (f.support : Set (Fin n →₀ ℕ))) :
    bind₁ (ksGen n m q α β) f ≠ 0 := by
  intro hz
  have hv := congrArg (MvPolynomial.aeval (ksLine α j)) hz
  rw [map_zero, MvPolynomial.aeval_bind₁] at hv
  simp only [ksGen_aeval_line n m q α β hα j] at hv
  exact power_probe_ne_zero _ f hf hsep hv

end SparseRatInterp

#print axioms SparseRatInterp.monomial_aeval_power
#print axioms SparseRatInterp.power_probe_ne_zero
#print axioms SparseRatInterp.bind_ksGen_ne_zero_of_separating_line

end

section -- SparseSeparatorDouble


set_option autoImplicit false

open scoped BigOperators

namespace SparseRatInterp

private noncomputable def shiftedExponentDifference {n : ℕ} (q : ℕ) (a b : Fin n →₀ ℕ) :
    Polynomial (ZMod q) :=
  ∑ k : Fin n, Polynomial.monomial k.val ((a k : ZMod q) - (b k : ZMod q))

private theorem shiftedExponentDifference_ne_zero {n q : ℕ} {a b : Fin n →₀ ℕ}
    (ha : ∀ k, a k < q) (hb : ∀ k, b k < q) (hab : a ≠ b) :
    shiftedExponentDifference q a b ≠ 0 := by
  classical
  intro h
  apply hab
  ext k
  have hc : (shiftedExponentDifference q a b).coeff k.val =
      (a k : ZMod q) - (b k : ZMod q) := by
    rw [shiftedExponentDifference, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single k, Polynomial.coeff_monomial_same]
    · intro j _ hj
      apply Polynomial.coeff_monomial_of_ne
      intro he
      exact hj (Fin.ext he.symm)
    · simp
  rw [h, Polynomial.coeff_zero] at hc
  have hz : (a k : ZMod q) = (b k : ZMod q) := sub_eq_zero.mp hc.symm
  exact (ZMod.val_natCast_of_lt (ha k)).symm.trans
    ((congrArg ZMod.val hz).trans (ZMod.val_natCast_of_lt (hb k)))

private theorem shiftedExponentDifference_natDegree_le {n q : ℕ} (a b : Fin n →₀ ℕ) :
    (shiftedExponentDifference q a b).natDegree ≤ n - 1 := by
  classical
  unfold shiftedExponentDifference
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact (Polynomial.natDegree_monomial_le _).trans (by have := k.isLt; omega)

private theorem shiftedExponentDifference_eval_of_collision {n m q : ℕ} [Fact q.Prime]
    (a b : Fin n →₀ ℕ) (j : Fin m) (hj : j.val + 1 < q)
    (h : (∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q)) =
      ∑ k : Fin n, b k * ((j.val + 1) ^ (k.val + 1) % q)) :
    (shiftedExponentDifference q a b).eval ((j.val + 1 : ℕ) : ZMod q) = 0 := by
  let x : ZMod q := ((j.val + 1 : ℕ) : ZMod q)
  change (shiftedExponentDifference q a b).eval x = 0
  have hx : x ≠ 0 := by
    intro h0
    have hval : x.val = j.val + 1 := ZMod.val_natCast_of_lt hj
    rw [h0, ZMod.val_zero] at hval
    omega
  have hz := congrArg (fun c : ℕ => (c : ZMod q)) h
  push_cast at hz
  simp only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hz
  have hsum : (∑ k : Fin n, ((a k : ZMod q) - (b k : ZMod q)) * x^(k.val + 1)) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    simpa only [x, Nat.cast_add, Nat.cast_one] using hz
  have hmul : (shiftedExponentDifference q a b).eval x * x = 0 := by
    simpa only [shiftedExponentDifference, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      Finset.sum_mul, pow_succ, mul_assoc] using hsum
  exact (mul_eq_zero.mp hmul).resolve_right hx

private theorem exists_ks_exponent_injOn_of_offDiag_card {n m q : ℕ}
    (A : Finset (Fin n →₀ ℕ)) (hcount : A.offDiag.card * (n - 1) < m) (hmq : m < q)
    (hq : q.Prime) (hdigits : ∀ a ∈ A, ∀ k, a k < q) :
    ∃ j : Fin m, Set.InjOn
      (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q))
      (↑A : Set (Fin n →₀ ℕ)) := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  have hxlt (j : Fin m) : j.val + 1 < q := (Nat.succ_le_of_lt j.isLt).trans_lt hmq
  let x : Fin m ↪ ZMod q := ⟨fun j => ((j.val + 1 : ℕ) : ZMod q), by
    intro i j h
    apply Fin.ext
    have hmod := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hxlt i), ZMod.val_natCast_of_lt (hxlt j)] at hmod
    omega⟩
  let wt (j : Fin m) (a : Fin n →₀ ℕ) : ℕ :=
    ∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q)
  let bad (p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) : Finset (Fin m) :=
    Finset.univ.filter (fun j => wt j p.1 = wt j p.2)
  have hbad : ∀ p ∈ A.offDiag, (bad p).card ≤ n - 1 := by
    intro p hp
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
    let P := shiftedExponentDifference q p.1 p.2
    have hP : P ≠ 0 := shiftedExponentDifference_ne_zero (hdigits _ ha) (hdigits _ hb) hab
    have hmap : ((bad p).map x).card ≤ P.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (Finset.mem_def.mpr hy)
      apply (Polynomial.mem_roots hP).mpr
      exact shiftedExponentDifference_eval_of_collision p.1 p.2 j (hxlt j)
        (Finset.mem_filter.mp hj).2
    rw [Finset.card_map] at hmap
    exact hmap.trans (shiftedExponentDifference_natDegree_le p.1 p.2)
  have htotal : (A.offDiag.biUnion bad).card < (Finset.univ : Finset (Fin m)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_biUnion_le_card_mul _ _ _ hbad).trans_lt hcount
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card htotal
  refine ⟨j, ?_⟩
  intro a ha b hb he
  by_contra hab
  apply hj
  exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩⟩

/-- The KS weights at a single index separate up to `2 * s` exponent vectors of individual degree
at most `d`, at the original parameter `ksM n s d`. -/
theorem exists_ks_exponent_injOn_double {n s d q : ℕ} (A : Finset (Fin n →₀ ℕ))
    (hA : A.card ≤ 2 * s) (hdeg : ∀ a ∈ A, ∀ k, a k ≤ d)
    (hm : 0 < ksM n s d) (hq : q.Prime) (hmq : ksM n s d ≤ q) :
    ∃ j : Fin (ksM n s d), Set.InjOn
      (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q))
      (↑A : Set (Fin n →₀ ℕ)) := by
  have hprod : 0 < n * d * s := by
    by_contra! h
    have hz : n * d * s = 0 := Nat.eq_zero_of_le_zero h
    simp [ksM, hz] at hm
  have hnd : 0 < n * d := Nat.pos_of_mul_pos_right hprod
  have hs : 0 < s := Nat.pos_of_mul_pos_left hprod
  have hn : 0 < n := Nat.pos_of_mul_pos_right hnd
  have hd : 0 < d := Nat.pos_of_mul_pos_left hnd
  have hm_q : ksM n s d < q := by
    refine lt_of_le_of_ne hmq ?_
    intro he
    have h : (ksM n s d).Prime := by simpa only [he] using hq
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) h
  have hdq : d < q := by
    have hd_le : d ≤ n * d * s :=
      (Nat.le_mul_of_pos_left d hn).trans (Nat.le_mul_of_pos_right _ hs)
    have hd_m : d ≤ ksM n s d :=
      hd_le.trans (by simpa only [ksM, pow_two] using Nat.le_mul_of_pos_right _ hprod)
    exact hd_m.trans_lt hm_q
  have hcount : A.offDiag.card * (n - 1) < ksM n s d := by
    by_cases hn1 : n = 1
    · simpa [hn1] using hm
    have hpair : A.offDiag.card < (2 * s)^2 := by
      rw [Finset.offDiag_card, pow_two]
      by_cases ha0 : A.card = 0
      · rw [ha0, zero_mul, Nat.zero_sub]
        positivity
      exact (Nat.sub_lt (by positivity) (Nat.pos_of_ne_zero ha0)).trans_le (Nat.mul_le_mul hA hA)
    have hquad : 4 * (n - 1) ≤ n^2 := by
      zify [show 1 ≤ n from hn]
      nlinarith [sq_nonneg ((n : ℤ) - 2)]
    calc
      A.offDiag.card * (n - 1) < (2 * s)^2 * (n - 1) :=
        Nat.mul_lt_mul_of_pos_right hpair (by omega)
      _ = (4 * (n - 1)) * s^2 := by ring
      _ ≤ n^2 * s^2 := Nat.mul_le_mul_right _ hquad
      _ = (n * s)^2 := by ring
      _ ≤ ksM n s d := by
        unfold ksM
        gcongr
        exact Nat.le_mul_of_pos_right _ hd
  exact exists_ks_exponent_injOn_of_offDiag_card A hcount hm_q hq
    (fun a ha k => (hdeg a ha k).trans_lt hdq)

#print axioms exists_ks_exponent_injOn_double

end SparseRatInterp

end

section -- SparseKSInjective


namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

/-- The polynomial image under the KS substitution determines the input
within the given sparse class, at the original seed parameter. -/
theorem ks_substitution_injOn_class {F : Type*} [Field F] (n s d q : ℕ)
    (hm : 0 < ksM n s d) (hq : q.Prime) (hmq : ksM n s d ≤ q)
    (α : Fin (ksM n s d) → F) (β : Fin n → F) (hα : Function.Injective α)
    (f g : MvPolynomial (Fin n) F) (hf : InP s d f) (hg : InP s d g)
    (heq : bind₁ (ksGen n (ksM n s d) q α β) f =
      bind₁ (ksGen n (ksM n s d) q α β) g) :
    f = g := by
  classical
  by_contra hne
  have hh : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (f - g).support ⊆ f.support ∪ g.support :=
    MvPolynomial.support_sub (Fin n) f g
  have hcardf : f.support.card ≤ s := hf.1
  have hcardg : g.support.card ≤ s := hg.1
  have hcard : (f - g).support.card ≤ 2 * s :=
    (Finset.card_le_card hsub).trans <|
      (Finset.card_union_le _ _).trans (by omega)
  have hdeg : ∀ a ∈ (f - g).support, ∀ k : Fin n, a k ≤ d := by
    intro a ha k
    rcases Finset.mem_union.mp (hsub ha) with hab | hab
    · exact (MvPolynomial.le_degreeOf_of_mem_support k hab).trans (hf.2 k)
    · exact (MvPolynomial.le_degreeOf_of_mem_support k hab).trans (hg.2 k)
  obtain ⟨j, hj⟩ := exists_ks_exponent_injOn_double _ hcard hdeg hm hq hmq
  exact (bind_ksGen_ne_zero_of_separating_line α β hα (f - g) hh j hj)
    (by rw [map_sub, heq, sub_self])

end SparseRatInterp

#print axioms SparseRatInterp.ks_substitution_injOn_class

end

namespace SparseRatInterp

theorem _root_.solution {F : Type} [Field F] (n s d q : ℕ)
    (hm : 0 < ksM n s d) (hq : q.Prime) (hmq : ksM n s d ≤ q)
    (α : Fin (ksM n s d) → F) (β : Fin n → F) (hα : Function.Injective α)
    (f g : MvPolynomial (Fin n) F) (hf : InP s d f) (hg : InP s d g)
    (heq : bind₁ (ksGen n (ksM n s d) q α β) f =
      bind₁ (ksGen n (ksM n s d) q α β) g) :
    f = g := ks_substitution_injOn_class n s d q hm hq hmq α β hα f g hf hg heq

end SparseRatInterp
