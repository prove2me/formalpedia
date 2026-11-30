-- Prove2me | solution 1 for SparseRatInterp.remark_4_10
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T17:48:12.416456+00:00
-- url     : https://prove2.me/submissions/efcf15db-db50-4a3b-beb3-7791f48799b0

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
-- Attribution: the sections SparseLogDerivative, SparseGeneratorSpecialize and the
-- generator-nonvanishing lemmas (through hitmap_inP) are reused verbatim from the accepted
-- Prove2Me submission cbb4690a-3862-47f6-9bd6-155e55347531 (user queelius) for
-- SparseRatInterp.lemma_4_8_system, licensed under the Apache License 2.0.
-- New in this file (namespace SparseRatInterp.R410Work): the degree bounds for the KS
-- generator and for b(Gamma), the characteristic-p constancy lemma, and the
-- characteristic-p version of the logarithmic-derivative uniqueness argument.


open MvPolynomial SparseLowFactors.BoundedDeg

section -- SparseLogDerivative


namespace SparseRatInterp

open MvPolynomial

private theorem totalDegree_pderiv_strict {K σ : Type*} [Field K]
    (p : MvPolynomial σ K) (i : σ) (hn : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hpos : 0 < p.totalDegree := by
    by_contra! h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    exact hn (hc.symm ▸ pderiv_C)
  rw [totalDegree_eq (pderiv i p), Finset.sup_lt_iff hpos]
  intro m hm
  have hm' : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hm ⊢
    exact fun hz => hm (by simp [coeff_pderiv, hz])
  have hd := le_totalDegree hm'
  have hstep : (Finsupp.toMultiset (m + Finsupp.single i 1)).card =
      (Finsupp.toMultiset m).card + 1 := by
    simp only [Finsupp.toMultiset_add, Multiset.card_add, Finsupp.toMultiset_single]
    simp
  calc
    (Finsupp.toMultiset m).card < (Finsupp.toMultiset (m + Finsupp.single i 1)).card := by
      rw [hstep]
      omega
    _ ≤ p.totalDegree := by simpa only [Finsupp.card_toMultiset, Function.id_def] using hd

private theorem constant_of_all_pderiv_zero {K σ : Type*} [Field K] [CharZero K]
    (p : MvPolynomial σ K) (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  by_cases hz : m = 0
  · subst m
    simp
  · rw [if_neg (fun eq => hz eq.symm)]
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hz
    have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    let k := m - Finsupp.single i 1
    have hk : k + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hmi
    have eq := coeff_pderiv (i := i) p k
    rw [h i, coeff_zero, hk] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_right (by exact_mod_cast (Nat.succ_ne_zero (k i)))

/-- Over characteristic zero, polynomials with equal logarithmic derivatives
in every variable are scalar multiples when the denominator is nonzero. -/
theorem scalar_iff_log_derivatives {K σ : Type*} [Field K] [CharZero K]
    (p q : MvPolynomial σ K) (hq : q ≠ 0) :
    (∀ i, q * pderiv i p = p * pderiv i q) ↔ ∃ c : K, p = C c * q := by
  constructor
  · intro h
    let : GCDMonoid (MvPolynomial σ K) := UniqueFactorizationMonoid.toGCDMonoid _
    obtain ⟨a,b,ha,hb,hg⟩ := extract_gcd p q
    let t := gcd p q
    have ht : t ≠ 0 := fun hz => hq (by rw [hb]; change t * b = 0; rw [hz, zero_mul])
    have hbn : b ≠ 0 := fun hz => hq (by rw [hb, hz, mul_zero])
    have hcop : IsRelPrime a b := gcd_isUnit_iff_isRelPrime.mp hg
    have hr (i : σ) : b * pderiv i a = a * pderiv i b := by
      have he := h i
      change p = t * a at ha
      change q = t * b at hb
      rw [ha, hb, pderiv_mul, pderiv_mul] at he
      apply mul_left_cancel₀ (mul_ne_zero ht ht)
      linear_combination he
    have hdb (i : σ) : pderiv i b = 0 := by
      by_contra hn
      have hdvd : b ∣ pderiv i b := hcop.symm.dvd_of_dvd_mul_left (by
        rw [← hr i]
        exact dvd_mul_right _ _)
      exact (not_lt_of_ge (totalDegree_le_of_dvd_of_isDomain hdvd hn))
        (totalDegree_pderiv_strict b i hn)
    have hda (i : σ) : pderiv i a = 0 := by
      have he := hr i
      rw [hdb, mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hbn
    have hac := constant_of_all_pderiv_zero a hda
    have hbc := constant_of_all_pderiv_zero b hdb
    have hbc₀ : b.coeff 0 ≠ 0 := fun hz => hbn (by rw [hbc, hz, map_zero])
    refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
    calc
      p = t * C (a.coeff 0) := ha.trans (congrArg (t * ·) hac)
      _ = t * C ((a.coeff 0 / b.coeff 0) * b.coeff 0) := by
        rw [div_mul_cancel₀ _ hbc₀]
      _ = C (a.coeff 0 / b.coeff 0) * q := by rw [map_mul, hb, ← hbc]; ring
  · rintro ⟨c, rfl⟩ i
    rw [pderiv_C_mul]
    ring

/-- Chain rule for the substitution used in the interpolation equations. -/
theorem pderiv_bind_sum {K σ τ : Type*} [Field K] [Fintype σ]
    (f : σ → MvPolynomial τ K) (p : MvPolynomial σ K) (j : τ) :
    pderiv j (bind₁ f p) =
      ∑ i : σ, bind₁ f (pderiv i p) * pderiv j (f i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k ih =>
    simp only [map_mul, map_add, bind₁_X_right, pderiv_mul, ih, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [pderiv_X_of_ne hik.symm]
      · simp

end SparseRatInterp

end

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

section -- SparseSeparator


set_option autoImplicit false

open scoped BigOperators

namespace SparseRatInterp

private noncomputable def exponentDifference {n : ℕ} (q : ℕ) (a b : Fin n →₀ ℕ) :
    Polynomial (ZMod q) :=
  ∑ k : Fin n, Polynomial.monomial (k.val + 1) ((a k : ZMod q) - (b k : ZMod q))

private theorem exponentDifference_ne_zero {n q : ℕ} {a b : Fin n →₀ ℕ}
    (ha : ∀ k, a k < q) (hb : ∀ k, b k < q) (hab : a ≠ b) :
    exponentDifference q a b ≠ 0 := by
  classical
  intro h
  apply hab
  ext k
  have hc : (exponentDifference q a b).coeff (k.val + 1) =
      (a k : ZMod q) - (b k : ZMod q) := by
    rw [exponentDifference, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single k, Polynomial.coeff_monomial_same]
    · intro j _ hj
      apply Polynomial.coeff_monomial_of_ne
      intro he
      exact hj (Fin.ext (by omega))
    · simp
  rw [h, Polynomial.coeff_zero] at hc
  have hz : (a k : ZMod q) = (b k : ZMod q) := sub_eq_zero.mp hc.symm
  exact (ZMod.val_natCast_of_lt (ha k)).symm.trans
    ((congrArg ZMod.val hz).trans (ZMod.val_natCast_of_lt (hb k)))

private theorem exponentDifference_natDegree_le {n q : ℕ} (a b : Fin n →₀ ℕ) :
    (exponentDifference q a b).natDegree ≤ n := by
  classical
  unfold exponentDifference
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact Polynomial.natDegree_monomial_le _ |>.trans (Nat.succ_le_of_lt k.isLt)

private theorem exponentDifference_eval_of_collision {n m q : ℕ} (a b : Fin n →₀ ℕ)
    (j : Fin m)
    (h : (∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q)) =
      ∑ k : Fin n, b k * ((j.val + 1) ^ (k.val + 1) % q)) :
    (exponentDifference q a b).eval ((j.val + 1 : ℕ) : ZMod q) = 0 := by
  have hz := congrArg (fun c : ℕ => (c : ZMod q)) h
  push_cast at hz
  simp only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hz
  simp only [exponentDifference, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    Nat.cast_add, Nat.cast_one, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  exact hz

/-- The ordered distinct pairs exclude a diagonal pair, so the union of their collision sets
contains fewer than `n * A.card ^ 2` evaluation indices. -/
theorem exists_ks_exponent_injOn_of_card {n m q : ℕ} (A : Finset (Fin n →₀ ℕ))
    (hA : A.Nonempty) (hn : 0 < n) (hcount : n * A.card ^ 2 ≤ m) (hmq : m ≤ q)
    (hq : q.Prime) (hdigits : ∀ a ∈ A, ∀ k, a k < q) :
    ∃ j : Fin m, Set.InjOn
      (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q))
      (↑A : Set (Fin n →₀ ℕ)) := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  let x : Fin m ↪ ZMod q := ⟨fun j => ((j.val + 1 : ℕ) : ZMod q), by
    intro i j h
    apply Fin.ext
    change ((i.val + 1 : ℕ) : ZMod q) = ((j.val + 1 : ℕ) : ZMod q) at h
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    have hi : i.val + 1 ≤ q := i.isLt.trans_le hmq
    have hj : j.val + 1 ≤ q := j.isLt.trans_le hmq
    rcases hi.lt_or_eq with hi | hi <;> rcases hj.lt_or_eq with hj | hj
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
      omega
    · rw [Nat.mod_eq_of_lt hi, hj, Nat.mod_self] at hmod
      omega
    · rw [hi, Nat.mod_self, Nat.mod_eq_of_lt hj] at hmod
      omega
    · omega⟩
  let wt (j : Fin m) (a : Fin n →₀ ℕ) : ℕ :=
    ∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q)
  let pairs := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  let bad (p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) : Finset (Fin m) :=
    Finset.univ.filter (fun j => wt j p.1 = wt j p.2)
  have hbad : ∀ p ∈ pairs, (bad p).card ≤ n := by
    intro p hp
    have hpair := Finset.mem_filter.mp hp
    have hmem := Finset.mem_product.mp hpair.1
    let P := exponentDifference q p.1 p.2
    have hP : P ≠ 0 := exponentDifference_ne_zero
      (hdigits _ hmem.1) (hdigits _ hmem.2) hpair.2
    have hmap : ((bad p).map x).card ≤ P.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (Finset.mem_def.mpr hy)
      apply (Polynomial.mem_roots hP).mpr
      exact exponentDifference_eval_of_collision p.1 p.2 j (Finset.mem_filter.mp hj).2
    rw [Finset.card_map] at hmap
    exact hmap.trans (exponentDifference_natDegree_le p.1 p.2)
  have hpairs : pairs.card < A.card ^ 2 := by
    rw [pow_two, ← Finset.card_product]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    obtain ⟨a, ha⟩ := hA
    intro he
    have hmem : (a, a) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨ha, ha⟩
    rw [← he] at hmem
    exact (Finset.mem_filter.mp hmem).2 rfl
  have htotal : (pairs.biUnion bad).card < (Finset.univ : Finset (Fin m)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    calc
      (pairs.biUnion bad).card ≤ pairs.card * n :=
        Finset.card_biUnion_le_card_mul _ _ _ hbad
      _ < A.card ^ 2 * n := Nat.mul_lt_mul_of_pos_right hpairs hn
      _ ≤ m := by simpa only [Nat.mul_comm] using hcount
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card htotal
  refine ⟨j, ?_⟩
  intro a ha b hb he
  by_contra hab
  apply hj
  exact Finset.mem_biUnion.mpr ⟨(a, b),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩⟩

#print axioms exists_ks_exponent_injOn_of_card

end SparseRatInterp

end

section -- SparseSeparatorInP


set_option autoImplicit false

open scoped BigOperators

namespace SparseRatInterp

/-- A nonzero sparse polynomial admits a KS index whose integer weights distinguish
its support. The prime can be any prime at least the number of indices. -/
theorem exists_ks_exponent_injOn {F : Type*} [CommSemiring F] {n s d q : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) (hp : InP s d f)
    (hm : 0 < ksM n s d) (hq : q.Prime) (hmq : ksM n s d ≤ q) :
    ∃ j : Fin (ksM n s d), Set.InjOn
      (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q))
      (↑f.support : Set (Fin n →₀ ℕ)) := by
  have hprod : 0 < n * d * s := by
    by_contra! h
    have hz : n * d * s = 0 := Nat.eq_zero_of_le_zero h
    simp [ksM, hz] at hm
  have hnd : 0 < n * d := Nat.pos_of_mul_pos_right hprod
  have hs : 0 < s := Nat.pos_of_mul_pos_left hprod
  have hn : 0 < n := Nat.pos_of_mul_pos_right hnd
  have hd : 0 < d := Nat.pos_of_mul_pos_left hnd
  have hnd_ge_n : n ≤ n * d := Nat.le_mul_of_pos_right n hd
  have hnd_ge_d : d ≤ n * d := Nat.le_mul_of_pos_left d hn
  have hN : n * d ≤ n * d * s := Nat.le_mul_of_pos_right _ hs
  have hd_le : d ≤ n * d * s := hnd_ge_d.trans hN
  have hdq : d < q := by
    by_cases hd1 : d = 1
    · simpa [hd1] using hq.one_lt
    · have hdsq : d * d ≤ ksM n s d := by
        simpa only [ksM, pow_two] using Nat.mul_le_mul hd_le hd_le
      have hdlt : d < d * d := by
        have h := Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) hd
        simpa using h
      exact hdlt.trans_le (hdsq.trans hmq)
  have hsparse : f.support.card ≤ s := hp.1
  have hn2 : n ≤ (n * d) ^ 2 := by
    rw [pow_two]
    exact hnd_ge_n.trans (Nat.le_mul_of_pos_right _ hnd)
  have hcount : n * f.support.card ^ 2 ≤ ksM n s d := by
    calc
      n * f.support.card ^ 2 ≤ (n * d) ^ 2 * s ^ 2 := by gcongr
      _ = ksM n s d := by simp only [ksM, mul_pow]
  apply exists_ks_exponent_injOn_of_card f.support (MvPolynomial.support_nonempty.mpr hf)
    hn hcount hmq hq
  intro a ha k
  exact ((MvPolynomial.le_degreeOf_of_mem_support k ha).trans (hp.2 k)).trans_lt hdq

#print axioms exists_ks_exponent_injOn

end SparseRatInterp

end

section -- SparseKSMain


namespace SparseRatInterp

open MvPolynomial

/-- The KS substitution detects each nonzero sparse polynomial by one
monomial-separating power line selected from the original seed grid. -/
theorem ks_hit {F : Type*} [Field F] (n s d q : ℕ)
    (hq : q.Prime) (hm : 0 < ksM n s d) (hmq : ksM n s d ≤ q)
    (α : Fin (ksM n s d) → F) (β : Fin n → F) (hα : Function.Injective α)
    (g : MvPolynomial (Fin n) F) (hg : g ≠ 0) (hp : InP s d g) :
    bind₁ (ksGen n (ksM n s d) q α β) g ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ks_exponent_injOn hg hp hm hq hmq
  exact bind_ksGen_ne_zero_of_separating_line α β hα g hg j hj

end SparseRatInterp

#print axioms SparseRatInterp.ks_hit

end

section -- SparseParamHit


set_option autoImplicit false

namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

/-- The prime-range hypothesis forces positive input degree because the seed
grid is empty when the degree bound is zero. -/
theorem paramM_pos_degree (n s d q : ℕ) (hq : q.Prime)
    (hq2 : q ≤ 2 * paramM n s d) : 0 < d := by
  by_contra! hd
  have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
  have hq0 : q ≤ 0 := by simpa [paramM, hd0] using hq2
  exact (Nat.not_lt_of_ge hq0) hq.pos

/-- A minor of order at most twice the input individual-degree bound stays
inside the sparse class of the fixed seed grid in equation (4). -/
theorem hitmap {F : Type} [Field F] (n s d q : ℕ) (hq : q.Prime)
    (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F) (hα : Function.Injective α)
    {r : ℕ} (hr : r ≤ 2 * d) (Φ : MvPolynomial (Fin n) F) (hΦ : Φ ≠ 0)
    (hSparse : IsSparse (s ^ r) Φ) (hDeg : IndDegLE (r * d) Φ) :
    aeval (ksGen n (paramM n s d) q α β) Φ ≠ 0 := by
  have hd := paramM_pos_degree n s d q hq hq2
  have hm : 0 < paramM n s d := by
    have hqpos := hq.pos
    omega
  have hs : 0 < s := by
    by_contra! h
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero h
    have hExp : 2 * d ≠ 0 := by omega
    simp [paramM, hs0, zero_pow hExp] at hm
  have hSparse' : IsSparse (s ^ (2 * d)) Φ :=
    hSparse.trans (Nat.pow_le_pow_right hs hr)
  have hDegreeBound : r * d ≤ 2 * d ^ 2 := by
    calc
      r * d ≤ (2 * d) * d := Nat.mul_le_mul_right d hr
      _ = 2 * d ^ 2 := by ring
  have hP : InP (s ^ (2 * d)) (2 * d ^ 2) Φ :=
    ⟨hSparse', fun i => (hDeg i).trans hDegreeBound⟩
  exact ks_hit n (s ^ (2 * d)) (2 * d ^ 2) q hq hm hmq α β hα Φ hΦ hP

/-- The same fixed grid detects the nonzero sparse leading coefficients of
the input polynomials. -/
theorem hitmap_inP {F : Type} [Field F] (n s d q : ℕ) (hq : q.Prime)
    (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F) (hα : Function.Injective α)
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) (hP : InP s d f) :
    aeval (ksGen n (paramM n s d) q α β) f ≠ 0 := by
  have hd := paramM_pos_degree n s d q hq hq2
  exact hitmap n s d q hq hmq hq2 α β hα (r := 1) (by omega) f hf
    (by simpa only [pow_one] using hP.1) (by simpa only [one_mul] using hP.2)

end SparseRatInterp

#print axioms SparseRatInterp.hitmap
#print axioms SparseRatInterp.hitmap_inP

end

namespace SparseRatInterp
namespace R410Work
open MvPolynomial SparseLowFactors.BoundedDeg

theorem deg_aevalX {F : Type*} [Field F] (p : Polynomial F) (j : Fin 4) :
    (Polynomial.aeval (X j : MvPolynomial (Fin 4) F) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem deg_ksGen {F : Type*} [Field F] (n m q : ℕ) (hq : 0 < q) (α : Fin m → F) (β : Fin n → F)
    (hα : Function.Injective α) (hβ : Function.Injective β) (k : Fin n) :
    (ksGen n m q α β k).totalDegree ≤ (m - 1) + ((n - 1) + 1) + (q - 1) := by
  unfold ksGen
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
    (add_le_add ?_ ?_)) ?_)
  · refine (deg_aevalX _ _).trans ?_
    rw [Lagrange.natDegree_basis (hα.injOn) (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · refine (deg_aevalX _ _).trans ?_
      rw [Lagrange.natDegree_basis (hβ.injOn) (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin]
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      rw [totalDegree_X]
  · rw [totalDegree_X_pow]
    have := Nat.mod_lt (((i : ℕ) + 1) ^ ((k : ℕ) + 1)) hq
    omega

theorem deg_bind {F : Type*} [Field F] {n : ℕ} (G : Fin n → MvPolynomial (Fin 4) F) (D d : ℕ)
    (hG : ∀ k, (G k).totalDegree ≤ D) (b : MvPolynomial (Fin n) F) (hb : IndDegLE d b) :
    (bind₁ G b).totalDegree ≤ D * (n * d) := by
  classical
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ k ∈ m.support, (G k ^ m k).totalDegree
      ≤ ∑ k ∈ m.support, m k * D :=
        Finset.sum_le_sum fun k _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hG k))
    _ ≤ ∑ k : Fin n, d * D := by
        refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
          (Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ ?_)
        exact (monomial_le_degreeOf k hm).trans (hb k)
    _ = D * (n * d) := by simp [Finset.sum_const, Finset.card_univ]; ring


private theorem totalDegree_pderiv_strict' {K σ : Type*} [Field K]
    (p : MvPolynomial σ K) (i : σ) (hn : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hpos : 0 < p.totalDegree := by
    by_contra! h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    exact hn (hc.symm ▸ pderiv_C)
  rw [totalDegree_eq (pderiv i p), Finset.sup_lt_iff hpos]
  intro m hm
  have hm' : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hm ⊢
    exact fun hz => hm (by simp [coeff_pderiv, hz])
  have hd := le_totalDegree hm'
  have hstep : (Finsupp.toMultiset (m + Finsupp.single i 1)).card =
      (Finsupp.toMultiset m).card + 1 := by
    simp only [Finsupp.toMultiset_add, Multiset.card_add, Finsupp.toMultiset_single]
    simp
  calc
    (Finsupp.toMultiset m).card < (Finsupp.toMultiset (m + Finsupp.single i 1)).card := by
      rw [hstep]
      omega
    _ ≤ p.totalDegree := by simpa only [Finsupp.card_toMultiset, Function.id_def] using hd

theorem constant_of_pderiv_zero_charP {K σ : Type*} [Field K] (ch : ℕ) [CharP K ch]
    (f : MvPolynomial σ K) (hdeg : f.totalDegree < ch) (h : ∀ i, pderiv i f = 0) :
    f = C (f.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  by_cases hz : m = 0
  · subst m
    simp
  · rw [if_neg (fun eq => hz eq.symm)]
    by_contra hcm
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hz
    have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    let k := m - Finsupp.single i 1
    have hk : k + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hmi
    have eq := coeff_pderiv (i := i) f k
    rw [h i, coeff_zero, hk] at eq
    have hcast : ((k i : K) + 1) = 0 := (mul_eq_zero.mp eq.symm).resolve_left hcm
    have hki : k i + 1 = m i := by
      rw [← hk, Finsupp.add_apply, Finsupp.single_eq_same]
    have hdvd : ch ∣ k i + 1 := by
      rw [← CharP.cast_eq_zero_iff K ch]; push_cast; exact hcast
    have hmdeg : m i ≤ f.totalDegree := by
      have hmem : m ∈ f.support := mem_support_iff.mpr hcm
      refine le_trans ?_ (le_totalDegree hmem)
      exact (Finsupp.le_degree i m).trans (le_of_eq rfl)
    have := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    omega

end R410Work
end SparseRatInterp


namespace SparseRatInterp
namespace R410Work
open MvPolynomial

theorem scalar_iff_log_derivatives_charP {K σ : Type*} [Field K] (ch : ℕ) [CharP K ch]
    (p q : MvPolynomial σ K) (hq : q ≠ 0) (hpd : p.totalDegree < ch) (hqd : q.totalDegree < ch) :
    (∀ i, q * pderiv i p = p * pderiv i q) ↔ ∃ c : K, p = C c * q := by
  constructor
  · intro h
    let : GCDMonoid (MvPolynomial σ K) := UniqueFactorizationMonoid.toGCDMonoid _
    obtain ⟨a,b,ha,hb,hg⟩ := extract_gcd p q
    let t := gcd p q
    have ha' : p = t * a := ha
    have hb' : q = t * b := hb
    have ht : t ≠ 0 := fun hz => hq (by rw [hb']; rw [hz, zero_mul])
    have hbn : b ≠ 0 := fun hz => hq (by rw [hb', hz, mul_zero])
    have hcop : IsRelPrime a b := gcd_isUnit_iff_isRelPrime.mp hg
    have hr (i : σ) : b * pderiv i a = a * pderiv i b := by
      have he := h i
      rw [ha', hb', pderiv_mul, pderiv_mul] at he
      apply mul_left_cancel₀ (mul_ne_zero ht ht)
      linear_combination he
    have hdb (i : σ) : pderiv i b = 0 := by
      by_contra hn
      have hdvd : b ∣ pderiv i b := hcop.symm.dvd_of_dvd_mul_left (by
        rw [← hr i]
        exact dvd_mul_right _ _)
      exact (not_lt_of_ge (totalDegree_le_of_dvd_of_isDomain hdvd hn))
        (totalDegree_pderiv_strict' b i hn)
    have hda (i : σ) : pderiv i a = 0 := by
      have he := hr i
      rw [hdb, mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hbn
    have hadeg : a.totalDegree < ch := by
      by_cases ha0 : a = 0
      · rw [ha0, totalDegree_zero]; exact lt_of_le_of_lt (Nat.zero_le _) hpd
      · have hP0 : p ≠ 0 := by rw [ha']; exact mul_ne_zero ht ha0
        exact (totalDegree_le_of_dvd_of_isDomain ⟨t, by rw [ha', mul_comm]⟩ hP0).trans_lt hpd
    have hbdeg : b.totalDegree < ch :=
      (totalDegree_le_of_dvd_of_isDomain ⟨t, by rw [hb', mul_comm]⟩ hq).trans_lt hqd
    have hac := constant_of_pderiv_zero_charP ch a hadeg hda
    have hbc := constant_of_pderiv_zero_charP ch b hbdeg hdb
    have hbc₀ : b.coeff 0 ≠ 0 := fun hz => hbn (by rw [hbc, hz, map_zero])
    refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
    calc
      p = t * C (a.coeff 0) := ha'.trans (congrArg (t * ·) hac)
      _ = t * C ((a.coeff 0 / b.coeff 0) * b.coeff 0) := by
        rw [div_mul_cancel₀ _ hbc₀]
      _ = C (a.coeff 0 / b.coeff 0) * q := by rw [map_mul, hb', ← hbc]; ring
  · rintro ⟨c, rfl⟩ i
    rw [pderiv_C_mul]
    ring

end R410Work
end SparseRatInterp

open SparseRatInterp MvPolynomial SparseLowFactors.BoundedDeg

theorem solution {F : Type} [Field F] (p : ℕ) [CharP F p] (n s d q : ℕ)
    (hp : paramDelta n s d < p)
    (hq : q.Prime) (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F)
    (hα : Function.Injective α) (hβ : Function.Injective β)
    (b : MvPolynomial (Fin n) F) (hb : b ≠ 0) (hbP : InP s d b)
    (P : MvPolynomial (Fin 4) F) (hP : P.totalDegree ≤ paramDelta n s d) :
    (∀ ζ : Fin 4,
        bind₁ (ksGen n (paramM n s d) q α β) b * pderiv ζ P =
          P * ∑ i : Fin n, bind₁ (ksGen n (paramM n s d) q α β) (pderiv i b) *
            pderiv ζ (ksGen n (paramM n s d) q α β i)) ↔
      ∃ c : F, P = C c * bind₁ (ksGen n (paramM n s d) q α β) b := by
  let G := ksGen n (paramM n s d) q α β
  have hB : bind₁ G b ≠ 0 := hitmap_inP n s d q hq hmq hq2 α β hα b hb hbP
  have hGd : ∀ k, (G k).totalDegree ≤ 3 * paramM n s d + n := fun k =>
    (R410Work.deg_ksGen n _ q hq.pos α β hα hβ k).trans (by have := hq.two_le; omega)
  have hBd : (bind₁ G b).totalDegree < p := by
    refine (R410Work.deg_bind G _ d hGd b hbP.2).trans_lt ?_
    unfold paramDelta at hp
    calc (3 * paramM n s d + n) * (n * d) = (3 * paramM n s d + n) * n * d := by ring
      _ < p := hp
  change (∀ ζ : Fin 4, bind₁ G b * pderiv ζ P =
      P * ∑ i : Fin n, bind₁ G (pderiv i b) * pderiv ζ (G i)) ↔
      ∃ c : F, P = C c * bind₁ G b
  simpa only [pderiv_bind_sum] using
    R410Work.scalar_iff_log_derivatives_charP p P (bind₁ G b) hB (hP.trans_lt hp) hBd
