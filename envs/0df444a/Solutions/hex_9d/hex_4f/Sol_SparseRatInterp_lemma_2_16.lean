-- Prove2me | solution 1 for SparseRatInterp.lemma_2_16
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T13:31:31.518613+00:00
-- url     : https://prove2.me/submissions/b69815ea-1102-4648-8325-663ff11cec37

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

section -- SparseReviveDegree


set_option autoImplicit false

namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

private theorem rename_inP_of_injective {σ τ F : Type*} [Field F] {s d : ℕ}
    {p : MvPolynomial σ F} (hp : InP s d p) {e : σ → τ} (he : Function.Injective e) :
    InP s d (rename e p) := by
  classical
  constructor
  · change (rename e p).support.card ≤ s
    rw [support_rename_of_injective he]
    exact Finset.card_image_le.trans hp.1
  · intro j
    by_cases hj : j ∈ (rename e p).vars
    · obtain ⟨i, _, rfl⟩ := mem_vars_rename e p hj
      rw [degreeOf_rename_of_injective he]
      exact hp.2 i
    · have hj' : (rename e p).degreeOf j = 0 :=
        not_ne_iff.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hj)
      rw [hj']
      exact Nat.zero_le _

private theorem splitCoeff_inP {σ F : Type*} [Field F] {s d : ℕ}
    {p : MvPolynomial (Option σ) F} (hp : InP s d p) (j : ℕ) :
    InP s d ((optionEquivLeft F σ p).coeff j) := by
  classical
  constructor
  · change ((optionEquivLeft F σ p).coeff j).support.card ≤ s
    apply le_trans ?_ hp.1
    apply Finset.card_le_card_of_injOn (fun m : σ →₀ ℕ => m.optionElim j)
    · intro m hm
      exact (mem_support_coeff_optionEquivLeft F).mp hm
    · intro a _ b _ hab
      simpa only [Finsupp.some_optionElim] using congrArg Finsupp.some hab
  · intro i
    rw [degreeOf_le_iff]
    intro m hm
    have hmem : m.optionElim j ∈ p.support := (mem_support_coeff_optionEquivLeft F).mp hm
    simpa only [Finsupp.optionElim_apply_some] using
      (monomial_le_degreeOf (some i) hmem).trans (hp.2 (some i))

private noncomputable def splitAt {F : Type} [Field F] {n : ℕ} (i : Fin n) :
    MvPolynomial (Fin n) F →ₐ[F] Polynomial (MvPolynomial {k : Fin n // k ≠ i} F) :=
  (optionEquivLeft F _).toAlgHom.comp (rename (Equiv.optionSubtypeNe i).symm)

private theorem splitAt_natDegree {F : Type} [Field F] {n : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) F) :
    (splitAt i p).natDegree = p.degreeOf i :=
  (degreeOf_eq_natDegree i p).symm

private theorem revGen_eq_map_splitAt {F : Type} [Field F] {n m q : ℕ}
    (α : Fin m → F) (β : Fin n → F) (i : Fin n)
    (p : MvPolynomial (Fin n) F) :
    aeval (revGen n m q α β i) p =
      Polynomial.map (bind₁ (fun k : {k : Fin n // k ≠ i} => ksGen n m q α β k.val)).toRingHom
        (splitAt i p) := by
  change aeval (revGen n m q α β i) p =
    ((Polynomial.mapAlgHom (bind₁ (fun k : {k : Fin n // k ≠ i} =>
      ksGen n m q α β k.val))).comp (splitAt i)) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  by_cases hk : k = i
  · subst k
    simp [splitAt, revGen]
  · simp [splitAt, revGen, hk, Equiv.optionSubtypeNe_symm_of_ne hk]

private theorem revGen_natDegree_le {F : Type} [Field F] {n m q : ℕ}
    (α : Fin m → F) (β : Fin n → F) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    (aeval (revGen n m q α β i) p).natDegree ≤ p.degreeOf i := by
  rw [revGen_eq_map_splitAt, ← splitAt_natDegree i p]
  exact Polynomial.natDegree_map_le

private theorem revGen_natDegree_eq_for_inP {F : Type} [Field F] (n s d q : ℕ)
    (α : Fin (ksM n s d) → F) (β : Fin n → F)
    (hit : ∀ g : MvPolynomial (Fin n) F, g ≠ 0 → InP s d g →
      bind₁ (ksGen n (ksM n s d) q α β) g ≠ 0)
    (i : Fin n) (p : MvPolynomial (Fin n) F) (hp : p ≠ 0) (hP : InP s d p) :
    (aeval (revGen n (ksM n s d) q α β i) p).natDegree = p.degreeOf i ∧
    aeval (revGen n (ksM n s d) q α β i) p ≠ 0 := by
  let e : {k : Fin n // k ≠ i} → Fin n := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  have hsplit : splitAt i p ≠ 0 := by
    intro h
    apply hp
    unfold splitAt at h
    apply rename_injective _ (Equiv.injective (Equiv.optionSubtypeNe i).symm)
    apply (optionEquivLeft F _).injective
    simpa using h
  have hcoeff : (splitAt i p).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsplit
  have hcoeffP : InP s d (splitAt i p).leadingCoeff := by
    apply splitCoeff_inP
    exact rename_inP_of_injective hP (Equiv.injective (Equiv.optionSubtypeNe i).symm)
  have hlead : bind₁ (fun k : {k : Fin n // k ≠ i} => ksGen n (ksM n s d) q α β k.val)
      (splitAt i p).leadingCoeff ≠ 0 := by
    have hrename : rename e (splitAt i p).leadingCoeff ≠ 0 := by
      intro h
      apply hcoeff
      apply rename_injective _ he
      simpa using h
    simpa only [bind₁_rename, Function.comp_def, e] using
      hit _ hrename (rename_inP_of_injective hcoeffP he)
  rw [revGen_eq_map_splitAt]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlead, splitAt_natDegree]
  · intro h
    apply hlead
    have hc := congrArg (fun r : Polynomial (MvPolynomial (Fin 4) F) =>
      r.coeff (splitAt i p).natDegree) h
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact hc

/-- The revived substitution preserves individual degrees of factors whenever the KS
substitution hits all nonzero polynomials in the ambient sparse class. -/
theorem revGen_degree_clauses_of_hit {F : Type} [Field F] (n s d q : ℕ)
    (α : Fin (ksM n s d) → F) (β : Fin n → F)
    (hit : ∀ g : MvPolynomial (Fin n) F, g ≠ 0 → InP s d g →
      bind₁ (ksGen n (ksM n s d) q α β) g ≠ 0)
    (f : MvPolynomial (Fin n) F) (hf : InPF s d f) :
    (∀ i : Fin n,
      (MvPolynomial.aeval (revGen n (ksM n s d) q α β i) f).natDegree = f.degreeOf i) ∧
    (∀ i : Fin n,
      (i ∉ f.vars → ∃ c : MvPolynomial (Fin 4) F,
          MvPolynomial.aeval (revGen n (ksM n s d) q α β i) f = Polynomial.C c) ∧
      (i ∈ f.vars →
          1 ≤ (MvPolynomial.aeval (revGen n (ksM n s d) q α β i) f).natDegree)) := by
  have hdegree : ∀ i : Fin n, (aeval (revGen n (ksM n s d) q α β i) f).natDegree =
      f.degreeOf i := by
    intro i
    obtain ⟨g, hg, hP, r, rfl⟩ := hf
    let A : MvPolynomial (Fin n) F →ₐ[F] Polynomial (MvPolynomial (Fin 4) F) :=
      aeval (revGen n (ksM n s d) q α β i)
    obtain ⟨heq, hne⟩ := revGen_natDegree_eq_for_inP n s d q α β hit i (f * r) hg hP
    change (A (f * r)).natDegree = (f * r).degreeOf i at heq
    change A (f * r) ≠ 0 at hne
    rw [map_mul] at heq hne
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
      degreeOf_mul_eq (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)] at heq
    have hf_le := revGen_natDegree_le (q := q) α β i f
    have hr_le := revGen_natDegree_le (q := q) α β i r
    change (A f).natDegree ≤ f.degreeOf i at hf_le
    change (A r).natDegree ≤ r.degreeOf i at hr_le
    change (A f).natDegree = f.degreeOf i
    omega
  refine ⟨hdegree, fun i => ⟨?_, ?_⟩⟩
  · intro hi
    have h0 : f.degreeOf i = 0 :=
      not_ne_iff.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hi)
    exact ⟨_, Polynomial.eq_C_of_natDegree_eq_zero ((hdegree i).trans h0)⟩
  · intro hi
    rw [hdegree]
    exact Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)

#print axioms revGen_degree_clauses_of_hit

end SparseRatInterp

end

section -- SparseLemma216


namespace SparseRatInterp

open MvPolynomial

theorem lemma216_checked {F : Type} [Field F] (n s d q : ℕ)
    (hq : q.Prime) (hmq : ksM n s d ≤ q) (hq2 : q ≤ 2 * ksM n s d)
    (α : Fin (ksM n s d) → F) (β γ : Fin n → F)
    (hα : Function.Injective α) (f : MvPolynomial (Fin n) F) (hf : InPF s d f) :
    bind₁ (gen n (ksM n s d) q α β γ) f ≠ 0 ∧
    (∀ i : Fin n,
      (MvPolynomial.aeval (revGen n (ksM n s d) q α β i) f).natDegree = f.degreeOf i) ∧
    (∀ i : Fin n,
      (i ∉ f.vars → ∃ c : MvPolynomial (Fin 4) F,
          MvPolynomial.aeval (revGen n (ksM n s d) q α β i) f = Polynomial.C c) ∧
      (i ∈ f.vars →
          1 ≤ (MvPolynomial.aeval (revGen n (ksM n s d) q α β i) f).natDegree)) := by
  have hqpos := hq.pos
  have hm : 0 < ksM n s d := by omega
  let hit := ks_hit n s d q hq hm hmq α β hα
  refine ⟨?_, revGen_degree_clauses_of_hit n s d q α β hit f hf⟩
  obtain ⟨g, hg, hp, p, hprod⟩ := hf
  have H := bind_gen_ne_zero_of_bind_ksGen_ne_zero n (ksM n s d) q α β γ g (hit g hg hp)
  intro hz
  apply H
  rw [hprod, map_mul, hz, zero_mul]

end SparseRatInterp

#print axioms SparseRatInterp.lemma216_checked

end

namespace SparseRatInterp

theorem _root_.solution {F : Type} [Field F] (n s d q : ℕ)
    (hq : q.Prime) (hmq : ksM n s d ≤ q) (hq2 : q ≤ 2 * ksM n s d)
    (α : Fin (ksM n s d) → F) (β γ : Fin n → F)
    (hα : Function.Injective α) (hβ : Function.Injective β) (hγ : Function.Injective γ)
    (f : MvPolynomial (Fin n) F) (hf : InPF s d f) :
    bind₁ (gen n (ksM n s d) q α β γ) f ≠ 0 ∧
    (∀ i : Fin n,
      (MvPolynomial.aeval (revGen n (ksM n s d) q α β i) f).natDegree = f.degreeOf i) ∧
    (∀ i : Fin n,
      (i ∉ f.vars → ∃ c : MvPolynomial (Fin 4) F,
          MvPolynomial.aeval (revGen n (ksM n s d) q α β i) f = Polynomial.C c) ∧
      (i ∈ f.vars →
          1 ≤ (MvPolynomial.aeval (revGen n (ksM n s d) q α β i) f).natDegree)) := lemma216_checked n s d q hq hmq hq2 α β γ hα f hf

end SparseRatInterp
