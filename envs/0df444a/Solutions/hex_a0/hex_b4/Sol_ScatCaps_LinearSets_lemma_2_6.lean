-- Prove2me | solution 1 for ScatCaps.LinearSets.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T16:46:02.373833+00:00
-- url     : https://prove2.me/submissions/4eaf8a4f-f73f-4d55-b231-938953cd539b

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model

namespace ScatCapsAux

open Polynomial in
lemma card_fixed (E : Type*) [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) (hQ : 2 ≤ Q)
    (hdvd : Q - 1 ∣ Fintype.card E - 1) :
    (Finset.univ.filter (fun x : E => x ^ Q = x)).card = Q := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf g = Fintype.card E - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hprim : IsPrimitiveRoot (g : E) (Fintype.card E - 1) := by
    rw [← hord, ← orderOf_units]; exact IsPrimitiveRoot.orderOf _
  have hk : (Fintype.card E - 1) / (Q - 1) ≠ 0 := by
    have : 0 < Fintype.card E - 1 := by
      have := Fintype.one_lt_card (α := E); omega
    exact (Nat.div_pos (Nat.le_of_dvd this hdvd) (by omega)).ne'
  have hprim' := hprim.pow_of_dvd hk (Nat.div_dvd_of_dvd hdvd)
  rw [Nat.div_div_self hdvd (by have := Fintype.one_lt_card (α := E); omega)] at hprim'
  have hc := hprim'.card_nthRootsFinset
  have heq : Finset.univ.filter (fun x : E => x ^ Q = x) =
      insert 0 (nthRootsFinset (Q - 1) (1 : E)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      mem_nthRootsFinset (show 0 < Q - 1 by omega)]
    constructor
    · intro hx
      by_cases h0 : x = 0
      · left; exact h0
      · right
        have : x ^ (Q - 1) * x = 1 * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hx, one_mul]
        exact mul_right_cancel₀ h0 this
    · rintro (rfl | hx)
      · exact zero_pow (by omega)
      · rw [show Q = Q - 1 + 1 by omega, pow_succ, hx, one_mul]
  rw [heq, Finset.card_insert_of_notMem, hc]
  · omega
  · rw [mem_nthRootsFinset (show 0 < Q - 1 by omega)]
    rw [zero_pow (by omega)]; exact zero_ne_one

lemma mem_sub (E : Type*) [Field E] (p h q d : ℕ) [ExpChar E p] (hq : q = p ^ h) (x : E) :
    x ∈ ScatCaps.LinearSets.subfieldOf E p h d ↔ x ^ q ^ d = x := by
  unfold ScatCaps.LinearSets.subfieldOf
  rw [RingHom.mem_eqLocusField, iterateFrobenius_def, hq, ← pow_mul]
  rfl

lemma card_sub (E : Type*) [Field E] [Fintype E] (p h q d m : ℕ) [ExpChar E p] (hq : q = p ^ h)
    (hq2 : 2 ≤ q) (hd : 0 < d) (hdm : d ∣ m) (hcard : Fintype.card E = q ^ m) :
    Nat.card (ScatCaps.LinearSets.subfieldOf E p h d) = q ^ d := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight (mem_sub E p h q d hq)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  apply card_fixed E (q ^ d)
  · calc 2 ≤ q := hq2
      _ ≤ q ^ d := Nat.le_self_pow hd.ne' q
  · rw [hcard]; exact Nat.pow_sub_one_dvd_pow_sub_one q hdm

end ScatCapsAux

namespace ScatCapsAux
open ScatCaps.LinearSets

/-- Trace from `𝔽_{q^m}` to `𝔽_q`, as a function on the ambient field. -/
def tr {E : Type*} [Field E] (q m : ℕ) (w : E) : E := ∑ j ∈ Finset.range m, w ^ q ^ j

lemma frob_add {E : Type*} [Field E] (p h q : ℕ) [ExpChar E p] (hq : q = p ^ h) (k : ℕ)
    (x y : E) : (x + y) ^ q ^ k = x ^ q ^ k + y ^ q ^ k := by
  rw [hq, ← pow_mul]; exact add_pow_expChar_pow x y p (h * k)

lemma tr_add {E : Type*} [Field E] (q m : ℕ) (x y : E) (hadd : ∀ k, (x + y) ^ q ^ k = x ^ q ^ k + y ^ q ^ k) :
    tr q m (x + y) = tr q m x + tr q m y := by
  unfold tr; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hadd j)

lemma tr_frob1 {E : Type*} [Field E] (q m : ℕ) (w : E) (hw : w ^ q ^ m = w) :
    tr q m (w ^ q) = tr q m w := by
  unfold tr
  have e1 := Finset.sum_range_succ (fun j => w ^ q ^ j) m
  have e2 := Finset.sum_range_succ' (fun j => w ^ q ^ j) m
  simp only [pow_zero, pow_one] at e1 e2
  have : ∑ j ∈ Finset.range m, (w ^ q) ^ q ^ j = ∑ j ∈ Finset.range m, w ^ q ^ (j + 1) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← pow_mul, pow_succ, mul_comm]
  rw [this]
  rw [hw] at e1
  linear_combination e2.symm.trans e1

lemma frob_eq {E : Type*} [Field E] (p h q : ℕ) [ExpChar E p] (hq : q = p ^ h) (k : ℕ) (x : E) :
    iterateFrobenius E p (h * k) x = x ^ q ^ k := by
  rw [iterateFrobenius_def, hq, ← pow_mul]

lemma tr_frob {E : Type*} [Field E] (q m : ℕ) (w : E) (hw : w ^ q ^ m = w) (k : ℕ) :
    tr q m (w ^ q ^ k) = tr q m w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (w ^ q ^ k) ^ q ^ m = w ^ q ^ k := by
      rw [← pow_mul, mul_comm, pow_mul, hw]
    rw [pow_succ, pow_mul, tr_frob1 q m _ hk, ih]

lemma tr_zero {E : Type*} [Field E] (q m : ℕ) (hq : q ≠ 0) : tr q m (0 : E) = 0 := by
  unfold tr; exact Finset.sum_eq_zero (fun j _ => zero_pow (pow_ne_zero _ hq))

open Polynomial in
lemma tr_ne {E : Type*} [Field E] [Fintype E] [DecidableEq E] (q m : ℕ) (hq2 : 2 ≤ q) (hm : 0 < m)
    (hcardK : (Finset.univ.filter (fun x : E => x ^ q ^ m = x)).card = q ^ m) :
    ∃ u : E, u ^ q ^ m = u ∧ tr q m u ≠ 0 := by
  by_contra H
  push Not at H
  set P : E[X] := ∑ j ∈ Finset.range m, X ^ q ^ j with hP
  have hc1 : P.coeff 1 = 1 := by
    rw [hP, finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [coeff_X_pow]
      have : 1 ≠ q ^ j := by
        have : q ^ 1 ≤ q ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_one] at this; omega
      simp [this]
    · intro h0; exact absurd (Finset.mem_range.mpr hm) h0
  have hP0 : P ≠ 0 := by intro h0; rw [h0, coeff_zero] at hc1; exact zero_ne_one hc1
  have hdeg : P.natDegree ≤ q ^ (m - 1) := by
    rw [hP]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by simp at hj; omega)
  have hsub : (Finset.univ.filter (fun x : E => x ^ q ^ m = x)).val ⊆ P.roots := by
    intro z hz
    have hz' : z ^ q ^ m = z := by simpa using hz
    rw [mem_roots hP0, IsRoot.def]
    have := H z hz'
    unfold ScatCapsAux.tr at this
    rw [hP, eval_finsetSum]
    simpa using this
  have := card_le_degree_of_subset_roots hsub
  rw [hcardK] at this
  have hlt : q ^ (m - 1) < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- Abstract adjoint argument. -/
lemma dir {E : Type*} [Field E] (K : Subfield E) [Finite K] (t : E → E) (T S : E → E)
    (hT : ∀ x ∈ K, T x ∈ K) (hTsub : ∀ x ∈ K, ∀ y ∈ K, T (x - y) = T x - T y)
    (hid : ∀ x ∈ K, ∀ y ∈ K, t (T x * y) = t (x * S y)) (ht0 : t 0 = 0)
    (hnd : ∀ y ∈ K, y ≠ 0 → ∃ w ∈ K, t (w * y) ≠ 0)
    (hinj : ∀ x ∈ K, T x = 0 → x = 0) : ∀ y ∈ K, S y = 0 → y = 0 := by
  intro y hy hSy
  by_contra hy0
  obtain ⟨w, hw, htw⟩ := hnd y hy hy0
  let g : K → K := fun x => ⟨T x, hT x x.2⟩
  have hg : Function.Injective g := by
    intro x x' hxx
    have : T x = T x' := congrArg Subtype.val hxx
    have h0 : T (x - x') = 0 := by rw [hTsub x x.2 x' x'.2, this, sub_self]
    exact Subtype.ext (sub_eq_zero.mp (hinj _ (sub_mem x.2 x'.2) h0))
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hg) ⟨w, hw⟩
  have hTx : T x = w := congrArg Subtype.val hx
  apply htw
  rw [← hTx, hid x x.2 y hy, hSy, mul_zero, ht0]

end ScatCapsAux

open ScatCaps.LinearSets

theorem solution (E : Type*) [Field E] [Fintype E]
    (p h q n : ℕ) [ExpChar E p] (hs : Section2Setting E p h q n)
    (a : Fin (3 * n) → E) (ha : ∀ i, a i ∈ subfieldOf E p h (3 * n)) :
    {z : E | ∃ x : E, x ∈ subfieldOf E p h (3 * n) ∧ x ≠ 0 ∧
        z = linearized q n a x / x} =
      {z : E | ∃ x : E, x ∈ subfieldOf E p h (3 * n) ∧ x ≠ 0 ∧
        z = adjoint q n a x / x} := by
  classical
  obtain ⟨hp, hh, hq, hn, hcard⟩ := hs
  have hq2 : 2 ≤ q := by
    rw [hq]; calc 2 ≤ p := hp.two_le
      _ ≤ p ^ h := Nat.le_self_pow hh.ne' p
  set K := subfieldOf E p h (3 * n) with hK
  have hmem : ∀ x, x ∈ K ↔ x ^ q ^ (3 * n) = x := ScatCapsAux.mem_sub E p h q (3 * n) hq
  have hfr : ∀ k (x : E), iterateFrobenius E p (h * k) x = x ^ q ^ k :=
    ScatCapsAux.frob_eq p h q hq
  set t : E → E := ScatCapsAux.tr q (3 * n) with ht
  have tsum : ∀ (s : Finset (Fin (3 * n))) (f : Fin (3 * n) → E), t (∑ i ∈ s, f i) = ∑ i ∈ s, t (f i) := by
    intro s f
    simp only [ht, ScatCapsAux.tr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hfr, map_sum]
    exact Finset.sum_congr rfl (fun i _ => hfr j _)
  have tsub : ∀ u v : E, t (u - v) = t u - t v := by
    intro u v
    simp only [ht, ScatCapsAux.tr]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hfr, map_sub, hfr, hfr]
  have t0 : t 0 = 0 := ScatCapsAux.tr_zero q (3 * n) (by omega)
  have tfrob : ∀ w ∈ K, ∀ k, t (w ^ q ^ k) = t w := fun w hw k =>
    ScatCapsAux.tr_frob q (3 * n) w ((hmem w).mp hw) k
  -- maps
  set φ : E → E := linearized q n a with hφ
  set ψ : E → E := adjoint q n a with hψ
  have hφK : ∀ x ∈ K, φ x ∈ K := by
    intro x hx
    exact sum_mem (fun i _ => mul_mem (ha i) (pow_mem hx _))
  have hψK : ∀ x ∈ K, ψ x ∈ K := by
    intro x hx
    exact sum_mem (fun i _ => mul_mem (pow_mem (ha i) _) (pow_mem hx _))
  have hφsub : ∀ x y : E, φ (x - y) = φ x - φ y := by
    intro x y
    simp only [hφ, linearized]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hfr (i : ℕ) (x - y), map_sub, hfr, hfr]; ring
  have hψsub : ∀ x y : E, ψ (x - y) = ψ x - ψ y := by
    intro x y
    simp only [hψ, adjoint]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hfr (3 * n - (i : ℕ)) (x - y), map_sub, hfr, hfr]; ring
  have hadj : ∀ x ∈ K, ∀ y ∈ K, t (φ x * y) = t (x * ψ y) := by
    intro x hx y hy
    simp only [hφ, hψ, linearized, adjoint]
    rw [Finset.sum_mul, Finset.mul_sum, tsum, tsum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hw : a i * x ^ q ^ (i : ℕ) * y ∈ K :=
      mul_mem (mul_mem (ha i) (pow_mem hx _)) hy
    rw [← tfrob _ hw (3 * n - i)]
    congr 1
    have hi : (i : ℕ) < 3 * n := i.2
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hi.le, (hmem x).mp hx]
    ring
  have hnd : ∀ y ∈ K, y ≠ 0 → ∃ w ∈ K, t (w * y) ≠ 0 := by
    intro y hy hy0
    have hck : (Finset.univ.filter (fun x : E => x ^ q ^ (3 * n) = x)).card = q ^ (3 * n) := by
      apply ScatCapsAux.card_fixed E (q ^ (3 * n))
      · calc 2 ≤ q := hq2
          _ ≤ q ^ (3 * n) := Nat.le_self_pow (by omega) q
      · rw [hcard]; exact Nat.pow_sub_one_dvd_pow_sub_one q ⟨2, by omega⟩
    obtain ⟨u, hu, htu⟩ := ScatCapsAux.tr_ne q (3 * n) hq2 (by omega) hck
    refine ⟨u / y, div_mem ((hmem u).mpr hu) hy, ?_⟩
    rwa [div_mul_cancel₀ _ hy0]
  -- the two directions
  have key : ∀ (T S : E → E), (∀ x ∈ K, T x ∈ K) → (∀ x y : E, T (x - y) = T x - T y) →
      (∀ x ∈ K, ∀ y ∈ K, t (T x * y) = t (x * S y)) →
      ∀ z ∈ K, ∀ x ∈ K, x ≠ 0 → S x = z * x → ∃ y ∈ K, y ≠ 0 ∧ T y = z * y := by
    intro T S hTK hTsub hTS z hz x hx hx0 hSx
    by_contra H
    push Not at H
    have := ScatCapsAux.dir K t (fun u => T u - z * u) (fun u => S u - z * u)
      (fun u hu => sub_mem (hTK u hu) (mul_mem hz hu))
      (fun u hu v hv => by rw [hTsub]; ring)
      (fun u hu v hv => by
        rw [show (T u - z * u) * v = T u * v - z * u * v by ring,
          show u * (S v - z * v) = u * S v - z * u * v by ring, tsub, tsub, hTS u hu v hv])
      t0 hnd
      (fun u hu hTu => by
        by_contra hu0; exact H u hu hu0 (sub_eq_zero.mp hTu))
      x hx (by rw [hSx, sub_self])
    exact hx0 this
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hx0, rfl⟩
    have hzK : φ x / x ∈ K := div_mem (hφK x hx) hx
    obtain ⟨y, hy, hy0, hψy⟩ := key ψ φ hψK hψsub
      (fun u hu v hv => by rw [mul_comm, ← hadj v hv u hu, mul_comm])
      (φ x / x) hzK x hx hx0 (by field_simp)
    exact ⟨y, hy, hy0, by show φ x / x = ψ y / y; rw [hψy]; field_simp⟩
  · rintro ⟨x, hx, hx0, rfl⟩
    have hzK : ψ x / x ∈ K := div_mem (hψK x hx) hx
    obtain ⟨y, hy, hy0, hφy⟩ := key φ ψ hφK hφsub hadj (ψ x / x) hzK x hx hx0 (by field_simp)
    exact ⟨y, hy, hy0, by show ψ x / x = φ y / y; rw [hφy]; field_simp⟩
