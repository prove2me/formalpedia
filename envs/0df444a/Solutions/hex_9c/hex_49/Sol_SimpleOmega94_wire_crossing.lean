-- Prove2me | solution 1 for SimpleOmega94.wire_crossing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:33:56.880677+00:00
-- url     : https://prove2.me/submissions/abcc9ecd-6239-43fd-8403-4329cb31ceaa

import Theorems.hex_17.hex_b2.Thm_SimpleOmega94_lambda_dim_growth
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Vandermonde

set_option autoImplicit false

open scoped BigOperators

noncomputable section

open scoped Classical Matrix

namespace SimpleOmega94.WireCrossing

/-! ## Section 1: Fermionic Fock Space and CAR Operators -/

/-- Doubled energy `2 h(T) = ∑ i ∈ T, (2i + 1)`. -/
def deg2 (T : Finset ℕ) : ℕ :=
  ∑ i ∈ T, (2 * i + 1)

/-- Fermionic sign `(-1)^{|{x ∈ T : x < k}|}`. -/
def fockSign (k : ℕ) (T : Finset ℕ) : ℤ :=
  (-1 : ℤ) ^ (T.filter (· < k)).card

lemma fockSign_sq (k : ℕ) (T : Finset ℕ) : fockSign k T * fockSign k T = 1 := by
  unfold fockSign
  rw [← mul_pow]
  simp

lemma filter_lt_erase_of_lt {α : Type*} [LinearOrder α] {j k : α} {T : Finset α}
    (hj : j ∈ T) (hjk : j < k) :
    ((T.erase j).filter (· < k)).card + 1 = (T.filter (· < k)).card := by
  have hmem : j ∈ T.filter (· < k) := Finset.mem_filter.mpr ⟨hj, hjk⟩
  have heq : (T.erase j).filter (· < k) = (T.filter (· < k)).erase j := by
    ext x; simp [and_assoc]
  rw [heq, Finset.card_erase_add_one hmem]

lemma filter_lt_erase_of_le {α : Type*} [LinearOrder α] {j k : α} {T : Finset α}
    (hkj : k ≤ j) :
    (T.erase j).filter (· < k) = T.filter (· < k) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hxk⟩; exact ⟨hx, hxk⟩
  · rintro ⟨hx, hxk⟩; exact ⟨⟨ne_of_lt (lt_of_lt_of_le hxk hkj), hx⟩, hxk⟩

lemma filter_lt_insert_of_lt {α : Type*} [LinearOrder α] {j k : α} {T : Finset α}
    (hj : j ∉ T) (hjk : j < k) :
    ((insert j T).filter (· < k)).card = (T.filter (· < k)).card + 1 := by
  have heq : (insert j T).filter (· < k) = insert j (T.filter (· < k)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxk⟩
      · left; rfl
      · right; exact ⟨hx, hxk⟩
    · rintro (rfl | ⟨hx, hxk⟩)
      · exact ⟨Or.inl rfl, hjk⟩
      · exact ⟨Or.inr hx, hxk⟩
  rw [heq, Finset.card_insert_of_notMem (by simp [hj])]

lemma filter_lt_insert_of_le {α : Type*} [LinearOrder α] {j k : α} {T : Finset α}
    (hkj : k ≤ j) :
    (insert j T).filter (· < k) = T.filter (· < k) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hxk⟩
    · exact absurd (lt_of_lt_of_le hxk hkj) (lt_irrefl _)
    · exact ⟨hx, hxk⟩
  · rintro ⟨hx, hxk⟩
    exact ⟨Or.inr hx, hxk⟩

/-- Standard basis vector `e_T` in `Finset ℕ → S`. -/
def basisVec (S : Type*) [CommRing S] (T : Finset ℕ) : Finset ℕ → S :=
  fun U => if U = T then 1 else 0

/-- Left-wedging (creation) operator `c_k` on `Finset ℕ → S`. -/
def cOp (S : Type*) [CommRing S] (k : ℕ) : Module.End S (Finset ℕ → S) where
  toFun v T := if k ∈ T then (fockSign k T : S) * v (T.erase k) else 0
  map_add' u v := by
    funext T; simp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' r v := by
    funext T; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Contraction (annihilation) operator `a_k` on `Finset ℕ → S`. -/
def aOp (S : Type*) [CommRing S] (k : ℕ) : Module.End S (Finset ℕ → S) where
  toFun v T := if k ∉ T then (fockSign k T : S) * v (insert k T) else 0
  map_add' u v := by
    funext T; simp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' r v := by
    funext T; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma cOp_apply (S : Type*) [CommRing S] (k : ℕ) (v : Finset ℕ → S) (T : Finset ℕ) :
    cOp S k v T = if k ∈ T then (fockSign k T : S) * v (T.erase k) else 0 := rfl

lemma aOp_apply (S : Type*) [CommRing S] (k : ℕ) (v : Finset ℕ → S) (T : Finset ℕ) :
    aOp S k v T = if k ∉ T then (fockSign k T : S) * v (insert k T) else 0 := rfl

lemma cOp_anticomm (S : Type*) [CommRing S] (j k : ℕ) :
    cOp S j * cOp S k + cOp S k * cOp S j = 0 := by
  ext v T
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, Pi.add_apply,
    Pi.zero_apply, cOp_apply]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj : j ∈ T <;> simp [hj]
  · by_cases hj : j ∈ T
    · by_cases hk : k ∈ T
      · have hkj : k ∈ T.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, hk⟩
        have hjk' : j ∈ T.erase k := Finset.mem_erase.mpr ⟨hjk, hj⟩
        simp only [hj, hk, hkj, hjk', ↓reduceIte]
        rw [Finset.erase_right_comm]
        have hsign : fockSign j T * fockSign k (T.erase j) +
            fockSign k T * fockSign j (T.erase k) = 0 := by
          unfold fockSign
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · rw [filter_lt_erase_of_le (le_of_lt hlt)]
            rw [← filter_lt_erase_of_lt hj hlt, pow_succ]
            ring
          · rw [filter_lt_erase_of_le (le_of_lt hgt)]
            rw [← filter_lt_erase_of_lt hk hgt, pow_succ]
            ring
        have hcast : ((fockSign j T : S) * (fockSign k (T.erase j) : S) +
            (fockSign k T : S) * (fockSign j (T.erase k) : S)) = 0 := by
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_zero] using congrArg (Int.cast : ℤ → S) hsign
        calc (fockSign j T : S) * ((fockSign k (T.erase j) : S) * v ((T.erase k).erase j)) +
            (fockSign k T : S) * ((fockSign j (T.erase k) : S) * v ((T.erase k).erase j))
            = ((fockSign j T : S) * (fockSign k (T.erase j) : S) +
               (fockSign k T : S) * (fockSign j (T.erase k) : S)) * v ((T.erase k).erase j) := by
              ring
          _ = 0 := by rw [hcast, zero_mul]
      · have hkj : k ∉ T.erase j := fun h => hk (Finset.mem_of_mem_erase h)
        simp [hj, hk, hkj]
    · have hjk' : j ∉ T.erase k := fun h => hj (Finset.mem_of_mem_erase h)
      simp [hj, hjk']

lemma aOp_anticomm (S : Type*) [CommRing S] (j k : ℕ) :
    aOp S j * aOp S k + aOp S k * aOp S j = 0 := by
  ext v T
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, Pi.add_apply,
    Pi.zero_apply, aOp_apply]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj : j ∈ T <;> simp [hj]
  · by_cases hj : j ∉ T
    · by_cases hk : k ∉ T
      · have hkj : k ∉ insert j T := by simp [Ne.symm hjk, hk]
        have hjk' : j ∉ insert k T := by simp [hjk, hj]
        simp only [hj, hk, hkj, hjk']
        rw [Finset.insert_comm k j T]
        have hsign : fockSign j T * fockSign k (insert j T) +
            fockSign k T * fockSign j (insert k T) = 0 := by
          unfold fockSign
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · rw [filter_lt_insert_of_le (le_of_lt hlt), filter_lt_insert_of_lt hj hlt, pow_succ]
            ring
          · rw [filter_lt_insert_of_le (le_of_lt hgt), filter_lt_insert_of_lt hk hgt, pow_succ]
            ring
        have hcast : ((fockSign j T : S) * (fockSign k (insert j T) : S) +
            (fockSign k T : S) * (fockSign j (insert k T) : S)) = 0 := by
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_zero] using congrArg (Int.cast : ℤ → S) hsign
        calc (fockSign j T : S) * ((fockSign k (insert j T) : S) * v (insert j (insert k T))) +
            (fockSign k T : S) * ((fockSign j (insert k T) : S) * v (insert j (insert k T)))
            = ((fockSign j T : S) * (fockSign k (insert j T) : S) +
               (fockSign k T : S) * (fockSign j (insert k T) : S)) * v (insert j (insert k T)) := by
              ring
          _ = 0 := by rw [hcast, zero_mul]
      · push Not at hk
        have hkj : k ∈ insert j T := Finset.mem_insert_of_mem hk
        simp [hj, hk, hkj]
    · push Not at hj
      have hjk' : j ∈ insert k T := Finset.mem_insert_of_mem hj
      simp [hj, hjk']

lemma aOp_cOp_anticomm (S : Type*) [CommRing S] (j k : ℕ) :
    aOp S j * cOp S k + cOp S k * aOp S j = if j = k then 1 else 0 := by
  ext v T
  simp only [LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply, aOp_apply, cOp_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Module.End.one_apply]
    by_cases hj : j ∈ T
    · have hj' : j ∉ T.erase j := Finset.notMem_erase j T
      simp only [hj, not_true_eq_false, ↓reduceIte, zero_add, hj', not_false_eq_true,
        Finset.insert_erase hj]
      have hf : fockSign j (T.erase j) = fockSign j T := by
        unfold fockSign; rw [filter_lt_erase_of_le (le_refl j)]
      rw [hf, ← mul_assoc]
      have hsq : (fockSign j T : S) * (fockSign j T : S) = 1 := by
        simpa only [Int.cast_mul, Int.cast_one] using congrArg (Int.cast : ℤ → S) (fockSign_sq j T)
      rw [hsq, one_mul]
    · have hj' : j ∈ insert j T := Finset.mem_insert_self j T
      simp only [hj, not_false_eq_true, ↓reduceIte, hj', Finset.erase_insert hj, add_zero]
      have hf : fockSign j (insert j T) = fockSign j T := by
        unfold fockSign; rw [filter_lt_insert_of_le (le_refl j)]
      rw [hf, ← mul_assoc]
      have hsq : (fockSign j T : S) * (fockSign j T : S) = 1 := by
        simpa only [Int.cast_mul, Int.cast_one] using congrArg (Int.cast : ℤ → S) (fockSign_sq j T)
      rw [hsq, one_mul]
  · simp only [hjk, ↓reduceIte, LinearMap.zero_apply, Pi.zero_apply]
    by_cases hj : j ∉ T
    · by_cases hk : k ∈ T
      · have hk' : k ∈ insert j T := Finset.mem_insert_of_mem hk
        have hj' : j ∉ T.erase k := fun h => hj (Finset.mem_of_mem_erase h)
        simp only [hj, hk, hk', hj', ↓reduceIte]
        have hset : (insert j T).erase k = insert j (T.erase k) :=
          Finset.erase_insert_of_ne hjk
        rw [hset]
        have hsign : fockSign j T * fockSign k (insert j T) +
            fockSign k T * fockSign j (T.erase k) = 0 := by
          unfold fockSign
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · rw [filter_lt_insert_of_lt hj hlt, filter_lt_erase_of_le (le_of_lt hlt), pow_succ]
            ring
          · rw [filter_lt_insert_of_le (le_of_lt hgt), ← filter_lt_erase_of_lt hk hgt, pow_succ]
            ring
        have hcast : ((fockSign j T : S) * (fockSign k (insert j T) : S) +
            (fockSign k T : S) * (fockSign j (T.erase k) : S)) = 0 := by
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_zero] using congrArg (Int.cast : ℤ → S) hsign
        calc (fockSign j T : S) * ((fockSign k (insert j T) : S) * v (insert j (T.erase k))) +
            (fockSign k T : S) * ((fockSign j (T.erase k) : S) * v (insert j (T.erase k)))
            = ((fockSign j T : S) * (fockSign k (insert j T) : S) +
               (fockSign k T : S) * (fockSign j (T.erase k) : S)) * v (insert j (T.erase k)) := by
              ring
          _ = 0 := by rw [hcast, zero_mul]
      · have hk' : k ∉ insert j T := by simp [Ne.symm hjk, hk]
        simp [hj, hk, hk']
    · push Not at hj
      by_cases hk : k ∈ T
      · have hj' : j ∈ T.erase k := Finset.mem_erase.mpr ⟨hjk, hj⟩
        simp [hj, hk, hj']
      · simp [hj, hk]

/-! ## Section 2: Shuffle Signs, Ordered Products, and Algebraic Fermionic Wick Theorem -/

lemma mul_neg_one_pow {R : Type*} [Ring R] (r : R) (n : ℕ) :
    r * (-1 : R) ^ n = (-1 : R) ^ n * r :=
  ((Commute.neg_one_left r).pow_left n).symm.eq

lemma mul_intCast_comm {R : Type*} [Ring R] (r : R) (z : ℤ) :
    r * (z : R) = (z : R) * r :=
  (Int.cast_commute z r).symm.eq

/-- Number of inversions `(a, b) ∈ A × B` with `b < a`. -/
def invCount {m : ℕ} (A B : Finset (Fin m)) : ℕ :=
  ((A ×ˢ B).filter (fun p => p.2 < p.1)).card

/-- Shuffle sign `(-1)^{invCount A B}`. -/
def shuffleSign {m : ℕ} (A B : Finset (Fin m)) : ℤ :=
  (-1 : ℤ) ^ invCount A B

lemma invCount_empty_left {m : ℕ} (B : Finset (Fin m)) : invCount ∅ B = 0 := by
  simp [invCount]

lemma invCount_empty_right {m : ℕ} (A : Finset (Fin m)) : invCount A ∅ = 0 := by
  simp [invCount]

lemma shuffleSign_empty_left {m : ℕ} (B : Finset (Fin m)) : shuffleSign ∅ B = 1 := by
  simp [shuffleSign, invCount_empty_left]

lemma shuffleSign_empty_right {m : ℕ} (A : Finset (Fin m)) : shuffleSign A ∅ = 1 := by
  simp [shuffleSign, invCount_empty_right]

lemma invCount_union_left {m : ℕ} {A B C : Finset (Fin m)} (h : Disjoint A B) :
    invCount (A ∪ B) C = invCount A C + invCount B C := by
  unfold invCount
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
  exact Finset.disjoint_left.mp h hp1.1.1 hp2.1.1

lemma invCount_union_right {m : ℕ} {A B C : Finset (Fin m)} (h : Disjoint B C) :
    invCount A (B ∪ C) = invCount A B + invCount A C := by
  unfold invCount
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
  exact Finset.disjoint_left.mp h hp1.1.2 hp2.1.2

lemma invCount_singleton_left {m : ℕ} (a : Fin m) (B : Finset (Fin m)) :
    invCount {a} B = (B.filter (· < a)).card := by
  unfold invCount
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
    exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) h
  · intro b hb
    simp only [Finset.mem_filter] at hb
    exact ⟨(a, b), by simp [hb.1, hb.2], rfl⟩

lemma invCount_singleton_right {m : ℕ} (A : Finset (Fin m)) (b : Fin m) :
    invCount A {b} = (A.filter (b < ·)).card := by
  unfold invCount
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
    exact ⟨hp.1.1, hp.1.2 ▸ hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext h (hp₁.1.2.trans hp₂.1.2.symm)
  · intro a ha
    simp only [Finset.mem_filter] at ha
    exact ⟨(a, b), by simp [ha.1, ha.2], rfl⟩

lemma invCount_swap_add {m : ℕ} {A B : Finset (Fin m)} (h : Disjoint A B) :
    invCount A B + invCount B A = A.card * B.card := by
  unfold invCount
  have hba : ((B ×ˢ A).filter (fun p => p.2 < p.1)).card =
      ((A ×ˢ B).filter (fun p => p.1 < p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), by simp [hq.1.1, hq.1.2, hq.2], rfl⟩
  rw [hba, ← Finset.card_union_of_disjoint]
  · have hunion : ((A ×ˢ B).filter (fun p => p.2 < p.1)) ∪
        ((A ×ˢ B).filter (fun p => p.1 < p.2)) = A ×ˢ B := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        have hne : p.1 ≠ p.2 := fun heq => Finset.disjoint_left.mp h hp.1 (heq ▸ hp.2)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right; exact ⟨hp, hlt⟩
        · left; exact ⟨hp, hgt⟩
    rw [hunion, Finset.card_product]
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2

lemma shuffleSign_swap {m : ℕ} {A B : Finset (Fin m)} (h : Disjoint A B) :
    shuffleSign B A = (-1 : ℤ) ^ (A.card * B.card) * shuffleSign A B := by
  unfold shuffleSign
  rw [← invCount_swap_add h, pow_add]
  have hsq : (-1 : ℤ) ^ invCount A B * (-1 : ℤ) ^ invCount A B = 1 := by
    rw [← mul_pow]; simp
  calc (-1 : ℤ) ^ invCount B A
      = (-1 : ℤ) ^ invCount B A * ((-1 : ℤ) ^ invCount A B * (-1 : ℤ) ^ invCount A B) := by
        rw [hsq, mul_one]
    _ = (-1 : ℤ) ^ invCount A B * (-1 : ℤ) ^ invCount B A * (-1 : ℤ) ^ invCount A B := by ring

lemma shuffleSign_assoc {m : ℕ} {A B C : Finset (Fin m)}
    (hAB : Disjoint A B) (hBC : Disjoint B C) :
    shuffleSign A (B ∪ C) * shuffleSign B C = shuffleSign (A ∪ B) C * shuffleSign A B := by
  unfold shuffleSign
  rw [← pow_add, ← pow_add, invCount_union_right hBC, invCount_union_left hAB]
  congr 1; omega

/-- Ordered product `∏_{r ∈ A} f r` in increasing order of `Fin m`. -/
def orderedProd {R : Type*} [Monoid R] {m : ℕ} (f : Fin m → R) (A : Finset (Fin m)) : R :=
  ((A.sort (· ≤ ·)).map f).prod

lemma orderedProd_empty {R : Type*} [Monoid R] {m : ℕ} (f : Fin m → R) :
    orderedProd f ∅ = 1 := by
  simp [orderedProd]

lemma sort_insert_of_lt {m : ℕ} {a : Fin m} {A : Finset (Fin m)}
    (h : ∀ x ∈ A, a < x) :
    (insert a A).sort (· ≤ ·) = a :: A.sort (· ≤ ·) := by
  have ha : a ∉ A := fun ha => lt_irrefl a (h a ha)
  have hperm : ((insert a A).sort (· ≤ ·)).Perm (a :: A.sort (· ≤ ·)) :=
    (Finset.sort_perm_toList _ _).trans
      ((Finset.toList_insert ha).trans (List.Perm.cons a (Finset.sort_perm_toList _ _).symm))
  have hpw2 : (a :: A.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_cons]
    refine ⟨?_, Finset.pairwise_sort _ _⟩
    intro x hx
    rw [Finset.mem_sort] at hx
    exact le_of_lt (h x hx)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) hpw2

lemma sort_insert_of_gt {m : ℕ} {a : Fin m} {A : Finset (Fin m)}
    (h : ∀ x ∈ A, x < a) :
    (insert a A).sort (· ≤ ·) = A.sort (· ≤ ·) ++ [a] := by
  have ha : a ∉ A := fun ha => lt_irrefl a (h a ha)
  have hperm : ((insert a A).sort (· ≤ ·)).Perm (A.sort (· ≤ ·) ++ [a]) :=
    (Finset.sort_perm_toList _ _).trans
      ((Finset.toList_insert ha).trans
        (((List.Perm.cons a (Finset.sort_perm_toList _ _).symm).trans
          (List.perm_append_singleton a _).symm)))
  have hpw2 : (A.sort (· ≤ ·) ++ [a]).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [Finset.mem_sort] at hx
    rw [List.mem_singleton] at hy
    subst hy
    exact le_of_lt (h x hx)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) hpw2

lemma orderedProd_insert_of_lt {R : Type*} [Monoid R] {m : ℕ} (f : Fin m → R)
    {a : Fin m} {A : Finset (Fin m)} (h : ∀ x ∈ A, a < x) :
    orderedProd f (insert a A) = f a * orderedProd f A := by
  simp [orderedProd, sort_insert_of_lt h]

lemma orderedProd_insert_of_gt {R : Type*} [Monoid R] {m : ℕ} (f : Fin m → R)
    {a : Fin m} {A : Finset (Fin m)} (h : ∀ x ∈ A, x < a) :
    orderedProd f (insert a A) = orderedProd f A * f a := by
  simp [orderedProd, sort_insert_of_gt h]

lemma orderedProd_singleton {R : Type*} [Monoid R] {m : ℕ} (f : Fin m → R) (a : Fin m) :
    orderedProd f {a} = f a := by
  have := orderedProd_insert_of_lt f (a := a) (A := ∅) (by simp)
  simpa [orderedProd_empty] using this

/-- Moving an element `x` past an ordered product of elements that all anticommute with `x`. -/
lemma mul_orderedProd_anticomm {R : Type*} [Ring R] {m : ℕ} (x : R) (f : Fin m → R)
    (A : Finset (Fin m)) (hanti : ∀ i ∈ A, x * f i = -(f i * x)) :
    x * orderedProd f A = (-1 : R) ^ A.card * (orderedProd f A * x) := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hne : A.Nonempty
    · let a := A.min' hne
      have ha : a ∈ A := Finset.min'_mem A hne
      have hlt : ∀ b ∈ A.erase a, a < b := fun b hb => by
        have hb' := Finset.mem_erase.mp hb
        exact lt_of_le_of_ne (Finset.min'_le A b hb'.2) (Ne.symm hb'.1)
      have hA : A = insert a (A.erase a) := (Finset.insert_erase ha).symm
      have hsub : A.erase a ⊂ A := Finset.erase_ssubset ha
      have hcard : A.card = (A.erase a).card + 1 := (Finset.card_erase_add_one ha).symm
      rw [hA, orderedProd_insert_of_lt f hlt, ← mul_assoc, hanti a ha, neg_mul, mul_assoc]
      rw [ih (A.erase a) hsub (fun i hi => hanti i (Finset.mem_of_mem_erase hi))]
      rw [← hA, hcard, pow_succ, ← mul_assoc (f a), mul_neg_one_pow]
      simp [mul_assoc]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [orderedProd_empty]

/-- Moving a single factor `f a` into an ordered product of pairwise anticommuting factors. -/
lemma mul_orderedProd_insert {R : Type*} [Ring R] {m : ℕ} (f : Fin m → R)
    (hanti : ∀ i j, i ≠ j → f i * f j = -(f j * f i))
    {a : Fin m} {B : Finset (Fin m)} (ha : a ∉ B) :
    f a * orderedProd f B = (shuffleSign {a} B : R) * orderedProd f (insert a B) := by
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases hne : B.Nonempty
    · let b := B.min' hne
      have hb : b ∈ B := Finset.min'_mem B hne
      have hlt : ∀ x ∈ B.erase b, b < x := fun x hx => by
        have hx' := Finset.mem_erase.mp hx
        exact lt_of_le_of_ne (Finset.min'_le B x hx'.2) (Ne.symm hx'.1)
      have hB : B = insert b (B.erase b) := (Finset.insert_erase hb).symm
      have hne_ab : a ≠ b := fun h => ha (h ▸ hb)
      rcases lt_or_gt_of_ne hne_ab with hab | hba
      · have hlt_all : ∀ x ∈ B, a < x := fun x hx => lt_of_lt_of_le hab (Finset.min'_le B x hx)
        rw [orderedProd_insert_of_lt f hlt_all]
        have hinv : invCount {a} B = 0 := by
          rw [invCount_singleton_left, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx; exact not_lt.mpr (le_of_lt (hlt_all x hx))
        simp [shuffleSign, hinv]
      · have ha' : a ∉ B.erase b := fun h => ha (Finset.mem_of_mem_erase h)
        have hsub : B.erase b ⊂ B := Finset.erase_ssubset hb
        have hlt_ins : ∀ x ∈ insert a (B.erase b), b < x := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hba
          · exact hlt x hx'
        have hins : insert a B = insert b (insert a (B.erase b)) := by
          conv_lhs => rw [hB]
          exact Finset.insert_comm a b (B.erase b)
        conv_lhs => rw [hB, orderedProd_insert_of_lt f hlt]
        rw [← mul_assoc, hanti a b hne_ab, neg_mul, mul_assoc, ih (B.erase b) hsub ha']
        rw [hins, orderedProd_insert_of_lt f hlt_ins]
        have hinv : invCount {a} B = invCount {a} (B.erase b) + 1 := by
          rw [invCount_singleton_left, invCount_singleton_left]
          exact (filter_lt_erase_of_lt hb hba).symm
        unfold shuffleSign
        rw [hinv, pow_succ]
        simp only [Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_pow]
        rw [← mul_assoc, mul_neg_one_pow, mul_assoc]
        simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [orderedProd_empty, orderedProd_singleton, shuffleSign_empty_right]

/-- Determinant of the `U × V` submatrix of `M` (or `0` if `U.card ≠ V.card`). -/
def subDet {S : Type*} [CommRing S] {m : ℕ} (M : Fin m → Fin m → S)
    (U V : Finset (Fin m)) : S :=
  if h : U.card = V.card then
    Matrix.det (Matrix.of fun r s : Fin U.card =>
      M ((U.orderEmbOfFin rfl) r) ((V.orderEmbOfFin h.symm) s))
  else 0

lemma subDet_empty {S : Type*} [CommRing S] {m : ℕ} (M : Fin m → Fin m → S) :
    subDet M ∅ ∅ = 1 := by
  unfold subDet
  rw [dif_pos rfl]
  have h0 : (∅ : Finset (Fin m)).card = 0 := Finset.card_empty
  let e : Fin (∅ : Finset (Fin m)).card ≃ Fin 0 := finCongr h0
  rw [← Matrix.det_reindex_self e]
  exact Matrix.det_isEmpty

lemma mem_range_orderEmbOfFin {m k : ℕ} {U : Finset (Fin m)} (hU : U.card = k) {x : Fin m}
    (hx : x ∈ U) : x ∈ Set.range (U.orderEmbOfFin hU) := by
  rw [Finset.range_orderEmbOfFin]
  exact Finset.mem_coe.mpr hx

lemma orderEmbOfFin_erase_max {m k : ℕ} {U : Finset (Fin m)} (hU : U.card = k + 1)
    (hne : U.Nonempty) :
    let a := U.max' hne
    have ha : a ∈ U := Finset.max'_mem U hne
    have hU' : (U.erase a).card = k := by
      have := Finset.card_erase_add_one ha; omega
    (U.orderEmbOfFin hU) (Fin.last k) = a ∧
    ∀ r : Fin k, ((U.erase a).orderEmbOfFin hU') r = (U.orderEmbOfFin hU) (Fin.castSucc r) := by
  intro a ha hU'
  have hlast : (U.orderEmbOfFin hU) (Fin.last k) = a := by
    apply le_antisymm
    · exact Finset.le_max' U _ (Finset.orderEmbOfFin_mem U hU _)
    · obtain ⟨j, hj⟩ := mem_range_orderEmbOfFin hU ha
      rw [← hj]
      exact (U.orderEmbOfFin hU).monotone (Fin.le_last j)
  refine ⟨hlast, ?_⟩
  let e1 : Fin k ↪o Fin m :=
    (OrderEmbedding.ofStrictMono Fin.castSucc (fun _ _ h => h)).trans (U.orderEmbOfFin hU)
  have hrange : ∀ r : Fin k, e1 r ∈ U.erase a := by
    intro r
    refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem U hU _⟩
    intro heq
    have := (U.orderEmbOfFin hU).injective (heq.trans hlast.symm)
    exact Fin.castSucc_ne_last r this
  have heq : e1 = (U.erase a).orderEmbOfFin hU' := Finset.orderEmbOfFin_unique' hU' hrange
  intro r
  have := congrFun (congrArg DFunLike.coe heq) r
  exact this.symm

lemma orderEmbOfFin_erase_at {m k : ℕ} {V : Finset (Fin m)} (hV : V.card = k + 1)
    (j : Fin (k + 1)) :
    let b := (V.orderEmbOfFin hV) j
    have hb : b ∈ V := Finset.orderEmbOfFin_mem V hV j
    have hV' : (V.erase b).card = k := by
      have := Finset.card_erase_add_one hb; omega
    (V.filter (· < b)).card = j.1 ∧
    ∀ s : Fin k, ((V.erase b).orderEmbOfFin hV') s = (V.orderEmbOfFin hV) (j.succAbove s) := by
  intro b hb hV'
  have hcard_lt : (V.filter (· < b)).card = j.1 := by
    have hbij : (V.filter (· < b)).card =
        (Finset.univ.filter (fun i : Fin (k + 1) => i < j)).card := by
      refine Finset.card_bij
        (fun x hx => Classical.choose (mem_range_orderEmbOfFin hV (Finset.mem_filter.mp hx).1))
        ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hspec := Classical.choose_spec
          (mem_range_orderEmbOfFin hV (Finset.mem_filter.mp hx).1)
        exact (V.orderEmbOfFin hV).lt_iff_lt.mp (hspec.symm ▸ (Finset.mem_filter.mp hx).2)
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := Classical.choose_spec
          (mem_range_orderEmbOfFin hV (Finset.mem_filter.mp hx₁).1)
        have h2 := Classical.choose_spec
          (mem_range_orderEmbOfFin hV (Finset.mem_filter.mp hx₂).1)
        rw [← h1, ← h2, heq]
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨(V.orderEmbOfFin hV) i, ?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.orderEmbOfFin_mem V hV i, (V.orderEmbOfFin hV).strictMono hi⟩
        · apply (V.orderEmbOfFin hV).injective
          exact Classical.choose_spec
            (mem_range_orderEmbOfFin hV (Finset.orderEmbOfFin_mem V hV i))
    rw [hbij]
    have : Finset.univ.filter (fun i : Fin (k + 1) => i < j) = Finset.Iio j := by
      ext i; simp
    rw [this, Fin.card_Iio]
  refine ⟨hcard_lt, ?_⟩
  let e2 : Fin k ↪o Fin m := (Fin.succAboveOrderEmb j).trans (V.orderEmbOfFin hV)
  have hrange : ∀ s : Fin k, e2 s ∈ V.erase b := by
    intro s
    refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem V hV _⟩
    intro heq
    exact Fin.succAbove_ne j s ((V.orderEmbOfFin hV).injective heq)
  have heq : e2 = (V.erase b).orderEmbOfFin hV' := Finset.orderEmbOfFin_unique' hV' hrange
  intro s
  have := congrFun (congrArg DFunLike.coe heq) s
  exact this.symm

/-- Laplace expansion of `subDet M U V` along the maximum element `a = U.max'`. -/
lemma subDet_expand_max {S : Type*} [CommRing S] {m : ℕ} (M : Fin m → Fin m → S)
    {U V : Finset (Fin m)} (hne : U.Nonempty) (hcard : U.card = V.card) :
    let a := U.max' hne
    subDet M U V =
      ∑ b ∈ V, ((-1 : ℤ) ^ ((U.card - 1) + (V.filter (· < b)).card) : S) *
        M a b * subDet M (U.erase a) (V.erase b) := by
  intro a
  have hpos : 0 < U.card := Finset.card_pos.mpr hne
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hV : V.card = k + 1 := hcard.symm.trans hk
  have ha : a ∈ U := Finset.max'_mem U hne
  have hU' : (U.erase a).card = k := by
    have := Finset.card_erase_add_one ha; omega
  obtain ⟨hlast, hUemb⟩ := orderEmbOfFin_erase_max hk hne
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) S :=
    Matrix.of fun r s => M ((U.orderEmbOfFin hk) r) ((V.orderEmbOfFin hV) s)
  have hdet_eq : subDet M U V = Matrix.det A := by
    unfold subDet
    rw [dif_pos hcard]
    let e : Fin (k + 1) ≃ Fin U.card := finCongr hk.symm
    rw [← Matrix.det_reindex_self e.symm]
    congr 1
  rw [hdet_eq, Matrix.det_succ_row A (Fin.last k)]
  symm
  refine Finset.sum_bij (fun b hb => Classical.choose (mem_range_orderEmbOfFin hV hb))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro b₁ hb₁ b₂ hb₂ heq
    have h1 := Classical.choose_spec (mem_range_orderEmbOfFin hV hb₁)
    have h2 := Classical.choose_spec (mem_range_orderEmbOfFin hV hb₂)
    rw [← h1, ← h2, heq]
  · intro j _
    refine ⟨(V.orderEmbOfFin hV) j, Finset.orderEmbOfFin_mem V hV j, ?_⟩
    apply (V.orderEmbOfFin hV).injective
    exact Classical.choose_spec (mem_range_orderEmbOfFin hV (Finset.orderEmbOfFin_mem V hV j))
  · intro b hb
    set j := Classical.choose (mem_range_orderEmbOfFin hV hb)
    have hjb : (V.orderEmbOfFin hV) j = b := Classical.choose_spec (mem_range_orderEmbOfFin hV hb)
    obtain ⟨hflt, hVemb⟩ := orderEmbOfFin_erase_at hV j
    rw [hjb] at hflt
    have hV' : (V.erase b).card = k := by
      have := Finset.card_erase_add_one hb; omega
    have hsub : subDet M (U.erase a) (V.erase b) =
        Matrix.det (A.submatrix (Fin.last k).succAbove j.succAbove) := by
      unfold subDet
      rw [dif_pos (hU'.trans hV'.symm)]
      let e : Fin k ≃ Fin (U.erase a).card := finCongr hU'.symm
      rw [← Matrix.det_reindex_self e.symm]
      congr 1; ext r s
      have hr : (Fin.last k).succAbove r = Fin.castSucc r := congrFun Fin.succAbove_last r
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, A, hr]
      have h1 : ((U.erase a).orderEmbOfFin rfl) (e r) = ((U.erase a).orderEmbOfFin hU') r := by
        simp [e, Finset.orderEmbOfFin_apply]
      have h2 : ((V.erase b).orderEmbOfFin (hU'.trans hV'.symm).symm) (e s) =
          ((V.erase b).orderEmbOfFin hV') s := by
        simp [e, Finset.orderEmbOfFin_apply]
      have h2' : ∀ b' (hb' : b' ∈ V) (hVb' : (V.erase b').card = k),
          (V.orderEmbOfFin hV) j = b' →
          ((V.erase b').orderEmbOfFin hVb') s = (V.orderEmbOfFin hV) (j.succAbove s) := by
        rintro _ _ _ rfl; exact hVemb s
      simp only [Equiv.symm_symm]
      rw [h1, h2, hUemb r, h2' b hb hV' hjb]
    rw [hsub, hflt, hk]
    simp only [Fin.val_last, A, Matrix.of_apply, hlast, hjb]
    change ((-1 : ℤ) ^ (k + j.1) : S) * M a b * _ =
      (-1 : S) ^ (k + j.1) * M a b * _
    simp [pow_add]

/-- Single annihilation `x` commuting past an ordered product of creations `y_B`. -/
lemma single_fermionic_wick {S R : Type*} [CommRing S] [Ring R] [Algebra S R] {m : ℕ}
    (x : R) (y : Fin m → R) (v : Fin m → S)
    (hxy : ∀ j, x * y j + y j * x = algebraMap S R (v j))
    (B : Finset (Fin m)) :
    x * orderedProd y B =
      (-1 : R) ^ B.card * (orderedProd y B * x) +
      ∑ b ∈ B, ((shuffleSign {b} (B.erase b) : S) * v b) • orderedProd y (B.erase b) := by
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases hne : B.Nonempty
    · let b₀ := B.min' hne
      have hb₀ : b₀ ∈ B := Finset.min'_mem B hne
      have hlt : ∀ c ∈ B.erase b₀, b₀ < c := fun c hc => by
        have hc' := Finset.mem_erase.mp hc
        exact lt_of_le_of_ne (Finset.min'_le B c hc'.2) (Ne.symm hc'.1)
      have hB : B = insert b₀ (B.erase b₀) := (Finset.insert_erase hb₀).symm
      have hsub : B.erase b₀ ⊂ B := Finset.erase_ssubset hb₀
      have hcard : B.card = (B.erase b₀).card + 1 := (Finset.card_erase_add_one hb₀).symm
      have hswap : x * y b₀ = -(y b₀ * x) + algebraMap S R (v b₀) := by
        have h := eq_sub_of_add_eq (hxy b₀)
        rw [h, sub_eq_add_neg, add_comm]
      conv_lhs => rw [hB, orderedProd_insert_of_lt y hlt]
      rw [← mul_assoc, hswap, add_mul, neg_mul, mul_assoc, ih (B.erase b₀) hsub]
      rw [mul_add, neg_add, Algebra.algebraMap_eq_smul_one]
      have hterm1 : -(y b₀ * ((-1 : R) ^ (B.erase b₀).card * (orderedProd y (B.erase b₀) * x))) =
          (-1 : R) ^ B.card * (orderedProd y B * x) := by
        rw [hcard, pow_succ]
        conv_rhs => rw [hB, orderedProd_insert_of_lt y hlt]
        rw [← mul_assoc (y b₀), mul_neg_one_pow]
        simp [mul_assoc]
      rw [hterm1]
      have hsum_split :
          ∑ b ∈ B, ((shuffleSign {b} (B.erase b) : S) * v b) • orderedProd y (B.erase b) =
          ((shuffleSign {b₀} (B.erase b₀) : S) * v b₀) • orderedProd y (B.erase b₀) +
          ∑ b ∈ B.erase b₀, ((shuffleSign {b} (B.erase b) : S) * v b) • orderedProd y (B.erase b) := by
        rw [← Finset.add_sum_erase B _ hb₀]
      rw [hsum_split]
      have hinv0 : invCount {b₀} (B.erase b₀) = 0 := by
        rw [invCount_singleton_left, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc; exact not_lt.mpr (le_of_lt (hlt c hc))
      have hb0_term : ((v b₀ • (1 : R)) * orderedProd y (B.erase b₀)) =
          ((shuffleSign {b₀} (B.erase b₀) : S) * v b₀) • orderedProd y (B.erase b₀) := by
        simp [shuffleSign, hinv0]
      rw [hb0_term]
      have hrest : -(y b₀ * ∑ b ∈ B.erase b₀,
            ((shuffleSign {b} ((B.erase b₀).erase b) : S) * v b) •
              orderedProd y ((B.erase b₀).erase b)) =
          ∑ b ∈ B.erase b₀,
            ((shuffleSign {b} (B.erase b) : S) * v b) • orderedProd y (B.erase b) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hlt_b : b₀ < b := hlt b hb
        have hlt_er : ∀ c ∈ (B.erase b₀).erase b, b₀ < c := fun c hc =>
          hlt c (Finset.mem_of_mem_erase hc)
        have her : B.erase b = insert b₀ ((B.erase b₀).erase b) := by
          ext c
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hcb, hcB⟩
            by_cases hcb0 : c = b₀
            · left; exact hcb0
            · right; exact ⟨hcb, hcb0, hcB⟩
          · rintro (rfl | ⟨hcb, _, hcB⟩)
            · exact ⟨ne_of_lt hlt_b, hb₀⟩
            · exact ⟨hcb, hcB⟩
        rw [her, orderedProd_insert_of_lt y hlt_er]
        have hinv : invCount {b} (insert b₀ ((B.erase b₀).erase b)) =
            invCount {b} ((B.erase b₀).erase b) + 1 := by
          rw [invCount_singleton_left, invCount_singleton_left]
          exact filter_lt_insert_of_lt (by simp) hlt_b
        rw [mul_smul_comm, ← neg_smul]
        congr 1
        unfold shuffleSign
        rw [hinv, pow_succ]
        simp
      rw [add_assoc]
      congr 1
      rw [add_comm, hrest]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [orderedProd_empty]

/-- **Algebraic Fermionic Wick Theorem**: normal-ordering `orderedProd x A * orderedProd y B`. -/
theorem fermionic_wick {S R : Type*} [CommRing S] [Ring R] [Algebra S R] {m : ℕ}
    (x y : Fin m → R) (M : Fin m → Fin m → S)
    (hxy : ∀ i j, x i * y j + y j * x i = algebraMap S R (M i j))
    (A B : Finset (Fin m)) :
    orderedProd x A * orderedProd y B =
      ∑ U ∈ A.powerset, ∑ V ∈ B.powerset,
        if U.card = V.card then
          (((shuffleSign (A \ U) U * shuffleSign V (B \ V) *
            (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (A \ U).card * (B \ V).card) : ℤ) : S) *
            subDet M U V) • (orderedProd y (B \ V) * orderedProd x (A \ U))
        else 0 := by
  induction A using Finset.strongInduction generalizing B with
  | H A ih =>
    by_cases hne : A.Nonempty
    · let a := A.max' hne
      have ha : a ∈ A := Finset.max'_mem A hne
      let A' := A.erase a
      have hlt : ∀ c ∈ A', c < a := fun c hc => by
        have hc' := Finset.mem_erase.mp hc
        exact lt_of_le_of_ne (Finset.le_max' A c hc'.2) hc'.1
      have hA : A = insert a A' := (Finset.insert_erase ha).symm
      have hsub : A' ⊂ A := Finset.erase_ssubset ha
      conv_lhs => rw [hA, orderedProd_insert_of_gt x hlt]
      rw [mul_assoc, single_fermionic_wick (x a) y (M a) (hxy a) B, mul_add]
      have hpart1 :
          orderedProd x A' * ((-1 : R) ^ B.card * (orderedProd y B * x a)) =
          ∑ U ∈ A'.powerset, ∑ V ∈ B.powerset,
            if U.card = V.card then
              (((shuffleSign (A \ U) U * shuffleSign V (B \ V) *
                (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (A \ U).card * (B \ V).card) : ℤ) : S) *
                subDet M U V) • (orderedProd y (B \ V) * orderedProd x (A \ U))
            else 0 := by
        rw [← mul_assoc, mul_neg_one_pow, mul_assoc, ← mul_assoc (orderedProd x A'), ih A' hsub B]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hUA' : U ⊆ A' := Finset.mem_powerset.mp hU
        have haU : a ∉ U := fun h => Finset.notMem_erase a A (hUA' h)
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun V hV => ?_
        have hVB : V ⊆ B := Finset.mem_powerset.mp hV
        split_ifs with hUV
        · have hAU : A \ U = insert a (A' \ U) := by
            ext c
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, A']
            constructor
            · rintro ⟨hcA, hcU⟩
              by_cases hca : c = a
              · left; exact hca
              · right; exact ⟨⟨hca, hcA⟩, hcU⟩
            · rintro (rfl | ⟨⟨_, hcA⟩, hcU⟩)
              · exact ⟨ha, haU⟩
              · exact ⟨hcA, hcU⟩
          have hlt_AU : ∀ c ∈ A' \ U, c < a := fun c hc => hlt c (Finset.mem_sdiff.mp hc).1
          rw [hAU, orderedProd_insert_of_gt x hlt_AU]
          have hcard_AU : (insert a (A' \ U)).card = (A' \ U).card + 1 :=
            Finset.card_insert_of_notMem (by simp [A'])
          have hinv_AU : invCount (insert a (A' \ U)) U = invCount (A' \ U) U + U.card := by
            have h1 : insert a (A' \ U) = {a} ∪ (A' \ U) := by simp
            rw [h1, invCount_union_left (by simp [A']), invCount_singleton_left]
            have hflt : U.filter (· < a) = U :=
              Finset.filter_true_of_mem fun c hc => hlt c (hUA' hc)
            rw [hflt]; omega
          have hcard_BV : V.card + (B \ V).card = B.card :=
            Finset.card_sdiff_add_card_eq_card hVB |> fun h => by omega
          have hnegpow : ∀ (c : S) (r : R),
              (-1 : R) ^ B.card * (c • r) = (((-1 : ℤ) ^ B.card : S) * c) • r := by
            intro c r
            rw [show (-1 : R) ^ B.card = algebraMap S R ((-1 : ℤ) ^ B.card : S) by simp]
            rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
          rw [← mul_assoc (orderedProd y (B \ V)), smul_mul_assoc, hnegpow]
          congr 1
          rw [← mul_assoc]
          congr 1
          have hexp : B.card + (invCount (A' \ U) U + (U.card * (U.card - 1) / 2 +
                (A' \ U).card * (B \ V).card)) =
              (invCount (A' \ U) U + U.card) + (U.card * (U.card - 1) / 2 +
                ((A' \ U).card + 1) * (B \ V).card) := by
            nlinarith only [hUV, hcard_BV]
          have hint :
              (-1 : ℤ) ^ B.card * (shuffleSign (A' \ U) U * shuffleSign V (B \ V) *
                (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (A' \ U).card * (B \ V).card)) =
              shuffleSign (insert a (A' \ U)) U * shuffleSign V (B \ V) *
                (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (insert a (A' \ U)).card * (B \ V).card) := by
            unfold shuffleSign
            rw [hinv_AU, hcard_AU]
            calc (-1 : ℤ) ^ B.card * ((-1 : ℤ) ^ invCount (A' \ U) U * (-1 : ℤ) ^ invCount V (B \ V) *
                  (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (A' \ U).card * (B \ V).card))
                = (-1 : ℤ) ^ (B.card + (invCount (A' \ U) U +
                    (U.card * (U.card - 1) / 2 + (A' \ U).card * (B \ V).card))) *
                  (-1 : ℤ) ^ invCount V (B \ V) := by
                  rw [pow_add, pow_add]; ring
              _ = (-1 : ℤ) ^ ((invCount (A' \ U) U + U.card) +
                    (U.card * (U.card - 1) / 2 + ((A' \ U).card + 1) * (B \ V).card)) *
                  (-1 : ℤ) ^ invCount V (B \ V) := by rw [hexp]
              _ = (-1 : ℤ) ^ (invCount (A' \ U) U + U.card) * (-1 : ℤ) ^ invCount V (B \ V) *
                  (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + ((A' \ U).card + 1) * (B \ V).card) := by
                  rw [pow_add]; ring
          simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
            congrArg (Int.cast : ℤ → S) hint
        · simp
      have hpart2 :
          orderedProd x A' * (∑ b ∈ B, ((shuffleSign {b} (B.erase b) : S) * M a b) •
            orderedProd y (B.erase b)) =
          ∑ U ∈ A'.powerset, ∑ V ∈ B.powerset,
            if (insert a U).card = V.card then
              (((shuffleSign (A \ insert a U) (insert a U) * shuffleSign V (B \ V) *
                (-1 : ℤ) ^ ((insert a U).card * ((insert a U).card - 1) / 2 +
                  (A \ insert a U).card * (B \ V).card) : ℤ) : S) *
                subDet M (insert a U) V) •
                  (orderedProd y (B \ V) * orderedProd x (A \ insert a U))
            else 0 := by
        rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext b
          rw [mul_smul_comm, ih A' hsub (B.erase b), Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hUA' : U ⊆ A' := Finset.mem_powerset.mp hU
        have haU : a ∉ U := fun h => Finset.notMem_erase a A (hUA' h)
        have hAU : A \ insert a U = A' \ U := by
          ext c
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, A']
          tauto
        have hlt_U : ∀ c ∈ U, c < a := fun c hc => hlt c (hUA' hc)
        have hmax_ins : (insert a U).max' (Finset.insert_nonempty a U) = a := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]; intro c hc
            rcases Finset.mem_insert.mp hc with rfl | hcU
            · exact le_refl a
            · exact le_of_lt (hlt_U c hcU)
          · exact Finset.le_max' _ a (Finset.mem_insert_self a U)
        have her_ins : (insert a U).erase a = U := Finset.erase_insert haU
        have hcard_ins : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem haU
        have hregroup :
            ∑ b ∈ B, ((shuffleSign {b} (B.erase b) : S) * M a b) •
              ∑ V' ∈ (B.erase b).powerset,
                (if U.card = V'.card then
                  (((shuffleSign (A' \ U) U * shuffleSign V' ((B.erase b) \ V') *
                    (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 +
                      (A' \ U).card * ((B.erase b) \ V').card) : ℤ) : S) *
                    subDet M U V') •
                      (orderedProd y ((B.erase b) \ V') * orderedProd x (A' \ U))
                else 0) =
            ∑ V ∈ B.powerset,
              ∑ b ∈ V,
                if U.card = (V.erase b).card then
                  ((shuffleSign {b} (B.erase b) : S) * M a b) •
                    ((((shuffleSign (A' \ U) U * shuffleSign (V.erase b) (B \ V) *
                      (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 +
                        (A' \ U).card * (B \ V).card) : ℤ) : S) *
                      subDet M U (V.erase b)) •
                        (orderedProd y (B \ V) * orderedProd x (A' \ U)))
                else 0 := by
          trans (∑ b ∈ B, ∑ V' ∈ (B.erase b).powerset,
            if U.card = V'.card then
              ((shuffleSign {b} (B.erase b) : S) * M a b) •
                ((((shuffleSign (A' \ U) U * shuffleSign V' ((B.erase b) \ V') *
                  (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 +
                    (A' \ U).card * ((B.erase b) \ V').card) : ℤ) : S) *
                  subDet M U V') •
                    (orderedProd y ((B.erase b) \ V') * orderedProd x (A' \ U)))
            else 0)
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun V' _ => ?_
            split_ifs <;> simp
          · rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij
              (fun p _ => (⟨insert p.1 p.2, p.1⟩ : Σ V : Finset (Fin m), Fin m)) ?_ ?_ ?_ ?_
            · rintro ⟨b, V'⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
              exact ⟨Finset.insert_subset hp.1 (hp.2.trans (Finset.erase_subset b B)),
                Finset.mem_insert_self b V'⟩
            · rintro ⟨b₁, V₁⟩ hp₁ ⟨b₂, V₂⟩ hp₂ heq
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
              rcases heq with ⟨hins, rfl⟩
              simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
              have hb1 : b₁ ∉ V₁ := fun h => Finset.notMem_erase b₁ B (hp₁.2 h)
              have hb2 : b₁ ∉ V₂ := fun h => Finset.notMem_erase b₁ B (hp₂.2 h)
              have hV : V₁ = V₂ := by
                rw [← Finset.erase_insert hb1, ← Finset.erase_insert hb2, hins]
              subst hV; rfl
            · rintro ⟨V, b⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
              refine ⟨⟨b, V.erase b⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, Finset.mem_powerset]
                exact ⟨hp.1 hp.2, Finset.erase_subset_erase b hp.1⟩
              · simp [Finset.insert_erase hp.2]
            · rintro ⟨b, V'⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
              have hbV' : b ∉ V' := fun h => Finset.notMem_erase b B (hp.2 h)
              have her : (insert b V').erase b = V' := Finset.erase_insert hbV'
              have hsdiff : (B.erase b) \ V' = B \ insert b V' := by
                ext c; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
              simp [her, hsdiff]
        rw [hregroup]
        refine Finset.sum_congr rfl fun V hV => ?_
        have hVB : V ⊆ B := Finset.mem_powerset.mp hV
        by_cases hcardV : (insert a U).card = V.card
        · rw [if_pos hcardV]
          have hcond : ∀ b ∈ V, U.card = (V.erase b).card := fun b hb => by
            have := Finset.card_erase_add_one hb; omega
          have hsum_eq :
              ∑ b ∈ V, (if U.card = (V.erase b).card then
                ((shuffleSign {b} (B.erase b) : S) * M a b) •
                  ((((shuffleSign (A' \ U) U * shuffleSign (V.erase b) (B \ V) *
                    (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 +
                      (A' \ U).card * (B \ V).card) : ℤ) : S) *
                    subDet M U (V.erase b)) •
                      (orderedProd y (B \ V) * orderedProd x (A' \ U)))
              else 0) =
              ∑ b ∈ V,
                (((shuffleSign (A \ insert a U) (insert a U) * shuffleSign V (B \ V) *
                  (-1 : ℤ) ^ ((insert a U).card * ((insert a U).card - 1) / 2 +
                    (A \ insert a U).card * (B \ V).card) : ℤ) : S) *
                  (((-1 : ℤ) ^ (((insert a U).card - 1) + (V.filter (· < b)).card) : S) *
                    M a b * subDet M U (V.erase b))) •
                  (orderedProd y (B \ V) * orderedProd x (A \ insert a U)) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [if_pos (hcond b hb), smul_smul, hAU]
            congr 1
            have hinv_A : invCount (A' \ U) (insert a U) = invCount (A' \ U) U := by
              have h1 : insert a U = {a} ∪ U := by simp
              rw [h1, invCount_union_right (by simp [haU]), invCount_singleton_right]
              have hflt : (A' \ U).filter (a < ·) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro c hc; exact not_lt.mpr (le_of_lt (hlt c (Finset.mem_sdiff.mp hc).1))
              rw [hflt, Finset.card_empty, zero_add]
            have hinv_B : invCount {b} (B.erase b) + invCount (V.erase b) (B \ V) =
                invCount V (B \ V) + (V.filter (· < b)).card := by
              have hdisj_b : Disjoint (V.erase b) (B \ V) :=
                (Finset.disjoint_sdiff).mono_left (Finset.erase_subset b V)
              have hBer : B.erase b = (V.erase b) ∪ (B \ V) := by
                ext c
                simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
                constructor
                · rintro ⟨hcb, hcB⟩
                  by_cases hcV : c ∈ V
                  · left; exact ⟨hcb, hcV⟩
                  · right; exact ⟨hcB, hcV⟩
                · rintro (⟨hcb, hcV⟩ | ⟨hcB, hcV⟩)
                  · exact ⟨hcb, hVB hcV⟩
                  · exact ⟨fun h => hcV (h ▸ hb), hcB⟩
              have hVeq : V = {b} ∪ V.erase b := by
                rw [Finset.singleton_union, Finset.insert_erase hb]
              rw [hBer, invCount_union_right hdisj_b]
              conv_rhs => arg 1; arg 1; rw [hVeq]
              rw [invCount_union_left (by simp), invCount_singleton_left]
              have hflt : (V.erase b).filter (· < b) = V.filter (· < b) :=
                filter_lt_erase_of_le (le_refl b)
              rw [hflt]; omega
            have htri : (insert a U).card * ((insert a U).card - 1) / 2 =
                U.card * (U.card - 1) / 2 + U.card := by
              rw [hcard_ins, Nat.add_sub_cancel]
              cases hc : U.card with
              | zero => simp
              | succ n =>
                have h1 : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
                rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
            have hsign_eq :
                shuffleSign {b} (B.erase b) *
                  (shuffleSign (A' \ U) U * shuffleSign (V.erase b) (B \ V) *
                    (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (A' \ U).card * (B \ V).card)) =
                shuffleSign (A' \ U) (insert a U) * shuffleSign V (B \ V) *
                  (-1 : ℤ) ^ ((insert a U).card * ((insert a U).card - 1) / 2 +
                    (A' \ U).card * (B \ V).card) *
                  (-1 : ℤ) ^ (((insert a U).card - 1) + (V.filter (· < b)).card) := by
              unfold shuffleSign
              rw [hinv_A, htri, hcard_ins, Nat.add_sub_cancel]
              have hsq : (-1 : ℤ) ^ U.card * (-1 : ℤ) ^ U.card = 1 := by
                rw [← mul_pow]; simp
              calc (-1 : ℤ) ^ invCount {b} (B.erase b) *
                    ((-1 : ℤ) ^ invCount (A' \ U) U * (-1 : ℤ) ^ invCount (V.erase b) (B \ V) *
                      (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (A' \ U).card * (B \ V).card))
                  = (-1 : ℤ) ^ (invCount {b} (B.erase b) + invCount (V.erase b) (B \ V)) *
                    (-1 : ℤ) ^ invCount (A' \ U) U *
                    (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (A' \ U).card * (B \ V).card) *
                    ((-1 : ℤ) ^ U.card * (-1 : ℤ) ^ U.card) := by
                    rw [hsq, mul_one, pow_add]; ring
                _ = (-1 : ℤ) ^ (invCount V (B \ V) + (V.filter (· < b)).card) *
                    (-1 : ℤ) ^ invCount (A' \ U) U *
                    (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (A' \ U).card * (B \ V).card) *
                    ((-1 : ℤ) ^ U.card * (-1 : ℤ) ^ U.card) := by rw [hinv_B]
                _ = (-1 : ℤ) ^ invCount (A' \ U) U * (-1 : ℤ) ^ invCount V (B \ V) *
                    (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + U.card + (A' \ U).card * (B \ V).card) *
                    (-1 : ℤ) ^ (U.card + (V.filter (· < b)).card) := by
                    rw [pow_add, pow_add, pow_add, pow_add]; ring
            have hcast :
                ((shuffleSign {b} (B.erase b) : S) *
                  ((shuffleSign (A' \ U) U * shuffleSign (V.erase b) (B \ V) *
                    (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (A' \ U).card * (B \ V).card) : ℤ) : S)) =
                (((shuffleSign (A' \ U) (insert a U) * shuffleSign V (B \ V) *
                  (-1 : ℤ) ^ ((insert a U).card * ((insert a U).card - 1) / 2 +
                    (A' \ U).card * (B \ V).card) : ℤ) : S) *
                  ((-1 : ℤ) ^ (((insert a U).card - 1) + (V.filter (· < b)).card) : S)) := by
              simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
                congrArg (Int.cast : ℤ → S) hsign_eq
            calc (shuffleSign {b} (B.erase b) : S) * M a b *
                  (((shuffleSign (A' \ U) U * shuffleSign (V.erase b) (B \ V) *
                    (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (A' \ U).card * (B \ V).card) : ℤ) : S) *
                    subDet M U (V.erase b))
                = ((shuffleSign {b} (B.erase b) : S) *
                    ((shuffleSign (A' \ U) U * shuffleSign (V.erase b) (B \ V) *
                      (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (A' \ U).card * (B \ V).card) : ℤ) : S)) *
                    M a b * subDet M U (V.erase b) := by ring
              _ = (((shuffleSign (A' \ U) (insert a U) * shuffleSign V (B \ V) *
                    (-1 : ℤ) ^ ((insert a U).card * ((insert a U).card - 1) / 2 +
                      (A' \ U).card * (B \ V).card) : ℤ) : S) *
                    ((-1 : ℤ) ^ (((insert a U).card - 1) + (V.filter (· < b)).card) : S)) *
                    M a b * subDet M U (V.erase b) := by rw [hcast]
              _ = ((shuffleSign (A' \ U) (insert a U) * shuffleSign V (B \ V) *
                    (-1 : ℤ) ^ ((insert a U).card * ((insert a U).card - 1) / 2 +
                      (A' \ U).card * (B \ V).card) : ℤ) : S) *
                    (((-1 : ℤ) ^ (((insert a U).card - 1) + (V.filter (· < b)).card) : S) *
                      M a b * subDet M U (V.erase b)) := by ring
          rw [hsum_eq, ← Finset.sum_smul, ← Finset.mul_sum]
          congr 2
          have hexp := subDet_expand_max M (U := insert a U) (V := V)
            (Finset.insert_nonempty a U) hcardV
          simpa [hmax_ins, her_ins] using hexp.symm
        · rw [if_neg hcardV]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne_c : U.card ≠ (V.erase b).card := fun h => by
            have := Finset.card_erase_add_one hb; omega
          rw [if_neg hne_c]
      rw [hpart1, hpart2]
      have hdisj_ps : Disjoint A'.powerset (Finset.image (insert a) A'.powerset) := by
        rw [Finset.disjoint_left]
        intro U hU1 hU2
        rcases Finset.mem_image.mp hU2 with ⟨U', _, rfl⟩
        exact Finset.notMem_erase a A (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a U'))
      have hps : A.powerset = A'.powerset ∪ Finset.image (insert a) A'.powerset := by
        rw [hA, Finset.powerset_insert]
      rw [hps, Finset.sum_union hdisj_ps]
      congr 1
      rw [Finset.sum_image]
      intro U₁ hU₁ U₂ hU₂ heq
      have h1 : a ∉ U₁ := fun h => Finset.notMem_erase a A (Finset.mem_powerset.mp hU₁ h)
      have h2 : a ∉ U₂ := fun h => Finset.notMem_erase a A (Finset.mem_powerset.mp hU₂ h)
      rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, heq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [orderedProd_empty, one_mul, Finset.powerset_empty, Finset.sum_singleton]
      rw [Finset.sum_eq_single ∅]
      · simp [subDet_empty, shuffleSign_empty_left, shuffleSign_empty_right, orderedProd_empty]
      · intro V _ hV
        have hne_c : (∅ : Finset (Fin m)).card ≠ V.card := fun h =>
          hV (Finset.card_eq_zero.mp (by simpa using h.symm))
        rw [if_neg hne_c]
      · intro h; exact absurd (Finset.empty_mem_powerset B) h

/-- Algebraic normal-ordered product `Y(f⁺, f⁻) = ∑_A sgn(A, Aᶜ) (∏_A f⁺)(∏_{Aᶜ} f⁻)`. -/
def Y_alg {S R : Type*} [CommRing S] [Ring R] [Algebra S R] {m : ℕ}
    (fP fM : Fin m → R) : R :=
  ∑ A : Finset (Fin m), (shuffleSign A Aᶜ : S) • (orderedProd fP A * orderedProd fM Aᶜ)

/-- Joint normal-ordered product `:α_{I'} β_{J'}:`. -/
def normOrd2 {S R : Type*} [CommRing S] [Ring R] [Algebra S R] {m : ℕ}
    (aP aM bP bM : Fin m → R) (I' J' : Finset (Fin m)) : R :=
  ∑ A ∈ I'.powerset, ∑ B ∈ J'.powerset,
    ((shuffleSign A (I' \ A) * shuffleSign B (J' \ B) *
      (-1 : ℤ) ^ ((I' \ A).card * B.card) : ℤ) : S) •
      (orderedProd aP A * orderedProd bP B * orderedProd aM (I' \ A) * orderedProd bM (J' \ B))

lemma normOrd2_empty {S R : Type*} [CommRing S] [Ring R] [Algebra S R] {m : ℕ}
    (aP aM bP bM : Fin m → R) :
    normOrd2 (S := S) aP aM bP bM ∅ ∅ = 1 := by
  simp [normOrd2, orderedProd_empty, shuffleSign_empty_left]

/-- Swapping two ordered products whose factors pairwise anticommute. -/
lemma orderedProd_swap_anticomm {R : Type*} [Ring R] {m : ℕ}
    (f g : Fin m → R) (A B : Finset (Fin m))
    (hanti : ∀ i j, f i * g j = -(g j * f i)) :
    orderedProd g B * orderedProd f A =
      (-1 : R) ^ (A.card * B.card) * (orderedProd f A * orderedProd g B) := by
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases hne : B.Nonempty
    · let b := B.min' hne
      have hb : b ∈ B := Finset.min'_mem B hne
      have hlt : ∀ c ∈ B.erase b, b < c := fun c hc => by
        have hc' := Finset.mem_erase.mp hc
        exact lt_of_le_of_ne (Finset.min'_le B c hc'.2) (Ne.symm hc'.1)
      have hB' : B = insert b (B.erase b) := (Finset.insert_erase hb).symm
      have hsub : B.erase b ⊂ B := Finset.erase_ssubset hb
      have hcard : B.card = (B.erase b).card + 1 := (Finset.card_erase_add_one hb).symm
      conv_lhs => rw [hB', orderedProd_insert_of_lt g hlt]
      rw [mul_assoc, ih (B.erase b) hsub]
      rw [← mul_assoc (g b), mul_neg_one_pow, mul_assoc, ← mul_assoc (g b)]
      have hanti_b : ∀ i ∈ A, g b * f i = -(f i * g b) := fun i _ => by
        have := congrArg Neg.neg (hanti i b); simpa using this.symm
      rw [mul_orderedProd_anticomm (g b) f A hanti_b]
      rw [← mul_assoc ((-1 : R) ^ _), ← mul_assoc ((-1 : R) ^ _), ← pow_add,
        mul_assoc ((-1 : R) ^ _), mul_assoc (orderedProd f A), hcard, mul_add, mul_one,
        add_comm (A.card * (B.erase b).card) A.card]
      conv_rhs => arg 2; arg 2; rw [hB', orderedProd_insert_of_lt g hlt]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [orderedProd_empty]

/-- Swapping the two blocks in `normOrd2` multiplies by `(-1)^{|I'| |J'|}`. -/
lemma normOrd2_swap {S R : Type*} [CommRing S] [Ring R] [Algebra S R] {m : ℕ}
    (aP aM bP bM : Fin m → R) (I' J' : Finset (Fin m))
    (hPP : ∀ i j, aP i * bP j = -(bP j * aP i))
    (hMM : ∀ i j, aM i * bM j = -(bM j * aM i)) :
    normOrd2 (S := S) bP bM aP aM J' I' =
      (((-1 : ℤ) ^ (I'.card * J'.card) : ℤ) : S) • normOrd2 (S := S) aP aM bP bM I' J' := by
  unfold normOrd2
  rw [Finset.smul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hAI : A ⊆ I' := Finset.mem_powerset.mp hA
  have hBJ : B ⊆ J' := Finset.mem_powerset.mp hB
  have hswapP := orderedProd_swap_anticomm aP bP A B hPP
  have hswapM := orderedProd_swap_anticomm aM bM (I' \ A) (J' \ B) hMM
  have hprod :
      orderedProd bP B * orderedProd aP A * orderedProd bM (J' \ B) * orderedProd aM (I' \ A) =
      (((-1 : ℤ) ^ (A.card * B.card + (I' \ A).card * (J' \ B).card) : ℤ) : S) •
        (orderedProd aP A * orderedProd bP B * orderedProd aM (I' \ A) * orderedProd bM (J' \ B)) := by
    rw [mul_assoc (orderedProd bP B * orderedProd aP A), hswapP, hswapM]
    rw [mul_assoc, ← mul_assoc (orderedProd aP A * orderedProd bP B), mul_neg_one_pow]
    rw [← mul_assoc ((-1 : R) ^ _), ← mul_assoc ((-1 : R) ^ _), ← pow_add,
      show (-1 : R) ^ (A.card * B.card + (I' \ A).card * (J' \ B).card) =
        algebraMap S R (((-1 : ℤ) ^ (A.card * B.card + (I' \ A).card * (J' \ B).card) : ℤ) : S) by
        simp]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc]
    simp only [mul_assoc]
  rw [hprod, smul_smul, smul_smul]
  congr 1
  have hI : A.card + (I' \ A).card = I'.card := by
    have := Finset.card_sdiff_add_card_eq_card hAI; omega
  have hJ : B.card + (J' \ B).card = J'.card := by
    have := Finset.card_sdiff_add_card_eq_card hBJ; omega
  have hpar : (J' \ B).card * A.card + (A.card * B.card + (I' \ A).card * (J' \ B).card) +
      (I' \ A).card * B.card = I'.card * J'.card := by
    nlinarith only [hI, hJ]
  have hsq : (-1 : ℤ) ^ ((I' \ A).card * B.card) * (-1 : ℤ) ^ ((I' \ A).card * B.card) = 1 := by
    rw [← mul_pow]; simp
  have hint :
      shuffleSign B (J' \ B) * shuffleSign A (I' \ A) * (-1 : ℤ) ^ ((J' \ B).card * A.card) *
        (-1 : ℤ) ^ (A.card * B.card + (I' \ A).card * (J' \ B).card) =
      (-1 : ℤ) ^ (I'.card * J'.card) *
        (shuffleSign A (I' \ A) * shuffleSign B (J' \ B) * (-1 : ℤ) ^ ((I' \ A).card * B.card)) := by
    calc shuffleSign B (J' \ B) * shuffleSign A (I' \ A) * (-1 : ℤ) ^ ((J' \ B).card * A.card) *
          (-1 : ℤ) ^ (A.card * B.card + (I' \ A).card * (J' \ B).card)
        = shuffleSign A (I' \ A) * shuffleSign B (J' \ B) *
          (-1 : ℤ) ^ ((J' \ B).card * A.card + (A.card * B.card + (I' \ A).card * (J' \ B).card)) *
          ((-1 : ℤ) ^ ((I' \ A).card * B.card) * (-1 : ℤ) ^ ((I' \ A).card * B.card)) := by
          rw [hsq, mul_one, pow_add]; ring
      _ = shuffleSign A (I' \ A) * shuffleSign B (J' \ B) *
          (-1 : ℤ) ^ ((J' \ B).card * A.card + (A.card * B.card + (I' \ A).card * (J' \ B).card) +
            (I' \ A).card * B.card) *
          (-1 : ℤ) ^ ((I' \ A).card * B.card) := by rw [pow_add]; ring
      _ = (-1 : ℤ) ^ (I'.card * J'.card) *
          (shuffleSign A (I' \ A) * shuffleSign B (J' \ B) * (-1 : ℤ) ^ ((I' \ A).card * B.card)) := by
          rw [hpar]; ring
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
    congrArg (Int.cast : ℤ → S) hint

private lemma Y_alg_mul_sign {m : ℕ} {A B U V : Finset (Fin m)}
    (hUA : U ⊆ Aᶜ) (hVB : V ⊆ B) :
    shuffleSign A Aᶜ * shuffleSign B Bᶜ *
      (shuffleSign (Uᶜ \ A) U * shuffleSign V (B \ V) *
        (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (Uᶜ \ A).card * (B \ V).card)) =
    shuffleSign Uᶜ U * shuffleSign V Vᶜ * (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) *
      (shuffleSign A (Uᶜ \ A) * shuffleSign (B \ V) (Vᶜ \ (B \ V)) *
        (-1 : ℤ) ^ ((Uᶜ \ A).card * (B \ V).card)) := by
  have hBc : Bᶜ = Vᶜ \ (B \ V) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_compl]
    constructor
    · intro hxB; exact ⟨fun hxV => hxB (hVB hxV), fun hx => hxB hx.1⟩
    · rintro ⟨hxV, hx⟩ hxB; exact hx ⟨hxB, hxV⟩
  have hdisj1 : Disjoint A (Uᶜ \ A) := Finset.disjoint_sdiff
  have hdisj3 : Disjoint (Uᶜ \ A) U :=
    Finset.disjoint_left.mpr fun x hx hxU => (Finset.mem_compl.mp (Finset.mem_sdiff.mp hx).1) hxU
  have hAc_eq : Aᶜ = (Uᶜ \ A) ∪ U := by
    ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxU : x ∈ U
    · simp [hxU, Finset.mem_compl.mp (hUA hxU)]
    · simp [hxU]
  have hUc_eq : Uᶜ = A ∪ (Uᶜ \ A) := by
    ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxA : x ∈ A
    · exact ⟨fun _ => Or.inl hxA, fun _ hxU => (Finset.mem_compl.mp (hUA hxU)) hxA⟩
    · simp [hxA]
  have hsignA : shuffleSign A Aᶜ * shuffleSign (Uᶜ \ A) U =
      shuffleSign Uᶜ U * shuffleSign A (Uᶜ \ A) := by
    have h := shuffleSign_assoc hdisj1 hdisj3
    rwa [← hAc_eq, ← hUc_eq] at h
  have hdisj4 : Disjoint V (B \ V) := Finset.disjoint_sdiff
  have hdisj6 : Disjoint (B \ V) Bᶜ :=
    Finset.disjoint_left.mpr fun x hx hxB => (Finset.mem_compl.mp hxB) (Finset.mem_sdiff.mp hx).1
  have hB_eq : B = V ∪ (B \ V) := (Finset.union_sdiff_of_subset hVB).symm
  have hVc_eq : Vᶜ = (B \ V) ∪ Bᶜ := by
    ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxB : x ∈ B
    · simp [hxB]
    · exact ⟨fun _ => Or.inr hxB, fun _ hxV => hxB (hVB hxV)⟩
  have hsignB : shuffleSign B Bᶜ * shuffleSign V (B \ V) =
      shuffleSign V Vᶜ * shuffleSign (B \ V) Bᶜ := by
    have h := (shuffleSign_assoc hdisj4 hdisj6).symm
    rwa [← hB_eq, ← hVc_eq] at h
  rw [← hBc]
  calc shuffleSign A Aᶜ * shuffleSign B Bᶜ *
        (shuffleSign (Uᶜ \ A) U * shuffleSign V (B \ V) *
          (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (Uᶜ \ A).card * (B \ V).card))
      = (shuffleSign A Aᶜ * shuffleSign (Uᶜ \ A) U) *
        (shuffleSign B Bᶜ * shuffleSign V (B \ V)) *
        (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (Uᶜ \ A).card * (B \ V).card) := by ring
    _ = (shuffleSign Uᶜ U * shuffleSign A (Uᶜ \ A)) *
        (shuffleSign V Vᶜ * shuffleSign (B \ V) Bᶜ) *
        (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 + (Uᶜ \ A).card * (B \ V).card) := by
        rw [hsignA, hsignB]
    _ = shuffleSign Uᶜ U * shuffleSign V Vᶜ * (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) *
        (shuffleSign A (Uᶜ \ A) * shuffleSign (B \ V) Bᶜ *
          (-1 : ℤ) ^ ((Uᶜ \ A).card * (B \ V).card)) := by
        rw [pow_add]; ring

/-- Expanding `Y_alg aP aM * Y_alg bP bM` in terms of `subDet M⁺ U V` and `normOrd2`. -/
theorem Y_alg_mul_eq {S R : Type*} [CommRing S] [Ring R] [Algebra S R] {m : ℕ}
    (aP aM bP bM : Fin m → R) (M : Fin m → Fin m → S)
    (hcomm : ∀ i j, aM i * bP j + bP j * aM i = algebraMap S R (M i j)) :
    Y_alg (S := S) aP aM * Y_alg (S := S) bP bM =
      ∑ U : Finset (Fin m), ∑ V : Finset (Fin m),
        if U.card = V.card then
          (((shuffleSign Uᶜ U * shuffleSign V Vᶜ *
            (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) : ℤ) : S) *
            subDet M U V) • normOrd2 (S := S) aP aM bP bM Uᶜ Vᶜ
        else 0 := by
  unfold Y_alg
  rw [Finset.sum_mul]
  conv_lhs =>
    arg 2; ext A
    rw [Finset.mul_sum]
    arg 2; ext B
    rw [smul_mul_smul_comm, mul_assoc (orderedProd aP A),
      ← mul_assoc (orderedProd aM Aᶜ) (orderedProd bP B),
      fermionic_wick aM bP M hcomm Aᶜ B]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  have hlhs :
      ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
        ∑ U ∈ Aᶜ.powerset,
          ((shuffleSign A Aᶜ : S) * (shuffleSign B Bᶜ : S)) •
            (orderedProd aP A *
              ((∑ V ∈ B.powerset,
                if U.card = V.card then
                  (((shuffleSign (Aᶜ \ U) U * shuffleSign V (B \ V) *
                    (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 +
                      (Aᶜ \ U).card * (B \ V).card) : ℤ) : S) *
                    subDet M U V) • (orderedProd bP (B \ V) * orderedProd aM (Aᶜ \ U))
                else 0) *
              orderedProd bM Bᶜ)) =
      ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
        ∑ U ∈ Aᶜ.powerset, ∑ V ∈ B.powerset,
          if U.card = V.card then
            (((shuffleSign A Aᶜ * shuffleSign B Bᶜ *
              (shuffleSign (Aᶜ \ U) U * shuffleSign V (B \ V) *
                (-1 : ℤ) ^ (U.card * (U.card - 1) / 2 +
                  (Aᶜ \ U).card * (B \ V).card)) : ℤ) : S) * subDet M U V) •
              (orderedProd aP A * orderedProd bP (B \ V) *
                orderedProd aM (Aᶜ \ U) * orderedProd bM Bᶜ)
          else 0 := by
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
      Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    split_ifs
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      · simp [mul_assoc]
      · simp [mul_assoc]
    · simp
  rw [hlhs]
  have hrhs :
      ∑ U : Finset (Fin m), ∑ V : Finset (Fin m),
        (if U.card = V.card then
          (((shuffleSign Uᶜ U * shuffleSign V Vᶜ *
            (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) : ℤ) : S) *
            subDet M U V) • normOrd2 (S := S) aP aM bP bM Uᶜ Vᶜ
        else 0) =
      ∑ U : Finset (Fin m), ∑ V : Finset (Fin m),
        ∑ A ∈ Uᶜ.powerset, ∑ B' ∈ Vᶜ.powerset,
          if U.card = V.card then
            (((shuffleSign Uᶜ U * shuffleSign V Vᶜ *
              (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) *
              (shuffleSign A (Uᶜ \ A) * shuffleSign B' (Vᶜ \ B') *
                (-1 : ℤ) ^ ((Uᶜ \ A).card * B'.card)) : ℤ) : S) * subDet M U V) •
              (orderedProd aP A * orderedProd bP B' *
                orderedProd aM (Uᶜ \ A) * orderedProd bM (Vᶜ \ B'))
          else 0 := by
    refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
    split_ifs
    · unfold normOrd2
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun B' _ => ?_
      rw [smul_smul]
      congr 1
      simp only [Int.cast_mul]; ring
    · simp
  rw [hrhs]
  simp only [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ => ⟨p.2.2.1, ⟨p.2.2.2, ⟨p.1, p.2.1 \ p.2.2.2⟩⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨A, ⟨B, ⟨U, V⟩⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset] at hp ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_compl]
      intro hxU
      exact (Finset.mem_compl.mp (hp.1 hxU)) hx
    · intro x hx
      rw [Finset.mem_compl]
      exact (Finset.mem_sdiff.mp hx).2
  · rintro ⟨A₁, ⟨B₁, ⟨U₁, V₁⟩⟩⟩ hp₁ ⟨A₂, ⟨B₂, ⟨U₂, V₂⟩⟩⟩ hp₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, rfl, rfl, hB⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset] at hp₁ hp₂
    have hBeq : B₁ = B₂ := by
      rw [← Finset.sdiff_union_of_subset hp₁.2, ← Finset.sdiff_union_of_subset hp₂.2, hB]
    subst hBeq; rfl
  · rintro ⟨U, ⟨V, ⟨A, B'⟩⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset] at hp
    refine ⟨⟨A, ⟨V ∪ B', ⟨U, V⟩⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset]
      refine ⟨?_, Finset.subset_union_left⟩
      intro x hxU
      rw [Finset.mem_compl]
      intro hxA
      exact (Finset.mem_compl.mp (hp.1 hxA)) hxU
    · have hdisj : Disjoint V B' := Finset.disjoint_left.mpr fun x hxV hxB' =>
        (Finset.mem_compl.mp (hp.2 hxB')) hxV
      have hdiff : (V ∪ B') \ V = B' := Finset.union_sdiff_cancel_left hdisj
      simp [hdiff]
  · rintro ⟨A, ⟨B, ⟨U, V⟩⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset] at hp
    dsimp only
    split_ifs with hUV
    · have hAcU : Aᶜ \ U = Uᶜ \ A := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_compl]; tauto
      have hBc : Bᶜ = Vᶜ \ (B \ V) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_compl]
        have h := hp.2
        constructor
        · intro hxB; exact ⟨fun hxV => hxB (h hxV), fun hx => hxB hx.1⟩
        · rintro ⟨hxV, hx⟩ hxB; exact hx ⟨hxB, hxV⟩
      rw [hAcU]
      congr 1
      · congr 1
        exact congrArg (Int.cast : ℤ → S) (Y_alg_mul_sign hp.1 hp.2)
      · rw [hBc]
    · rfl

/-- Determinant of the negated transpose submatrix:
if `M⁻ s r = - M̃⁻ r s`, then `subDet M⁻ V U = (-1)^|U| * subDet M̃⁻ U V`. -/
lemma subDet_neg_transpose {S : Type*} [CommRing S] {m : ℕ}
    (Mneg Mtilde : Fin m → Fin m → S)
    (hrel : ∀ r s, Mneg s r = - Mtilde r s)
    (U V : Finset (Fin m)) :
    subDet Mneg V U = ((-1 : ℤ) ^ U.card : S) * subDet Mtilde U V := by
  unfold subDet
  by_cases h : U.card = V.card
  · rw [dif_pos h.symm, dif_pos h]
    let A : Matrix (Fin U.card) (Fin U.card) S :=
      Matrix.of fun r s => Mtilde ((U.orderEmbOfFin rfl) r) ((V.orderEmbOfFin h.symm) s)
    let e : Fin V.card ≃ Fin U.card := finCongr h.symm
    have hmat : Matrix.of (fun r s : Fin V.card =>
        Mneg ((V.orderEmbOfFin rfl) r) ((U.orderEmbOfFin h) s)) =
        (Matrix.reindex e.symm e.symm (-Aᵀ)) := by
      ext r s
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.neg_apply,
        Matrix.transpose_apply, Matrix.of_apply, A, e, hrel]
      rfl
    rw [hmat, Matrix.det_reindex_self, Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin]
    simp [A]
  · rw [dif_neg (Ne.symm h), dif_neg h, mul_zero]

/-- **Algebraic Graded Commutator Identity**:
`Y(α) Y(β) - (-1)^m Y(β) Y(α)` expands over `(U, V)` with coefficients
`subDet M⁺ U V - subDet M̃⁻ U V`. -/
theorem Y_alg_commutator_eq {S R : Type*} [CommRing S] [Ring R] [Algebra S R] {m : ℕ}
    (aP aM bP bM : Fin m → R) (Mpos Mneg Mtilde : Fin m → Fin m → S)
    (hPP : ∀ i j, aP i * bP j = -(bP j * aP i))
    (hMM : ∀ i j, aM i * bM j = -(bM j * aM i))
    (hpos : ∀ i j, aM i * bP j + bP j * aM i = algebraMap S R (Mpos i j))
    (hneg : ∀ i j, bM i * aP j + aP j * bM i = algebraMap S R (Mneg i j))
    (hrel : ∀ r s, Mneg s r = - Mtilde r s) :
    Y_alg (S := S) aP aM * Y_alg (S := S) bP bM -
      (((-1 : ℤ) ^ m : ℤ) : S) • (Y_alg (S := S) bP bM * Y_alg (S := S) aP aM) =
    ∑ U : Finset (Fin m), ∑ V : Finset (Fin m),
      if U.card = V.card then
        (((shuffleSign Uᶜ U * shuffleSign V Vᶜ *
          (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) : ℤ) : S) *
          (subDet Mpos U V - subDet Mtilde U V)) • normOrd2 (S := S) aP aM bP bM Uᶜ Vᶜ
      else 0 := by
  rw [Y_alg_mul_eq aP aM bP bM Mpos hpos,
    Y_alg_mul_eq bP bM aP aM Mneg hneg]
  conv_lhs => arg 2; arg 2; rw [Finset.sum_comm]
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun V _ => ?_
  by_cases hUV : U.card = V.card
  · rw [if_pos hUV, if_pos hUV.symm, if_pos hUV]
    rw [normOrd2_swap aP aM bP bM Uᶜ Vᶜ hPP hMM, subDet_neg_transpose Mneg Mtilde hrel U V]
    rw [smul_smul, smul_smul, ← sub_smul]
    congr 1
    have hUc : Uᶜ.card = m - U.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hVc : Vᶜ.card = m - V.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hUle : U.card ≤ m := by simpa using U.card_le_univ
    have hm : U.card + (m - U.card) = m := Nat.add_sub_of_le hUle
    have hswapU : shuffleSign U Uᶜ = (-1 : ℤ) ^ (Uᶜ.card * U.card) * shuffleSign Uᶜ U :=
      shuffleSign_swap disjoint_compl_left
    have hswapV : shuffleSign Vᶜ V = (-1 : ℤ) ^ (V.card * Vᶜ.card) * shuffleSign V Vᶜ :=
      shuffleSign_swap disjoint_compl_right
    have hsign_cancel :
        (-1 : ℤ) ^ m * (shuffleSign Vᶜ V * shuffleSign U Uᶜ * (-1 : ℤ) ^ (V.card * (V.card - 1) / 2)) *
          (-1 : ℤ) ^ U.card * (-1 : ℤ) ^ (Uᶜ.card * Vᶜ.card) =
        shuffleSign Uᶜ U * shuffleSign V Vᶜ * (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) := by
      rw [hswapU, hswapV, ← hUV, hUc, hVc, ← hUV]
      have hpar1 : m + (U.card * (m - U.card) + (m - U.card) * U.card) + U.card +
          (m - U.card) * (m - U.card) =
          2 * (U.card * (m - U.card)) + (m - U.card) * (m - U.card + 1) + 2 * U.card := by
        nlinarith only [hm]
      have heven : Even ((m - U.card) * (m - U.card + 1)) := Nat.even_mul_succ_self (m - U.card)
      obtain ⟨q, hq⟩ := heven
      have hpow1 : (-1 : ℤ) ^ (m + (U.card * (m - U.card) + (m - U.card) * U.card) +
          U.card + (m - U.card) * (m - U.card)) = 1 := by
        rw [hpar1, hq]
        have : 2 * (U.card * (m - U.card)) + (q + q) + 2 * U.card =
            2 * (U.card * (m - U.card) + q + U.card) := by omega
        rw [this, pow_mul]; norm_num
      calc (-1 : ℤ) ^ m *
            (((-1 : ℤ) ^ (U.card * (m - U.card)) * shuffleSign V Vᶜ) *
              ((-1 : ℤ) ^ ((m - U.card) * U.card) * shuffleSign Uᶜ U) *
              (-1 : ℤ) ^ (U.card * (U.card - 1) / 2)) *
            (-1 : ℤ) ^ U.card * (-1 : ℤ) ^ ((m - U.card) * (m - U.card))
          = (-1 : ℤ) ^ (m + (U.card * (m - U.card) + (m - U.card) * U.card) +
              U.card + (m - U.card) * (m - U.card)) *
            (shuffleSign Uᶜ U * shuffleSign V Vᶜ * (-1 : ℤ) ^ (U.card * (U.card - 1) / 2)) := by
            rw [pow_add, pow_add, pow_add, pow_add]; ring
        _ = shuffleSign Uᶜ U * shuffleSign V Vᶜ * (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) := by
            rw [hpow1, one_mul]
    have hcast :
        ((((-1 : ℤ) ^ m : ℤ) : S) *
          (((shuffleSign Vᶜ V * shuffleSign U Uᶜ * (-1 : ℤ) ^ (V.card * (V.card - 1) / 2) : ℤ) : S) *
            (((-1 : ℤ) ^ U.card : S) * (((-1 : ℤ) ^ (Uᶜ.card * Vᶜ.card) : ℤ) : S)))) =
        ((shuffleSign Uᶜ U * shuffleSign V Vᶜ * (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) : ℤ) : S) := by
      have h1 : (((-1 : ℤ) ^ m * (shuffleSign Vᶜ V * shuffleSign U Uᶜ * (-1 : ℤ) ^ (V.card * (V.card - 1) / 2)) *
          (-1 : ℤ) ^ U.card * (-1 : ℤ) ^ (Uᶜ.card * Vᶜ.card) : ℤ) : S) =
        ((shuffleSign Uᶜ U * shuffleSign V Vᶜ * (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) : ℤ) : S) :=
        congrArg (Int.cast : ℤ → S) hsign_cancel
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc] using h1
    calc ((shuffleSign Uᶜ U * shuffleSign V Vᶜ * (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) : ℤ) : S) *
          subDet Mpos U V -
          (((-1 : ℤ) ^ m : ℤ) : S) *
            (((shuffleSign Vᶜ V * shuffleSign U Uᶜ * (-1 : ℤ) ^ (V.card * (V.card - 1) / 2) : ℤ) : S) *
              (((-1 : ℤ) ^ U.card : S) * subDet Mtilde U V)) *
            (((-1 : ℤ) ^ (Uᶜ.card * Vᶜ.card) : ℤ) : S)
        = ((shuffleSign Uᶜ U * shuffleSign V Vᶜ * (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) : ℤ) : S) *
            subDet Mpos U V -
          (((((-1 : ℤ) ^ m : ℤ) : S) *
            (((shuffleSign Vᶜ V * shuffleSign U Uᶜ * (-1 : ℤ) ^ (V.card * (V.card - 1) / 2) : ℤ) : S) *
              (((-1 : ℤ) ^ U.card : S) * (((-1 : ℤ) ^ (Uᶜ.card * Vᶜ.card) : ℤ) : S)))) *
            subDet Mtilde U V) := by ring
      _ = ((shuffleSign Uᶜ U * shuffleSign V Vᶜ * (-1 : ℤ) ^ (U.card * (U.card - 1) / 2) : ℤ) : S) *
            (subDet Mpos U V - subDet Mtilde U V) := by rw [hcast]; ring
  · rw [if_neg hUV, if_neg (Ne.symm hUV), if_neg hUV, smul_zero, sub_zero]

/-! ## Section 3: Bivariate Laurent Polynomials and Truncated Rational Expansions -/

/-- Bivariate Laurent polynomials `ℤ[z, z⁻¹, w, w⁻¹]`. -/
abbrev LPoly : Type := AddMonoidAlgebra ℤ (ℤ × ℤ)

/-- Monomial `z^a w^b` in `LPoly`. -/
def monom (a b : ℤ) : LPoly :=
  AddMonoidAlgebra.single (a, b) (1 : ℤ)

def Z : LPoly := monom 1 0
def W : LPoly := monom 0 1
def Zpow (a : ℤ) : LPoly := monom a 0
def Wpow (b : ℤ) : LPoly := monom 0 b

lemma monom_mul_monom (a₁ b₁ a₂ b₂ : ℤ) :
    monom a₁ b₁ * monom a₂ b₂ = monom (a₁ + a₂) (b₁ + b₂) := by
  unfold monom
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rfl

lemma Zpow_mul_Wpow (a b : ℤ) : Zpow a * Wpow b = monom a b := by
  unfold Zpow Wpow
  rw [monom_mul_monom, add_zero, zero_add]

lemma monom_coeff (a b x y : ℤ) :
    (monom a b).coeff (x, y) = if a = x ∧ b = y then 1 else 0 := by
  unfold monom
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [Prod.mk.injEq]

lemma lpoly_one_coeff (x y : ℤ) : (1 : LPoly).coeff (x, y) = if x = 0 ∧ y = 0 then 1 else 0 := by
  have h1 : (1 : LPoly) = monom 0 0 := rfl
  rw [h1, monom_coeff]
  simp [eq_comm]

lemma lpoly_zsmul_coeff (c : ℤ) (f : LPoly) (x : ℤ × ℤ) :
    (c • f).coeff x = c * f.coeff x :=
  AddMonoidAlgebra.coeff_smul_apply c f x

lemma lpoly_mul_coeff_right (f g : LPoly) (x : ℤ × ℤ) :
    (f * g).coeff x = ∑ q ∈ g.coeff.support, f.coeff (x - q) * g.coeff q := by
  rw [AddMonoidAlgebra.coeff_mul_apply_right, Finsupp.sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sub_eq_add_neg]

lemma lpoly_mul_coeff_left (f g : LPoly) (x : ℤ × ℤ) :
    (f * g).coeff x = ∑ p ∈ f.coeff.support, f.coeff p * g.coeff (x - p) := by
  rw [mul_comm, lpoly_mul_coeff_right]
  refine Finset.sum_congr rfl fun p _ => mul_comm _ _

lemma lpoly_Z_sub_W_mul_coeff (f : LPoly) (a b : ℤ) :
    ((Z - W) * f).coeff (a, b) = f.coeff (a - 1, b) - f.coeff (a, b - 1) := by
  rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have hZ : (Z * f).coeff (a, b) = f.coeff (a - 1, b) := by
    unfold Z monom
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
    congr 1; ext <;> simp [sub_eq_add_neg, add_comm]
  have hW : (W * f).coeff (a, b) = f.coeff (a, b - 1) := by
    unfold W monom
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
    congr 1; ext <;> simp [sub_eq_add_neg, add_comm]
  rw [hZ, hW]

/-- Two bivariate Laurent polynomials agree on all `W`-degrees `≤ N`. -/
def AgreeBelowW (N : ℤ) (f g : LPoly) : Prop :=
  ∀ a b : ℤ, b ≤ N → f.coeff (a, b) = g.coeff (a, b)

/-- Two bivariate Laurent polynomials agree on all `Z`-degrees `≤ N`. -/
def AgreeBelowZ (N : ℤ) (f g : LPoly) : Prop :=
  ∀ a b : ℤ, a ≤ N → f.coeff (a, b) = g.coeff (a, b)

/-- A bivariate Laurent polynomial is supported on `W`-degrees `≥ B`. -/
def SuppWGe (B : ℤ) (f : LPoly) : Prop :=
  ∀ a b : ℤ, b < B → f.coeff (a, b) = 0

/-- A bivariate Laurent polynomial is supported on `Z`-degrees `≥ A`. -/
def SuppZGe (A : ℤ) (f : LPoly) : Prop :=
  ∀ a b : ℤ, a < A → f.coeff (a, b) = 0

lemma AgreeBelowW.refl {N : ℤ} (f : LPoly) : AgreeBelowW N f f := fun _ _ _ => rfl
lemma AgreeBelowW.symm {N : ℤ} {f g : LPoly} (h : AgreeBelowW N f g) : AgreeBelowW N g f :=
  fun a b hb => (h a b hb).symm
lemma AgreeBelowW.trans {N : ℤ} {f g h : LPoly} (h1 : AgreeBelowW N f g)
    (h2 : AgreeBelowW N g h) : AgreeBelowW N f h :=
  fun a b hb => (h1 a b hb).trans (h2 a b hb)
lemma AgreeBelowW.mono {N₁ N₂ : ℤ} {f g : LPoly} (hN : N₁ ≤ N₂) (h : AgreeBelowW N₂ f g) :
    AgreeBelowW N₁ f g := fun a b hb => h a b (le_trans hb hN)

lemma AgreeBelowZ.refl {N : ℤ} (f : LPoly) : AgreeBelowZ N f f := fun _ _ _ => rfl
lemma AgreeBelowZ.symm {N : ℤ} {f g : LPoly} (h : AgreeBelowZ N f g) : AgreeBelowZ N g f :=
  fun a b ha => (h a b ha).symm
lemma AgreeBelowZ.trans {N : ℤ} {f g h : LPoly} (h1 : AgreeBelowZ N f g)
    (h2 : AgreeBelowZ N g h) : AgreeBelowZ N f h :=
  fun a b ha => (h1 a b ha).trans (h2 a b ha)
lemma AgreeBelowZ.mono {N₁ N₂ : ℤ} {f g : LPoly} (hN : N₁ ≤ N₂) (h : AgreeBelowZ N₂ f g) :
    AgreeBelowZ N₁ f g := fun a b ha => h a b (le_trans ha hN)

lemma AgreeBelowW.add {N : ℤ} {f₁ g₁ f₂ g₂ : LPoly}
    (h1 : AgreeBelowW N f₁ g₁) (h2 : AgreeBelowW N f₂ g₂) :
    AgreeBelowW N (f₁ + f₂) (g₁ + g₂) := by
  intro a b hb; simp [AddMonoidAlgebra.coeff_add, h1 a b hb, h2 a b hb]

lemma AgreeBelowZ.add {N : ℤ} {f₁ g₁ f₂ g₂ : LPoly}
    (h1 : AgreeBelowZ N f₁ g₁) (h2 : AgreeBelowZ N f₂ g₂) :
    AgreeBelowZ N (f₁ + f₂) (g₁ + g₂) := by
  intro a b ha; simp [AddMonoidAlgebra.coeff_add, h1 a b ha, h2 a b ha]

lemma AgreeBelowW.zsmul {N : ℤ} (c : ℤ) {f g : LPoly} (h : AgreeBelowW N f g) :
    AgreeBelowW N (c • f) (c • g) := by
  intro a b hb; rw [lpoly_zsmul_coeff, lpoly_zsmul_coeff, h a b hb]

lemma AgreeBelowZ.zsmul {N : ℤ} (c : ℤ) {f g : LPoly} (h : AgreeBelowZ N f g) :
    AgreeBelowZ N (c • f) (c • g) := by
  intro a b ha; rw [lpoly_zsmul_coeff, lpoly_zsmul_coeff, h a b ha]

lemma AgreeBelowW.sum {ι : Type*} {s : Finset ι} {N : ℤ} {f g : ι → LPoly}
    (h : ∀ i ∈ s, AgreeBelowW N (f i) (g i)) :
    AgreeBelowW N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro a b hb
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i hi => h i hi a b hb

lemma AgreeBelowZ.sum {ι : Type*} {s : Finset ι} {N : ℤ} {f g : ι → LPoly}
    (h : ∀ i ∈ s, AgreeBelowZ N (f i) (g i)) :
    AgreeBelowZ N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro a b ha
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i hi => h i hi a b ha

lemma SuppWGe.mul {B₁ B₂ : ℤ} {f g : LPoly} (hf : SuppWGe B₁ f) (hg : SuppWGe B₂ g) :
    SuppWGe (B₁ + B₂) (f * g) := by
  intro a b hb
  rw [lpoly_mul_coeff_right]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq2 : B₂ ≤ q.2 := by
    by_contra hlt; push Not at hlt
    exact (Finsupp.mem_support_iff.mp hq) (hg q.1 q.2 hlt)
  have hf0 : f.coeff ((a, b) - q) = 0 := hf (a - q.1) (b - q.2) (by omega)
  rw [hf0, zero_mul]

lemma SuppZGe.mul {A₁ A₂ : ℤ} {f g : LPoly} (hf : SuppZGe A₁ f) (hg : SuppZGe A₂ g) :
    SuppZGe (A₁ + A₂) (f * g) := by
  intro a b ha
  rw [lpoly_mul_coeff_right]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq1 : A₂ ≤ q.1 := by
    by_contra hlt; push Not at hlt
    exact (Finsupp.mem_support_iff.mp hq) (hg q.1 q.2 hlt)
  have hf0 : f.coeff ((a, b) - q) = 0 := hf (a - q.1) (b - q.2) (by omega)
  rw [hf0, zero_mul]

lemma SuppWGe.add {B : ℤ} {f g : LPoly} (hf : SuppWGe B f) (hg : SuppWGe B g) :
    SuppWGe B (f + g) := fun a b hb => by simp [AddMonoidAlgebra.coeff_add, hf a b hb, hg a b hb]

lemma SuppZGe.add {A : ℤ} {f g : LPoly} (hf : SuppZGe A f) (hg : SuppZGe A g) :
    SuppZGe A (f + g) := fun a b ha => by simp [AddMonoidAlgebra.coeff_add, hf a b ha, hg a b ha]

lemma SuppWGe.zsmul {B : ℤ} (c : ℤ) {f : LPoly} (hf : SuppWGe B f) :
    SuppWGe B (c • f) := fun a b hb => by rw [lpoly_zsmul_coeff, hf a b hb, mul_zero]

lemma SuppZGe.zsmul {A : ℤ} (c : ℤ) {f : LPoly} (hf : SuppZGe A f) :
    SuppZGe A (c • f) := fun a b ha => by rw [lpoly_zsmul_coeff, hf a b ha, mul_zero]

lemma SuppWGe.sum {ι : Type*} {s : Finset ι} {B : ℤ} {f : ι → LPoly}
    (hf : ∀ i ∈ s, SuppWGe B (f i)) : SuppWGe B (∑ i ∈ s, f i) := by
  intro a b hb
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi a b hb

lemma SuppZGe.sum {ι : Type*} {s : Finset ι} {A : ℤ} {f : ι → LPoly}
    (hf : ∀ i ∈ s, SuppZGe A (f i)) : SuppZGe A (∑ i ∈ s, f i) := by
  intro a b ha
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi a b ha

lemma SuppWGe.mono {B₁ B₂ : ℤ} {f : LPoly} (h : B₁ ≤ B₂) (hf : SuppWGe B₂ f) :
    SuppWGe B₁ f := fun a b hb => hf a b (lt_of_lt_of_le hb h)

lemma SuppZGe.mono {A₁ A₂ : ℤ} {f : LPoly} (h : A₁ ≤ A₂) (hf : SuppZGe A₂ f) :
    SuppZGe A₁ f := fun a b ha => hf a b (lt_of_lt_of_le ha h)

lemma suppWGe_one : SuppWGe 0 (1 : LPoly) := fun a b hb => by
  rw [lpoly_one_coeff]; simp [ne_of_lt hb]

lemma suppZGe_one : SuppZGe 0 (1 : LPoly) := fun a b ha => by
  rw [lpoly_one_coeff]; simp [ne_of_lt ha]

lemma suppWGe_Z_sub_W : SuppWGe 0 (Z - W) := fun a b hb => by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have h1 : Z.coeff (a, b) = 0 := by rw [Z, monom_coeff]; simp [ne_of_gt hb]
  have h2 : W.coeff (a, b) = 0 := by rw [W, monom_coeff]; simp [show (1 : ℤ) ≠ b by omega]
  rw [h1, h2, sub_zero]

lemma suppZGe_Z_sub_W : SuppZGe 0 (Z - W) := fun a b ha => by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have h1 : Z.coeff (a, b) = 0 := by rw [Z, monom_coeff]; simp [show (1 : ℤ) ≠ a by omega]
  have h2 : W.coeff (a, b) = 0 := by rw [W, monom_coeff]; simp [ne_of_gt ha]
  rw [h1, h2, sub_zero]

lemma AgreeBelowW.mul_right {N B : ℤ} {f g h : LPoly}
    (hfg : AgreeBelowW (N - B) f g) (hh : SuppWGe B h) :
    AgreeBelowW N (f * h) (g * h) := by
  intro a b hb
  rw [lpoly_mul_coeff_right, lpoly_mul_coeff_right]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq2 : B ≤ q.2 := by
    by_contra hlt; push Not at hlt
    exact (Finsupp.mem_support_iff.mp hq) (hh q.1 q.2 hlt)
  congr 1
  exact hfg (a - q.1) (b - q.2) (by omega)

lemma AgreeBelowW.mul_left {N B : ℤ} {f g h : LPoly}
    (hfg : AgreeBelowW (N - B) f g) (hh : SuppWGe B h) :
    AgreeBelowW N (h * f) (h * g) := by
  rw [mul_comm h f, mul_comm h g]
  exact hfg.mul_right hh

lemma AgreeBelowZ.mul_right {N A : ℤ} {f g h : LPoly}
    (hfg : AgreeBelowZ (N - A) f g) (hh : SuppZGe A h) :
    AgreeBelowZ N (f * h) (g * h) := by
  intro a b ha
  rw [lpoly_mul_coeff_right, lpoly_mul_coeff_right]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : A ≤ q.1 := by
    by_contra hlt; push Not at hlt
    exact (Finsupp.mem_support_iff.mp hq) (hh q.1 q.2 hlt)
  congr 1
  exact hfg (a - q.1) (b - q.2) (by omega)

lemma AgreeBelowZ.mul_left {N A : ℤ} {f g h : LPoly}
    (hfg : AgreeBelowZ (N - A) f g) (hh : SuppZGe A h) :
    AgreeBelowZ N (h * f) (h * g) := by
  rw [mul_comm h f, mul_comm h g]
  exact hfg.mul_right hh

lemma AgreeBelowW.mul_nonneg {N : ℤ} {f₁ g₁ f₂ g₂ : LPoly}
    (h1 : AgreeBelowW N f₁ g₁) (h2 : AgreeBelowW N f₂ g₂)
    (sf₂ : SuppWGe 0 f₂) (sg₁ : SuppWGe 0 g₁) :
    AgreeBelowW N (f₁ * f₂) (g₁ * g₂) :=
  ((h1.mono (by omega : N - 0 ≤ N)).mul_right sf₂).trans
    ((h2.mono (by omega : N - 0 ≤ N)).mul_left sg₁)

lemma AgreeBelowZ.mul_nonneg {N : ℤ} {f₁ g₁ f₂ g₂ : LPoly}
    (h1 : AgreeBelowZ N f₁ g₁) (h2 : AgreeBelowZ N f₂ g₂)
    (sf₂ : SuppZGe 0 f₂) (sg₁ : SuppZGe 0 g₁) :
    AgreeBelowZ N (f₁ * f₂) (g₁ * g₂) :=
  ((h1.mono (by omega : N - 0 ≤ N)).mul_right sf₂).trans
    ((h2.mono (by omega : N - 0 ≤ N)).mul_left sg₁)

/-- Truncated expansion of `(z - w)^{-d}` in `w / z` up to `w^N`. -/
def Fpos (d N : ℕ) : LPoly :=
  ∑ q ∈ Finset.range (N + 1),
    (Nat.choose (q + d - 1) (d - 1) : ℤ) • monom (-(q : ℤ) - (d : ℤ)) (q : ℤ)

/-- Truncated expansion of `(z - w)^{-d}` in `z / w` up to `z^N`. -/
def Fneg (d N : ℕ) : LPoly :=
  (-1 : ℤ) ^ d • ∑ p ∈ Finset.range (N + 1),
    (Nat.choose (p + d - 1) (d - 1) : ℤ) • monom (p : ℤ) (-(p : ℤ) - (d : ℤ))

lemma Fpos_coeff (d N : ℕ) (a b : ℤ) :
    (Fpos d N).coeff (a, b) =
      if 0 ≤ b ∧ b ≤ N ∧ a = -b - (d : ℤ) then
        (Nat.choose (b.toNat + d - 1) (d - 1) : ℤ)
      else 0 := by
  unfold Fpos
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hrew : ∀ q ∈ Finset.range (N + 1),
      ((Nat.choose (q + d - 1) (d - 1) : ℤ) • monom (-(q : ℤ) - (d : ℤ)) (q : ℤ)).coeff (a, b) =
      (Nat.choose (q + d - 1) (d - 1) : ℤ) *
        (if -(q : ℤ) - (d : ℤ) = a ∧ (q : ℤ) = b then 1 else 0) := by
    intro q _
    rw [lpoly_zsmul_coeff, monom_coeff]
  rw [Finset.sum_congr rfl hrew]
  by_cases h : 0 ≤ b ∧ b ≤ N ∧ a = -b - (d : ℤ)
  · rw [if_pos h]
    rcases h with ⟨hb0, hbN, ha⟩
    have hq_mem : b.toNat ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single b.toNat]
    · have hbq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
      simp [hbq, ha]
    · intro q _ hne
      have : ¬(-(q : ℤ) - (d : ℤ) = a ∧ (q : ℤ) = b) := fun ⟨_, hqb⟩ => hne (by omega)
      simp [this]
    · intro hnot; exact absurd hq_mem hnot
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.mem_range] at hq
    have : ¬(-(q : ℤ) - (d : ℤ) = a ∧ (q : ℤ) = b) := by
      rintro ⟨h1, rfl⟩
      exact h ⟨Int.natCast_nonneg q, by omega, h1.symm⟩
    simp [this]

lemma Fneg_coeff (d N : ℕ) (a b : ℤ) :
    (Fneg d N).coeff (a, b) =
      if 0 ≤ a ∧ a ≤ N ∧ b = -a - (d : ℤ) then
        (-1 : ℤ) ^ d * (Nat.choose (a.toNat + d - 1) (d - 1) : ℤ)
      else 0 := by
  unfold Fneg
  rw [lpoly_zsmul_coeff, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hrew : ∀ p ∈ Finset.range (N + 1),
      ((Nat.choose (p + d - 1) (d - 1) : ℤ) • monom (p : ℤ) (-(p : ℤ) - (d : ℤ))).coeff (a, b) =
      (Nat.choose (p + d - 1) (d - 1) : ℤ) *
        (if (p : ℤ) = a ∧ -(p : ℤ) - (d : ℤ) = b then 1 else 0) := by
    intro p _
    rw [lpoly_zsmul_coeff, monom_coeff]
  rw [Finset.sum_congr rfl hrew]
  by_cases h : 0 ≤ a ∧ a ≤ N ∧ b = -a - (d : ℤ)
  · rw [if_pos h]
    rcases h with ⟨ha0, haN, hb⟩
    have hp_mem : a.toNat ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single a.toNat]
    · have hap : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
      simp [hap, hb]
    · intro p _ hne
      have : ¬((p : ℤ) = a ∧ -(p : ℤ) - (d : ℤ) = b) := fun ⟨hpa, _⟩ => hne (by omega)
      simp [this]
    · intro hnot; exact absurd hp_mem hnot
  · rw [if_neg h]
    have hsum : ∑ p ∈ Finset.range (N + 1),
        (Nat.choose (p + d - 1) (d - 1) : ℤ) *
          (if (p : ℤ) = a ∧ -(p : ℤ) - (d : ℤ) = b then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_range] at hp
      have : ¬((p : ℤ) = a ∧ -(p : ℤ) - (d : ℤ) = b) := by
        rintro ⟨rfl, h2⟩
        exact h ⟨Int.natCast_nonneg p, by omega, h2.symm⟩
      simp [this]
    rw [hsum, mul_zero]

lemma suppWGe_Fpos (d N : ℕ) : SuppWGe 0 (Fpos d N) := by
  intro a b hb
  rw [Fpos_coeff, if_neg]
  omega

lemma suppZGe_Fneg (d N : ℕ) : SuppZGe 0 (Fneg d N) := by
  intro a b ha
  rw [Fneg_coeff, if_neg]
  omega

/-- Stars-and-bars hockey-stick identity:
`∑_{j = 0}^q C(j + r, r) = C(q + r + 1, r + 1)`. -/
lemma sum_choose_hockey (q r : ℕ) :
    ∑ j ∈ Finset.range (q + 1), Nat.choose (j + r) r = Nat.choose (q + r + 1) (r + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : q + 1 + r + 1 = (q + r + 1) + 1 := by omega
    have h2 : q + 1 + r = q + r + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (q + r + 1) r, add_comm]

/-- Stars-and-bars Chu–Vandermonde identity:
`∑_{j = 0}^q C(j + r₁, r₁) * C(q - j + r₂, r₂) = C(q + r₁ + r₂ + 1, r₁ + r₂ + 1)`. -/
lemma sum_choose_stars_bars (r₁ r₂ q : ℕ) :
    ∑ j ∈ Finset.range (q + 1),
      Nat.choose (j + r₁) r₁ * Nat.choose (q - j + r₂) r₂ =
    Nat.choose (q + r₁ + r₂ + 1) (r₁ + r₂ + 1) := by
  induction r₁ generalizing q with
  | zero =>
    simp only [Nat.add_zero, Nat.choose_zero_right, one_mul, zero_add]
    have hrev : ∑ j ∈ Finset.range (q + 1), Nat.choose (q - j + r₂) r₂ =
        ∑ j ∈ Finset.range (q + 1), Nat.choose (j + r₂) r₂ := by
      refine Finset.sum_bij (fun j _ => q - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro j hj; rw [Finset.mem_range] at hj; exact ⟨q - j, by rw [Finset.mem_range]; omega, by omega⟩
      · intro j _; rfl
    rw [hrev, sum_choose_hockey]
  | succ r₁ ih_r =>
    induction q with
    | zero => simp
    | succ q ih_q =>
      have hsplit : ∀ j ∈ Finset.range (q + 1 + 1),
          Nat.choose (j + (r₁ + 1)) (r₁ + 1) * Nat.choose (q + 1 - j + r₂) r₂ =
          Nat.choose (j + r₁) r₁ * Nat.choose (q + 1 - j + r₂) r₂ +
          (if j = 0 then 0 else Nat.choose (j - 1 + (r₁ + 1)) (r₁ + 1) * Nat.choose (q + 1 - j + r₂) r₂) := by
        intro j _
        cases j with
        | zero => simp
        | succ j =>
          have h1 : j + 1 + (r₁ + 1) = (j + 1 + r₁) + 1 := by omega
          have h2 : j + 1 - 1 + (r₁ + 1) = j + 1 + r₁ := by omega
          rw [if_neg (Nat.succ_ne_zero j), h1, h2, Nat.choose_succ_succ, add_mul]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih_r (q + 1)]
      have hshift :
          ∑ j ∈ Finset.range (q + 1 + 1),
            (if j = 0 then 0 else Nat.choose (j - 1 + (r₁ + 1)) (r₁ + 1) * Nat.choose (q + 1 - j + r₂) r₂) =
          ∑ j ∈ Finset.range (q + 1),
            Nat.choose (j + (r₁ + 1)) (r₁ + 1) * Nat.choose (q - j + r₂) r₂ := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : q + 1 - (j + 1) = q - j := by omega
        rw [this]
      rw [hshift, ih_q]
      have h1 : q + 1 + (r₁ + 1) + r₂ + 1 = (q + 1 + r₁ + r₂ + 1) + 1 := by omega
      have h2 : q + (r₁ + 1) + r₂ + 1 = q + 1 + r₁ + r₂ + 1 := by omega
      have h3 : r₁ + 1 + r₂ + 1 = (r₁ + r₂ + 1) + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (q + 1 + r₁ + r₂ + 1) (r₁ + r₂ + 1)]

lemma Fpos_mul_agreeBelowW {d₁ d₂ N₁ N₂ N : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hN₁ : N ≤ N₁) (hN₂ : N ≤ N₂) :
    AgreeBelowW (N : ℤ) (Fpos d₁ N₁ * Fpos d₂ N₂) (Fpos (d₁ + d₂) N) := by
  intro a b hb
  rw [Fpos_coeff]
  by_cases hb0 : 0 ≤ b
  · set q : ℕ := b.toNat
    have hbq : (q : ℤ) = b := Int.toNat_of_nonneg hb0
    have hqN : q ≤ N := by omega
    rw [lpoly_mul_coeff_right]
    have hsum :
        ∑ p ∈ (Fpos d₂ N₂).coeff.support, (Fpos d₁ N₁).coeff ((a, b) - p) * (Fpos d₂ N₂).coeff p =
        ∑ q₂ ∈ Finset.range (q + 1),
          (Fpos d₁ N₁).coeff (a - (-(q₂ : ℤ) - (d₂ : ℤ)), (q - q₂ : ℕ)) *
            (Nat.choose (q₂ + d₂ - 1) (d₂ - 1) : ℤ) := by
      have hsub : (Fpos d₂ N₂).coeff.support ⊆
          (Finset.range (N₂ + 1)).image (fun q₂ : ℕ => (-(q₂ : ℤ) - (d₂ : ℤ), (q₂ : ℤ))) := by
        intro p hp
        have hne : (Fpos d₂ N₂).coeff p ≠ 0 := Finsupp.mem_support_iff.mp hp
        rcases p with ⟨x, y⟩
        rw [Fpos_coeff] at hne
        split_ifs at hne with hy
        · rw [Finset.mem_image]
          refine ⟨y.toNat, by rw [Finset.mem_range]; omega, ?_⟩
          have hy' : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy.1
          ext <;> simp [hy', hy.2.2]
        · exact absurd rfl hne
      rw [Finset.sum_subset hsub]
      · rw [Finset.sum_image (by intro x _ y _ h; simp only [Prod.mk.injEq] at h; omega)]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : q + 1 ≤ N₂ + 1))]
        · refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
          rw [Finset.mem_range] at hq₂
          have hval : (Fpos d₂ N₂).coeff (-(q₂ : ℤ) - (d₂ : ℤ), (q₂ : ℤ)) =
              (Nat.choose (q₂ + d₂ - 1) (d₂ - 1) : ℤ) := by
            rw [Fpos_coeff, if_pos ⟨Int.natCast_nonneg q₂, by omega, rfl⟩]
            simp
          rw [hval]
          have hsub_y : b - (q₂ : ℤ) = ((q - q₂ : ℕ) : ℤ) := by omega
          change (Fpos d₁ N₁).coeff (a - (-(q₂ : ℤ) - (d₂ : ℤ)), b - (q₂ : ℤ)) * _ = _
          rw [hsub_y]
        · intro q₂ hq₂ hnot
          rw [Finset.mem_range] at hq₂ hnot
          have hlt : b - (q₂ : ℤ) < 0 := by omega
          have hf0 : (Fpos d₁ N₁).coeff ((a, b) - (-(q₂ : ℤ) - (d₂ : ℤ), (q₂ : ℤ))) = 0 :=
            suppWGe_Fpos d₁ N₁ _ _ hlt
          rw [hf0, zero_mul]
      · intro p _ hnot
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
    rw [hsum]
    by_cases ha : a = -b - ((d₁ + d₂ : ℕ) : ℤ)
    · rw [if_pos ⟨hb0, hb, ha⟩]
      have hterm : ∀ q₂ ∈ Finset.range (q + 1),
          (Fpos d₁ N₁).coeff (a - (-(q₂ : ℤ) - (d₂ : ℤ)), (q - q₂ : ℕ)) *
            (Nat.choose (q₂ + d₂ - 1) (d₂ - 1) : ℤ) =
          (Nat.choose ((q - q₂) + d₁ - 1) (d₁ - 1) : ℤ) *
            (Nat.choose (q₂ + d₂ - 1) (d₂ - 1) : ℤ) := by
        intro q₂ hq₂
        rw [Finset.mem_range] at hq₂
        rw [Fpos_coeff, if_pos]
        · simp
        · refine ⟨Int.natCast_nonneg _, by omega, by push_cast at ha ⊢; omega⟩
      rw [Finset.sum_congr rfl hterm]
      have hrev :
          ∑ q₂ ∈ Finset.range (q + 1),
            Nat.choose (q - q₂ + d₁ - 1) (d₁ - 1) * Nat.choose (q₂ + d₂ - 1) (d₂ - 1) =
          ∑ j ∈ Finset.range (q + 1),
            Nat.choose (j + (d₁ - 1)) (d₁ - 1) * Nat.choose (q - j + (d₂ - 1)) (d₂ - 1) := by
        refine Finset.sum_bij (fun q₂ _ => q - q₂) ?_ ?_ ?_ ?_
        · intro q₂ hq₂; rw [Finset.mem_range] at hq₂ ⊢; omega
        · intro x hx y hy h; rw [Finset.mem_range] at hx hy; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨q - j, by rw [Finset.mem_range]; omega, by omega⟩
        · intro q₂ hq₂
          rw [Finset.mem_range] at hq₂
          have e1 : q - q₂ + d₁ - 1 = q - q₂ + (d₁ - 1) := by omega
          have e2 : q₂ + d₂ - 1 = q - (q - q₂) + (d₂ - 1) := by omega
          rw [e1, e2]
      have hnat :
          ∑ q₂ ∈ Finset.range (q + 1),
            Nat.choose (q - q₂ + d₁ - 1) (d₁ - 1) * Nat.choose (q₂ + d₂ - 1) (d₂ - 1) =
          Nat.choose (q + (d₁ + d₂) - 1) (d₁ + d₂ - 1) := by
        rw [hrev, sum_choose_stars_bars]
        have e1 : q + (d₁ - 1) + (d₂ - 1) + 1 = q + (d₁ + d₂) - 1 := by omega
        have e2 : (d₁ - 1) + (d₂ - 1) + 1 = d₁ + d₂ - 1 := by omega
        rw [e1, e2]
      exact_mod_cast hnat
    · rw [if_neg (by intro h; exact ha h.2.2)]
      refine Finset.sum_eq_zero fun q₂ hq₂ => ?_
      rw [Finset.mem_range] at hq₂
      rw [Fpos_coeff, if_neg]
      · simp
      · intro hc; exact ha (by push_cast; omega)
  · rw [if_neg (by intro h; exact hb0 h.1)]
    exact (suppWGe_Fpos d₁ N₁).mul (suppWGe_Fpos d₂ N₂) a b (by omega)

lemma Fneg_mul_agreeBelowZ {d₁ d₂ N₁ N₂ N : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hN₁ : N ≤ N₁) (hN₂ : N ≤ N₂) :
    AgreeBelowZ (N : ℤ) (Fneg d₁ N₁ * Fneg d₂ N₂) (Fneg (d₁ + d₂) N) := by
  intro a b ha
  rw [Fneg_coeff]
  by_cases ha0 : 0 ≤ a
  · set p : ℕ := a.toNat
    have hap : (p : ℤ) = a := Int.toNat_of_nonneg ha0
    have hpN : p ≤ N := by omega
    rw [lpoly_mul_coeff_right]
    have hsum :
        ∑ q ∈ (Fneg d₂ N₂).coeff.support, (Fneg d₁ N₁).coeff ((a, b) - q) * (Fneg d₂ N₂).coeff q =
        ∑ p₂ ∈ Finset.range (p + 1),
          (Fneg d₁ N₁).coeff ((p - p₂ : ℕ), b - (-(p₂ : ℤ) - (d₂ : ℤ))) *
            ((-1 : ℤ) ^ d₂ * (Nat.choose (p₂ + d₂ - 1) (d₂ - 1) : ℤ)) := by
      have hsub : (Fneg d₂ N₂).coeff.support ⊆
          (Finset.range (N₂ + 1)).image (fun p₂ : ℕ => ((p₂ : ℤ), -(p₂ : ℤ) - (d₂ : ℤ))) := by
        intro q hq
        have hne : (Fneg d₂ N₂).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
        rcases q with ⟨x, y⟩
        rw [Fneg_coeff] at hne
        split_ifs at hne with hx
        · rw [Finset.mem_image]
          refine ⟨x.toNat, by rw [Finset.mem_range]; omega, ?_⟩
          have hx' : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.1
          ext <;> simp [hx', hx.2.2]
        · exact absurd rfl hne
      rw [Finset.sum_subset hsub]
      · rw [Finset.sum_image (by intro x _ y _ h; simp only [Prod.mk.injEq] at h; omega)]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : p + 1 ≤ N₂ + 1))]
        · refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
          rw [Finset.mem_range] at hp₂
          have hval : (Fneg d₂ N₂).coeff ((p₂ : ℤ), -(p₂ : ℤ) - (d₂ : ℤ)) =
              (-1 : ℤ) ^ d₂ * (Nat.choose (p₂ + d₂ - 1) (d₂ - 1) : ℤ) := by
            rw [Fneg_coeff, if_pos ⟨Int.natCast_nonneg p₂, by omega, rfl⟩]
            simp
          rw [hval]
          have hsub_x : a - (p₂ : ℤ) = ((p - p₂ : ℕ) : ℤ) := by omega
          change (Fneg d₁ N₁).coeff (a - (p₂ : ℤ), b - (-(p₂ : ℤ) - (d₂ : ℤ))) * _ = _
          rw [hsub_x]
        · intro p₂ hp₂ hnot
          rw [Finset.mem_range] at hp₂ hnot
          have hlt : a - (p₂ : ℤ) < 0 := by omega
          have hf0 : (Fneg d₁ N₁).coeff ((a, b) - ((p₂ : ℤ), -(p₂ : ℤ) - (d₂ : ℤ))) = 0 :=
            suppZGe_Fneg d₁ N₁ _ _ hlt
          rw [hf0, zero_mul]
      · intro q _ hnot
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
    rw [hsum]
    by_cases hb : b = -a - ((d₁ + d₂ : ℕ) : ℤ)
    · rw [if_pos ⟨ha0, ha, hb⟩]
      have hterm : ∀ p₂ ∈ Finset.range (p + 1),
          (Fneg d₁ N₁).coeff ((p - p₂ : ℕ), b - (-(p₂ : ℤ) - (d₂ : ℤ))) *
            ((-1 : ℤ) ^ d₂ * (Nat.choose (p₂ + d₂ - 1) (d₂ - 1) : ℤ)) =
          (-1 : ℤ) ^ (d₁ + d₂) *
            ((Nat.choose ((p - p₂) + d₁ - 1) (d₁ - 1) : ℤ) *
              (Nat.choose (p₂ + d₂ - 1) (d₂ - 1) : ℤ)) := by
        intro p₂ hp₂
        rw [Finset.mem_range] at hp₂
        rw [Fneg_coeff, if_pos]
        · simp only [Int.toNat_natCast, pow_add]; ring
        · refine ⟨Int.natCast_nonneg _, by omega, by push_cast at hb ⊢; omega⟩
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      have hrev :
          ∑ p₂ ∈ Finset.range (p + 1),
            Nat.choose (p - p₂ + d₁ - 1) (d₁ - 1) * Nat.choose (p₂ + d₂ - 1) (d₂ - 1) =
          ∑ j ∈ Finset.range (p + 1),
            Nat.choose (j + (d₁ - 1)) (d₁ - 1) * Nat.choose (p - j + (d₂ - 1)) (d₂ - 1) := by
        refine Finset.sum_bij (fun p₂ _ => p - p₂) ?_ ?_ ?_ ?_
        · intro p₂ hp₂; rw [Finset.mem_range] at hp₂ ⊢; omega
        · intro x hx y hy h; rw [Finset.mem_range] at hx hy; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨p - j, by rw [Finset.mem_range]; omega, by omega⟩
        · intro p₂ hp₂
          rw [Finset.mem_range] at hp₂
          have e1 : p - p₂ + d₁ - 1 = p - p₂ + (d₁ - 1) := by omega
          have e2 : p₂ + d₂ - 1 = p - (p - p₂) + (d₂ - 1) := by omega
          rw [e1, e2]
      have hnat :
          ∑ p₂ ∈ Finset.range (p + 1),
            Nat.choose (p - p₂ + d₁ - 1) (d₁ - 1) * Nat.choose (p₂ + d₂ - 1) (d₂ - 1) =
          Nat.choose (p + (d₁ + d₂) - 1) (d₁ + d₂ - 1) := by
        rw [hrev, sum_choose_stars_bars]
        have e1 : p + (d₁ - 1) + (d₂ - 1) + 1 = p + (d₁ + d₂) - 1 := by omega
        have e2 : (d₁ - 1) + (d₂ - 1) + 1 = d₁ + d₂ - 1 := by omega
        rw [e1, e2]
      exact_mod_cast hnat
    · rw [if_neg (by intro h; exact hb h.2.2)]
      refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
      rw [Finset.mem_range] at hp₂
      rw [Fneg_coeff, if_neg]
      · simp
      · intro hc; exact hb (by push_cast; omega)
  · rw [if_neg (by intro h; exact ha0 h.1)]
    exact (suppZGe_Fneg d₁ N₁).mul (suppZGe_Fneg d₂ N₂) a b (by omega)

lemma Z_sub_W_mul_Fpos_one (N : ℕ) :
    AgreeBelowW (N : ℤ) ((Z - W) * Fpos 1 N) 1 := by
  intro a b hb
  rw [lpoly_Z_sub_W_mul_coeff, Fpos_coeff, Fpos_coeff, lpoly_one_coeff]
  by_cases hb0 : b < 0
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
  · by_cases hbe0 : b = 0
    · subst hbe0
      have hneg2 : ¬ (0 ≤ (0 : ℤ) - 1 ∧ (0 : ℤ) - 1 ≤ (N : ℤ) ∧ a = -((0 : ℤ) - 1) - (1 : ℕ)) := by
        omega
      rw [if_neg hneg2, sub_zero]
      by_cases ha0 : a = 0
      · subst ha0; simp
      · rw [if_neg (by omega), if_neg (by omega)]
    · have hb1 : 1 ≤ b := by omega
      by_cases hab : a = -b
      · subst hab
        rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
        simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]

lemma Z_sub_W_mul_Fpos_succ {d N : ℕ} (hd : 2 ≤ d) :
    AgreeBelowW (N : ℤ) ((Z - W) * Fpos d N) (Fpos (d - 1) N) := by
  intro a b hb
  rw [lpoly_Z_sub_W_mul_coeff, Fpos_coeff, Fpos_coeff, Fpos_coeff]
  by_cases hb0 : b < 0
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
  · by_cases hbe0 : b = 0
    · subst hbe0
      have hneg2 : ¬ (0 ≤ (0 : ℤ) - 1 ∧ (0 : ℤ) - 1 ≤ (N : ℤ) ∧ a = -((0 : ℤ) - 1) - (d : ℤ)) := by
        omega
      rw [if_neg hneg2, sub_zero]
      by_cases ha : a = -((d - 1 : ℕ) : ℤ)
      · rw [if_pos ⟨le_refl 0, hb, by omega⟩, if_pos ⟨le_refl 0, hb, by omega⟩]
        simp
      · rw [if_neg (by omega), if_neg (by omega)]
    · have hb1 : 1 ≤ b := by omega
      by_cases ha : a = -b - ((d - 1 : ℕ) : ℤ)
      · rw [if_pos ⟨by omega, hb, by omega⟩, if_pos ⟨by omega, by omega, by omega⟩,
          if_pos ⟨by omega, hb, ha⟩]
        set q : ℕ := b.toNat
        have hq1 : 1 ≤ q := by omega
        have hbm1 : (b - 1).toNat = q - 1 := by omega
        rw [hbm1]
        have hnat : Nat.choose (q - 1 + d - 1) (d - 1) + Nat.choose (q + (d - 1) - 1) (d - 1 - 1) =
            Nat.choose (q + d - 1) (d - 1) := by
          have e1 : q + d - 1 = (q - 1 + d - 1) + 1 := by omega
          have e2 : d - 1 = (d - 1 - 1) + 1 := by omega
          have e3 : q + (d - 1) - 1 = q - 1 + d - 1 := by omega
          rw [e1, e3]
          conv_lhs => arg 1; rw [e2]
          conv_rhs => rw [e2]
          rw [Nat.choose_succ_succ, add_comm]
        have hint : (Nat.choose (q - 1 + d - 1) (d - 1) : ℤ) +
            (Nat.choose (q + (d - 1) - 1) (d - 1 - 1) : ℤ) =
            (Nat.choose (q + d - 1) (d - 1) : ℤ) := by exact_mod_cast hnat
        linarith only [hint]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by intro h; exact ha h.2.2), sub_zero]

lemma Z_sub_W_mul_Fneg_one (N : ℕ) :
    AgreeBelowZ (N : ℤ) ((Z - W) * Fneg 1 N) 1 := by
  intro a b ha
  rw [lpoly_Z_sub_W_mul_coeff, Fneg_coeff, Fneg_coeff, lpoly_one_coeff]
  by_cases ha0 : a < 0
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
  · by_cases hae0 : a = 0
    · subst hae0
      have hneg1 : ¬ (0 ≤ (0 : ℤ) - 1 ∧ (0 : ℤ) - 1 ≤ (N : ℤ) ∧ b = -((0 : ℤ) - 1) - (1 : ℕ)) := by
        omega
      rw [if_neg hneg1, zero_sub]
      by_cases hb0 : b = 0
      · subst hb0; simp
      · rw [if_neg (by omega), if_neg (by omega), neg_zero]
    · have ha1 : 1 ≤ a := by omega
      by_cases hab : b = -a
      · subst hab
        rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
        simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]

lemma Z_sub_W_mul_Fneg_succ {d N : ℕ} (hd : 2 ≤ d) :
    AgreeBelowZ (N : ℤ) ((Z - W) * Fneg d N) (Fneg (d - 1) N) := by
  intro a b ha
  rw [lpoly_Z_sub_W_mul_coeff, Fneg_coeff, Fneg_coeff, Fneg_coeff]
  by_cases ha0 : a < 0
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
  · by_cases hae0 : a = 0
    · subst hae0
      have hneg1 : ¬ (0 ≤ (0 : ℤ) - 1 ∧ (0 : ℤ) - 1 ≤ (N : ℤ) ∧ b = -((0 : ℤ) - 1) - (d : ℤ)) := by
        omega
      rw [if_neg hneg1, zero_sub]
      by_cases hb : b = -((d - 1 : ℕ) : ℤ)
      · rw [if_pos ⟨le_refl 0, ha, by omega⟩, if_pos ⟨le_refl 0, ha, by omega⟩]
        simp only [Int.toNat_zero, zero_add, Nat.choose_self, Int.ofNat_one, mul_one]
        have hd_eq : d = (d - 1) + 1 := by omega
        conv_lhs => rw [hd_eq, pow_succ]
        ring
      · rw [if_neg (by omega), if_neg (by omega), neg_zero]
    · have ha1 : 1 ≤ a := by omega
      by_cases hb : b = -a - ((d - 1 : ℕ) : ℤ)
      · rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos ⟨by omega, ha, by omega⟩,
          if_pos ⟨by omega, ha, hb⟩]
        set p : ℕ := a.toNat
        have hp1 : 1 ≤ p := by omega
        have ham1 : (a - 1).toNat = p - 1 := by omega
        rw [ham1]
        have hnat : Nat.choose (p - 1 + d - 1) (d - 1) + Nat.choose (p + (d - 1) - 1) (d - 1 - 1) =
            Nat.choose (p + d - 1) (d - 1) := by
          have e1 : p + d - 1 = (p - 1 + d - 1) + 1 := by omega
          have e2 : d - 1 = (d - 1 - 1) + 1 := by omega
          have e3 : p + (d - 1) - 1 = p - 1 + d - 1 := by omega
          rw [e1, e3]
          conv_lhs => arg 1; rw [e2]
          conv_rhs => rw [e2]
          rw [Nat.choose_succ_succ, add_comm]
        have hint : (Nat.choose (p - 1 + d - 1) (d - 1) : ℤ) +
            (Nat.choose (p + (d - 1) - 1) (d - 1 - 1) : ℤ) =
            (Nat.choose (p + d - 1) (d - 1) : ℤ) := by exact_mod_cast hnat
        have hpow : (-1 : ℤ) ^ d = - ((-1 : ℤ) ^ (d - 1)) := by
          have hd_eq : d = (d - 1) + 1 := by omega
          conv_lhs => rw [hd_eq, pow_succ]
          ring
        rw [hpow, ← hint]
        ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by intro h; exact hb h.2.2), sub_zero]

lemma suppWGe_Z_sub_W_pow (k : ℕ) : SuppWGe 0 ((Z - W) ^ k) := by
  induction k with
  | zero => exact suppWGe_one
  | succ k ih => rw [pow_succ]; simpa using ih.mul suppWGe_Z_sub_W

lemma suppZGe_Z_sub_W_pow (k : ℕ) : SuppZGe 0 ((Z - W) ^ k) := by
  induction k with
  | zero => exact suppZGe_one
  | succ k ih => rw [pow_succ]; simpa using ih.mul suppZGe_Z_sub_W

lemma Z_sub_W_pow_mul_Fpos_cancel {d L N : ℕ} (hd : 1 ≤ d) (hdL : d ≤ L) :
    AgreeBelowW (N : ℤ) ((Z - W) ^ L * Fpos d N) ((Z - W) ^ (L - d)) := by
  induction d generalizing L with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      have hL : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hL, pow_succ, mul_assoc]
      have h1 := ((Z_sub_W_mul_Fpos_one N).mono (by omega : (N : ℤ) - 0 ≤ (N : ℤ))).mul_left
        (suppWGe_Z_sub_W_pow (L - 1))
      simpa using h1
    | succ d =>
      have hL : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hL, pow_succ, mul_assoc]
      have hstep : AgreeBelowW (N : ℤ) ((Z - W) ^ (L - 1) * ((Z - W) * Fpos (d + 2) N))
          ((Z - W) ^ (L - 1) * Fpos (d + 1) N) :=
        ((Z_sub_W_mul_Fpos_succ (d := d + 2) (N := N) (by omega)).mono
          (by omega : (N : ℤ) - 0 ≤ (N : ℤ))).mul_left (suppWGe_Z_sub_W_pow (L - 1))
      have hrec := ih (L := L - 1) (by omega) (by omega)
      have hsub : L - 1 - (d + 1) = L - (d + 2) := by omega
      rw [hsub] at hrec
      exact hstep.trans hrec

lemma Z_sub_W_pow_mul_Fneg_cancel {d L N : ℕ} (hd : 1 ≤ d) (hdL : d ≤ L) :
    AgreeBelowZ (N : ℤ) ((Z - W) ^ L * Fneg d N) ((Z - W) ^ (L - d)) := by
  induction d generalizing L with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      have hL : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hL, pow_succ, mul_assoc]
      have h1 := ((Z_sub_W_mul_Fneg_one N).mono (by omega : (N : ℤ) - 0 ≤ (N : ℤ))).mul_left
        (suppZGe_Z_sub_W_pow (L - 1))
      simpa using h1
    | succ d =>
      have hL : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hL, pow_succ, mul_assoc]
      have hstep : AgreeBelowZ (N : ℤ) ((Z - W) ^ (L - 1) * ((Z - W) * Fneg (d + 2) N))
          ((Z - W) ^ (L - 1) * Fneg (d + 1) N) :=
        ((Z_sub_W_mul_Fneg_succ (d := d + 2) (N := N) (by omega)).mono
          (by omega : (N : ℤ) - 0 ≤ (N : ℤ))).mul_left (suppZGe_Z_sub_W_pow (L - 1))
      have hrec := ih (L := L - 1) (by omega) (by omega)
      have hsub : L - 1 - (d + 1) = L - (d + 2) := by omega
      rw [hsub] at hrec
      exact hstep.trans hrec

lemma Z_sub_W_pow_mul_Fpos_top (L N : ℕ) :
    AgreeBelowW (N : ℤ) ((Z - W) ^ L * Fpos (L + 1) N) (Fpos 1 N) := by
  induction L with
  | zero => simp [AgreeBelowW.refl]
  | succ L ih =>
    rw [pow_succ, mul_assoc]
    have hstep : AgreeBelowW (N : ℤ) ((Z - W) ^ L * ((Z - W) * Fpos (L + 2) N))
        ((Z - W) ^ L * Fpos (L + 1) N) :=
      ((Z_sub_W_mul_Fpos_succ (d := L + 2) (N := N) (by omega)).mono
        (by omega : (N : ℤ) - 0 ≤ (N : ℤ))).mul_left (suppWGe_Z_sub_W_pow L)
    exact hstep.trans ih

lemma Z_sub_W_pow_mul_Fneg_top (L N : ℕ) :
    AgreeBelowZ (N : ℤ) ((Z - W) ^ L * Fneg (L + 1) N) (Fneg 1 N) := by
  induction L with
  | zero => simp [AgreeBelowZ.refl]
  | succ L ih =>
    rw [pow_succ, mul_assoc]
    have hstep : AgreeBelowZ (N : ℤ) ((Z - W) ^ L * ((Z - W) * Fneg (L + 2) N))
        ((Z - W) ^ L * Fneg (L + 1) N) :=
      ((Z_sub_W_mul_Fneg_succ (d := L + 2) (N := N) (by omega)).mono
        (by omega : (N : ℤ) - 0 ≤ (N : ℤ))).mul_left (suppZGe_Z_sub_W_pow L)
    exact hstep.trans ih

lemma Fpos_one_sub_Fneg_one (N₁ N₂ : ℕ) (s : ℤ)
    (h1 : s ≤ N₁) (h2 : -s - 1 ≤ N₂) :
    (Fpos 1 N₁).coeff (-s - 1, s) - (Fneg 1 N₂).coeff (-s - 1, s) = 1 := by
  rw [Fpos_coeff, Fneg_coeff]
  by_cases hs : 0 ≤ s
  · rw [if_pos ⟨hs, h1, by omega⟩, if_neg (by omega)]
    simp
  · rw [if_neg (by omega), if_pos ⟨by omega, h2, by omega⟩]
    simp

/-- Product of `Fpos` over a nonempty `Fin k` agrees below `N` with a single `Fpos`. -/
lemma prod_Fpos_agreeBelowW {k N : ℕ} (hk : 1 ≤ k) (d M : Fin k → ℕ)
    (hd : ∀ r, 1 ≤ d r) (hM : ∀ r, N ≤ M r) :
    AgreeBelowW (N : ℤ) (∏ r : Fin k, Fpos (d r) (M r)) (Fpos (∑ r : Fin k, d r) N) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [Fin.prod_univ_one, Fin.sum_univ_one]
      intro a b hb
      rw [Fpos_coeff, Fpos_coeff]
      have hM0 := hM 0
      by_cases h : 0 ≤ b ∧ b ≤ N ∧ a = -b - (d 0 : ℤ)
      · rw [if_pos ⟨h.1, by omega, h.2.2⟩, if_pos h]
      · rw [if_neg (by intro hc; exact h ⟨hc.1, hb, hc.2.2⟩), if_neg h]
    | succ k =>
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      have hih := ih (by omega) (fun r => d r.castSucc) (fun r => M r.castSucc)
        (fun r => hd r.castSucc) (fun r => hM r.castSucc)
      have hsupp_last : SuppWGe 0 (Fpos (d (Fin.last (k + 1))) (M (Fin.last (k + 1)))) :=
        suppWGe_Fpos _ _
      have hsupp_sum : SuppWGe 0 (Fpos (∑ r : Fin (k + 1), d r.castSucc) N) := suppWGe_Fpos _ _
      have h1 : AgreeBelowW (N : ℤ)
          ((∏ r : Fin (k + 1), Fpos (d r.castSucc) (M r.castSucc)) *
            Fpos (d (Fin.last (k + 1))) (M (Fin.last (k + 1))))
          (Fpos (∑ r : Fin (k + 1), d r.castSucc) N *
            Fpos (d (Fin.last (k + 1))) (M (Fin.last (k + 1)))) :=
        hih.mul_nonneg (AgreeBelowW.refl _) hsupp_last hsupp_sum
      have hdsum : 1 ≤ ∑ r : Fin (k + 1), d r.castSucc := by
        calc 1 ≤ d (Fin.castSucc (0 : Fin (k + 1))) := hd _
          _ ≤ ∑ r : Fin (k + 1), d r.castSucc :=
              Finset.single_le_sum (f := fun r : Fin (k + 1) => d r.castSucc)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (k + 1)))
      have h2 := Fpos_mul_agreeBelowW hdsum (hd (Fin.last (k + 1))) (le_refl N) (hM (Fin.last (k + 1)))
      exact h1.trans h2

/-- Product of `Fneg` over a nonempty `Fin k` agrees below `N` with a single `Fneg`. -/
lemma prod_Fneg_agreeBelowZ {k N : ℕ} (hk : 1 ≤ k) (d M : Fin k → ℕ)
    (hd : ∀ r, 1 ≤ d r) (hM : ∀ r, N ≤ M r) :
    AgreeBelowZ (N : ℤ) (∏ r : Fin k, Fneg (d r) (M r)) (Fneg (∑ r : Fin k, d r) N) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [Fin.prod_univ_one, Fin.sum_univ_one]
      intro a b ha
      rw [Fneg_coeff, Fneg_coeff]
      have hM0 := hM 0
      by_cases h : 0 ≤ a ∧ a ≤ N ∧ b = -a - (d 0 : ℤ)
      · rw [if_pos ⟨h.1, by omega, h.2.2⟩, if_pos h]
      · rw [if_neg (by intro hc; exact h ⟨hc.1, ha, hc.2.2⟩), if_neg h]
    | succ k =>
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      have hih := ih (by omega) (fun r => d r.castSucc) (fun r => M r.castSucc)
        (fun r => hd r.castSucc) (fun r => hM r.castSucc)
      have hsupp_last : SuppZGe 0 (Fneg (d (Fin.last (k + 1))) (M (Fin.last (k + 1)))) :=
        suppZGe_Fneg _ _
      have hsupp_sum : SuppZGe 0 (Fneg (∑ r : Fin (k + 1), d r.castSucc) N) := suppZGe_Fneg _ _
      have h1 : AgreeBelowZ (N : ℤ)
          ((∏ r : Fin (k + 1), Fneg (d r.castSucc) (M r.castSucc)) *
            Fneg (d (Fin.last (k + 1))) (M (Fin.last (k + 1))))
          (Fneg (∑ r : Fin (k + 1), d r.castSucc) N *
            Fneg (d (Fin.last (k + 1))) (M (Fin.last (k + 1)))) :=
        hih.mul_nonneg (AgreeBelowZ.refl _) hsupp_last hsupp_sum
      have hdsum : 1 ≤ ∑ r : Fin (k + 1), d r.castSucc := by
        calc 1 ≤ d (Fin.castSucc (0 : Fin (k + 1))) := hd _
          _ ≤ ∑ r : Fin (k + 1), d r.castSucc :=
              Finset.single_le_sum (f := fun r : Fin (k + 1) => d r.castSucc)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (k + 1)))
      have h2 := Fneg_mul_agreeBelowZ hdsum (hd (Fin.last (k + 1))) (le_refl N) (hM (Fin.last (k + 1)))
      exact h1.trans h2

/-- Scalar contraction determinant `(-1)^{∑_{r ∈ U} I r} * det [C(I r + J s, I r)]_{U, V}`. -/
def cDet {m : ℕ} (I J : Fin m → ℕ) (U V : Finset (Fin m)) : ℤ :=
  (-1 : ℤ) ^ (∑ r ∈ U, I r) *
    subDet (fun r s => (Nat.choose (I r + J s) (I r) : ℤ)) U V

/-- Total pole order `d(U, V) = ∑_{r ∈ U} I r + ∑_{s ∈ V} J s + |U|`. -/
def dUV {m : ℕ} (I J : Fin m → ℕ) (U V : Finset (Fin m)) : ℕ :=
  (∑ r ∈ U, I r) + (∑ s ∈ V, J s) + U.card

/-- Truncated Cauchy pairing matrices `M⁺`, `M̃⁻`, `M⁻` in `LPoly`. -/
def Mpos (K : ℕ) {m : ℕ} (I J : Fin m → ℕ) (r s : Fin m) : LPoly :=
  ((-1 : ℤ) ^ (I r) * (Nat.choose (I r + J s) (I r) : ℤ)) • Fpos (I r + J s + 1) (K - J s)

def Mtilde (K : ℕ) {m : ℕ} (I J : Fin m → ℕ) (r s : Fin m) : LPoly :=
  ((-1 : ℤ) ^ (I r) * (Nat.choose (I r + J s) (I r) : ℤ)) • Fneg (I r + J s + 1) (K - I r)

def Mneg (K : ℕ) {m : ℕ} (I J : Fin m → ℕ) (s r : Fin m) : LPoly :=
  - Mtilde K I J r s

lemma suppWGe_subDet_Mpos {K m : ℕ} (I J : Fin m → ℕ) (U V : Finset (Fin m)) :
    SuppWGe 0 (subDet (Mpos K I J) U V) := by
  unfold subDet
  split_ifs with hUV
  · rw [Matrix.det_apply]
    refine SuppWGe.sum fun σ _ => ?_
    have hprod : SuppWGe 0 (∏ r : Fin U.card,
        (Matrix.of fun a b : Fin U.card =>
          Mpos K I J ((U.orderEmbOfFin rfl) a) ((V.orderEmbOfFin hUV.symm) b)) (σ r) r) := by
      simp only [Matrix.of_apply]
      have hgen : ∀ (s : Finset (Fin U.card)),
          SuppWGe 0 (∏ r ∈ s,
            Mpos K I J ((U.orderEmbOfFin rfl) (σ r)) ((V.orderEmbOfFin hUV.symm) r)) := by
        intro s
        induction s using Finset.induction with
        | empty => simpa using suppWGe_one
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have ha_supp : SuppWGe 0 (Mpos K I J ((U.orderEmbOfFin rfl) (σ a))
              ((V.orderEmbOfFin hUV.symm) a)) :=
            (suppWGe_Fpos _ _).zsmul _
          simpa using ha_supp.mul ih
      exact hgen Finset.univ
    rw [Units.smul_def]
    exact hprod.zsmul _
  · intro a b _; rw [AddMonoidAlgebra.coeff_zero]; rfl

lemma suppZGe_subDet_Mtilde {K m : ℕ} (I J : Fin m → ℕ) (U V : Finset (Fin m)) :
    SuppZGe 0 (subDet (Mtilde K I J) U V) := by
  unfold subDet
  split_ifs with hUV
  · rw [Matrix.det_apply]
    refine SuppZGe.sum fun σ _ => ?_
    have hprod : SuppZGe 0 (∏ r : Fin U.card,
        (Matrix.of fun a b : Fin U.card =>
          Mtilde K I J ((U.orderEmbOfFin rfl) a) ((V.orderEmbOfFin hUV.symm) b)) (σ r) r) := by
      simp only [Matrix.of_apply]
      have hgen : ∀ (s : Finset (Fin U.card)),
          SuppZGe 0 (∏ r ∈ s,
            Mtilde K I J ((U.orderEmbOfFin rfl) (σ r)) ((V.orderEmbOfFin hUV.symm) r)) := by
        intro s
        induction s using Finset.induction with
        | empty => simpa using suppZGe_one
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have ha_supp : SuppZGe 0 (Mtilde K I J ((U.orderEmbOfFin rfl) (σ a))
              ((V.orderEmbOfFin hUV.symm) a)) :=
            (suppZGe_Fneg _ _).zsmul _
          simpa using ha_supp.mul ih
      exact hgen Finset.univ
    rw [Units.smul_def]
    exact hprod.zsmul _
  · intro a b _; rw [AddMonoidAlgebra.coeff_zero]; rfl

lemma sum_orderEmbOfFin {m k : ℕ} (U : Finset (Fin m)) (hU : U.card = k) (f : Fin m → ℕ) :
    ∑ r : Fin k, f ((U.orderEmbOfFin hU) r) = ∑ x ∈ U, f x := by
  refine Finset.sum_bij (fun r _ => (U.orderEmbOfFin hU) r) ?_ ?_ ?_ ?_
  · intro r _; exact Finset.orderEmbOfFin_mem U hU r
  · intro r₁ _ r₂ _ h; exact (U.orderEmbOfFin hU).injective h
  · intro x hx
    obtain ⟨r, hr⟩ := mem_range_orderEmbOfFin hU hx
    exact ⟨r, Finset.mem_univ r, hr⟩
  · intro _ _; rfl

lemma subDet_Mpos_agreeBelowW {K m N : ℕ} (I J : Fin m → ℕ)
    {U V : Finset (Fin m)} (hne : U.Nonempty) (hUV : U.card = V.card)
    (hN : ∀ s ∈ V, N ≤ K - J s) :
    AgreeBelowW (N : ℤ) (subDet (Mpos K I J) U V) (cDet I J U V • Fpos (dUV I J U V) N) := by
  unfold cDet subDet
  rw [dif_pos hUV, dif_pos hUV, Matrix.det_apply, Matrix.det_apply]
  rw [mul_comm ((-1 : ℤ) ^ _), Finset.sum_mul, Finset.sum_smul]
  refine AgreeBelowW.sum fun σ _ => ?_
  simp only [Matrix.of_apply]
  let u := U.orderEmbOfFin rfl
  let v := V.orderEmbOfFin hUV.symm
  have hprod_smul :
      ∏ r : Fin U.card, Mpos K I J (u (σ r)) (v r) =
      (∏ r : Fin U.card, ((-1 : ℤ) ^ (I (u (σ r))) * (Nat.choose (I (u (σ r)) + J (v r)) (I (u (σ r))) : ℤ))) •
        ∏ r : Fin U.card, Fpos (I (u (σ r)) + J (v r) + 1) (K - J (v r)) := by
    have hgen : ∀ (s : Finset (Fin U.card)),
        ∏ r ∈ s, Mpos K I J (u (σ r)) (v r) =
        (∏ r ∈ s, ((-1 : ℤ) ^ (I (u (σ r))) * (Nat.choose (I (u (σ r)) + J (v r)) (I (u (σ r))) : ℤ))) •
          ∏ r ∈ s, Fpos (I (u (σ r)) + J (v r) + 1) (K - J (v r)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih]
        unfold Mpos
        rw [smul_mul_smul_comm]
    exact hgen Finset.univ
  change AgreeBelowW (N : ℤ) (Equiv.Perm.sign σ • ∏ r : Fin U.card, Mpos K I J (u (σ r)) (v r)) _
  rw [hprod_smul]
  have hsumI : ∑ r : Fin U.card, I (u (σ r)) = ∑ r ∈ U, I r := by
    rw [Equiv.sum_comp σ (fun r => I (u r))]
    exact sum_orderEmbOfFin U rfl I
  have hscalar :
      Equiv.Perm.sign σ •
        ((∏ r : Fin U.card, ((-1 : ℤ) ^ (I (u (σ r))) * (Nat.choose (I (u (σ r)) + J (v r)) (I (u (σ r))) : ℤ))) •
          ∏ r : Fin U.card, Fpos (I (u (σ r)) + J (v r) + 1) (K - J (v r))) =
      (Equiv.Perm.sign σ • (∏ r : Fin U.card, (Nat.choose (I (u (σ r)) + J (v r)) (I (u (σ r))) : ℤ)) *
        (-1 : ℤ) ^ (∑ r ∈ U, I r)) •
        ∏ r : Fin U.card, Fpos (I (u (σ r)) + J (v r) + 1) (K - J (v r)) := by
    rw [Units.smul_def, smul_smul, Units.smul_def]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsumI]
    simp only [zsmul_eq_mul, Int.cast_id]; ring
  rw [hscalar]
  refine AgreeBelowW.zsmul _ ?_
  have hd_eq : ∑ r : Fin U.card, (I (u (σ r)) + J (v r) + 1) = dUV I J U V := by
    unfold dUV
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h2 : ∑ r : Fin U.card, J (v r) = ∑ s ∈ V, J s := sum_orderEmbOfFin V hUV.symm J
    have h3 : ∑ _r : Fin U.card, (1 : ℕ) = U.card := by simp
    omega
  rw [← hd_eq]
  exact prod_Fpos_agreeBelowW (Finset.card_pos.mpr hne)
    (fun r => I (u (σ r)) + J (v r) + 1) (fun r => K - J (v r))
    (fun _ => by omega) (fun r => hN _ (Finset.orderEmbOfFin_mem V hUV.symm r))

lemma subDet_Mtilde_agreeBelowZ {K m N : ℕ} (I J : Fin m → ℕ)
    {U V : Finset (Fin m)} (hne : U.Nonempty) (hUV : U.card = V.card)
    (hN : ∀ r ∈ U, N ≤ K - I r) :
    AgreeBelowZ (N : ℤ) (subDet (Mtilde K I J) U V) (cDet I J U V • Fneg (dUV I J U V) N) := by
  unfold cDet subDet
  rw [dif_pos hUV, dif_pos hUV, Matrix.det_apply, Matrix.det_apply]
  rw [mul_comm ((-1 : ℤ) ^ _), Finset.sum_mul, Finset.sum_smul]
  refine AgreeBelowZ.sum fun σ _ => ?_
  simp only [Matrix.of_apply]
  let u := U.orderEmbOfFin rfl
  let v := V.orderEmbOfFin hUV.symm
  have hprod_smul :
      ∏ r : Fin U.card, Mtilde K I J (u (σ r)) (v r) =
      (∏ r : Fin U.card, ((-1 : ℤ) ^ (I (u (σ r))) * (Nat.choose (I (u (σ r)) + J (v r)) (I (u (σ r))) : ℤ))) •
        ∏ r : Fin U.card, Fneg (I (u (σ r)) + J (v r) + 1) (K - I (u (σ r))) := by
    have hgen : ∀ (s : Finset (Fin U.card)),
        ∏ r ∈ s, Mtilde K I J (u (σ r)) (v r) =
        (∏ r ∈ s, ((-1 : ℤ) ^ (I (u (σ r))) * (Nat.choose (I (u (σ r)) + J (v r)) (I (u (σ r))) : ℤ))) •
          ∏ r ∈ s, Fneg (I (u (σ r)) + J (v r) + 1) (K - I (u (σ r))) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih]
        unfold Mtilde
        rw [smul_mul_smul_comm]
    exact hgen Finset.univ
  change AgreeBelowZ (N : ℤ) (Equiv.Perm.sign σ • ∏ r : Fin U.card, Mtilde K I J (u (σ r)) (v r)) _
  rw [hprod_smul]
  have hsumI : ∑ r : Fin U.card, I (u (σ r)) = ∑ r ∈ U, I r := by
    rw [Equiv.sum_comp σ (fun r => I (u r))]
    exact sum_orderEmbOfFin U rfl I
  have hscalar :
      Equiv.Perm.sign σ •
        ((∏ r : Fin U.card, ((-1 : ℤ) ^ (I (u (σ r))) * (Nat.choose (I (u (σ r)) + J (v r)) (I (u (σ r))) : ℤ))) •
          ∏ r : Fin U.card, Fneg (I (u (σ r)) + J (v r) + 1) (K - I (u (σ r)))) =
      (Equiv.Perm.sign σ • (∏ r : Fin U.card, (Nat.choose (I (u (σ r)) + J (v r)) (I (u (σ r))) : ℤ)) *
        (-1 : ℤ) ^ (∑ r ∈ U, I r)) •
        ∏ r : Fin U.card, Fneg (I (u (σ r)) + J (v r) + 1) (K - I (u (σ r))) := by
    rw [Units.smul_def, smul_smul, Units.smul_def]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsumI]
    simp only [zsmul_eq_mul, Int.cast_id]; ring
  rw [hscalar]
  refine AgreeBelowZ.zsmul _ ?_
  have hd_eq : ∑ r : Fin U.card, (I (u (σ r)) + J (v r) + 1) = dUV I J U V := by
    unfold dUV
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h2 : ∑ r : Fin U.card, J (v r) = ∑ s ∈ V, J s := sum_orderEmbOfFin V hUV.symm J
    have h3 : ∑ _r : Fin U.card, (1 : ℕ) = U.card := by simp
    omega
  rw [← hd_eq]
  exact prod_Fneg_agreeBelowZ (Finset.card_pos.mpr hne)
    (fun r => I (u (σ r)) + J (v r) + 1) (fun r => K - I (u (σ r)))
    (fun _ => by omega) (fun r => hN _ (Finset.orderEmbOfFin_mem U rfl (σ r)))

/-! ## Section 4: Truncated Vertex Operators, Master Commutator, and Energy Factorization -/

abbrev EndL : Type := Module.End LPoly (Finset ℕ → LPoly)

lemma endL_sum_apply {ι : Type*} (s : Finset ι) (f : ι → EndL) (v : Finset ℕ → LPoly)
    (T : Finset ℕ) : (∑ i ∈ s, f i) v T = ∑ i ∈ s, f i v T := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

lemma endL_smul_anticomm (a b : LPoly) (x y : EndL) :
    (a • x) * (b • y) + (b • y) * (a • x) = (a * b) • (x * y + y * x) := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm b a, ← smul_add]

/-- Truncated creation part of `ψ^{(i)}(var)` up to mode `K`. -/
def psiPlus (K i : ℕ) (var : ℤ → LPoly) : EndL :=
  ∑ k ∈ Finset.range (K + 1),
    ((Nat.choose k i : ℤ) • var ((k : ℤ) - (i : ℤ))) • cOp LPoly k

/-- Truncated annihilation part of `ψ^{(i)}(var)` up to mode `K`. -/
def psiMinus (K i : ℕ) (var : ℤ → LPoly) : EndL :=
  ∑ k ∈ Finset.range (K + 1),
    (((-1 : ℤ) ^ i * (Nat.choose (k + i) i : ℤ)) • var (-(k : ℤ) - (i : ℤ) - 1)) • aOp LPoly k

/-- Truncated normal-ordered vertex operator `Y_{K, I}(var)`. -/
def Y_op (K : ℕ) {m : ℕ} (I : Fin m → ℕ) (var : ℤ → LPoly) : EndL :=
  Y_alg (S := LPoly) (fun r => psiPlus K (I r) var) (fun r => psiMinus K (I r) var)

lemma psiPlus_anticomm (K i j : ℕ) (v₁ v₂ : ℤ → LPoly) :
    psiPlus K i v₁ * psiPlus K j v₂ = -(psiPlus K j v₂ * psiPlus K i v₁) := by
  apply eq_neg_of_add_eq_zero_left
  unfold psiPlus
  rw [Finset.sum_mul, Finset.sum_mul]
  conv_lhs =>
    arg 1; arg 2; ext k₁; rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; arg 2; ext k₂; rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k₂ _ => ?_
  rw [endL_smul_anticomm, cOp_anticomm LPoly k₁ k₂, smul_zero]

lemma psiMinus_anticomm (K i j : ℕ) (v₁ v₂ : ℤ → LPoly) :
    psiMinus K i v₁ * psiMinus K j v₂ = -(psiMinus K j v₂ * psiMinus K i v₁) := by
  apply eq_neg_of_add_eq_zero_left
  unfold psiMinus
  rw [Finset.sum_mul, Finset.sum_mul]
  conv_lhs =>
    arg 1; arg 2; ext k₁; rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; arg 2; ext k₂; rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k₂ _ => ?_
  rw [endL_smul_anticomm, aOp_anticomm LPoly k₁ k₂, smul_zero]

lemma choose_mul_choose_eq (q i j : ℕ) :
    Nat.choose (q + j + i) i * Nat.choose (q + j) j =
    Nat.choose (i + j) i * Nat.choose (q + i + j) (i + j) := by
  have h1 := Nat.choose_mul (n := q + i + j) (k := i + j) (s := i) (by omega)
  have h2 : q + i + j - i = q + j := by omega
  have h3 : i + j - i = j := by omega
  have h4 : q + j + i = q + i + j := by omega
  rw [h2, h3] at h1
  rw [h4, mul_comm (Nat.choose (i + j) i), h1]

lemma psiMinus_Z_psiPlus_W_anticomm {K i j : ℕ} (hj : j ≤ K) :
    psiMinus K i Zpow * psiPlus K j Wpow + psiPlus K j Wpow * psiMinus K i Zpow =
    algebraMap LPoly EndL
      (((-1 : ℤ) ^ i * (Nat.choose (i + j) i : ℤ)) • Fpos (i + j + 1) (K - j)) := by
  unfold psiMinus psiPlus
  rw [Finset.sum_mul, Finset.sum_mul]
  conv_lhs =>
    arg 1; arg 2; ext k₁; rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; arg 2; ext k₂; rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have hdiag : ∀ k₁ ∈ Finset.range (K + 1),
      (∑ k₂ ∈ Finset.range (K + 1),
        (((-1 : ℤ) ^ i * (Nat.choose (k₁ + i) i : ℤ)) • Zpow (-(k₁ : ℤ) - (i : ℤ) - 1)) • aOp LPoly k₁ *
        (((Nat.choose k₂ j : ℤ) • Wpow ((k₂ : ℤ) - (j : ℤ))) • cOp LPoly k₂)) +
      (∑ k₂ ∈ Finset.range (K + 1),
        (((Nat.choose k₂ j : ℤ) • Wpow ((k₂ : ℤ) - (j : ℤ))) • cOp LPoly k₂) *
        ((((-1 : ℤ) ^ i * (Nat.choose (k₁ + i) i : ℤ)) • Zpow (-(k₁ : ℤ) - (i : ℤ) - 1)) • aOp LPoly k₁)) =
      algebraMap LPoly EndL
        (((-1 : ℤ) ^ i * (Nat.choose (k₁ + i) i : ℤ) * (Nat.choose k₁ j : ℤ)) •
          monom (-(k₁ : ℤ) - (i : ℤ) - 1) ((k₁ : ℤ) - (j : ℤ))) := by
    intro k₁ hk₁
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single k₁]
    · rw [endL_smul_anticomm, aOp_cOp_anticomm, if_pos rfl]
      rw [Algebra.algebraMap_eq_smul_one]
      congr 1
      rw [smul_mul_smul_comm, Zpow_mul_Wpow]
    · intro k₂ _ hne
      rw [endL_smul_anticomm, aOp_cOp_anticomm, if_neg (Ne.symm hne), smul_zero]
    · intro h; exact absurd hk₁ h
  rw [Finset.sum_congr rfl hdiag, ← map_sum]
  congr 1
  unfold Fpos
  rw [Finset.smul_sum]
  -- Drop terms `k < j` (where `choose k j = 0`) and reindex `k = q + j`
  have hsplit : ∑ k ∈ Finset.range (K + 1),
      ((-1 : ℤ) ^ i * (Nat.choose (k + i) i : ℤ) * (Nat.choose k j : ℤ)) •
        monom (-(k : ℤ) - (i : ℤ) - 1) ((k : ℤ) - (j : ℤ)) =
      ∑ k ∈ Finset.Ico j (K + 1),
        ((-1 : ℤ) ^ i * (Nat.choose (k + i) i : ℤ) * (Nat.choose k j : ℤ)) •
          monom (-(k : ℤ) - (i : ℤ) - 1) ((k : ℤ) - (j : ℤ)) := by
    symm
    refine Finset.sum_subset (by intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega) ?_
    intro k hk hnot
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico] at hnot
    have hkj : k < j := by omega
    rw [Nat.choose_eq_zero_of_lt hkj]
    simp
  rw [hsplit]
  refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
  · intro q hq; rw [Finset.mem_range] at hq
    exact ⟨q + j, by rw [Finset.mem_Ico]; omega, by omega⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    set q := k - j
    have hk_eq : k = q + j := by omega
    rw [smul_smul, hk_eq]
    have hch : (Nat.choose (q + j + i) i : ℤ) * (Nat.choose (q + j) j : ℤ) =
        (Nat.choose (i + j) i : ℤ) * (Nat.choose (q + (i + j + 1) - 1) (i + j + 1 - 1) : ℤ) := by
      have h1 := choose_mul_choose_eq q i j
      have h2 : q + (i + j + 1) - 1 = q + i + j := by omega
      have h3 : i + j + 1 - 1 = i + j := by omega
      rw [h2, h3]
      exact_mod_cast h1
    have hcoeff : (-1 : ℤ) ^ i * (Nat.choose (q + j + i) i : ℤ) * (Nat.choose (q + j) j : ℤ) =
        (-1 : ℤ) ^ i * (Nat.choose (i + j) i : ℤ) *
          (Nat.choose (q + (i + j + 1) - 1) (i + j + 1 - 1) : ℤ) := by
      rw [mul_assoc, hch]; ring
    have hexp1 : -((q + j : ℕ) : ℤ) - (i : ℤ) - 1 = -(q : ℤ) - ((i + j + 1 : ℕ) : ℤ) := by
      push_cast; omega
    have hexp2 : ((q + j : ℕ) : ℤ) - (j : ℤ) = (q : ℤ) := by push_cast; omega
    rw [hcoeff, hexp1, hexp2]

lemma psiMinus_W_psiPlus_Z_anticomm {K i j : ℕ} (hi : i ≤ K) :
    psiMinus K j Wpow * psiPlus K i Zpow + psiPlus K i Zpow * psiMinus K j Wpow =
    algebraMap LPoly EndL
      (-(((-1 : ℤ) ^ i * (Nat.choose (i + j) i : ℤ)) • Fneg (i + j + 1) (K - i))) := by
  unfold psiMinus psiPlus
  rw [Finset.sum_mul, Finset.sum_mul]
  conv_lhs =>
    arg 1; arg 2; ext k₁; rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; arg 2; ext k₂; rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have hdiag : ∀ k₁ ∈ Finset.range (K + 1),
      (∑ k₂ ∈ Finset.range (K + 1),
        (((-1 : ℤ) ^ j * (Nat.choose (k₁ + j) j : ℤ)) • Wpow (-(k₁ : ℤ) - (j : ℤ) - 1)) • aOp LPoly k₁ *
        (((Nat.choose k₂ i : ℤ) • Zpow ((k₂ : ℤ) - (i : ℤ))) • cOp LPoly k₂)) +
      (∑ k₂ ∈ Finset.range (K + 1),
        (((Nat.choose k₂ i : ℤ) • Zpow ((k₂ : ℤ) - (i : ℤ))) • cOp LPoly k₂) *
        ((((-1 : ℤ) ^ j * (Nat.choose (k₁ + j) j : ℤ)) • Wpow (-(k₁ : ℤ) - (j : ℤ) - 1)) • aOp LPoly k₁)) =
      algebraMap LPoly EndL
        (((-1 : ℤ) ^ j * (Nat.choose (k₁ + j) j : ℤ) * (Nat.choose k₁ i : ℤ)) •
          monom ((k₁ : ℤ) - (i : ℤ)) (-(k₁ : ℤ) - (j : ℤ) - 1)) := by
    intro k₁ hk₁
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single k₁]
    · rw [endL_smul_anticomm, aOp_cOp_anticomm, if_pos rfl]
      rw [Algebra.algebraMap_eq_smul_one]
      congr 1
      rw [smul_mul_smul_comm, mul_comm (Wpow _), Zpow_mul_Wpow]
    · intro k₂ _ hne
      rw [endL_smul_anticomm, aOp_cOp_anticomm, if_neg (Ne.symm hne), smul_zero]
    · intro h; exact absurd hk₁ h
  rw [Finset.sum_congr rfl hdiag, ← map_sum]
  congr 1
  unfold Fneg
  rw [smul_smul, ← neg_smul, Finset.smul_sum]
  have hsplit : ∑ k ∈ Finset.range (K + 1),
      ((-1 : ℤ) ^ j * (Nat.choose (k + j) j : ℤ) * (Nat.choose k i : ℤ)) •
        monom ((k : ℤ) - (i : ℤ)) (-(k : ℤ) - (j : ℤ) - 1) =
      ∑ k ∈ Finset.Ico i (K + 1),
        ((-1 : ℤ) ^ j * (Nat.choose (k + j) j : ℤ) * (Nat.choose k i : ℤ)) •
          monom ((k : ℤ) - (i : ℤ)) (-(k : ℤ) - (j : ℤ) - 1) := by
    symm
    refine Finset.sum_subset (by intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega) ?_
    intro k hk hnot
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico] at hnot
    have hki : k < i := by omega
    rw [Nat.choose_eq_zero_of_lt hki]
    simp
  rw [hsplit]
  refine Finset.sum_bij (fun k _ => k - i) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
  · intro p hp; rw [Finset.mem_range] at hp
    exact ⟨p + i, by rw [Finset.mem_Ico]; omega, by omega⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    set p := k - i
    have hk_eq : k = p + i := by omega
    rw [smul_smul, hk_eq]
    have hch : (Nat.choose (p + i + j) j : ℤ) * (Nat.choose (p + i) i : ℤ) =
        (Nat.choose (i + j) i : ℤ) * (Nat.choose (p + (i + j + 1) - 1) (i + j + 1 - 1) : ℤ) := by
      have h1 := choose_mul_choose_eq p j i
      have h2 : Nat.choose (j + i) j = Nat.choose (i + j) i := by
        rw [add_comm j i, Nat.choose_symm_add]
      have h3 : p + (i + j + 1) - 1 = p + j + i := by omega
      have h4 : i + j + 1 - 1 = j + i := by omega
      rw [h3, h4, ← h2]
      exact_mod_cast h1
    have hsign : -((-1 : ℤ) ^ i * (-1 : ℤ) ^ (i + j + 1)) = (-1 : ℤ) ^ j := by
      have hsq : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by rw [← mul_pow]; simp
      rw [pow_succ, pow_add]
      calc -((-1 : ℤ) ^ i * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ j * -1))
          = ((-1 : ℤ) ^ i * (-1 : ℤ) ^ i) * (-1 : ℤ) ^ j := by ring
        _ = (-1 : ℤ) ^ j := by rw [hsq, one_mul]
    have hcoeff : (-1 : ℤ) ^ j * (Nat.choose (p + i + j) j : ℤ) * (Nat.choose (p + i) i : ℤ) =
        -((-1 : ℤ) ^ i * (Nat.choose (i + j) i : ℤ) * (-1 : ℤ) ^ (i + j + 1)) *
          (Nat.choose (p + (i + j + 1) - 1) (i + j + 1 - 1) : ℤ) := by
      rw [mul_assoc, hch, ← hsign]; ring
    have hexp1 : ((p + i : ℕ) : ℤ) - (i : ℤ) = (p : ℤ) := by push_cast; omega
    have hexp2 : -((p + i : ℕ) : ℤ) - (j : ℤ) - 1 = -(p : ℤ) - ((i + j + 1 : ℕ) : ℤ) := by
      push_cast; omega
    rw [hcoeff, hexp1, hexp2]

/-! ### Support Bounds for `normOrd2` on `basisVec LPoly β` -/

def VecSuppWGe (B : ℤ) (v : Finset ℕ → LPoly) : Prop :=
  ∀ T, SuppWGe B (v T)

def VecSuppZGe (A : ℤ) (v : Finset ℕ → LPoly) : Prop :=
  ∀ T, SuppZGe A (v T)

def VecSuppSub (β : Finset ℕ) (v : Finset ℕ → LPoly) : Prop :=
  ∀ T, ¬ T ⊆ β → v T = 0

lemma vecSupp_basisVec (β : Finset ℕ) :
    VecSuppWGe 0 (basisVec LPoly β) ∧ VecSuppZGe 0 (basisVec LPoly β) ∧
      VecSuppSub β (basisVec LPoly β) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T a b hb
    unfold basisVec; split_ifs
    · exact suppWGe_one a b hb
    · rw [AddMonoidAlgebra.coeff_zero]; rfl
  · intro T a b ha
    unfold basisVec; split_ifs
    · exact suppZGe_one a b ha
    · rw [AddMonoidAlgebra.coeff_zero]; rfl
  · intro T hnot
    unfold basisVec
    rw [if_neg (fun h => hnot (by rw [h]))]

lemma suppWGe_monom {a b B : ℤ} (hb : B ≤ b) : SuppWGe B (monom a b) := by
  intro x y hy
  rw [monom_coeff, if_neg]
  omega

lemma suppZGe_monom {a b A : ℤ} (ha : A ≤ a) : SuppZGe A (monom a b) := by
  intro x y hx
  rw [monom_coeff, if_neg]
  omega

lemma psiPlus_Z_vecSupp {K i : ℕ} {A B : ℤ} {v : Finset ℕ → LPoly}
    (hW : VecSuppWGe B v) (hZ : VecSuppZGe A v) :
    VecSuppWGe B (psiPlus K i Zpow v) ∧ VecSuppZGe A (psiPlus K i Zpow v) := by
  have hterm : ∀ k ∈ Finset.range (K + 1), ∀ T,
      SuppWGe B ((((Nat.choose k i : ℤ) • Zpow ((k : ℤ) - (i : ℤ))) • cOp LPoly k) v T) ∧
      SuppZGe A ((((Nat.choose k i : ℤ) • Zpow ((k : ℤ) - (i : ℤ))) • cOp LPoly k) v T) := by
    intro k _ T
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, cOp_apply]
    by_cases hki : k < i
    · rw [Nat.choose_eq_zero_of_lt hki]
      simp only [Nat.cast_zero, zero_smul, zero_mul]
      exact ⟨fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl,
        fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl⟩
    · split_ifs
      · have hW1 : SuppWGe 0 ((Nat.choose k i : ℤ) • Zpow ((k : ℤ) - (i : ℤ))) :=
          (suppWGe_monom (le_refl 0)).zsmul _
        have hZ1 : SuppZGe 0 ((Nat.choose k i : ℤ) • Zpow ((k : ℤ) - (i : ℤ))) :=
          (suppZGe_monom (by omega)).zsmul _
        have hW2 : SuppWGe B ((fockSign k T : LPoly) * v (T.erase k)) := by
          have : (fockSign k T : LPoly) * v (T.erase k) = fockSign k T • v (T.erase k) := by
            simp [zsmul_eq_mul]
          rw [this]; exact (hW _).zsmul _
        have hZ2 : SuppZGe A ((fockSign k T : LPoly) * v (T.erase k)) := by
          have : (fockSign k T : LPoly) * v (T.erase k) = fockSign k T • v (T.erase k) := by
            simp [zsmul_eq_mul]
          rw [this]; exact (hZ _).zsmul _
        exact ⟨by simpa using hW1.mul hW2, by simpa using hZ1.mul hZ2⟩
      · rw [mul_zero]
        exact ⟨fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl,
          fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl⟩
  refine ⟨fun T => ?_, fun T => ?_⟩
  · unfold psiPlus; rw [endL_sum_apply]
    exact SuppWGe.sum fun k hk => (hterm k hk T).1
  · unfold psiPlus; rw [endL_sum_apply]
    exact SuppZGe.sum fun k hk => (hterm k hk T).2

lemma psiPlus_W_vecSupp {K j : ℕ} {A B : ℤ} {v : Finset ℕ → LPoly}
    (hW : VecSuppWGe B v) (hZ : VecSuppZGe A v) :
    VecSuppWGe B (psiPlus K j Wpow v) ∧ VecSuppZGe A (psiPlus K j Wpow v) := by
  have hterm : ∀ k ∈ Finset.range (K + 1), ∀ T,
      SuppWGe B ((((Nat.choose k j : ℤ) • Wpow ((k : ℤ) - (j : ℤ))) • cOp LPoly k) v T) ∧
      SuppZGe A ((((Nat.choose k j : ℤ) • Wpow ((k : ℤ) - (j : ℤ))) • cOp LPoly k) v T) := by
    intro k _ T
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, cOp_apply]
    by_cases hkj : k < j
    · rw [Nat.choose_eq_zero_of_lt hkj]
      simp only [Nat.cast_zero, zero_smul, zero_mul]
      exact ⟨fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl,
        fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl⟩
    · split_ifs
      · have hW1 : SuppWGe 0 ((Nat.choose k j : ℤ) • Wpow ((k : ℤ) - (j : ℤ))) :=
          (suppWGe_monom (by omega)).zsmul _
        have hZ1 : SuppZGe 0 ((Nat.choose k j : ℤ) • Wpow ((k : ℤ) - (j : ℤ))) :=
          (suppZGe_monom (le_refl 0)).zsmul _
        have hW2 : SuppWGe B ((fockSign k T : LPoly) * v (T.erase k)) := by
          have : (fockSign k T : LPoly) * v (T.erase k) = fockSign k T • v (T.erase k) := by
            simp [zsmul_eq_mul]
          rw [this]; exact (hW _).zsmul _
        have hZ2 : SuppZGe A ((fockSign k T : LPoly) * v (T.erase k)) := by
          have : (fockSign k T : LPoly) * v (T.erase k) = fockSign k T • v (T.erase k) := by
            simp [zsmul_eq_mul]
          rw [this]; exact (hZ _).zsmul _
        exact ⟨by simpa using hW1.mul hW2, by simpa using hZ1.mul hZ2⟩
      · rw [mul_zero]
        exact ⟨fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl,
          fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl⟩
  refine ⟨fun T => ?_, fun T => ?_⟩
  · unfold psiPlus; rw [endL_sum_apply]
    exact SuppWGe.sum fun k hk => (hterm k hk T).1
  · unfold psiPlus; rw [endL_sum_apply]
    exact SuppZGe.sum fun k hk => (hterm k hk T).2

lemma psiMinus_Z_vecSupp {K i : ℕ} {A B : ℤ} {β : Finset ℕ} {v : Finset ℕ → LPoly}
    (hW : VecSuppWGe B v) (hZ : VecSuppZGe A v) (hSub : VecSuppSub β v) :
    VecSuppWGe B (psiMinus K i Zpow v) ∧
    VecSuppZGe (A - ((β.sup id + i + 1 : ℕ) : ℤ)) (psiMinus K i Zpow v) ∧
    VecSuppSub β (psiMinus K i Zpow v) := by
  have hterm : ∀ k ∈ Finset.range (K + 1), ∀ T,
      let t := ((((-1 : ℤ) ^ i * (Nat.choose (k + i) i : ℤ)) • Zpow (-(k : ℤ) - (i : ℤ) - 1)) •
        aOp LPoly k) v T
      SuppWGe B t ∧ SuppZGe (A - ((β.sup id + i + 1 : ℕ) : ℤ)) t ∧ (¬ T ⊆ β → t = 0) := by
    intro k _ T
    dsimp only
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, aOp_apply]
    by_cases hsub_ins : insert k T ⊆ β
    · have hkβ : k ∈ β := hsub_ins (Finset.mem_insert_self k T)
      have hkle : k ≤ β.sup id := Finset.le_sup (f := id) hkβ
      have hTβ : T ⊆ β := (Finset.subset_insert k T).trans hsub_ins
      by_cases hkT : k ∉ T
      · rw [if_pos hkT]
        have hW1 : SuppWGe 0 (((-1 : ℤ) ^ i * (Nat.choose (k + i) i : ℤ)) •
            Zpow (-(k : ℤ) - (i : ℤ) - 1)) :=
          (suppWGe_monom (le_refl 0)).zsmul _
        have hZ1 : SuppZGe (-((β.sup id + i + 1 : ℕ) : ℤ))
            (((-1 : ℤ) ^ i * (Nat.choose (k + i) i : ℤ)) • Zpow (-(k : ℤ) - (i : ℤ) - 1)) :=
          (suppZGe_monom (by push_cast; omega)).zsmul _
        have hW2 : SuppWGe B ((fockSign k T : LPoly) * v (insert k T)) := by
          have : (fockSign k T : LPoly) * v (insert k T) = fockSign k T • v (insert k T) := by
            simp [zsmul_eq_mul]
          rw [this]; exact (hW _).zsmul _
        have hZ2 : SuppZGe A ((fockSign k T : LPoly) * v (insert k T)) := by
          have : (fockSign k T : LPoly) * v (insert k T) = fockSign k T • v (insert k T) := by
            simp [zsmul_eq_mul]
          rw [this]; exact (hZ _).zsmul _
        refine ⟨by simpa using hW1.mul hW2, ?_, fun h => absurd hTβ h⟩
        have hmul := hZ1.mul hZ2
        rwa [show -((β.sup id + i + 1 : ℕ) : ℤ) + A = A - ((β.sup id + i + 1 : ℕ) : ℤ) by omega] at hmul
      · rw [if_neg hkT, mul_zero]
        exact ⟨fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl,
          fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl, fun _ => rfl⟩
    · have hv0 : v (insert k T) = 0 := hSub (insert k T) hsub_ins
      rw [hv0, mul_zero, ite_self, mul_zero]
      exact ⟨fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl,
        fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl, fun _ => rfl⟩
  refine ⟨fun T => ?_, fun T => ?_, fun T hT => ?_⟩
  · unfold psiMinus; rw [endL_sum_apply]
    exact SuppWGe.sum fun k hk => (hterm k hk T).1
  · unfold psiMinus; rw [endL_sum_apply]
    exact SuppZGe.sum fun k hk => (hterm k hk T).2.1
  · unfold psiMinus; rw [endL_sum_apply]
    exact Finset.sum_eq_zero fun k hk => (hterm k hk T).2.2 hT

lemma psiMinus_W_vecSupp {K j : ℕ} {A B : ℤ} {β : Finset ℕ} {v : Finset ℕ → LPoly}
    (hW : VecSuppWGe B v) (hZ : VecSuppZGe A v) (hSub : VecSuppSub β v) :
    VecSuppWGe (B - ((β.sup id + j + 1 : ℕ) : ℤ)) (psiMinus K j Wpow v) ∧
    VecSuppZGe A (psiMinus K j Wpow v) ∧
    VecSuppSub β (psiMinus K j Wpow v) := by
  have hterm : ∀ k ∈ Finset.range (K + 1), ∀ T,
      let t := ((((-1 : ℤ) ^ j * (Nat.choose (k + j) j : ℤ)) • Wpow (-(k : ℤ) - (j : ℤ) - 1)) •
        aOp LPoly k) v T
      SuppWGe (B - ((β.sup id + j + 1 : ℕ) : ℤ)) t ∧ SuppZGe A t ∧ (¬ T ⊆ β → t = 0) := by
    intro k _ T
    dsimp only
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, aOp_apply]
    by_cases hsub_ins : insert k T ⊆ β
    · have hkβ : k ∈ β := hsub_ins (Finset.mem_insert_self k T)
      have hkle : k ≤ β.sup id := Finset.le_sup (f := id) hkβ
      have hTβ : T ⊆ β := (Finset.subset_insert k T).trans hsub_ins
      by_cases hkT : k ∉ T
      · rw [if_pos hkT]
        have hW1 : SuppWGe (-((β.sup id + j + 1 : ℕ) : ℤ))
            (((-1 : ℤ) ^ j * (Nat.choose (k + j) j : ℤ)) • Wpow (-(k : ℤ) - (j : ℤ) - 1)) :=
          (suppWGe_monom (by push_cast; omega)).zsmul _
        have hZ1 : SuppZGe 0 (((-1 : ℤ) ^ j * (Nat.choose (k + j) j : ℤ)) •
            Wpow (-(k : ℤ) - (j : ℤ) - 1)) :=
          (suppZGe_monom (le_refl 0)).zsmul _
        have hW2 : SuppWGe B ((fockSign k T : LPoly) * v (insert k T)) := by
          have : (fockSign k T : LPoly) * v (insert k T) = fockSign k T • v (insert k T) := by
            simp [zsmul_eq_mul]
          rw [this]; exact (hW _).zsmul _
        have hZ2 : SuppZGe A ((fockSign k T : LPoly) * v (insert k T)) := by
          have : (fockSign k T : LPoly) * v (insert k T) = fockSign k T • v (insert k T) := by
            simp [zsmul_eq_mul]
          rw [this]; exact (hZ _).zsmul _
        refine ⟨?_, by simpa using hZ1.mul hZ2, fun h => absurd hTβ h⟩
        have hmul := hW1.mul hW2
        rwa [show -((β.sup id + j + 1 : ℕ) : ℤ) + B = B - ((β.sup id + j + 1 : ℕ) : ℤ) by omega] at hmul
      · rw [if_neg hkT, mul_zero]
        exact ⟨fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl,
          fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl, fun _ => rfl⟩
    · have hv0 : v (insert k T) = 0 := hSub (insert k T) hsub_ins
      rw [hv0, mul_zero, ite_self, mul_zero]
      exact ⟨fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl,
        fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl, fun _ => rfl⟩
  refine ⟨fun T => ?_, fun T => ?_, fun T hT => ?_⟩
  · unfold psiMinus; rw [endL_sum_apply]
    exact SuppWGe.sum fun k hk => (hterm k hk T).1
  · unfold psiMinus; rw [endL_sum_apply]
    exact SuppZGe.sum fun k hk => (hterm k hk T).2.1
  · unfold psiMinus; rw [endL_sum_apply]
    exact Finset.sum_eq_zero fun k hk => (hterm k hk T).2.2 hT

lemma orderedProd_psiPlus_vecSupp {K m : ℕ} (I : Fin m → ℕ) (var : ℤ → LPoly)
    (hstep : ∀ i A B v, VecSuppWGe B v → VecSuppZGe A v →
      VecSuppWGe B (psiPlus K i var v) ∧ VecSuppZGe A (psiPlus K i var v))
    (S : Finset (Fin m)) {A B : ℤ} {v : Finset ℕ → LPoly}
    (hW : VecSuppWGe B v) (hZ : VecSuppZGe A v) :
    VecSuppWGe B (orderedProd (fun r => psiPlus K (I r) var) S v) ∧
    VecSuppZGe A (orderedProd (fun r => psiPlus K (I r) var) S v) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · let a := S.min' hne
      have ha : a ∈ S := Finset.min'_mem S hne
      have hlt : ∀ x ∈ S.erase a, a < x := fun x hx => by
        have hx' := Finset.mem_erase.mp hx
        exact lt_of_le_of_ne (Finset.min'_le S x hx'.2) (Ne.symm hx'.1)
      have hS : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
      rw [hS, orderedProd_insert_of_lt _ hlt, Module.End.mul_apply]
      obtain ⟨hW', hZ'⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
      exact hstep (I a) A B _ hW' hZ'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, orderedProd_empty, Module.End.one_apply]
      exact ⟨hW, hZ⟩

lemma orderedProd_psiMinus_W_vecSupp {K m : ℕ} (J : Fin m → ℕ)
    (S : Finset (Fin m)) {A B : ℤ} {β : Finset ℕ} {v : Finset ℕ → LPoly}
    (hW : VecSuppWGe B v) (hZ : VecSuppZGe A v) (hSub : VecSuppSub β v) :
    VecSuppWGe (B - ((∑ s ∈ S, (β.sup id + J s + 1) : ℕ) : ℤ))
      (orderedProd (fun r => psiMinus K (J r) Wpow) S v) ∧
    VecSuppZGe A (orderedProd (fun r => psiMinus K (J r) Wpow) S v) ∧
    VecSuppSub β (orderedProd (fun r => psiMinus K (J r) Wpow) S v) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · let a := S.min' hne
      have ha : a ∈ S := Finset.min'_mem S hne
      have hlt : ∀ x ∈ S.erase a, a < x := fun x hx => by
        have hx' := Finset.mem_erase.mp hx
        exact lt_of_le_of_ne (Finset.min'_le S x hx'.2) (Ne.symm hx'.1)
      have hS : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
      rw [hS, orderedProd_insert_of_lt _ hlt, Module.End.mul_apply]
      obtain ⟨hW', hZ', hSub'⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
      obtain ⟨hW2, hZ2, hSub2⟩ := psiMinus_W_vecSupp (K := K) (j := J a) hW' hZ' hSub'
      refine ⟨?_, hZ2, hSub2⟩
      have hsum : ∑ s ∈ insert a (S.erase a), (β.sup id + J s + 1) =
          (β.sup id + J a + 1) + ∑ s ∈ S.erase a, (β.sup id + J s + 1) :=
        Finset.sum_insert (Finset.notMem_erase a S)
      rw [hsum]
      intro T
      have hT := hW2 T
      rwa [show B - ((∑ s ∈ S.erase a, (β.sup id + J s + 1) : ℕ) : ℤ) - ((β.sup id + J a + 1 : ℕ) : ℤ) =
          B - (((β.sup id + J a + 1) + ∑ s ∈ S.erase a, (β.sup id + J s + 1) : ℕ) : ℤ) by
        push_cast; omega] at hT
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, orderedProd_empty, Module.End.one_apply]
      simpa using ⟨hW, hZ, hSub⟩

lemma orderedProd_psiMinus_Z_vecSupp {K m : ℕ} (I : Fin m → ℕ)
    (S : Finset (Fin m)) {A B : ℤ} {β : Finset ℕ} {v : Finset ℕ → LPoly}
    (hW : VecSuppWGe B v) (hZ : VecSuppZGe A v) (hSub : VecSuppSub β v) :
    VecSuppWGe B (orderedProd (fun r => psiMinus K (I r) Zpow) S v) ∧
    VecSuppZGe (A - ((∑ r ∈ S, (β.sup id + I r + 1) : ℕ) : ℤ))
      (orderedProd (fun r => psiMinus K (I r) Zpow) S v) ∧
    VecSuppSub β (orderedProd (fun r => psiMinus K (I r) Zpow) S v) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · let a := S.min' hne
      have ha : a ∈ S := Finset.min'_mem S hne
      have hlt : ∀ x ∈ S.erase a, a < x := fun x hx => by
        have hx' := Finset.mem_erase.mp hx
        exact lt_of_le_of_ne (Finset.min'_le S x hx'.2) (Ne.symm hx'.1)
      have hS : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
      rw [hS, orderedProd_insert_of_lt _ hlt, Module.End.mul_apply]
      obtain ⟨hW', hZ', hSub'⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
      obtain ⟨hW2, hZ2, hSub2⟩ := psiMinus_Z_vecSupp (K := K) (i := I a) hW' hZ' hSub'
      refine ⟨hW2, ?_, hSub2⟩
      have hsum : ∑ r ∈ insert a (S.erase a), (β.sup id + I r + 1) =
          (β.sup id + I a + 1) + ∑ r ∈ S.erase a, (β.sup id + I r + 1) :=
        Finset.sum_insert (Finset.notMem_erase a S)
      rw [hsum]
      intro T
      have hT := hZ2 T
      rwa [show A - ((∑ r ∈ S.erase a, (β.sup id + I r + 1) : ℕ) : ℤ) - ((β.sup id + I a + 1 : ℕ) : ℤ) =
          A - (((β.sup id + I a + 1) + ∑ r ∈ S.erase a, (β.sup id + I r + 1) : ℕ) : ℤ) by
        push_cast; omega] at hT
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, orderedProd_empty, Module.End.one_apply]
      simpa using ⟨hW, hZ, hSub⟩

lemma normOrd2_vecSupp {K m : ℕ} (I J : Fin m → ℕ) (I' J' : Finset (Fin m))
    (α β : Finset ℕ) :
    SuppWGe (-((∑ s : Fin m, (β.sup id + J s + 1) : ℕ) : ℤ))
      (normOrd2 (S := LPoly) (fun r => psiPlus K (I r) Zpow) (fun r => psiMinus K (I r) Zpow)
        (fun s => psiPlus K (J s) Wpow) (fun s => psiMinus K (J s) Wpow) I' J'
        (basisVec LPoly β) α) ∧
    SuppZGe (-((∑ r : Fin m, (β.sup id + I r + 1) : ℕ) : ℤ))
      (normOrd2 (S := LPoly) (fun r => psiPlus K (I r) Zpow) (fun r => psiMinus K (I r) Zpow)
        (fun s => psiPlus K (J s) Wpow) (fun s => psiMinus K (J s) Wpow) I' J'
        (basisVec LPoly β) α) := by
  unfold normOrd2
  simp only [endL_sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ A ∈ I'.powerset, ∀ B ∈ J'.powerset,
      let v := (orderedProd (fun r => psiPlus K (I r) Zpow) A *
        orderedProd (fun s => psiPlus K (J s) Wpow) B *
        orderedProd (fun r => psiMinus K (I r) Zpow) (I' \ A) *
        orderedProd (fun s => psiMinus K (J s) Wpow) (J' \ B)) (basisVec LPoly β) α
      SuppWGe (-((∑ s : Fin m, (β.sup id + J s + 1) : ℕ) : ℤ)) v ∧
      SuppZGe (-((∑ r : Fin m, (β.sup id + I r + 1) : ℕ) : ℤ)) v := by
    intro A _ B _
    dsimp only
    simp only [Module.End.mul_apply]
    obtain ⟨hW0, hZ0, hSub0⟩ := vecSupp_basisVec β
    obtain ⟨hW1, hZ1, hSub1⟩ := orderedProd_psiMinus_W_vecSupp (K := K) J (J' \ B) hW0 hZ0 hSub0
    obtain ⟨hW2, hZ2, _⟩ := orderedProd_psiMinus_Z_vecSupp (K := K) I (I' \ A) hW1 hZ1 hSub1
    obtain ⟨hW3, hZ3⟩ := orderedProd_psiPlus_vecSupp (K := K) J Wpow
      (fun j _ _ _ hW hZ => psiPlus_W_vecSupp hW hZ) B hW2 hZ2
    obtain ⟨hW4, hZ4⟩ := orderedProd_psiPlus_vecSupp (K := K) I Zpow
      (fun i _ _ _ hW hZ => psiPlus_Z_vecSupp hW hZ) A hW3 hZ3
    have hleW : ∑ s ∈ J' \ B, (β.sup id + J s + 1) ≤ ∑ s : Fin m, (β.sup id + J s + 1) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hleZ : ∑ r ∈ I' \ A, (β.sup id + I r + 1) ≤ ∑ r : Fin m, (β.sup id + I r + 1) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    refine ⟨(hW4 α).mono (by omega), (hZ4 α).mono (by omega)⟩
  refine ⟨SuppWGe.sum fun A hA => SuppWGe.sum fun B hB => ?_,
    SuppZGe.sum fun A hA => SuppZGe.sum fun B hB => ?_⟩
  · rw [← zsmul_eq_mul]; exact (hterm A hA B hB).1.zsmul _
  · rw [← zsmul_eq_mul]; exact (hterm A hA B hB).2.zsmul _

/-- **Master Commutator Identity** at `(z^{-s-1} w^s)` for truncated vertex operators `Y_op K`. -/
theorem master_commutator_coeff {m K : ℕ} (hm : 1 ≤ m) (I J : Fin m → ℕ)
    (α β : Finset ℕ) (s : ℤ)
    (hKI : ∀ r, I r ≤ K) (hKJ : ∀ r, J r ≤ K)
    (hKW : ∀ r, s + ((∑ t : Fin m, (β.sup id + J t + 1) : ℕ) : ℤ) ≤ ((K - J r : ℕ) : ℤ))
    (hKZ : ∀ r, -s - 1 + ((∑ t : Fin m, (β.sup id + I t + 1) : ℕ) : ℤ) ≤ ((K - I r : ℕ) : ℤ)) :
    let L := (∑ r : Fin m, I r) + (∑ r : Fin m, J r) + m - 1
    (((Z - W) ^ L) *
      ((Y_op K I Zpow * Y_op K J Wpow -
        (((-1 : ℤ) ^ m : ℤ) : LPoly) • (Y_op K J Wpow * Y_op K I Zpow))
        (basisVec LPoly β) α)).coeff (-s - 1, s) =
    ((-1 : ℤ) ^ (m * (m - 1) / 2) * cDet I J Finset.univ Finset.univ) *
      if α = β then 1 else 0 := by
  intro L
  have hcomm := Y_alg_commutator_eq (S := LPoly) (R := EndL)
    (fun r => psiPlus K (I r) Zpow) (fun r => psiMinus K (I r) Zpow)
    (fun s => psiPlus K (J s) Wpow) (fun s => psiMinus K (J s) Wpow)
    (Mpos K I J) (Mneg K I J) (Mtilde K I J)
    (fun r s => psiPlus_anticomm K (I r) (J s) Zpow Wpow)
    (fun r s => psiMinus_anticomm K (I r) (J s) Zpow Wpow)
    (fun r s => psiMinus_Z_psiPlus_W_anticomm (hKJ s))
    (fun s r => psiMinus_W_psiPlus_Z_anticomm (hKI r))
    (fun _ _ => rfl)
  change (((Z - W) ^ L) *
    ((Y_alg (S := LPoly) (fun r => psiPlus K (I r) Zpow) (fun r => psiMinus K (I r) Zpow) *
      Y_alg (S := LPoly) (fun s => psiPlus K (J s) Wpow) (fun s => psiMinus K (J s) Wpow) -
      (((-1 : ℤ) ^ m : ℤ) : LPoly) •
        (Y_alg (S := LPoly) (fun s => psiPlus K (J s) Wpow) (fun s => psiMinus K (J s) Wpow) *
         Y_alg (S := LPoly) (fun r => psiPlus K (I r) Zpow) (fun r => psiMinus K (I r) Zpow)))
      (basisVec LPoly β) α)).coeff (-s - 1, s) = _
  rw [hcomm]
  simp only [endL_sum_apply, Finset.mul_sum,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  set BW : ℕ := ∑ t : Fin m, (β.sup id + J t + 1)
  set BZ : ℕ := ∑ t : Fin m, (β.sup id + I t + 1)
  set NW : ℕ := (s + (BW : ℤ)).toNat
  set NZ : ℕ := (-s - 1 + (BZ : ℤ)).toNat
  have hBW_pos : 1 ≤ BW := by
    let r0 : Fin m := ⟨0, hm⟩
    calc 1 ≤ β.sup id + J r0 + 1 := by omega
      _ ≤ ∑ t : Fin m, (β.sup id + J t + 1) :=
          Finset.single_le_sum (f := fun t : Fin m => β.sup id + J t + 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r0)
  have hBZ_pos : 1 ≤ BZ := by
    let r0 : Fin m := ⟨0, hm⟩
    calc 1 ≤ β.sup id + I r0 + 1 := by omega
      _ ≤ ∑ t : Fin m, (β.sup id + I t + 1) :=
          Finset.single_le_sum (f := fun t : Fin m => β.sup id + I t + 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ r0)
  have hNW_le : ∀ r, NW ≤ K - J r := fun r => by have := hKW r; omega
  have hNZ_le : ∀ r, NZ ≤ K - I r := fun r => by have := hKZ r; omega
  have hs_le_NW : s + (BW : ℤ) ≤ (NW : ℤ) := by omega
  have hs_le_NZ : -s - 1 + (BZ : ℤ) ≤ (NZ : ℤ) := by omega
  -- Only `U = univ, V = univ` survives!
  rw [Finset.sum_eq_single Finset.univ]
  · rw [Finset.sum_eq_single Finset.univ]
    · rw [if_pos rfl]
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.compl_univ,
        shuffleSign_empty_left, shuffleSign_empty_right, one_mul, Finset.card_univ,
        Fintype.card_fin, normOrd2_empty, Module.End.one_apply]
      have hsign_mul :
          ((Z - W) ^ L *
            (((((-1 : ℤ) ^ (m * (m - 1) / 2) : ℤ) : LPoly) *
              (subDet (Mpos K I J) Finset.univ Finset.univ -
                subDet (Mtilde K I J) Finset.univ Finset.univ)) *
              basisVec LPoly β α)).coeff (-s - 1, s) =
          ((-1 : ℤ) ^ (m * (m - 1) / 2)) *
            (((Z - W) ^ L * subDet (Mpos K I J) Finset.univ Finset.univ).coeff (-s - 1, s) -
             ((Z - W) ^ L * subDet (Mtilde K I J) Finset.univ Finset.univ).coeff (-s - 1, s)) *
            if α = β then 1 else 0 := by
        unfold basisVec
        by_cases hαβ : α = β
        · subst hαβ
          simp only [↓reduceIte, mul_one]
          have h1 : (Z - W) ^ L *
              (((((-1 : ℤ) ^ (m * (m - 1) / 2) : ℤ) : LPoly) *
                (subDet (Mpos K I J) Finset.univ Finset.univ -
                  subDet (Mtilde K I J) Finset.univ Finset.univ))) =
              ((-1 : ℤ) ^ (m * (m - 1) / 2)) •
                ((Z - W) ^ L * subDet (Mpos K I J) Finset.univ Finset.univ -
                 (Z - W) ^ L * subDet (Mtilde K I J) Finset.univ Finset.univ) := by
            rw [zsmul_eq_mul, mul_sub]; ring
          rw [h1, lpoly_zsmul_coeff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
        · simp only [hαβ, ↓reduceIte, mul_zero]
          rw [AddMonoidAlgebra.coeff_zero]; rfl
      rw [hsign_mul]
      have hne_u : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      have hd_top : dUV I J Finset.univ Finset.univ = L + 1 := by
        unfold dUV L; simp only [Finset.card_univ, Fintype.card_fin]; omega
      have hpos_det := subDet_Mpos_agreeBelowW (K := K) (N := NW) I J hne_u rfl
        (fun r _ => hNW_le r)
      have hneg_det := subDet_Mtilde_agreeBelowZ (K := K) (N := NZ) I J hne_u rfl
        (fun r _ => hNZ_le r)
      have hpos_L : AgreeBelowW (NW : ℤ)
          ((Z - W) ^ L * subDet (Mpos K I J) Finset.univ Finset.univ)
          (cDet I J Finset.univ Finset.univ • Fpos 1 NW) := by
        have h1 := (hpos_det.mono (by omega : (NW : ℤ) - 0 ≤ (NW : ℤ))).mul_left
          (suppWGe_Z_sub_W_pow L)
        have h2 : (Z - W) ^ L * (cDet I J Finset.univ Finset.univ • Fpos (dUV I J Finset.univ Finset.univ) NW) =
            cDet I J Finset.univ Finset.univ • ((Z - W) ^ L * Fpos (L + 1) NW) := by
          rw [hd_top, mul_smul_comm]
        rw [h2] at h1
        exact h1.trans ((Z_sub_W_pow_mul_Fpos_top L NW).zsmul _)
      have hneg_L : AgreeBelowZ (NZ : ℤ)
          ((Z - W) ^ L * subDet (Mtilde K I J) Finset.univ Finset.univ)
          (cDet I J Finset.univ Finset.univ • Fneg 1 NZ) := by
        have h1 := (hneg_det.mono (by omega : (NZ : ℤ) - 0 ≤ (NZ : ℤ))).mul_left
          (suppZGe_Z_sub_W_pow L)
        have h2 : (Z - W) ^ L * (cDet I J Finset.univ Finset.univ • Fneg (dUV I J Finset.univ Finset.univ) NZ) =
            cDet I J Finset.univ Finset.univ • ((Z - W) ^ L * Fneg (L + 1) NZ) := by
          rw [hd_top, mul_smul_comm]
        rw [h2] at h1
        exact h1.trans ((Z_sub_W_pow_mul_Fneg_top L NZ).zsmul _)
      rw [hpos_L (-s - 1) s (by omega), hneg_L (-s - 1) s (by omega),
        lpoly_zsmul_coeff, lpoly_zsmul_coeff, ← mul_sub,
        Fpos_one_sub_Fneg_one NW NZ s (by omega) (by omega), mul_one]
    · intro V _ hV
      by_cases hUV : (Finset.univ : Finset (Fin m)).card = V.card
      · exfalso
        exact hV (Finset.eq_univ_of_card V (by simpa using hUV.symm))
      · rw [if_neg hUV]
        simp only [LinearMap.zero_apply, Pi.zero_apply, mul_zero]
        rw [AddMonoidAlgebra.coeff_zero]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro U _ hU
    refine Finset.sum_eq_zero fun V _ => ?_
    by_cases hUV : U.card = V.card
    · rw [if_pos hUV]
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hUe : U = ∅
      · subst hUe
        have hVe : V = ∅ := Finset.card_eq_zero.mp (by simpa using hUV.symm)
        subst hVe
        rw [subDet_empty, subDet_empty, sub_self, mul_zero, zero_mul, mul_zero]
        rw [AddMonoidAlgebra.coeff_zero]; rfl
      · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUe
        have hUlt : U.card < m := by
          have hle : U.card ≤ m := by simpa using U.card_le_univ
          have hne_c : U.card ≠ m := fun h => hU (Finset.eq_univ_of_card U (by simpa using h))
          omega
        have hd_ge : 1 ≤ dUV I J U V := by
          unfold dUV; have := Finset.card_pos.mpr hne; omega
        have hd_le : dUV I J U V ≤ L := by
          unfold dUV L
          have h1 : ∑ r ∈ U, I r ≤ ∑ r : Fin m, I r :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have h2 : ∑ s ∈ V, J s ≤ ∑ s : Fin m, J s :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          omega
        set N_op : LPoly := normOrd2 (S := LPoly)
          (fun r => psiPlus K (I r) Zpow) (fun r => psiMinus K (I r) Zpow)
          (fun s => psiPlus K (J s) Wpow) (fun s => psiMinus K (J s) Wpow)
          Uᶜ Vᶜ (basisVec LPoly β) α
        obtain ⟨hNW_op, hNZ_op⟩ := normOrd2_vecSupp (K := K) I J Uᶜ Vᶜ α β
        have hpos_det := subDet_Mpos_agreeBelowW (K := K) (N := NW) I J hne hUV
          (fun r _ => hNW_le r)
        have hneg_det := subDet_Mtilde_agreeBelowZ (K := K) (N := NZ) I J hne hUV
          (fun r _ => hNZ_le r)
        have hpos_L : AgreeBelowW (NW : ℤ)
            ((Z - W) ^ L * subDet (Mpos K I J) U V)
            (cDet I J U V • (Z - W) ^ (L - dUV I J U V)) := by
          have h1 := (hpos_det.mono (by omega : (NW : ℤ) - 0 ≤ (NW : ℤ))).mul_left
            (suppWGe_Z_sub_W_pow L)
          rw [mul_smul_comm] at h1
          exact h1.trans ((Z_sub_W_pow_mul_Fpos_cancel hd_ge hd_le).zsmul _)
        have hneg_L : AgreeBelowZ (NZ : ℤ)
            ((Z - W) ^ L * subDet (Mtilde K I J) U V)
            (cDet I J U V • (Z - W) ^ (L - dUV I J U V)) := by
          have h1 := (hneg_det.mono (by omega : (NZ : ℤ) - 0 ≤ (NZ : ℤ))).mul_left
            (suppZGe_Z_sub_W_pow L)
          rw [mul_smul_comm] at h1
          exact h1.trans ((Z_sub_W_pow_mul_Fneg_cancel hd_ge hd_le).zsmul _)
        have hpos_N : (((Z - W) ^ L * subDet (Mpos K I J) U V) * N_op).coeff (-s - 1, s) =
            ((cDet I J U V • (Z - W) ^ (L - dUV I J U V)) * N_op).coeff (-s - 1, s) := by
          have h := (hpos_L.mono (by omega : s - -(BW : ℤ) ≤ (NW : ℤ))).mul_right hNW_op
          exact h (-s - 1) s (le_refl s)
        have hneg_N : (((Z - W) ^ L * subDet (Mtilde K I J) U V) * N_op).coeff (-s - 1, s) =
            ((cDet I J U V • (Z - W) ^ (L - dUV I J U V)) * N_op).coeff (-s - 1, s) := by
          have h := (hneg_L.mono (by omega : (-s - 1) - -(BZ : ℤ) ≤ (NZ : ℤ))).mul_right hNZ_op
          exact h (-s - 1) s (le_refl (-s - 1))
        set sgn : ℤ := shuffleSign Uᶜ U * shuffleSign V Vᶜ * (-1 : ℤ) ^ (U.card * (U.card - 1) / 2)
        have hrearr :
            (Z - W) ^ L * (((sgn : LPoly) * (subDet (Mpos K I J) U V - subDet (Mtilde K I J) U V)) * N_op) =
            sgn • (((Z - W) ^ L * subDet (Mpos K I J) U V) * N_op -
                   ((Z - W) ^ L * subDet (Mtilde K I J) U V) * N_op) := by
          rw [zsmul_eq_mul, mul_sub, sub_mul]; ring
        rw [hrearr, lpoly_zsmul_coeff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          hpos_N, hneg_N, sub_self, mul_zero]
    · rw [if_neg hUV]
      simp only [LinearMap.zero_apply, Pi.zero_apply, mul_zero]
      rw [AddMonoidAlgebra.coeff_zero]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Matrix Elements, Variable Swap, Energy Shift, and Factorization -/

/-- Matrix element `⟨α | Y_{K, I}[b] | β⟩ ∈ ℤ`. -/
def Y_mat (K : ℕ) {m : ℕ} (I : Fin m → ℕ) (b : ℤ) (α β : Finset ℕ) : ℤ :=
  (Y_op K I Zpow (basisVec LPoly β) α).coeff (b, 0)

/-- Swap automorphism `(a, b) ↦ (b, a)` on `LPoly`. -/
def swapAddEquiv : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def swapLPoly : LPoly ≃ₐ[ℤ] LPoly :=
  AddMonoidAlgebra.domCongr ℤ ℤ swapAddEquiv

lemma swapLPoly_coeff (f : LPoly) (a b : ℤ) :
    (swapLPoly f).coeff (a, b) = f.coeff (b, a) := by
  unfold swapLPoly
  rw [AddMonoidAlgebra.coeff_domCongr]
  rfl

lemma swapLPoly_monom (a b : ℤ) : swapLPoly (monom a b) = monom b a := by
  apply AddMonoidAlgebra.coeff_injective
  ext ⟨x, y⟩
  rw [swapLPoly_coeff, monom_coeff, monom_coeff]
  simp [and_comm]

lemma swapLPoly_Zpow (a : ℤ) : swapLPoly (Zpow a) = Wpow a :=
  swapLPoly_monom a 0

lemma swapLPoly_cOp (k : ℕ) (v : Finset ℕ → LPoly) (T : Finset ℕ) :
    swapLPoly (cOp LPoly k v T) = cOp LPoly k (fun U => swapLPoly (v U)) T := by
  simp only [cOp_apply]
  by_cases hk : k ∈ T
  · rw [if_pos hk, if_pos hk, map_mul, map_intCast]
  · rw [if_neg hk, if_neg hk, map_zero]

lemma swapLPoly_aOp (k : ℕ) (v : Finset ℕ → LPoly) (T : Finset ℕ) :
    swapLPoly (aOp LPoly k v T) = aOp LPoly k (fun U => swapLPoly (v U)) T := by
  simp only [aOp_apply]
  by_cases hk : k ∉ T
  · rw [if_pos hk, if_pos hk, map_mul, map_intCast]
  · rw [if_neg hk, if_neg hk, map_zero]

lemma swapLPoly_psiPlus (K i : ℕ) (v : Finset ℕ → LPoly) (T : Finset ℕ) :
    swapLPoly (psiPlus K i Zpow v T) = psiPlus K i Wpow (fun U => swapLPoly (v U)) T := by
  unfold psiPlus
  simp only [endL_sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_zsmul, swapLPoly_Zpow, swapLPoly_cOp]

lemma swapLPoly_psiMinus (K i : ℕ) (v : Finset ℕ → LPoly) (T : Finset ℕ) :
    swapLPoly (psiMinus K i Zpow v T) = psiMinus K i Wpow (fun U => swapLPoly (v U)) T := by
  unfold psiMinus
  simp only [endL_sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_zsmul, swapLPoly_Zpow, swapLPoly_aOp]

lemma swapLPoly_orderedProd {m : ℕ} (f g : Fin m → EndL)
    (hstep : ∀ r v T, swapLPoly (f r v T) = g r (fun U => swapLPoly (v U)) T)
    (S : Finset (Fin m)) (v : Finset ℕ → LPoly) (T : Finset ℕ) :
    swapLPoly (orderedProd f S v T) = orderedProd g S (fun U => swapLPoly (v U)) T := by
  induction S using Finset.strongInduction generalizing v T with
  | H S ih =>
    by_cases hne : S.Nonempty
    · let a := S.min' hne
      have ha : a ∈ S := Finset.min'_mem S hne
      have hlt : ∀ x ∈ S.erase a, a < x := fun x hx => by
        have hx' := Finset.mem_erase.mp hx
        exact lt_of_le_of_ne (Finset.min'_le S x hx'.2) (Ne.symm hx'.1)
      have hS : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
      rw [hS, orderedProd_insert_of_lt f hlt, orderedProd_insert_of_lt g hlt,
        Module.End.mul_apply, Module.End.mul_apply, hstep]
      have hfun : (fun U => swapLPoly (orderedProd f (S.erase a) v U)) =
          orderedProd g (S.erase a) (fun U => swapLPoly (v U)) := by
        funext U; exact ih (S.erase a) (Finset.erase_ssubset ha) v U
      rw [hfun]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, orderedProd_empty, orderedProd_empty,
        Module.End.one_apply, Module.End.one_apply]

lemma swapLPoly_Y_op (K : ℕ) {m : ℕ} (I : Fin m → ℕ) (α β : Finset ℕ) :
    swapLPoly (Y_op K I Zpow (basisVec LPoly β) α) = Y_op K I Wpow (basisVec LPoly β) α := by
  have hbasis : (fun U => swapLPoly (basisVec LPoly β U)) = basisVec LPoly β := by
    funext U; unfold basisVec; split_ifs <;> simp
  unfold Y_op Y_alg
  simp only [endL_sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, Module.End.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [map_mul, map_intCast]
  congr 1
  rw [swapLPoly_orderedProd _ _ (fun r => swapLPoly_psiPlus K (I r))]
  have hfun : (fun U => swapLPoly (orderedProd (fun r => psiMinus K (I r) Zpow) Aᶜ (basisVec LPoly β) U)) =
      orderedProd (fun r => psiMinus K (I r) Wpow) Aᶜ (basisVec LPoly β) := by
    funext U
    rw [swapLPoly_orderedProd _ _ (fun r => swapLPoly_psiMinus K (I r)), hbasis]
  rw [hfun]

/-- Vector supported only on `W`-degree `0`. -/
def OnlyZ (v : Finset ℕ → LPoly) : Prop :=
  ∀ T a b, b ≠ 0 → (v T).coeff (a, b) = 0

lemma onlyZ_basisVec (β : Finset ℕ) : OnlyZ (basisVec LPoly β) := by
  intro T a b hb
  unfold basisVec; split_ifs
  · rw [lpoly_one_coeff]; simp [hb]
  · rw [AddMonoidAlgebra.coeff_zero]; rfl

lemma onlyZ_Zpow_mul {c a₀ : ℤ} {f : LPoly} (hf : ∀ a b, b ≠ 0 → f.coeff (a, b) = 0) :
    ∀ a b, b ≠ 0 → ((c • Zpow a₀) * f).coeff (a, b) = 0 := by
  intro a b hb
  rw [smul_mul_assoc, lpoly_zsmul_coeff]
  unfold Zpow monom
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  have : ((a, b) + (-a₀, 0)).2 = b := by simp
  have hf0 := hf (a - a₀) b hb
  have heq : -(a₀, (0 : ℤ)) + (a, b) = (a - a₀, b) := by ext <;> simp [sub_eq_add_neg, add_comm]
  rw [heq, hf0, mul_zero]

lemma onlyZ_psiPlus (K i : ℕ) {v : Finset ℕ → LPoly} (hv : OnlyZ v) :
    OnlyZ (psiPlus K i Zpow v) := by
  intro T a b hb
  unfold psiPlus
  rw [endL_sum_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, cOp_apply]
  by_cases hk : k ∈ T
  · rw [if_pos hk]
    refine onlyZ_Zpow_mul (fun x y hy => ?_) a b hb
    rw [show (fockSign k T : LPoly) * v (T.erase k) = fockSign k T • v (T.erase k) by
      simp [zsmul_eq_mul], lpoly_zsmul_coeff, hv _ x y hy, mul_zero]
  · rw [if_neg hk, mul_zero, AddMonoidAlgebra.coeff_zero]; rfl

lemma onlyZ_psiMinus (K i : ℕ) {v : Finset ℕ → LPoly} (hv : OnlyZ v) :
    OnlyZ (psiMinus K i Zpow v) := by
  intro T a b hb
  unfold psiMinus
  rw [endL_sum_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, aOp_apply]
  by_cases hk : k ∉ T
  · rw [if_pos hk]
    refine onlyZ_Zpow_mul (fun x y hy => ?_) a b hb
    rw [show (fockSign k T : LPoly) * v (insert k T) = fockSign k T • v (insert k T) by
      simp [zsmul_eq_mul], lpoly_zsmul_coeff, hv _ x y hy, mul_zero]
  · rw [if_neg hk, mul_zero, AddMonoidAlgebra.coeff_zero]; rfl

lemma onlyZ_orderedProd {m : ℕ} (f : Fin m → EndL)
    (hstep : ∀ r v, OnlyZ v → OnlyZ (f r v)) (S : Finset (Fin m)) {v : Finset ℕ → LPoly}
    (hv : OnlyZ v) : OnlyZ (orderedProd f S v) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · let a := S.min' hne
      have ha : a ∈ S := Finset.min'_mem S hne
      have hlt : ∀ x ∈ S.erase a, a < x := fun x hx => by
        have hx' := Finset.mem_erase.mp hx
        exact lt_of_le_of_ne (Finset.min'_le S x hx'.2) (Ne.symm hx'.1)
      have hS : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
      rw [hS, orderedProd_insert_of_lt f hlt, Module.End.mul_apply]
      exact hstep a _ (ih (S.erase a) (Finset.erase_ssubset ha))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, orderedProd_empty, Module.End.one_apply]
      exact hv

lemma Y_op_Z_coeff (K : ℕ) {m : ℕ} (I : Fin m → ℕ) (α β : Finset ℕ) (a b : ℤ) :
    (Y_op K I Zpow (basisVec LPoly β) α).coeff (a, b) =
      if b = 0 then Y_mat K I a α β else 0 := by
  by_cases hb : b = 0
  · subst hb; simp [Y_mat]
  · rw [if_neg hb]
    have hZ : OnlyZ (Y_op K I Zpow (basisVec LPoly β)) := by
      intro T x y hy
      unfold Y_op Y_alg
      rw [endL_sum_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun A _ => ?_
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Module.End.mul_apply]
      rw [← zsmul_eq_mul, lpoly_zsmul_coeff]
      have h1 := onlyZ_orderedProd (fun r => psiMinus K (I r) Zpow)
        (fun r _ hv => onlyZ_psiMinus K (I r) hv) Aᶜ (onlyZ_basisVec β)
      have h2 := onlyZ_orderedProd (fun r => psiPlus K (I r) Zpow)
        (fun r _ hv => onlyZ_psiPlus K (I r) hv) A h1
      rw [h2 T x y hy, mul_zero]
    exact hZ α a b hb

lemma Y_op_W_coeff (K : ℕ) {m : ℕ} (I : Fin m → ℕ) (α β : Finset ℕ) (a b : ℤ) :
    (Y_op K I Wpow (basisVec LPoly β) α).coeff (a, b) =
      if a = 0 then Y_mat K I b α β else 0 := by
  rw [← swapLPoly_Y_op, swapLPoly_coeff, Y_op_Z_coeff]

/-! ### Energy Shift and Finite State Support -/

/-- Energy conservation predicate: every `(a, b)`-component of `v T` has `deg2 T = E + 2a + 2b`. -/
def HasEnergy (E : ℤ) (v : Finset ℕ → LPoly) : Prop :=
  ∀ T a b, (v T).coeff (a, b) ≠ 0 → (deg2 T : ℤ) = E + 2 * a + 2 * b

lemma hasEnergy_basisVec (β : Finset ℕ) : HasEnergy (deg2 β : ℤ) (basisVec LPoly β) := by
  intro T a b hne
  unfold basisVec at hne
  split_ifs at hne with hT
  · subst hT
    rw [lpoly_one_coeff] at hne
    split_ifs at hne with hab
    · rcases hab with ⟨rfl, rfl⟩; omega
    · exact absurd rfl hne
  · rw [AddMonoidAlgebra.coeff_zero] at hne; exact absurd rfl hne

lemma deg2_insert_of_notMem {k : ℕ} {T : Finset ℕ} (hk : k ∉ T) :
    deg2 (insert k T) = deg2 T + (2 * k + 1) := by
  unfold deg2
  rw [Finset.sum_insert hk, add_comm]

lemma deg2_erase_add {k : ℕ} {T : Finset ℕ} (hk : k ∈ T) :
    deg2 (T.erase k) + (2 * k + 1) = deg2 T := by
  have := deg2_insert_of_notMem (Finset.notMem_erase k T)
  rw [Finset.insert_erase hk] at this
  exact this.symm

lemma hasEnergy_psiPlus_Z {K i : ℕ} {E : ℤ} {v : Finset ℕ → LPoly} (hv : HasEnergy E v) :
    HasEnergy (E + (2 * (i : ℤ) + 1)) (psiPlus K i Zpow v) := by
  intro T a b hne
  unfold psiPlus at hne
  rw [endL_sum_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
  obtain ⟨k, _, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, cOp_apply] at hkne
  by_cases hkT : k ∈ T
  · rw [if_pos hkT, smul_mul_assoc, lpoly_zsmul_coeff] at hkne
    unfold Zpow monom at hkne
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at hkne
    have heq : -(((k : ℤ) - (i : ℤ)), (0 : ℤ)) + (a, b) = (a - ((k : ℤ) - (i : ℤ)), b) := by
      ext <;> simp [sub_eq_add_neg, add_comm]
    rw [heq, show (fockSign k T : LPoly) * v (T.erase k) = fockSign k T • v (T.erase k) by
      simp [zsmul_eq_mul], lpoly_zsmul_coeff] at hkne
    have hv_ne : (v (T.erase k)).coeff (a - ((k : ℤ) - (i : ℤ)), b) ≠ 0 := by
      intro h0; rw [h0, mul_zero, mul_zero] at hkne; exact hkne rfl
    have hE := hv (T.erase k) (a - ((k : ℤ) - (i : ℤ))) b hv_ne
    have hdeg := deg2_erase_add hkT
    omega
  · rw [if_neg hkT, mul_zero, AddMonoidAlgebra.coeff_zero] at hkne; exact absurd rfl hkne

lemma hasEnergy_psiMinus_Z {K i : ℕ} {E : ℤ} {v : Finset ℕ → LPoly} (hv : HasEnergy E v) :
    HasEnergy (E + (2 * (i : ℤ) + 1)) (psiMinus K i Zpow v) := by
  intro T a b hne
  unfold psiMinus at hne
  rw [endL_sum_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
  obtain ⟨k, _, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, aOp_apply] at hkne
  by_cases hkT : k ∉ T
  · rw [if_pos hkT, smul_mul_assoc, lpoly_zsmul_coeff] at hkne
    unfold Zpow monom at hkne
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at hkne
    have heq : -((-(k : ℤ) - (i : ℤ) - 1), (0 : ℤ)) + (a, b) = (a + (k : ℤ) + (i : ℤ) + 1, b) := by
      ext
      · simp; omega
      · simp
    rw [heq, show (fockSign k T : LPoly) * v (insert k T) = fockSign k T • v (insert k T) by
      simp [zsmul_eq_mul], lpoly_zsmul_coeff] at hkne
    have hv_ne : (v (insert k T)).coeff (a + (k : ℤ) + (i : ℤ) + 1, b) ≠ 0 := by
      intro h0; rw [h0, mul_zero, mul_zero] at hkne; exact hkne rfl
    have hE := hv (insert k T) (a + (k : ℤ) + (i : ℤ) + 1) b hv_ne
    have hdeg := deg2_insert_of_notMem hkT
    omega
  · rw [if_neg hkT, mul_zero, AddMonoidAlgebra.coeff_zero] at hkne; exact absurd rfl hkne

lemma hasEnergy_orderedProd {m : ℕ} (I : Fin m → ℕ) (f : Fin m → EndL)
    (hstep : ∀ r E v, HasEnergy E v → HasEnergy (E + (2 * (I r : ℤ) + 1)) (f r v))
    (S : Finset (Fin m)) {E : ℤ} {v : Finset ℕ → LPoly} (hv : HasEnergy E v) :
    HasEnergy (E + ∑ r ∈ S, (2 * (I r : ℤ) + 1)) (orderedProd f S v) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · let a := S.min' hne
      have ha : a ∈ S := Finset.min'_mem S hne
      have hlt : ∀ x ∈ S.erase a, a < x := fun x hx => by
        have hx' := Finset.mem_erase.mp hx
        exact lt_of_le_of_ne (Finset.min'_le S x hx'.2) (Ne.symm hx'.1)
      have hS : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
      rw [hS, orderedProd_insert_of_lt f hlt, Module.End.mul_apply]
      have h1 := hstep a _ _ (ih (S.erase a) (Finset.erase_ssubset ha))
      have hsum : ∑ r ∈ insert a (S.erase a), (2 * (I r : ℤ) + 1) =
          (2 * (I a : ℤ) + 1) + ∑ r ∈ S.erase a, (2 * (I r : ℤ) + 1) :=
        Finset.sum_insert (Finset.notMem_erase a S)
      rw [hsum]
      intro T x y hxy
      have := h1 T x y hxy
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, orderedProd_empty, Module.End.one_apply]
      simpa using hv

lemma Y_mat_energy {K m : ℕ} (I : Fin m → ℕ) (b : ℤ) (α β : Finset ℕ)
    (hne : Y_mat K I b α β ≠ 0) :
    (deg2 α : ℤ) = (deg2 β : ℤ) + 2 * b + ∑ r : Fin m, (2 * (I r : ℤ) + 1) := by
  have hE : HasEnergy ((deg2 β : ℤ) + ∑ r : Fin m, (2 * (I r : ℤ) + 1))
      (Y_op K I Zpow (basisVec LPoly β)) := by
    intro T x y hxy
    unfold Y_op Y_alg at hxy
    rw [endL_sum_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hxy
    obtain ⟨A, _, hAne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Module.End.mul_apply] at hAne
    rw [← zsmul_eq_mul, lpoly_zsmul_coeff] at hAne
    have hnz : (orderedProd (fun r => psiPlus K (I r) Zpow) A
        (orderedProd (fun r => psiMinus K (I r) Zpow) Aᶜ (basisVec LPoly β)) T).coeff (x, y) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hAne; exact hAne rfl
    have h1 := hasEnergy_orderedProd I (fun r => psiMinus K (I r) Zpow)
      (fun r _ _ hv => hasEnergy_psiMinus_Z hv) Aᶜ (hasEnergy_basisVec β)
    have h2 := hasEnergy_orderedProd I (fun r => psiPlus K (I r) Zpow)
      (fun r _ _ hv => hasEnergy_psiPlus_Z hv) A h1
    have hsum : (∑ r ∈ Aᶜ, (2 * (I r : ℤ) + 1)) + ∑ r ∈ A, (2 * (I r : ℤ) + 1) =
        ∑ r : Fin m, (2 * (I r : ℤ) + 1) := by
      rw [add_comm, Finset.sum_add_sum_compl]
    have hres := h2 T x y hnz
    omega
  have := hE α b 0 hne
  omega

/-- Every `cOp k`, `aOp k` (`k ≤ K`) keeps Fock states inside `(β ∪ range (K + 1)).powerset`. -/
lemma Y_op_state_support (K : ℕ) {m : ℕ} (I : Fin m → ℕ) (var : ℤ → LPoly) (β : Finset ℕ) :
    VecSuppSub (β ∪ Finset.range (K + 1)) (Y_op K I var (basisVec LPoly β)) := by
  set U := β ∪ Finset.range (K + 1)
  have hc : ∀ k ∈ Finset.range (K + 1), ∀ v, VecSuppSub U v → VecSuppSub U (cOp LPoly k v) := by
    intro k hk v hv T hT
    rw [cOp_apply]
    split_ifs with hkT
    · have hnot : ¬ T.erase k ⊆ U := by
        intro hsub
        apply hT
        intro x hx
        by_cases hxk : x = k
        · subst hxk; exact Finset.mem_union_right β hk
        · exact hsub (Finset.mem_erase.mpr ⟨hxk, hx⟩)
      rw [hv _ hnot, mul_zero]
    · rfl
  have ha : ∀ k ∈ Finset.range (K + 1), ∀ v, VecSuppSub U v → VecSuppSub U (aOp LPoly k v) := by
    intro k _ v hv T hT
    rw [aOp_apply]
    by_cases hkT : k ∉ T
    · rw [if_pos hkT]
      have hnot : ¬ insert k T ⊆ U := fun hsub => hT ((Finset.subset_insert k T).trans hsub)
      rw [hv _ hnot, mul_zero]
    · rw [if_neg hkT]
  have hpP : ∀ i v, VecSuppSub U v → VecSuppSub U (psiPlus K i var v) := by
    intro i v hv T hT
    unfold psiPlus
    rw [endL_sum_apply]
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hc k hk v hv T hT, mul_zero]
  have hpM : ∀ i v, VecSuppSub U v → VecSuppSub U (psiMinus K i var v) := by
    intro i v hv T hT
    unfold psiMinus
    rw [endL_sum_apply]
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ha k hk v hv T hT, mul_zero]
  have hord : ∀ (f : Fin m → EndL), (∀ r v, VecSuppSub U v → VecSuppSub U (f r v)) →
      ∀ S v, VecSuppSub U v → VecSuppSub U (orderedProd f S v) := by
    intro f hf S v hv
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases hne : S.Nonempty
      · let a := S.min' hne
        have ha_m : a ∈ S := Finset.min'_mem S hne
        have hlt : ∀ x ∈ S.erase a, a < x := fun x hx => by
          have hx' := Finset.mem_erase.mp hx
          exact lt_of_le_of_ne (Finset.min'_le S x hx'.2) (Ne.symm hx'.1)
        have hS : S = insert a (S.erase a) := (Finset.insert_erase ha_m).symm
        rw [hS, orderedProd_insert_of_lt f hlt, Module.End.mul_apply]
        exact hf a _ (ih (S.erase a) (Finset.erase_ssubset ha_m))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, orderedProd_empty, Module.End.one_apply]
        exact hv
  have h0 : VecSuppSub U (basisVec LPoly β) := by
    intro T hT
    unfold basisVec
    rw [if_neg (fun h => hT (by rw [h]; exact Finset.subset_union_left))]
  intro T hT
  unfold Y_op Y_alg
  rw [endL_sum_apply]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Module.End.mul_apply]
  refine Finset.sum_eq_zero fun A _ => ?_
  have h1 := hord _ (fun r => hpM (I r)) Aᶜ _ h0
  have h2 := hord _ (fun r => hpP (I r)) A _ h1
  rw [h2 T hT, mul_zero]

lemma vec_eq_sum_basisVec {U : Finset ℕ} {v : Finset ℕ → LPoly} (hSub : VecSuppSub U v) :
    v = ∑ γ ∈ U.powerset, v γ • basisVec LPoly γ := by
  funext T
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hTU : T ⊆ U
  · rw [Finset.sum_eq_single T]
    · simp [basisVec]
    · intro γ _ hne; simp [basisVec, Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_powerset.mpr hTU) hnot
  · rw [hSub T hTU]
    symm
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hne : T ≠ γ := fun h => hTU (h ▸ Finset.mem_powerset.mp hγ)
    simp [basisVec, hne]

lemma Y_op_Z_mul_W_coeff {K m M : ℕ} (I J : Fin m → ℕ) (α β : Finset ℕ) (a b : ℤ)
    (hM : (deg2 β : ℤ) + 2 * b + ∑ r : Fin m, (2 * (J r : ℤ) + 1) ≤ (M : ℤ)) :
    ((Y_op K I Zpow * Y_op K J Wpow) (basisVec LPoly β) α).coeff (a, b) =
      ∑ γ : (Σ d : Fin (M + 1), StrictPart d.1),
        Y_mat K I a α γ.2.1 * Y_mat K J b γ.2.1 β := by
  set U := β ∪ Finset.range (K + 1)
  have hdecomp := vec_eq_sum_basisVec (Y_op_state_support K J Wpow β)
  rw [Module.End.mul_apply]
  conv_lhs => arg 1; rw [hdecomp]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ γ ∈ U.powerset,
      (Y_op K J Wpow (basisVec LPoly β) γ * Y_op K I Zpow (basisVec LPoly γ) α).coeff (a, b) =
      Y_mat K I a α γ * Y_mat K J b γ β := by
    intro γ _
    rw [lpoly_mul_coeff_left]
    by_cases hmem : (0, b) ∈ (Y_op K J Wpow (basisVec LPoly β) γ).coeff.support
    · rw [Finset.sum_eq_single (0, b)]
      · rw [Y_op_W_coeff, if_pos rfl]
        have hsub : (a, b) - (0, b) = (a, 0) := by ext <;> simp
        rw [hsub, Y_op_Z_coeff, if_pos rfl, mul_comm]
      · intro p _ hne
        rcases p with ⟨px, py⟩
        by_cases hpx : px = 0
        · subst hpx
          have hpy : py ≠ b := fun h => hne (by subst h; rfl)
          have hsub : (a, b) - (0, py) = (a, b - py) := by ext <;> simp
          rw [hsub, Y_op_Z_coeff, if_neg (by omega), mul_zero]
        · rw [Y_op_W_coeff, if_neg hpx, zero_mul]
      · intro hnot; exact absurd hmem hnot
    · have h0 : Y_mat K J b γ β = 0 := by
        have := Finsupp.notMem_support_iff.mp hmem
        rwa [Y_op_W_coeff, if_pos rfl] at this
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      rcases p with ⟨px, py⟩
      by_cases hpx : px = 0
      · subst hpx
        by_cases hpy : py = b
        · subst hpy; exact absurd hp hmem
        · have hsub : (a, b) - (0, py) = (a, b - py) := by ext <;> simp
          rw [hsub, Y_op_Z_coeff, if_neg (by omega), mul_zero]
      · rw [Y_op_W_coeff, if_neg hpx, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  -- Match the sum over `U.powerset` with the sum over `Σ d : Fin (M + 1), StrictPart d.1`
  let S_common : Finset (Finset ℕ) := U.powerset.filter (fun γ => deg2 γ ≤ M)
  have hlhs_filt :
      ∑ γ ∈ U.powerset, Y_mat K I a α γ * Y_mat K J b γ β =
      ∑ γ ∈ S_common, Y_mat K I a α γ * Y_mat K J b γ β := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro γ hγ hnot
    by_cases hJ0 : Y_mat K J b γ β = 0
    · rw [hJ0, mul_zero]
    · exfalso
      have hE := Y_mat_energy J b γ β hJ0
      exact hnot (Finset.mem_filter.mpr ⟨hγ, by omega⟩)
  rw [hlhs_filt]
  symm
  let imgSet : Finset (Σ d : Fin (M + 1), StrictPart d.1) :=
    Finset.univ.filter (fun γ => γ.2.1 ⊆ U)
  have hrhs_filt :
      ∑ γ : (Σ d : Fin (M + 1), StrictPart d.1), Y_mat K I a α γ.2.1 * Y_mat K J b γ.2.1 β =
      ∑ γ ∈ imgSet, Y_mat K I a α γ.2.1 * Y_mat K J b γ.2.1 β := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro γ _ hnot
    have hnotU : ¬ γ.2.1 ⊆ U := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hW0 : Y_op K J Wpow (basisVec LPoly β) γ.2.1 = 0 :=
      Y_op_state_support K J Wpow β γ.2.1 hnotU
    have hJ0 : Y_mat K J b γ.2.1 β = 0 := by
      have := congrArg (fun f : LPoly => f.coeff (0, b)) hW0
      rw [Y_op_W_coeff, if_pos rfl, AddMonoidAlgebra.coeff_zero] at this
      exact this
    rw [hJ0, mul_zero]
  rw [hrhs_filt]
  refine Finset.sum_bij (fun γ _ => γ.2.1) ?_ ?_ ?_ ?_
  · intro γ hγ
    have hγU : γ.2.1 ⊆ U := (Finset.mem_filter.mp hγ).2
    have hdeg : deg2 γ.2.1 ≤ M := by
      have : deg2 γ.2.1 = γ.1.1 := γ.2.2
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hγU, hdeg⟩
  · intro γ₁ _ γ₂ _ h
    have hd : γ₁.1 = γ₂.1 := Fin.ext (by rw [← γ₁.2.2, ← γ₂.2.2, h])
    rcases γ₁ with ⟨d₁, ⟨S₁, hS₁⟩⟩
    rcases γ₂ with ⟨d₂, ⟨S₂, hS₂⟩⟩
    dsimp only at hd h
    subst hd; subst h; rfl
  · intro γ hγ
    obtain ⟨hγU, hdeg⟩ := Finset.mem_filter.mp hγ
    refine ⟨⟨⟨deg2 γ, by omega⟩, ⟨γ, rfl⟩⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mp hγU⟩
  · intro _ _; rfl

lemma Y_op_W_mul_Z_coeff {K m M : ℕ} (I J : Fin m → ℕ) (α β : Finset ℕ) (a b : ℤ)
    (hM : (deg2 β : ℤ) + 2 * a + ∑ r : Fin m, (2 * (I r : ℤ) + 1) ≤ (M : ℤ)) :
    ((Y_op K J Wpow * Y_op K I Zpow) (basisVec LPoly β) α).coeff (a, b) =
      ∑ γ : (Σ d : Fin (M + 1), StrictPart d.1),
        Y_mat K J b α γ.2.1 * Y_mat K I a γ.2.1 β := by
  have hsw := Y_op_Z_mul_W_coeff (K := K) (M := M) J I α β b a hM
  have hsw2 : swapLPoly ((Y_op K J Zpow * Y_op K I Wpow) (basisVec LPoly β) α) =
      (Y_op K J Wpow * Y_op K I Zpow) (basisVec LPoly β) α := by
    set U := β ∪ Finset.range (K + 1)
    rw [Module.End.mul_apply, Module.End.mul_apply]
    have h1' : Y_op K I Wpow (basisVec LPoly β) =
        ∑ γ ∈ U.powerset, Y_op K I Wpow (basisVec LPoly β) γ • basisVec LPoly γ :=
      vec_eq_sum_basisVec (Y_op_state_support K I Wpow β)
    have h2' : Y_op K I Zpow (basisVec LPoly β) =
        ∑ γ ∈ U.powerset, swapLPoly (Y_op K I Wpow (basisVec LPoly β) γ) • basisVec LPoly γ := by
      funext T
      rw [vec_eq_sum_basisVec (Y_op_state_support K I Zpow β)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      congr 1
      rw [← swapLPoly_Y_op]
      apply AddMonoidAlgebra.coeff_injective
      ext ⟨x, y⟩
      rw [swapLPoly_coeff, swapLPoly_coeff]
    rw [h1', h2', map_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_mul, swapLPoly_Y_op]
  rw [← hsw2, swapLPoly_coeff, hsw]

lemma Z_sub_W_pow_mul_coeff (L : ℕ) (f : LPoly) (a b : ℤ) :
    ((Z - W) ^ L * f).coeff (a, b) =
      ∑ ℓ ∈ Finset.range (L + 1),
        (-1 : ℤ) ^ ℓ * (Nat.choose L ℓ : ℤ) * f.coeff (a - ((L - ℓ : ℕ) : ℤ), b - (ℓ : ℤ)) := by
  induction L generalizing a b with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', mul_assoc, lpoly_Z_sub_W_mul_coeff, ih (a - 1) b, ih a (b - 1)]
    have hsplit :
        ∑ ℓ ∈ Finset.range (L + 1 + 1),
          (-1 : ℤ) ^ ℓ * (Nat.choose (L + 1) ℓ : ℤ) *
            f.coeff (a - ((L + 1 - ℓ : ℕ) : ℤ), b - (ℓ : ℤ)) =
        (∑ ℓ ∈ Finset.range (L + 1),
          (-1 : ℤ) ^ ℓ * (Nat.choose L ℓ : ℤ) *
            f.coeff (a - 1 - ((L - ℓ : ℕ) : ℤ), b - (ℓ : ℤ))) -
        (∑ ℓ ∈ Finset.range (L + 1),
          (-1 : ℤ) ^ ℓ * (Nat.choose L ℓ : ℤ) *
            f.coeff (a - ((L - ℓ : ℕ) : ℤ), b - 1 - (ℓ : ℤ))) := by
      -- Peel off `ℓ = 0` on LHS and shift the second sum by `ℓ' = ℓ + 1`
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.cast_zero, sub_zero]
      have hterm : ∀ ℓ ∈ Finset.range (L + 1),
          (-1 : ℤ) ^ (ℓ + 1) * (Nat.choose (L + 1) (ℓ + 1) : ℤ) *
            f.coeff (a - ((L + 1 - (ℓ + 1) : ℕ) : ℤ), b - ((ℓ + 1 : ℕ) : ℤ)) =
          ((-1 : ℤ) ^ (ℓ + 1) * (Nat.choose L (ℓ + 1) : ℤ) *
            f.coeff (a - 1 - ((L - (ℓ + 1) : ℕ) : ℤ), b - ((ℓ + 1 : ℕ) : ℤ))) -
          ((-1 : ℤ) ^ ℓ * (Nat.choose L ℓ : ℤ) *
            f.coeff (a - ((L - ℓ : ℕ) : ℤ), b - 1 - (ℓ : ℤ))) := by
        intro ℓ hℓ
        rw [Finset.mem_range] at hℓ
        rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
        have hb' : b - ((ℓ + 1 : ℕ) : ℤ) = b - 1 - (ℓ : ℤ) := by push_cast; omega
        by_cases hℓL : ℓ = L
        · rw [hb', hℓL, Nat.choose_eq_zero_of_lt (by omega : L < L + 1)]
          simp only [Nat.cast_zero, add_zero, mul_zero, zero_mul, zero_sub, pow_succ]
          ring
        · have ha' : a - ((L - ℓ : ℕ) : ℤ) = a - 1 - ((L - (ℓ + 1) : ℕ) : ℤ) := by
            have : L - ℓ = (L - (ℓ + 1)) + 1 := by omega
            rw [this]; push_cast; omega
          rw [hb', pow_succ, mul_add, add_mul]
          conv_lhs => arg 2; rw [ha']
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hsum1 :
          (∑ ℓ ∈ Finset.range (L + 1),
            (-1 : ℤ) ^ (ℓ + 1) * (Nat.choose L (ℓ + 1) : ℤ) *
              f.coeff (a - 1 - ((L - (ℓ + 1) : ℕ) : ℤ), b - ((ℓ + 1 : ℕ) : ℤ))) +
          f.coeff (a - ((L + 1 : ℕ) : ℤ), b) =
          ∑ ℓ ∈ Finset.range (L + 1),
            (-1 : ℤ) ^ ℓ * (Nat.choose L ℓ : ℤ) *
              f.coeff (a - 1 - ((L - ℓ : ℕ) : ℤ), b - (ℓ : ℤ)) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : L < L + 1)]
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          Nat.cast_zero, sub_zero]
        congr 1
        have ha0 : a - ((L + 1 : ℕ) : ℤ) = a - 1 - (L : ℤ) := by push_cast; omega
        rw [ha0]
      linarith only [hsum1]
    exact hsplit.symm

/-! ## Section 5: Pascal Factorization, Cauchy–Binet, and `ℤ`-Invertibility of `C_{IJ}` -/

/-- Downward-closed family `ℱ_m(M) = { I : Finset ℕ | |I| = m ∧ deg2 I ≤ M }`. -/
abbrev Family (m M : ℕ) : Type :=
  { I : Finset ℕ // I.card = m ∧ deg2 I ≤ M }

lemma family_subset_range {m M : ℕ} (I : Family m M) : I.1 ⊆ Finset.range (M + 1) := by
  intro i hi
  rw [Finset.mem_range]
  have hle : 2 * i + 1 ≤ deg2 I.1 :=
    Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hi
  have := I.2.2
  omega

instance instFintypeFamily (m M : ℕ) : Fintype (Family m M) :=
  Fintype.ofInjective
    (fun I : Family m M => (⟨I.1, Finset.mem_powerset.mpr (family_subset_range I)⟩ :
      { S : Finset ℕ // S ∈ (Finset.range (M + 1)).powerset }))
    (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))

/-- Strictly increasing enumeration of the elements of `I : Family m M`. -/
def sortedElem {m M : ℕ} (I : Family m M) : Fin m ↪o ℕ :=
  I.1.orderEmbOfFin I.2.1

lemma sortedElem_le {m M : ℕ} (I : Family m M) (r : Fin m) : sortedElem I r ≤ M := by
  have hmem : sortedElem I r ∈ I.1 := Finset.orderEmbOfFin_mem I.1 I.2.1 r
  have := family_subset_range I hmem
  rw [Finset.mem_range] at this
  omega

lemma sum_sortedElem_deg2 {m M : ℕ} (I : Family m M) :
    ∑ r : Fin m, (2 * sortedElem I r + 1) = deg2 I.1 := by
  unfold deg2
  refine Finset.sum_bij (fun r _ => sortedElem I r) ?_ ?_ ?_ ?_
  · intro r _; exact Finset.orderEmbOfFin_mem I.1 I.2.1 r
  · intro r₁ _ r₂ _ h; exact (sortedElem I).injective h
  · intro x hx
    have hmem : x ∈ Set.range (sortedElem I) := by
      unfold sortedElem; rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hx
    obtain ⟨r, hr⟩ := hmem
    exact ⟨r, Finset.mem_univ r, hr⟩
  · intro _ _; rfl

lemma sum_sortedElem_eq {m M : ℕ} (I : Family m M) :
    2 * (∑ r : Fin m, sortedElem I r) + m = deg2 I.1 := by
  have h := sum_sortedElem_deg2 I
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simpa using h

/-- Unitriangular determinant lemma: if `L i i = 1` and `L i j ≠ 0 → i = j ∨ f j < f i`,
then `L.det = 1`. -/
lemma det_eq_one_of_deg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℤ) (f : ι → ℕ)
    (hdiag : ∀ i, L i i = 1)
    (hdeg : ∀ i j, L i j ≠ 0 → i = j ∨ f j < f i) :
    L.det = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [hdiag]
  · intro σ _ hσ
    have hzero : ∏ i : ι, L (σ i) i = 0 := by
      by_contra hne
      have hle : ∀ i : ι, f i ≤ f (σ i) := by
        intro i
        have hi : L (σ i) i ≠ 0 := fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
        rcases hdeg (σ i) i hi with heq | hlt
        · rw [heq]
        · exact le_of_lt hlt
      have hex : ∃ i₀ : ι, f i₀ < f (σ i₀) := by
        have hnot : ¬ ∀ i, σ i = i := fun h => hσ (Equiv.ext h)
        push Not at hnot
        obtain ⟨i₀, hi₀⟩ := hnot
        have hi : L (σ i₀) i₀ ≠ 0 := fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ i₀) h0)
        rcases hdeg (σ i₀) i₀ hi with heq | hlt
        · exact absurd heq hi₀
        · exact ⟨i₀, hlt⟩
      obtain ⟨i₀, hi₀⟩ := hex
      have hlt_sum : ∑ i : ι, f i < ∑ i : ι, f (σ i) :=
        Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
      rw [Equiv.sum_comp σ f] at hlt_sum
      exact lt_irrefl _ hlt_sum
    rw [hzero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pascal factorization `C(i + j, i) = ∑_{ℓ ≤ M} C(i, ℓ) * C(j, ℓ)` for `i ≤ M`. -/
lemma choose_add_eq_sum_mul {i j M : ℕ} (hi : i ≤ M) :
    Nat.choose (i + j) i = ∑ ℓ ∈ Finset.range (M + 1), Nat.choose i ℓ * Nat.choose j ℓ := by
  rw [Nat.add_choose_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose i a * Nat.choose j b)]
  have hsym : ∑ ℓ ∈ Finset.range (i + 1), Nat.choose i ℓ * Nat.choose j (i - ℓ) =
      ∑ ℓ ∈ Finset.range (i + 1), Nat.choose i ℓ * Nat.choose j ℓ := by
    refine Finset.sum_bij (fun ℓ _ => i - ℓ) ?_ ?_ ?_ ?_
    · intro ℓ hℓ; rw [Finset.mem_range] at hℓ ⊢; omega
    · intro x hx y hy h; rw [Finset.mem_range] at hx hy; omega
    · intro ℓ hℓ; rw [Finset.mem_range] at hℓ; exact ⟨i - ℓ, by rw [Finset.mem_range]; omega, by omega⟩
    · intro ℓ hℓ
      rw [Finset.mem_range] at hℓ
      rw [Nat.choose_symm (by omega : ℓ ≤ i)]
  rw [hsym]
  refine Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ M + 1)) ?_
  intro ℓ hℓ hnot
  rw [Finset.mem_range] at hℓ hnot
  rw [Nat.choose_eq_zero_of_lt (by omega : i < ℓ), zero_mul]

/-- Cauchy–Binet formula for an `m × N` matrix times an `N × m` matrix over `ℤ`. -/
lemma det_mul_cauchy_binet {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℤ)
    (B : Matrix (Fin N) (Fin m) ℤ) :
    (A * B).det =
      ∑ K : { S : Finset (Fin N) // S.card = m },
        (Matrix.of fun r s : Fin m => A r ((K.1.orderEmbOfFin K.2) s)).det *
        (Matrix.of fun r s : Fin m => B ((K.1.orderEmbOfFin K.2) r) s).det := by
  -- Step 1: Expand `(A * B).det` over functions `f : Fin m → Fin N`
  have hstep1 :
      (A * B).det =
      ∑ f : Fin m → Fin N,
        (∏ r : Fin m, B (f r) r) * (Matrix.of fun r s : Fin m => A r (f s)).det := by
    rw [Matrix.det_apply]
    have hexp : ∀ σ : Equiv.Perm (Fin m),
        Equiv.Perm.sign σ • ∏ r : Fin m, (A * B) (σ r) r =
        ∑ f : Fin m → Fin N,
          (∏ r : Fin m, B (f r) r) * (Equiv.Perm.sign σ • ∏ r : Fin m, A (σ r) (f r)) := by
      intro σ
      have hprod : ∏ r : Fin m, (A * B) (σ r) r =
          ∑ f : Fin m → Fin N, ∏ r : Fin m, (A (σ r) (f r) * B (f r) r) := by
        simp only [Matrix.mul_apply]
        exact Fintype.prod_sum (fun r ℓ => A (σ r) ℓ * B ℓ r)
      rw [hprod, Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun σ _ => hexp σ), Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum, Matrix.det_apply]
    rfl
  rw [hstep1]
  -- Step 2: Restrict to injective `f : Fin m → Fin N`
  have hinj_sum :
      ∑ f : Fin m → Fin N,
        (∏ r : Fin m, B (f r) r) * (Matrix.of fun r s : Fin m => A r (f s)).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin N => Function.Injective f),
        (∏ r : Fin m, B (f r) r) * (Matrix.of fun r s : Fin m => A r (f s)).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro f _ hnot
    have hni : ¬ Function.Injective f := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨s₁, s₂, heq, hne⟩ := hni
    have hdet0 : (Matrix.of fun r s : Fin m => A r (f s)).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r => by simp [heq])
    rw [hdet0, mul_zero]
  rw [hinj_sum]
  -- Step 3: Bijection between injective `f` and `(K, τ)` with `f = K.emb ∘ τ`
  have hrhs :
      ∑ K : { S : Finset (Fin N) // S.card = m },
        (Matrix.of fun r s : Fin m => A r ((K.1.orderEmbOfFin K.2) s)).det *
        (Matrix.of fun r s : Fin m => B ((K.1.orderEmbOfFin K.2) r) s).det =
      ∑ p : { S : Finset (Fin N) // S.card = m } × Equiv.Perm (Fin m),
        (∏ r : Fin m, B ((p.1.1.orderEmbOfFin p.1.2) (p.2 r)) r) *
          (Equiv.Perm.sign p.2 • (Matrix.of fun r s : Fin m => A r ((p.1.1.orderEmbOfFin p.1.2) s)).det) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Matrix.det_apply (Matrix.of fun r s : Fin m => B ((K.1.orderEmbOfFin K.2) r) s),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    ring
  rw [hrhs]
  symm
  refine Finset.sum_bij (fun p _ => fun r => (p.1.1.orderEmbOfFin p.1.2) (p.2 r)) ?_ ?_ ?_ ?_
  · rintro ⟨K, τ⟩ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (K.1.orderEmbOfFin K.2).injective.comp τ.injective
  · rintro ⟨K₁, τ₁⟩ _ ⟨K₂, τ₂⟩ _ hfun
    have hK : K₁ = K₂ := by
      apply Subtype.ext
      ext x
      have h1 : x ∈ K₁.1 ↔ ∃ r : Fin m, (K₁.1.orderEmbOfFin K₁.2) (τ₁ r) = x := by
        constructor
        · intro hx
          have hmem : x ∈ Set.range (K₁.1.orderEmbOfFin K₁.2) := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hx
          obtain ⟨s, hs⟩ := hmem
          exact ⟨τ₁.symm s, by simp [hs]⟩
        · rintro ⟨r, rfl⟩; exact Finset.orderEmbOfFin_mem K₁.1 K₁.2 _
      have h2 : x ∈ K₂.1 ↔ ∃ r : Fin m, (K₂.1.orderEmbOfFin K₂.2) (τ₂ r) = x := by
        constructor
        · intro hx
          have hmem : x ∈ Set.range (K₂.1.orderEmbOfFin K₂.2) := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hx
          obtain ⟨s, hs⟩ := hmem
          exact ⟨τ₂.symm s, by simp [hs]⟩
        · rintro ⟨r, rfl⟩; exact Finset.orderEmbOfFin_mem K₂.1 K₂.2 _
      rw [h1, h2]
      exact exists_congr fun r => by rw [congrFun hfun r]
    subst hK
    have hτ : τ₁ = τ₂ := by
      apply Equiv.ext
      intro r
      exact (K₁.1.orderEmbOfFin K₁.2).injective (congrFun hfun r)
    subst hτ; rfl
  · intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    let S : Finset (Fin N) := Finset.univ.image f
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let K : { S : Finset (Fin N) // S.card = m } := ⟨S, hScard⟩
    have hrange : ∀ r : Fin m, f r ∈ Set.range (K.1.orderEmbOfFin K.2) := fun r => by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ r))
    let g : Fin m → Fin m := fun r => Classical.choose (hrange r)
    have hg_spec : ∀ r, (K.1.orderEmbOfFin K.2) (g r) = f r :=
      fun r => Classical.choose_spec (hrange r)
    have hg_inj : Function.Injective g := fun r₁ r₂ h =>
      hinj (by rw [← hg_spec r₁, ← hg_spec r₂, h])
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨(K, τ), Finset.mem_univ _, ?_⟩
    funext r
    exact hg_spec r
  · rintro ⟨K, τ⟩ _
    congr 1
    let A_K : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun r s => A r ((K.1.orderEmbOfFin K.2) s)
    have hsub : Matrix.of (fun r s : Fin m => A r ((K.1.orderEmbOfFin K.2) (τ s))) =
        (A_Kᵀ.submatrix τ id)ᵀ := by
      ext r s; rfl
    rw [hsub, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
    simp only [Units.smul_def, zsmul_eq_mul, Int.cast_id]; rfl

/-- Lower-triangular Pascal minor matrix `L_{I, K} = det [C(i_r, k_s)]`. -/
def pascalMinor {m : ℕ} (I K : Fin m ↪o ℕ) : ℤ :=
  (Matrix.of fun r s : Fin m => (Nat.choose (I r) (K s) : ℤ)).det

/-- If `pascalMinor I K ≠ 0`, then `K r ≤ I r` for all `r : Fin m`. -/
lemma pascalMinor_ne_zero_le {m : ℕ} {I K : Fin m ↪o ℕ} (hne : pascalMinor I K ≠ 0) :
    ∀ r : Fin m, K r ≤ I r := by
  unfold pascalMinor at hne
  rw [Matrix.det_apply] at hne
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hle_σ : ∀ a : Fin m, K a ≤ I (σ a) := by
    intro a
    by_contra hlt; push Not at hlt
    have h0 : (Nat.choose (I (σ a)) (K a) : ℤ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt hlt]; rfl
    have hprod0 : ∏ b : Fin m, (Matrix.of fun r s : Fin m => (Nat.choose (I r) (K s) : ℤ)) (σ b) b = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (by simpa using h0)
    rw [hprod0, smul_zero] at hσ
    exact hσ rfl
  -- Apply `hle_σ` to `σ⁻¹`: for all `a`, `K (σ⁻¹ a) ≤ I a`.
  intro r
  let S : Finset (Fin m) := Finset.univ.filter (fun a : Fin m => a ≤ r)
  have hcard : S.card = r.1 + 1 := by
    have : S = Finset.Iic r := by ext a; simp [S]
    rw [this, Fin.card_Iic]
  -- Since `σ⁻¹` is injective on `S` of size `r + 1`, some `a ∈ S` has `r ≤ σ⁻¹ a`.
  have hex : ∃ a ∈ S, r ≤ σ.symm a := by
    by_contra hall; push Not at hall
    have hsub : S.image σ.symm ⊆ Finset.Iio r := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rw [Finset.mem_Iio]
      exact hall a ha
    have hle_c := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.symm.injective, hcard, Fin.card_Iio] at hle_c
    omega
  obtain ⟨a, haS, hra⟩ := hex
  have har : a ≤ r := (Finset.mem_filter.mp haS).2
  calc K r ≤ K (σ.symm a) := K.monotone hra
    _ ≤ I (σ (σ.symm a)) := hle_σ (σ.symm a)
    _ = I a := by simp
    _ ≤ I r := I.monotone har

/-- On the diagonal, `pascalMinor I I = 1`. -/
lemma pascalMinor_self {m : ℕ} (I : Fin m ↪o ℕ) : pascalMinor I I = 1 := by
  unfold pascalMinor
  refine det_eq_one_of_deg _ (fun r => I r) (fun r => by simp) ?_
  intro r s hne
  simp only [Matrix.of_apply] at hne
  have hle : I s ≤ I r := by
    by_contra hlt; push Not at hlt
    rw [Nat.choose_eq_zero_of_lt hlt] at hne
    exact hne rfl
  rcases eq_or_lt_of_le hle with heq | hlt
  · left; exact I.injective heq.symm
  · right; exact hlt

/-- The wire-crossing Gram matrix `G_{I, J} = det [C(i_r + j_s, i_r)]` on `Family m M`. -/
def gramMat (m M : ℕ) : Matrix (Family m M) (Family m M) ℤ :=
  Matrix.of fun I J =>
    (Matrix.of fun r s : Fin m => (Nat.choose (sortedElem I r + sortedElem J s) (sortedElem I r) : ℤ)).det

/-- The lower-triangular Pascal matrix `L_{I, K} = pascalMinor (sortedElem I) (sortedElem K)` on `Family m M`. -/
def pascalMat (m M : ℕ) : Matrix (Family m M) (Family m M) ℤ :=
  Matrix.of fun I K => pascalMinor (sortedElem I) (sortedElem K)

lemma gramMat_eq_pascalMat_mul_transpose (m M : ℕ) :
    gramMat m M = pascalMat m M * (pascalMat m M)ᵀ := by
  ext I J
  simp only [gramMat, Matrix.of_apply, Matrix.mul_apply, pascalMat, Matrix.transpose_apply]
  let A : Matrix (Fin m) (Fin (M + 1)) ℤ :=
    Matrix.of fun r ℓ => (Nat.choose (sortedElem I r) ℓ.1 : ℤ)
  let B : Matrix (Fin (M + 1)) (Fin m) ℤ :=
    Matrix.of fun ℓ s => (Nat.choose (sortedElem J s) ℓ.1 : ℤ)
  have hAB : (Matrix.of fun r s : Fin m =>
      (Nat.choose (sortedElem I r + sortedElem J s) (sortedElem I r) : ℤ)) = A * B := by
    ext r s
    simp only [Matrix.of_apply, Matrix.mul_apply, A, B]
    have hch := choose_add_eq_sum_mul (j := sortedElem J s) (sortedElem_le I r)
    rw [hch, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun ℓ => (Nat.choose (sortedElem I r) ℓ : ℤ) *
      (Nat.choose (sortedElem J s) ℓ : ℤ))]
    simp
  rw [hAB, det_mul_cauchy_binet A B]
  -- Every nonzero term `K` has `K_nat ∈ Family m M`!
  let valEmb : Fin (M + 1) ↪o ℕ := OrderEmbedding.ofStrictMono Fin.val (fun _ _ h => h)
  let toNatFinset : { S : Finset (Fin (M + 1)) // S.card = m } → Finset ℕ :=
    fun K => K.1.map valEmb.toEmbedding
  have hcard_nat : ∀ K : { S : Finset (Fin (M + 1)) // S.card = m }, (toNatFinset K).card = m :=
    fun K => by simp [toNatFinset, K.2]
  have hemb_eq : ∀ K : { S : Finset (Fin (M + 1)) // S.card = m },
      ∀ r : Fin m, ((toNatFinset K).orderEmbOfFin (hcard_nat K)) r = ((K.1.orderEmbOfFin K.2) r).1 := by
    intro K
    let e : Fin m ↪o ℕ := (K.1.orderEmbOfFin K.2).trans valEmb
    have hrange : ∀ r : Fin m, e r ∈ toNatFinset K := fun r =>
      Finset.mem_map.mpr ⟨(K.1.orderEmbOfFin K.2) r, Finset.orderEmbOfFin_mem K.1 K.2 r, rfl⟩
    have heq : e = (toNatFinset K).orderEmbOfFin (hcard_nat K) :=
      Finset.orderEmbOfFin_unique' (hcard_nat K) hrange
    intro r
    exact (congrFun (congrArg DFunLike.coe heq) r).symm
  -- Restrict LHS sum to those `K` whose `toNatFinset K` has `deg2 ≤ M`
  let goodK : Finset { S : Finset (Fin (M + 1)) // S.card = m } :=
    Finset.univ.filter (fun K => deg2 (toNatFinset K) ≤ M)
  have hrestrict :
      ∑ K : { S : Finset (Fin (M + 1)) // S.card = m },
        (Matrix.of fun r s : Fin m => A r ((K.1.orderEmbOfFin K.2) s)).det *
        (Matrix.of fun r s : Fin m => B ((K.1.orderEmbOfFin K.2) r) s).det =
      ∑ K ∈ goodK,
        (Matrix.of fun r s : Fin m => A r ((K.1.orderEmbOfFin K.2) s)).det *
        (Matrix.of fun r s : Fin m => B ((K.1.orderEmbOfFin K.2) r) s).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro K _ hnot
    by_cases hA0 : (Matrix.of fun r s : Fin m => A r ((K.1.orderEmbOfFin K.2) s)).det = 0
    · rw [hA0, zero_mul]
    · exfalso
      have hminor : pascalMinor (sortedElem I) ((toNatFinset K).orderEmbOfFin (hcard_nat K)) ≠ 0 := by
        unfold pascalMinor
        convert hA0 using 2
        ext r s; simp [A, hemb_eq]
      have hle := pascalMinor_ne_zero_le hminor
      have hdeg_le : deg2 (toNatFinset K) ≤ deg2 I.1 := by
        have h1 : deg2 (toNatFinset K) = ∑ r : Fin m, (2 * ((toNatFinset K).orderEmbOfFin (hcard_nat K) r) + 1) := by
          unfold deg2
          symm
          refine Finset.sum_bij (fun r _ => (toNatFinset K).orderEmbOfFin (hcard_nat K) r) ?_ ?_ ?_ ?_
          · intro r _; exact Finset.orderEmbOfFin_mem _ _ r
          · intro r₁ _ r₂ _ h; exact ((toNatFinset K).orderEmbOfFin (hcard_nat K)).injective h
          · intro x hx
            have hmem : x ∈ Set.range ((toNatFinset K).orderEmbOfFin (hcard_nat K)) := by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hx
            obtain ⟨r, hr⟩ := hmem
            exact ⟨r, Finset.mem_univ r, hr⟩
          · intro _ _; rfl
        rw [h1, ← sum_sortedElem_deg2 I]
        exact Finset.sum_le_sum fun r _ => by have := hle r; omega
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hdeg_le I.2.2⟩)
  rw [hrestrict]
  refine Finset.sum_bij
    (fun K hK => (⟨toNatFinset K, hcard_nat K, (Finset.mem_filter.mp hK).2⟩ : Family m M))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro K₁ _ K₂ _ h
    have hval : toNatFinset K₁ = toNatFinset K₂ := congrArg Subtype.val h
    apply Subtype.ext
    ext x
    have h1 : x ∈ K₁.1 ↔ x.1 ∈ toNatFinset K₁ := (Finset.mem_map' valEmb.toEmbedding).symm
    have h2 : x ∈ K₂.1 ↔ x.1 ∈ toNatFinset K₂ := (Finset.mem_map' valEmb.toEmbedding).symm
    rw [h1, h2, hval]
  · intro K _
    let S : Finset (Fin (M + 1)) :=
      K.1.attach.image (fun x => ⟨x.1, Finset.mem_range.mp (family_subset_range K x.2)⟩)
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injective]
      · simpa using K.2.1
      · intro a b h; exact Subtype.ext (congrArg Fin.val h)
    have hto : toNatFinset ⟨S, hScard⟩ = K.1 := by
      ext x
      simp only [toNatFinset, Finset.mem_map, S, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, valEmb]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy
      · intro hx
        exact ⟨⟨x, Finset.mem_range.mp (family_subset_range K hx)⟩, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨⟨S, hScard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hto]; exact K.2.2⟩,
      Subtype.ext hto⟩
  · intro K hK
    have hA_eq : (Matrix.of fun r s : Fin m => A r ((K.1.orderEmbOfFin K.2) s)).det =
        pascalMinor (sortedElem I) (sortedElem ⟨toNatFinset K, hcard_nat K, (Finset.mem_filter.mp hK).2⟩) := by
      unfold pascalMinor
      congr 1; ext r s; simp only [Matrix.of_apply, A, sortedElem, hemb_eq]
    have hB_eq : (Matrix.of fun r s : Fin m => B ((K.1.orderEmbOfFin K.2) r) s).det =
        pascalMinor (sortedElem J) (sortedElem ⟨toNatFinset K, hcard_nat K, (Finset.mem_filter.mp hK).2⟩) := by
      unfold pascalMinor
      rw [← Matrix.det_transpose]
      congr 1; ext r s; simp only [Matrix.transpose_apply, Matrix.of_apply, B, sortedElem, hemb_eq]
    rw [hA_eq, hB_eq]

lemma pascalMat_det (m M : ℕ) : (pascalMat m M).det = 1 := by
  refine det_eq_one_of_deg (pascalMat m M) (fun I => deg2 I.1)
    (fun I => pascalMinor_self (sortedElem I)) ?_
  intro I K hne
  simp only [pascalMat, Matrix.of_apply] at hne
  have hle := pascalMinor_ne_zero_le hne
  by_cases heq : I = K
  · left; exact heq
  · right
    have hne_emb : ∃ r : Fin m, sortedElem K r < sortedElem I r := by
      by_contra hall; push Not at hall
      apply heq
      apply Subtype.ext
      ext x
      have h_eq : ∀ r : Fin m, sortedElem K r = sortedElem I r :=
        fun r => le_antisymm (hle r) (hall r)
      have hI : x ∈ I.1 ↔ x ∈ Set.range (sortedElem I) := by
        unfold sortedElem; rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.symm
      have hK : x ∈ K.1 ↔ x ∈ Set.range (sortedElem K) := by
        unfold sortedElem; rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.symm
      rw [hI, hK]
      exact exists_congr fun r => by rw [h_eq r]
    obtain ⟨r₀, hr₀⟩ := hne_emb
    rw [← sum_sortedElem_deg2 K, ← sum_sortedElem_deg2 I]
    exact Finset.sum_lt_sum (fun r _ => by have := hle r; omega)
      ⟨r₀, Finset.mem_univ r₀, by omega⟩

lemma gramMat_det (m M : ℕ) : (gramMat m M).det = 1 := by
  rw [gramMat_eq_pascalMat_mul_transpose, Matrix.det_mul, Matrix.det_transpose,
    pascalMat_det, one_mul]

/-- The full commutator scalar matrix `C_{I, J} = (-1)^{m(m-1)/2} * cDet (sortedElem I) (sortedElem J) univ univ`. -/
def commMat (m M : ℕ) : Matrix (Family m M) (Family m M) ℤ :=
  Matrix.of fun I J =>
    (-1 : ℤ) ^ (m * (m - 1) / 2) * cDet (sortedElem I) (sortedElem J) Finset.univ Finset.univ

/-- Explicit `ℤ`-inverse of `commMat m M`! -/
lemma commMat_has_left_inv (m M : ℕ) :
    ∃ W : Matrix (Family m M) (Family m M) ℤ,
      ∀ I J : Family m M,
        ∑ I' : Family m M, W I I' * commMat m M I' J = if I = J then 1 else 0 := by
  let sgn : Family m M → ℤ := fun I => (-1 : ℤ) ^ (m * (m - 1) / 2) * (-1 : ℤ) ^ (∑ r : Fin m, sortedElem I r)
  have hsgn_sq : ∀ I, sgn I * sgn I = 1 := fun I => by
    dsimp only [sgn]
    have h1 : (-1 : ℤ) ^ (m * (m - 1) / 2) * (-1 : ℤ) ^ (m * (m - 1) / 2) = 1 := by
      rw [← mul_pow]; simp
    have h2 : (-1 : ℤ) ^ (∑ r : Fin m, sortedElem I r) * (-1 : ℤ) ^ (∑ r : Fin m, sortedElem I r) = 1 := by
      rw [← mul_pow]; simp
    calc (-1 : ℤ) ^ (m * (m - 1) / 2) * (-1 : ℤ) ^ (∑ r : Fin m, sortedElem I r) *
          ((-1 : ℤ) ^ (m * (m - 1) / 2) * (-1 : ℤ) ^ (∑ r : Fin m, sortedElem I r))
        = ((-1 : ℤ) ^ (m * (m - 1) / 2) * (-1 : ℤ) ^ (m * (m - 1) / 2)) *
          ((-1 : ℤ) ^ (∑ r : Fin m, sortedElem I r) * (-1 : ℤ) ^ (∑ r : Fin m, sortedElem I r)) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hcomm_eq : ∀ I J : Family m M, commMat m M I J = sgn I * gramMat m M I J := by
    intro I J
    unfold commMat gramMat cDet subDet
    simp only [Matrix.of_apply, sgn, ↓reduceDIte]
    rw [mul_assoc]
    congr 2
    have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
    let e : Fin (Finset.univ : Finset (Fin m)).card ≃ Fin m :=
      { toFun := fun i => ⟨i.1, by have hi := i.2; omega⟩
        invFun := fun i => ⟨i.1, by have hi := i.2; omega⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl }
    rw [← Matrix.det_reindex_self e]
    congr 1; ext r s
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    have huniv : ∀ a : Fin m, ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl) (e.symm a) = a := by
      intro a
      have heq : (Finset.univ : Finset (Fin m)).orderEmbOfFin rfl =
          OrderEmbedding.ofStrictMono e (fun _ _ h => h) :=
        (Finset.orderEmbOfFin_unique' rfl (fun _ => Finset.mem_univ _)).symm
      rw [heq]
      exact e.apply_symm_apply a
    rw [huniv r, huniv s]
  refine ⟨Matrix.of fun I I' => (gramMat m M).adjugate I I' * sgn I', ?_⟩
  intro I J
  have hmul : ∑ I' : Family m M,
      ((gramMat m M).adjugate I I' * sgn I') * commMat m M I' J =
      ((gramMat m M).adjugate * gramMat m M) I J := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [hcomm_eq I' J]
    calc (gramMat m M).adjugate I I' * sgn I' * (sgn I' * gramMat m M I' J)
        = (gramMat m M).adjugate I I' * (sgn I' * sgn I') * gramMat m M I' J := by ring
      _ = (gramMat m M).adjugate I I' * gramMat m M I' J := by rw [hsgn_sq I', mul_one]
  simpa [Matrix.adjugate_mul, gramMat_det, Matrix.one_apply] using hmul

/-! ## Section 6: Finite-`n` Wire Crossing Construction and Asymptotic Bounds -/

/-- Index set for the positive cut `X_+ Y_+ | X_- Y_-`. -/
abbrev IdxPos (M_X M_pos : ℕ) : Type :=
  Fin (M_X + 1) × Fin (M_X + 1) × Fin (M_X + 1) × (Σ d : Fin (M_pos + 1), StrictPart d.1)

/-- Index set for the negative cut `X_+ Y_- | X_- Y_+`. -/
abbrev IdxNeg (M_X M_neg : ℕ) : Type :=
  Fin (M_X + 1) × Fin (M_X + 1) × Fin (M_X + 1) × (Σ d : Fin (M_neg + 1), StrictPart d.1)

lemma strictPart_deg2 {d : ℕ} (α : StrictPart d) : deg2 α.1 = d := α.2

lemma strictPart_sup_le {d M : ℕ} (α : StrictPart d) (hd : d ≤ M) : α.1.sup id ≤ M := by
  rw [Finset.sup_le_iff]
  intro x hx
  have hle : 2 * x + 1 ≤ deg2 α.1 :=
    Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hx
  have hdeg : deg2 α.1 = d := α.2
  simp only [id_eq]
  omega

/-- Finite-parameter wire-crossing tensor identity over `ℤ`. -/
theorem wire_crossing_fixed {m M_X M_Y d_Y M_pos M_neg : ℕ} (s : ℤ)
    (hm : 1 ≤ m) (hdY : d_Y ≤ M_Y)
    (hMpos : (M_X : ℤ) + (M_Y : ℤ) + 2 * s ≤ (M_pos : ℤ))
    (hMneg : (M_X : ℤ) + (M_Y : ℤ) - 2 * s - 2 ≤ (M_neg : ℤ)) :
    ∃ (A B : IdxPos M_X M_pos → Family m M_X → StrictPart d_Y → ℤ)
      (C D : IdxNeg M_X M_neg → Family m M_X → StrictPart d_Y → ℤ),
      ∀ (I J : Family m M_X) (α β : StrictPart d_Y),
        (∑ r : IdxPos M_X M_pos, A r I α * B r J β) +
        (∑ r : IdxNeg M_X M_neg, C r I β * D r J α) =
        if I = J ∧ α = β then 1 else 0 := by
  let K : ℕ := (m + 1) * (M_Y + M_X + 1) + s.natAbs + M_X + 2
  let A_raw : IdxPos M_X M_pos → Family m M_X → StrictPart d_Y → ℤ := fun r I α =>
    let dI := r.1.1
    let dJ := r.2.1.1
    let ℓ := r.2.2.1.1
    let γ := r.2.2.2.2.1
    let L := (dI + dJ) / 2 - 1
    if deg2 I.1 = dI ∧ ℓ ≤ L then
      (-1 : ℤ) ^ ℓ * (Nat.choose L ℓ : ℤ) *
        Y_mat K (sortedElem I) (-s - 1 - ((L - ℓ : ℕ) : ℤ)) α.1 γ
    else 0
  let B_raw : IdxPos M_X M_pos → Family m M_X → StrictPart d_Y → ℤ := fun r J β =>
    let dJ := r.2.1.1
    let ℓ := r.2.2.1.1
    let γ := r.2.2.2.2.1
    if deg2 J.1 = dJ then
      Y_mat K (sortedElem J) (s - (ℓ : ℤ)) γ β.1
    else 0
  let C_raw : IdxNeg M_X M_neg → Family m M_X → StrictPart d_Y → ℤ := fun r I β =>
    let dI := r.1.1
    let dJ := r.2.1.1
    let ℓ := r.2.2.1.1
    let γ := r.2.2.2.2.1
    let L := (dI + dJ) / 2 - 1
    if deg2 I.1 = dI ∧ ℓ ≤ L then
      -((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ ℓ * (Nat.choose L ℓ : ℤ)) *
        Y_mat K (sortedElem I) (-s - 1 - ((L - ℓ : ℕ) : ℤ)) γ β.1
    else 0
  let D_raw : IdxNeg M_X M_neg → Family m M_X → StrictPart d_Y → ℤ := fun r J α =>
    let dJ := r.2.1.1
    let ℓ := r.2.2.1.1
    let γ := r.2.2.2.2.1
    if deg2 J.1 = dJ then
      Y_mat K (sortedElem J) (s - (ℓ : ℤ)) α.1 γ
    else 0
  -- Prove the raw identity `T_+^{raw} + T_-^{raw} = commMat I J * δ_{α, β}`
  have hraw : ∀ (I J : Family m M_X) (α β : StrictPart d_Y),
      (∑ r : IdxPos M_X M_pos, A_raw r I α * B_raw r J β) +
      (∑ r : IdxNeg M_X M_neg, C_raw r I β * D_raw r J α) =
      commMat m M_X I J * if α = β then 1 else 0 := by
    intro I J α β
    have hdegI := sum_sortedElem_eq I
    have hdegJ := sum_sortedElem_eq J
    let L : ℕ := (∑ r : Fin m, sortedElem I r) + (∑ r : Fin m, sortedElem J r) + m - 1
    have hL_eq : (deg2 I.1 + deg2 J.1) / 2 - 1 = L := by
      have : deg2 I.1 + deg2 J.1 = 2 * ((∑ r : Fin m, sortedElem I r) + (∑ r : Fin m, sortedElem J r) + m) := by
        omega
      rw [this, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    have hL_le : L ≤ M_X := by
      have h1 := I.2.2; have h2 := J.2.2; omega
    have h2L : 2 * L + 2 = deg2 I.1 + deg2 J.1 := by omega
    -- Collapse `∑ r : IdxPos, A_raw r I α * B_raw r J β`
    have hpos_sum :
        ∑ r : IdxPos M_X M_pos, A_raw r I α * B_raw r J β =
        ((Z - W) ^ L *
          ((Y_op K (sortedElem I) Zpow * Y_op K (sortedElem J) Wpow)
            (basisVec LPoly β.1) α.1)).coeff (-s - 1, s) := by
      rw [Z_sub_W_pow_mul_coeff]
      simp only [Fintype.sum_prod_type]
      let dI0 : Fin (M_X + 1) := ⟨deg2 I.1, by have := I.2.2; omega⟩
      let dJ0 : Fin (M_X + 1) := ⟨deg2 J.1, by have := J.2.2; omega⟩
      rw [Finset.sum_eq_single dI0]
      · rw [Finset.sum_eq_single dJ0]
        · have hℓ_sum :
              ∑ ℓ : Fin (M_X + 1), ∑ γ : (Σ d : Fin (M_pos + 1), StrictPart d.1),
                A_raw (dI0, dJ0, ℓ, γ) I α * B_raw (dI0, dJ0, ℓ, γ) J β =
              ∑ ℓ ∈ Finset.range (L + 1),
                (-1 : ℤ) ^ ℓ * (Nat.choose L ℓ : ℤ) *
                  ((Y_op K (sortedElem I) Zpow * Y_op K (sortedElem J) Wpow)
                    (basisVec LPoly β.1) α.1).coeff (-s - 1 - ((L - ℓ : ℕ) : ℤ), s - (ℓ : ℤ)) := by
            rw [Fin.sum_univ_eq_sum_range (fun ℓ =>
              ∑ γ : (Σ d : Fin (M_pos + 1), StrictPart d.1),
                (if deg2 I.1 = deg2 I.1 ∧ ℓ ≤ (deg2 I.1 + deg2 J.1) / 2 - 1 then
                  (-1 : ℤ) ^ ℓ * (Nat.choose ((deg2 I.1 + deg2 J.1) / 2 - 1) ℓ : ℤ) *
                    Y_mat K (sortedElem I)
                      (-s - 1 - (((deg2 I.1 + deg2 J.1) / 2 - 1 - ℓ : ℕ) : ℤ)) α.1 γ.2.1
                else 0) *
                (if deg2 J.1 = deg2 J.1 then
                  Y_mat K (sortedElem J) (s - (ℓ : ℤ)) γ.2.1 β.1
                else 0))]
            rw [← Finset.sum_subset (Finset.range_mono (by omega : L + 1 ≤ M_X + 1))]
            · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
              rw [Finset.mem_range] at hℓ
              have hℓL : ℓ ≤ L := by omega
              have hM_bound : (deg2 β.1 : ℤ) + 2 * (s - (ℓ : ℤ)) +
                  ∑ r : Fin m, (2 * (sortedElem J r : ℤ) + 1) ≤ (M_pos : ℤ) := by
                have hJsum : (∑ r : Fin m, (2 * (sortedElem J r : ℤ) + 1)) = (deg2 J.1 : ℤ) := by
                  exact_mod_cast sum_sortedElem_deg2 J
                have hβdeg : deg2 β.1 = d_Y := β.2
                have hJle := J.2.2
                omega
              rw [Y_op_Z_mul_W_coeff (K := K) (M := M_pos) (sortedElem I) (sortedElem J)
                α.1 β.1 (-s - 1 - ((L - ℓ : ℕ) : ℤ)) (s - (ℓ : ℤ)) hM_bound, Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [hL_eq, if_pos ⟨rfl, hℓL⟩, if_pos rfl]; ring
            · intro ℓ _ hnot
              rw [Finset.mem_range] at hnot
              refine Finset.sum_eq_zero fun γ _ => ?_
              rw [hL_eq, if_neg (by omega), zero_mul]
          exact hℓ_sum
        · intro dJ _ hne
          refine Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun γ _ => ?_
          have hne_val : deg2 J.1 ≠ dJ.1 := fun h => hne (Fin.ext h.symm)
          simp [B_raw, hne_val]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro dI _ hne
        refine Finset.sum_eq_zero fun dJ _ => Finset.sum_eq_zero fun ℓ _ =>
          Finset.sum_eq_zero fun γ _ => ?_
        have hne_val : deg2 I.1 ≠ dI.1 := fun h => hne (Fin.ext h.symm)
        simp [A_raw, hne_val]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Collapse `∑ r : IdxNeg, C_raw r I β * D_raw r J α`
    have hneg_sum :
        ∑ r : IdxNeg M_X M_neg, C_raw r I β * D_raw r J α =
        -((-1 : ℤ) ^ m) * ((Z - W) ^ L *
          ((Y_op K (sortedElem J) Wpow * Y_op K (sortedElem I) Zpow)
            (basisVec LPoly β.1) α.1)).coeff (-s - 1, s) := by
      rw [Z_sub_W_pow_mul_coeff, Finset.mul_sum]
      simp only [Fintype.sum_prod_type]
      let dI0 : Fin (M_X + 1) := ⟨deg2 I.1, by have := I.2.2; omega⟩
      let dJ0 : Fin (M_X + 1) := ⟨deg2 J.1, by have := J.2.2; omega⟩
      rw [Finset.sum_eq_single dI0]
      · rw [Finset.sum_eq_single dJ0]
        · rw [Fin.sum_univ_eq_sum_range (fun ℓ =>
            ∑ γ : (Σ d : Fin (M_neg + 1), StrictPart d.1),
              (if deg2 I.1 = deg2 I.1 ∧ ℓ ≤ (deg2 I.1 + deg2 J.1) / 2 - 1 then
                -((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ ℓ * (Nat.choose ((deg2 I.1 + deg2 J.1) / 2 - 1) ℓ : ℤ)) *
                  Y_mat K (sortedElem I)
                    (-s - 1 - (((deg2 I.1 + deg2 J.1) / 2 - 1 - ℓ : ℕ) : ℤ)) γ.2.1 β.1
              else 0) *
              (if deg2 J.1 = deg2 J.1 then
                Y_mat K (sortedElem J) (s - (ℓ : ℤ)) α.1 γ.2.1
              else 0))]
          rw [← Finset.sum_subset (Finset.range_mono (by omega : L + 1 ≤ M_X + 1))]
          · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
            rw [Finset.mem_range] at hℓ
            have hℓL : ℓ ≤ L := by omega
            have hM_bound : (deg2 β.1 : ℤ) + 2 * (-s - 1 - ((L - ℓ : ℕ) : ℤ)) +
                ∑ r : Fin m, (2 * (sortedElem I r : ℤ) + 1) ≤ (M_neg : ℤ) := by
              have hIsum : (∑ r : Fin m, (2 * (sortedElem I r : ℤ) + 1)) = (deg2 I.1 : ℤ) := by
                exact_mod_cast sum_sortedElem_deg2 I
              have hβdeg : deg2 β.1 = d_Y := β.2
              have hIle := I.2.2
              have hsubL : ((L - ℓ : ℕ) : ℤ) = (L : ℤ) - (ℓ : ℤ) := by omega
              omega
            rw [Y_op_W_mul_Z_coeff (K := K) (M := M_neg) (sortedElem I) (sortedElem J)
              α.1 β.1 (-s - 1 - ((L - ℓ : ℕ) : ℤ)) (s - (ℓ : ℤ)) hM_bound, Finset.mul_sum,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [hL_eq, if_pos ⟨rfl, hℓL⟩, if_pos rfl]; ring
          · intro ℓ _ hnot
            rw [Finset.mem_range] at hnot
            refine Finset.sum_eq_zero fun γ _ => ?_
            rw [hL_eq, if_neg (by omega), zero_mul]
        · intro dJ _ hne
          refine Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun γ _ => ?_
          have hne_val : deg2 J.1 ≠ dJ.1 := fun h => hne (Fin.ext h.symm)
          simp [D_raw, hne_val]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro dI _ hne
        refine Finset.sum_eq_zero fun dJ _ => Finset.sum_eq_zero fun ℓ _ =>
          Finset.sum_eq_zero fun γ _ => ?_
        have hne_val : deg2 I.1 ≠ dI.1 := fun h => hne (Fin.ext h.symm)
        simp [C_raw, hne_val]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpos_sum, hneg_sum]
    have hcomb :
        ((Z - W) ^ L *
          ((Y_op K (sortedElem I) Zpow * Y_op K (sortedElem J) Wpow)
            (basisVec LPoly β.1) α.1)).coeff (-s - 1, s) +
        -((-1 : ℤ) ^ m) * ((Z - W) ^ L *
          ((Y_op K (sortedElem J) Wpow * Y_op K (sortedElem I) Zpow)
            (basisVec LPoly β.1) α.1)).coeff (-s - 1, s) =
        ((Z - W) ^ L *
          ((Y_op K (sortedElem I) Zpow * Y_op K (sortedElem J) Wpow -
            (((-1 : ℤ) ^ m : ℤ) : LPoly) •
              (Y_op K (sortedElem J) Wpow * Y_op K (sortedElem I) Zpow))
            (basisVec LPoly β.1) α.1)).coeff (-s - 1, s) := by
      simp only [LinearMap.sub_apply, Pi.sub_apply, LinearMap.smul_apply, Pi.smul_apply,
        smul_eq_mul, mul_sub]
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      have hsm : ((Z - W) ^ L *
          ((((-1 : ℤ) ^ m : ℤ) : LPoly) *
            (Y_op K (sortedElem J) Wpow * Y_op K (sortedElem I) Zpow)
              (basisVec LPoly β.1) α.1)) =
          ((-1 : ℤ) ^ m) • ((Z - W) ^ L *
            (Y_op K (sortedElem J) Wpow * Y_op K (sortedElem I) Zpow)
              (basisVec LPoly β.1) α.1) := by
        rw [zsmul_eq_mul]; ring
      rw [hsm, lpoly_zsmul_coeff]; ring
    rw [hcomb]
    have hsupβ : β.1.sup id ≤ M_Y := strictPart_sup_le β hdY
    have hsumJ : ∑ t : Fin m, (β.1.sup id + sortedElem J t + 1) ≤ m * (M_Y + M_X + 1) := by
      calc ∑ t : Fin m, (β.1.sup id + sortedElem J t + 1)
          ≤ ∑ _t : Fin m, (M_Y + M_X + 1) :=
            Finset.sum_le_sum fun t _ => by have := sortedElem_le J t; omega
        _ = m * (M_Y + M_X + 1) := by simp
    have hsumI : ∑ t : Fin m, (β.1.sup id + sortedElem I t + 1) ≤ m * (M_Y + M_X + 1) := by
      calc ∑ t : Fin m, (β.1.sup id + sortedElem I t + 1)
          ≤ ∑ _t : Fin m, (M_Y + M_X + 1) :=
            Finset.sum_le_sum fun t _ => by have := sortedElem_le I t; omega
        _ = m * (M_Y + M_X + 1) := by simp
    have hmaster := master_commutator_coeff (K := K) hm (sortedElem I) (sortedElem J) α.1 β.1 s
      (fun r => by have := sortedElem_le I r; omega)
      (fun r => by have := sortedElem_le J r; omega)
      (fun r => by
        have hJr := sortedElem_le J r
        have hK_ge : m * (M_Y + M_X + 1) + s.natAbs + 2 ≤ K - sortedElem J r := by
          have hmul : (m + 1) * (M_Y + M_X + 1) = m * (M_Y + M_X + 1) + (M_Y + M_X + 1) := by ring
          dsimp only [K]; omega
        have hs_le : s ≤ (s.natAbs : ℤ) := Int.le_natAbs
        omega)
      (fun r => by
        have hIr := sortedElem_le I r
        have hK_ge : m * (M_Y + M_X + 1) + s.natAbs + 2 ≤ K - sortedElem I r := by
          have hmul : (m + 1) * (M_Y + M_X + 1) = m * (M_Y + M_X + 1) + (M_Y + M_X + 1) := by ring
          dsimp only [K]; omega
        have hs_le : -s ≤ (s.natAbs : ℤ) := by
          simpa using Int.le_natAbs (a := -s)
        omega)
    rw [hmaster]
    have hαβ : (α.1 = β.1) ↔ (α = β) := Subtype.ext_iff.symm
    simp only [commMat, Matrix.of_apply, hαβ]
  -- Invert `commMat` on the left at site `X_+`!
  obtain ⟨W, hW⟩ := commMat_has_left_inv m M_X
  refine ⟨fun r I α => ∑ I' : Family m M_X, W I I' * A_raw r I' α, B_raw,
    fun r I β => ∑ I' : Family m M_X, W I I' * C_raw r I' β, D_raw, ?_⟩
  intro I J α β
  have h1 : ∑ r : IdxPos M_X M_pos, (∑ I' : Family m M_X, W I I' * A_raw r I' α) * B_raw r J β =
      ∑ I' : Family m M_X, W I I' * ∑ r : IdxPos M_X M_pos, A_raw r I' α * B_raw r J β := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I' _ => (Finset.mul_sum _ _ _).symm
  have h2 : ∑ r : IdxNeg M_X M_neg, (∑ I' : Family m M_X, W I I' * C_raw r I' β) * D_raw r J α =
      ∑ I' : Family m M_X, W I I' * ∑ r : IdxNeg M_X M_neg, C_raw r I' β * D_raw r J α := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I' _ => (Finset.mul_sum _ _ _).symm
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hterm : ∀ I' : Family m M_X,
      W I I' * (∑ r : IdxPos M_X M_pos, A_raw r I' α * B_raw r J β) +
      W I I' * (∑ r : IdxNeg M_X M_neg, C_raw r I' β * D_raw r J α) =
      (W I I' * commMat m M_X I' J) * if α = β then 1 else 0 := by
    intro I'
    rw [← mul_add, hraw I' J α β, mul_assoc]
  rw [Finset.sum_congr rfl (fun I' _ => hterm I'), ← Finset.sum_mul, hW I J]
  by_cases hIJ : I = J <;> by_cases hαβ : α = β <;> simp [hIJ, hαβ]

/-! ### Elementary Analytic & Counting Lemmas for Asymptotics -/

lemma strictPartDim_zero : strictPartDim 0 = 1 := by
  unfold strictPartDim
  have huniq : Unique (StrictPart 0) :=
    { default := ⟨∅, by simp⟩
      uniq := fun I => by
        apply Subtype.ext
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hle : 2 * i + 1 ≤ ∑ j ∈ I.1, (2 * j + 1) :=
          Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hi
        have := I.2; omega }
  exact Fintype.card_unique

lemma sum_strictPartDim_pos (M : ℕ) :
    0 < ∑ d : Fin (M + 1), strictPartDim d.1 := by
  have h0 : 0 < strictPartDim (0 : Fin (M + 1)).1 := by
    simp [strictPartDim_zero]
  exact lt_of_lt_of_le h0
    (Finset.single_le_sum (f := fun d : Fin (M + 1) => strictPartDim d.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (M + 1))))

lemma sum_strictPartDim_le (M : ℕ) :
    ((∑ d : Fin (M + 1), strictPartDim d.1 : ℕ) : ℝ) ≤
      ((M + 1 : ℕ) : ℝ) * Real.exp (lambdaConst * Real.sqrt ((M : ℝ) / 2)) := by
  have hup := lambda_dim_growth.1
  have hc0 : 0 ≤ lambdaConst := by
    unfold lambdaConst
    exact div_nonneg (le_of_lt Real.pi_pos) (Real.sqrt_nonneg 3)
  rw [Nat.cast_sum]
  calc ∑ d : Fin (M + 1), (strictPartDim d.1 : ℝ)
      ≤ ∑ _d : Fin (M + 1), Real.exp (lambdaConst * Real.sqrt ((M : ℝ) / 2)) := by
        refine Finset.sum_le_sum fun d _ => ?_
        by_cases h0 : strictPartDim d.1 = 0
        · rw [h0, Nat.cast_zero]; exact le_of_lt (Real.exp_pos _)
        · have hpos : (0 : ℝ) < (strictPartDim d.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
          rw [← Real.exp_log hpos]
          apply Real.exp_le_exp.mpr
          calc Real.log (strictPartDim d.1 : ℝ)
              ≤ lambdaConst * Real.sqrt ((d.1 : ℝ) / 2) := hup d.1
            _ ≤ lambdaConst * Real.sqrt ((M : ℝ) / 2) := by
                apply mul_le_mul_of_nonneg_left _ hc0
                apply Real.sqrt_le_sqrt
                have hd : (d.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp d.2
                linarith only [hd]
    _ = ((M + 1 : ℕ) : ℝ) * Real.exp (lambdaConst * Real.sqrt ((M : ℝ) / 2)) := by
        simp

lemma pigeonhole_family {d_X M_X : ℕ} (hd1 : 1 ≤ d_X) (hdM : d_X ≤ M_X) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M_X ∧ strictPartDim d_X ≤ M_X * Fintype.card (Family m M_X) := by
  let f : StrictPart d_X → (Σ m : Fin M_X, Family (m.1 + 1) M_X) := fun I =>
    have hne : I.1.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have h0 : ∑ j ∈ I.1, (2 * j + 1) = 0 := by rw [hempty]; simp
      have := I.2; omega
    have hcard_pos : 1 ≤ I.1.card := Finset.card_pos.mpr hne
    have hcard_le : I.1.card ≤ M_X := by
      have h1 : I.1.card ≤ ∑ j ∈ I.1, (2 * j + 1) := by
        calc I.1.card = ∑ _j ∈ I.1, 1 := by simp
          _ ≤ ∑ j ∈ I.1, (2 * j + 1) := Finset.sum_le_sum fun j _ => by omega
      have := I.2; omega
    ⟨⟨I.1.card - 1, by omega⟩, ⟨I.1, by dsimp only; omega, by change ∑ j ∈ I.1, (2 * j + 1) ≤ M_X; have := I.2; omega⟩⟩
  have hfinj : Function.Injective f := fun I₁ I₂ h => by
    have hval : (f I₁).2.1 = (f I₂).2.1 := by
      have h1 := congrArg (fun p : Σ m : Fin M_X, Family (m.1 + 1) M_X => p.2.1) h
      exact h1
    exact Subtype.ext hval
  have hle_sum : strictPartDim d_X ≤ ∑ m : Fin M_X, Fintype.card (Family (m.1 + 1) M_X) := by
    have hcard := Fintype.card_le_of_injective f hfinj
    simpa [strictPartDim, Fintype.card_sigma] using hcard
  have hne_fin : (Finset.univ : Finset (Fin M_X)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨m₀, _, hm₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun m : Fin M_X => Fintype.card (Family (m.1 + 1) M_X)) hne_fin
  refine ⟨m₀.1 + 1, by omega, by omega, ?_⟩
  calc strictPartDim d_X
      ≤ ∑ m : Fin M_X, Fintype.card (Family (m.1 + 1) M_X) := hle_sum
    _ ≤ ∑ _m : Fin M_X, Fintype.card (Family (m₀.1 + 1) M_X) :=
        Finset.sum_le_sum fun m _ => hm₀_max m (Finset.mem_univ m)
    _ = M_X * Fintype.card (Family (m₀.1 + 1) M_X) := by simp

lemma four_log_le_of_quad {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (n : ℕ) (y : ℝ), N ≤ n → 0 < y → y ≤ C * (n : ℝ) ^ 2 →
      4 * Real.log y ≤ (n : ℝ) * ε := by
  let a : ℝ := ε / (16 * Real.sqrt C)
  have hsqrtC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have ha : 0 < a := div_pos hε (by positivity)
  refine ⟨max 1 (Nat.ceil (16 * |Real.log a| / ε)), ?_⟩
  intro n y hn hy hyC
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1]
  have hn_ceil : 16 * |Real.log a| / ε ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hlog_a : 8 * |Real.log a| ≤ (n : ℝ) * (ε / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hn_ceil (le_of_lt hε)
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
    linarith only [hmul]
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsqrt_le : Real.sqrt y ≤ Real.sqrt C * (n : ℝ) := by
    calc Real.sqrt y ≤ Real.sqrt (C * (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hyC
      _ = Real.sqrt C * Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_mul (le_of_lt hC) _
      _ = Real.sqrt C * (n : ℝ) := by rw [Real.sqrt_sq (le_of_lt hn_pos)]
  have hlogy : Real.log y = 2 * Real.log (Real.sqrt y) := by
    conv_lhs => rw [← Real.sq_sqrt (le_of_lt hy)]
    rw [Real.log_pow]; norm_num
  have hlog_sq : Real.log (Real.sqrt y) ≤ a * Real.sqrt y - Real.log a := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos ha hsqrt_pos)
    rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hsqrt_pos)] at h1
    linarith only [h1]
  have hprod : 8 * (a * Real.sqrt y) ≤ (n : ℝ) * (ε / 2) := by
    have h1 : a * Real.sqrt C = ε / 16 := by
      dsimp only [a]; field_simp [ne_of_gt hsqrtC]
    calc 8 * (a * Real.sqrt y)
        ≤ 8 * (a * (Real.sqrt C * (n : ℝ))) := by
          gcongr
      _ = 8 * ((a * Real.sqrt C) * (n : ℝ)) := by ring
      _ = (n : ℝ) * (ε / 2) := by rw [h1]; ring
  have hneg_log : -Real.log a ≤ |Real.log a| := neg_le_abs (Real.log a)
  linarith only [hlogy, hlog_sq, hprod, hlog_a, hneg_log]

/-- Main proof of Theorem 3.4 (Crossing wires). -/
theorem wire_crossing_proof (t u δ ε : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hδ : |δ| < t ^ 2 + u ^ 2) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (qX qY Rpos Rneg : ℕ),
        0 < qX ∧ 0 < qY ∧ 0 < Rpos ∧ 0 < Rneg ∧
        (n : ℝ) * (t - ε) ≤ Real.log (qX : ℝ) ∧
        (n : ℝ) * (u - ε) ≤ Real.log (qY : ℝ) ∧
        Real.log (Rpos : ℝ) ≤ (n : ℝ) * (Real.sqrt (t ^ 2 + u ^ 2 + δ) + ε) ∧
        Real.log (Rneg : ℝ) ≤ (n : ℝ) * (Real.sqrt (t ^ 2 + u ^ 2 - δ) + ε) ∧
        ∃ (A B : Fin Rpos → Fin qX → Fin qY → ℤ)
          (C D : Fin Rneg → Fin qX → Fin qY → ℤ),
          ∀ (x₁ x₂ : Fin qX) (y₁ y₂ : Fin qY),
            (∑ r : Fin Rpos, A r x₁ y₁ * B r x₂ y₂) +
            (∑ r : Fin Rneg, C r x₁ y₂ * D r x₂ y₁) =
            if x₁ = x₂ ∧ y₁ = y₂ then 1 else 0 := by
  set c₀ : ℝ := lambdaConst
  have hc0 : 0 < c₀ := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
  have hSp : 0 < t ^ 2 + u ^ 2 + δ := by linarith only [(abs_lt.mp hδ).1]
  have hSm : 0 < t ^ 2 + u ^ 2 - δ := by linarith only [(abs_lt.mp hδ).2]
  -- Choose slack parameters `ε₁` and `η`
  set ε₁ : ℝ := min (ε / 4) (min (t / 2) (u / 2))
  have hε1 : 0 < ε₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε1_le : ε₁ ≤ ε / 4 := min_le_left _ _
  have hε1_t : ε₁ ≤ t / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε1_u : ε₁ ≤ u / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  set η : ℝ := min (c₀ / 2) (min (c₀ * ε₁ / t) (c₀ * ε₁ / u))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη_c0 : η ≤ c₀ / 2 := min_le_left _ _
  have hη_t : η ≤ c₀ * ε₁ / t := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_u : η ≤ c₀ * ε₁ / u := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨M₀, hM₀⟩ := lambda_dim_growth.2.2 η hη
  -- Constant `C_quad` bounding `M_X + 1`, `M_pos + 1`, `M_neg + 1` by `C_quad * n^2` for `n ≥ 1`
  set C_quad : ℝ := 4 * (t ^ 2 + u ^ 2) / c₀ ^ 2 + 2
  have hC_quad : 0 < C_quad := by positivity
  obtain ⟨N_log, hN_log⟩ := four_log_le_of_quad hC_quad (by positivity : 0 < ε / 2)
  -- Threshold `N₀` ensuring all floor inequalities hold cleanly
  set B_sq : ℝ := max (max ((M₀ + 2 : ℝ) * c₀ ^ 2 / (2 * t ^ 2)) ((M₀ + 2 : ℝ) * c₀ ^ 2 / (2 * u ^ 2)))
    (max (max (c₀ ^ 2 / (t * ε₁)) (c₀ ^ 2 / (u * ε₁)))
         (max (2 * c₀ ^ 2 / (t ^ 2 + u ^ 2 + δ)) (2 * c₀ ^ 2 / (t ^ 2 + u ^ 2 - δ))))
  set N₀ : ℕ := max (max N_log 1) (Nat.ceil (Real.sqrt (max 0 B_sq)) + 1)
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_log : N_log ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1_nat : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1]
  have hn_sq_ge : B_sq ≤ (n : ℝ) ^ 2 := by
    have h1 : Real.sqrt (max 0 B_sq) ≤ (n : ℝ) := by
      have hceil : Real.sqrt (max 0 B_sq) ≤ (Nat.ceil (Real.sqrt (max 0 B_sq)) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (Real.sqrt (max 0 B_sq)) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have hleR : (Nat.ceil (Real.sqrt (max 0 B_sq)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hle
      linarith only [hceil, hleR]
    calc B_sq ≤ max 0 B_sq := le_max_right _ _
      _ = (Real.sqrt (max 0 B_sq)) ^ 2 := (Real.sq_sqrt (le_max_left _ _)).symm
      _ ≤ (n : ℝ) ^ 2 := by nlinarith only [h1, Real.sqrt_nonneg (max 0 B_sq)]
  -- Unpack individual bounds on `n^2`
  have hnsq_MX : (M₀ + 2 : ℝ) * c₀ ^ 2 / (2 * t ^ 2) ≤ (n : ℝ) ^ 2 :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_sq_ge
  have hnsq_MY : (M₀ + 2 : ℝ) * c₀ ^ 2 / (2 * u ^ 2) ≤ (n : ℝ) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_sq_ge
  have hnsq_t : c₀ ^ 2 / (t * ε₁) ≤ (n : ℝ) ^ 2 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn_sq_ge
  have hnsq_u : c₀ ^ 2 / (u * ε₁) ≤ (n : ℝ) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn_sq_ge
  have hnsq_Sp : 2 * c₀ ^ 2 / (t ^ 2 + u ^ 2 + δ) ≤ (n : ℝ) ^ 2 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_sq_ge
  have hnsq_Sm : 2 * c₀ ^ 2 / (t ^ 2 + u ^ 2 - δ) ≤ (n : ℝ) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_sq_ge
  -- Define integer energy cutoffs
  set M_X : ℕ := Nat.floor (2 * ((n : ℝ) * t / c₀) ^ 2)
  set M_Y : ℕ := Nat.floor (2 * ((n : ℝ) * u / c₀) ^ 2)
  set s : ℤ := Int.floor (δ * (n : ℝ) ^ 2 / c₀ ^ 2)
  have hMX_le : (M_X : ℝ) ≤ 2 * ((n : ℝ) * t / c₀) ^ 2 := Nat.floor_le (by positivity)
  have hMX_gt : 2 * ((n : ℝ) * t / c₀) ^ 2 - 1 < (M_X : ℝ) := by
    have := Nat.lt_floor_add_one (2 * ((n : ℝ) * t / c₀) ^ 2); linarith only [this]
  have hMY_le : (M_Y : ℝ) ≤ 2 * ((n : ℝ) * u / c₀) ^ 2 := Nat.floor_le (by positivity)
  have hMY_gt : 2 * ((n : ℝ) * u / c₀) ^ 2 - 1 < (M_Y : ℝ) := by
    have := Nat.lt_floor_add_one (2 * ((n : ℝ) * u / c₀) ^ 2); linarith only [this]
  have hs_le : (s : ℝ) ≤ δ * (n : ℝ) ^ 2 / c₀ ^ 2 := Int.floor_le _
  have hs_gt : δ * (n : ℝ) ^ 2 / c₀ ^ 2 - 1 < (s : ℝ) := by
    have := Int.lt_floor_add_one (δ * (n : ℝ) ^ 2 / c₀ ^ 2); linarith only [this]
  -- Check `M₀ ≤ M_X`, `1 ≤ M_X`, `M₀ ≤ M_Y`, `1 ≤ M_Y`
  have hMX_ge_M0 : M₀ ≤ M_X ∧ 1 ≤ M_X := by
    have hmul : (M₀ + 2 : ℝ) ≤ 2 * ((n : ℝ) * t / c₀) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hnsq_MX (by positivity : 0 ≤ 2 * t ^ 2 / c₀ ^ 2)
      have hl : (M₀ + 2 : ℝ) * c₀ ^ 2 / (2 * t ^ 2) * (2 * t ^ 2 / c₀ ^ 2) = (M₀ + 2 : ℝ) := by
        field_simp [ne_of_gt hc0, ne_of_gt ht]
      have hr : (n : ℝ) ^ 2 * (2 * t ^ 2 / c₀ ^ 2) = 2 * ((n : ℝ) * t / c₀) ^ 2 := by ring
      linarith only [h1, hl, hr]
    have hR : (M₀ + 1 : ℝ) < (M_X : ℝ) := by linarith only [hmul, hMX_gt]
    have hN : M₀ + 1 ≤ M_X := by
      have : ((M₀ + 1 : ℕ) : ℝ) < (M_X : ℝ) := by push_cast; linarith only [hR]
      exact le_of_lt (Nat.cast_lt.mp this)
    exact ⟨by omega, by omega⟩
  have hMY_ge_M0 : M₀ ≤ M_Y ∧ 1 ≤ M_Y := by
    have hmul : (M₀ + 2 : ℝ) ≤ 2 * ((n : ℝ) * u / c₀) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hnsq_MY (by positivity : 0 ≤ 2 * u ^ 2 / c₀ ^ 2)
      have hl : (M₀ + 2 : ℝ) * c₀ ^ 2 / (2 * u ^ 2) * (2 * u ^ 2 / c₀ ^ 2) = (M₀ + 2 : ℝ) := by
        field_simp [ne_of_gt hc0, ne_of_gt hu]
      have hr : (n : ℝ) ^ 2 * (2 * u ^ 2 / c₀ ^ 2) = 2 * ((n : ℝ) * u / c₀) ^ 2 := by ring
      linarith only [h1, hl, hr]
    have hR : (M₀ + 1 : ℝ) < (M_Y : ℝ) := by linarith only [hmul, hMY_gt]
    have hN : M₀ + 1 ≤ M_Y := by
      have : ((M₀ + 1 : ℕ) : ℝ) < (M_Y : ℝ) := by push_cast; linarith only [hR]
      exact le_of_lt (Nat.cast_lt.mp this)
    exact ⟨by omega, by omega⟩
  -- Pick `d_X ≤ M_X` and `d_Y ≤ M_Y` from `lambda_dim_growth`
  obtain ⟨d_X, hdX_le, hdX_log⟩ := hM₀ M_X hMX_ge_M0.1
  obtain ⟨d_Y, hdY_le, hdY_log⟩ := hM₀ M_Y hMY_ge_M0.1
  -- Lower bounds on `√(M_X / 2)` and `√(M_Y / 2)`
  have hsqrt_MX : (n : ℝ) * (t - ε₁) / c₀ ≤ Real.sqrt ((M_X : ℝ) / 2) := by
    have hnonneg : 0 ≤ (n : ℝ) * (t - ε₁) / c₀ := by
      have : 0 ≤ t - ε₁ := by linarith only [ht, hε1_t]
      positivity
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_le_sqrt
    have hdiff : 1 ≤ (n : ℝ) ^ 2 * (t * ε₁) / c₀ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hnsq_t (by positivity : 0 ≤ t * ε₁ / c₀ ^ 2)
      have hl : c₀ ^ 2 / (t * ε₁) * (t * ε₁ / c₀ ^ 2) = 1 := by
        field_simp [ne_of_gt hc0, ne_of_gt ht, ne_of_gt hε1]
      have hr : (n : ℝ) ^ 2 * (t * ε₁ / c₀ ^ 2) = (n : ℝ) ^ 2 * (t * ε₁) / c₀ ^ 2 := by ring
      linarith only [h1, hl, hr]
    have hquad : ((n : ℝ) * (t - ε₁) / c₀) ^ 2 + (n : ℝ) ^ 2 * (t * ε₁) / c₀ ^ 2 ≤
        ((n : ℝ) * t / c₀) ^ 2 := by
      have h1 : ε₁ * (t - ε₁) ≥ 0 := mul_nonneg (le_of_lt hε1) (by linarith only [ht, hε1_t])
      have h2 : 0 ≤ (n : ℝ) ^ 2 / c₀ ^ 2 := by positivity
      have h3 : ((n : ℝ) * t / c₀) ^ 2 - (((n : ℝ) * (t - ε₁) / c₀) ^ 2 + (n : ℝ) ^ 2 * (t * ε₁) / c₀ ^ 2) =
          ((n : ℝ) ^ 2 / c₀ ^ 2) * (ε₁ * (t - ε₁)) := by ring
      have h4 : 0 ≤ ((n : ℝ) ^ 2 / c₀ ^ 2) * (ε₁ * (t - ε₁)) := mul_nonneg h2 h1
      linarith only [h3, h4]
    linarith only [hMX_gt, hdiff, hquad]
  have hsqrt_MY : (n : ℝ) * (u - ε₁) / c₀ ≤ Real.sqrt ((M_Y : ℝ) / 2) := by
    have hnonneg : 0 ≤ (n : ℝ) * (u - ε₁) / c₀ := by
      have : 0 ≤ u - ε₁ := by linarith only [hu, hε1_u]
      positivity
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_le_sqrt
    have hdiff : 1 ≤ (n : ℝ) ^ 2 * (u * ε₁) / c₀ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hnsq_u (by positivity : 0 ≤ u * ε₁ / c₀ ^ 2)
      have hl : c₀ ^ 2 / (u * ε₁) * (u * ε₁ / c₀ ^ 2) = 1 := by
        field_simp [ne_of_gt hc0, ne_of_gt hu, ne_of_gt hε1]
      have hr : (n : ℝ) ^ 2 * (u * ε₁ / c₀ ^ 2) = (n : ℝ) ^ 2 * (u * ε₁) / c₀ ^ 2 := by ring
      linarith only [h1, hl, hr]
    have hquad : ((n : ℝ) * (u - ε₁) / c₀) ^ 2 + (n : ℝ) ^ 2 * (u * ε₁) / c₀ ^ 2 ≤
        ((n : ℝ) * u / c₀) ^ 2 := by
      have h1 : ε₁ * (u - ε₁) ≥ 0 := mul_nonneg (le_of_lt hε1) (by linarith only [hu, hε1_u])
      have h2 : 0 ≤ (n : ℝ) ^ 2 / c₀ ^ 2 := by positivity
      have h3 : ((n : ℝ) * u / c₀) ^ 2 - (((n : ℝ) * (u - ε₁) / c₀) ^ 2 + (n : ℝ) ^ 2 * (u * ε₁) / c₀ ^ 2) =
          ((n : ℝ) ^ 2 / c₀ ^ 2) * (ε₁ * (u - ε₁)) := by ring
      have h4 : 0 ≤ ((n : ℝ) ^ 2 / c₀ ^ 2) * (ε₁ * (u - ε₁)) := mul_nonneg h2 h1
      linarith only [h3, h4]
    linarith only [hMY_gt, hdiff, hquad]
  -- Deduce `0 < Real.log (strictPartDim d_X)` and `0 < Real.log (strictPartDim d_Y)`, hence `2 ≤ strictPartDim`!
  have hdX_log_pos : (n : ℝ) * (t - 2 * ε₁) ≤ Real.log (strictPartDim d_X : ℝ) := by
    have h1 : 0 < c₀ - η := by linarith only [hc0, hη_c0]
    have h2 : (c₀ - η) * ((n : ℝ) * (t - ε₁) / c₀) ≤ (c₀ - η) * Real.sqrt ((M_X : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hsqrt_MX (le_of_lt h1)
    have hηt : η * t / c₀ ≤ ε₁ := by
      have := mul_le_mul_of_nonneg_right hη_t (by positivity : 0 ≤ t / c₀)
      have hl : η * (t / c₀) = η * t / c₀ := by ring
      have hr : c₀ * ε₁ / t * (t / c₀) = ε₁ := by field_simp [ne_of_gt hc0, ne_of_gt ht]
      linarith only [this, hl, hr]
    have h3 : (n : ℝ) * (t - 2 * ε₁) ≤ (c₀ - η) * ((n : ℝ) * (t - ε₁) / c₀) := by
      have heq : (c₀ - η) * ((n : ℝ) * (t - ε₁) / c₀) - (n : ℝ) * (t - 2 * ε₁) =
          (n : ℝ) * (ε₁ - η * t / c₀ + η * ε₁ / c₀) := by
        field_simp [ne_of_gt hc0]; ring
      have hpos_rhs : 0 ≤ (n : ℝ) * (ε₁ - η * t / c₀ + η * ε₁ / c₀) := by
        have hpos1 : 0 ≤ η * ε₁ / c₀ := by positivity
        have hpos2 : 0 ≤ ε₁ - η * t / c₀ + η * ε₁ / c₀ := by linarith only [hηt, hpos1]
        exact mul_nonneg (le_of_lt hn_pos) hpos2
      linarith only [heq, hpos_rhs]
    linarith only [h3, h2, hdX_log]
  have hdY_log_pos : (n : ℝ) * (u - 2 * ε₁) ≤ Real.log (strictPartDim d_Y : ℝ) := by
    have h1 : 0 < c₀ - η := by linarith only [hc0, hη_c0]
    have h2 : (c₀ - η) * ((n : ℝ) * (u - ε₁) / c₀) ≤ (c₀ - η) * Real.sqrt ((M_Y : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hsqrt_MY (le_of_lt h1)
    have hηu : η * u / c₀ ≤ ε₁ := by
      have := mul_le_mul_of_nonneg_right hη_u (by positivity : 0 ≤ u / c₀)
      have hl : η * (u / c₀) = η * u / c₀ := by ring
      have hr : c₀ * ε₁ / u * (u / c₀) = ε₁ := by field_simp [ne_of_gt hc0, ne_of_gt hu]
      linarith only [this, hl, hr]
    have h3 : (n : ℝ) * (u - 2 * ε₁) ≤ (c₀ - η) * ((n : ℝ) * (u - ε₁) / c₀) := by
      have heq : (c₀ - η) * ((n : ℝ) * (u - ε₁) / c₀) - (n : ℝ) * (u - 2 * ε₁) =
          (n : ℝ) * (ε₁ - η * u / c₀ + η * ε₁ / c₀) := by
        field_simp [ne_of_gt hc0]; ring
      have hpos_rhs : 0 ≤ (n : ℝ) * (ε₁ - η * u / c₀ + η * ε₁ / c₀) := by
        have hpos1 : 0 ≤ η * ε₁ / c₀ := by positivity
        have hpos2 : 0 ≤ ε₁ - η * u / c₀ + η * ε₁ / c₀ := by linarith only [hηu, hpos1]
        exact mul_nonneg (le_of_lt hn_pos) hpos2
      linarith only [heq, hpos_rhs]
    linarith only [h3, h2, hdY_log]
  -- Wait: `t - 2 * ε₁ ≥ 0`, check strictly positive! Even simpler: `(c₀ - η) * √(M_X / 2) > 0`!
  have hdX_gt1 : 2 ≤ strictPartDim d_X := by
    have hpos_log : 0 < Real.log (strictPartDim d_X : ℝ) := by
      have h1 : 0 < c₀ - η := by linarith only [hc0, hη_c0]
      have h2 : 0 < Real.sqrt ((M_X : ℝ) / 2) := Real.sqrt_pos.mpr (by
        have : (1 : ℝ) ≤ (M_X : ℝ) := by exact_mod_cast hMX_ge_M0.2
        linarith only [this])
      exact lt_of_lt_of_le (mul_pos h1 h2) hdX_log
    by_contra hle; push Not at hle
    have hle1 : strictPartDim d_X ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [h0, Nat.cast_zero, Real.log_zero] at hpos_log; linarith only [hpos_log]
    · rw [h1, Nat.cast_one, Real.log_one] at hpos_log; linarith only [hpos_log]
  have hdY_gt1 : 2 ≤ strictPartDim d_Y := by
    have hpos_log : 0 < Real.log (strictPartDim d_Y : ℝ) := by
      have h1 : 0 < c₀ - η := by linarith only [hc0, hη_c0]
      have h2 : 0 < Real.sqrt ((M_Y : ℝ) / 2) := Real.sqrt_pos.mpr (by
        have : (1 : ℝ) ≤ (M_Y : ℝ) := by exact_mod_cast hMY_ge_M0.2
        linarith only [this])
      exact lt_of_lt_of_le (mul_pos h1 h2) hdY_log
    by_contra hle; push Not at hle
    have hle1 : strictPartDim d_Y ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [h0, Nat.cast_zero, Real.log_zero] at hpos_log; linarith only [hpos_log]
    · rw [h1, Nat.cast_one, Real.log_one] at hpos_log; linarith only [hpos_log]
  have hdX_pos : 1 ≤ d_X := by
    by_contra h0; push Not at h0
    have hd0 : d_X = 0 := by omega
    rw [hd0, strictPartDim_zero] at hdX_gt1; omega
  -- Pigeonhole for `m ∈ {1, ..., M_X}`
  obtain ⟨m, hm1, hmM, hpig⟩ := pigeonhole_family hdX_pos hdX_le
  -- Define `M_pos` and `M_neg`
  have hMpos_nonneg : (0 : ℤ) ≤ (M_X : ℤ) + (M_Y : ℤ) + 2 * s := by
    have hmul : 4 ≤ 2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 + δ) / c₀ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hnsq_Sp (by positivity : 0 ≤ 2 * (t ^ 2 + u ^ 2 + δ) / c₀ ^ 2)
      have hl : 2 * c₀ ^ 2 / (t ^ 2 + u ^ 2 + δ) * (2 * (t ^ 2 + u ^ 2 + δ) / c₀ ^ 2) = 4 := by
        field_simp [ne_of_gt hc0, ne_of_gt hSp]; ring
      have hr : (n : ℝ) ^ 2 * (2 * (t ^ 2 + u ^ 2 + δ) / c₀ ^ 2) =
          2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 + δ) / c₀ ^ 2 := by ring
      linarith only [h1, hl, hr]
    have hR : (0 : ℝ) < (M_X : ℝ) + (M_Y : ℝ) + 2 * (s : ℝ) := by
      have hsum : 2 * ((n : ℝ) * t / c₀) ^ 2 + 2 * ((n : ℝ) * u / c₀) ^ 2 +
          2 * (δ * (n : ℝ) ^ 2 / c₀ ^ 2) = 2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 + δ) / c₀ ^ 2 := by ring
      linarith only [hMX_gt, hMY_gt, hs_gt, hmul, hsum]
    have : ((0 : ℤ) : ℝ) < (((M_X : ℤ) + (M_Y : ℤ) + 2 * s : ℤ) : ℝ) := by
      push_cast; exact hR
    exact le_of_lt (Int.cast_lt.mp this)
  have hMneg_nonneg : (0 : ℤ) ≤ (M_X : ℤ) + (M_Y : ℤ) - 2 * s - 2 := by
    have hmul : 4 ≤ 2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 - δ) / c₀ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hnsq_Sm (by positivity : 0 ≤ 2 * (t ^ 2 + u ^ 2 - δ) / c₀ ^ 2)
      have hl : 2 * c₀ ^ 2 / (t ^ 2 + u ^ 2 - δ) * (2 * (t ^ 2 + u ^ 2 - δ) / c₀ ^ 2) = 4 := by
        field_simp [ne_of_gt hc0, ne_of_gt hSm]; ring
      have hr : (n : ℝ) ^ 2 * (2 * (t ^ 2 + u ^ 2 - δ) / c₀ ^ 2) =
          2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 - δ) / c₀ ^ 2 := by ring
      linarith only [h1, hl, hr]
    have hR : (0 : ℝ) < (M_X : ℝ) + (M_Y : ℝ) - 2 * (s : ℝ) - 2 := by
      have hsum : 2 * ((n : ℝ) * t / c₀) ^ 2 + 2 * ((n : ℝ) * u / c₀) ^ 2 -
          2 * (δ * (n : ℝ) ^ 2 / c₀ ^ 2) = 2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 - δ) / c₀ ^ 2 := by ring
      linarith only [hMX_gt, hMY_gt, hs_le, hmul, hsum]
    have : ((0 : ℤ) : ℝ) < (((M_X : ℤ) + (M_Y : ℤ) - 2 * s - 2 : ℤ) : ℝ) := by
      push_cast; exact hR
    exact le_of_lt (Int.cast_lt.mp this)
  set M_pos : ℕ := ((M_X : ℤ) + (M_Y : ℤ) + 2 * s).toNat
  set M_neg : ℕ := ((M_X : ℤ) + (M_Y : ℤ) - 2 * s - 2).toNat
  have hMpos_eq : (M_pos : ℤ) = (M_X : ℤ) + (M_Y : ℤ) + 2 * s := Int.toNat_of_nonneg hMpos_nonneg
  have hMneg_eq : (M_neg : ℤ) = (M_X : ℤ) + (M_Y : ℤ) - 2 * s - 2 := Int.toNat_of_nonneg hMneg_nonneg
  -- Exact upper bounds on `M_pos`, `M_neg`
  have hMpos_R : (M_pos : ℝ) ≤ 2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 + δ) / c₀ ^ 2 := by
    have hcast : (M_pos : ℝ) = (M_X : ℝ) + (M_Y : ℝ) + 2 * (s : ℝ) := by exact_mod_cast hMpos_eq
    have hsum : 2 * ((n : ℝ) * t / c₀) ^ 2 + 2 * ((n : ℝ) * u / c₀) ^ 2 +
        2 * (δ * (n : ℝ) ^ 2 / c₀ ^ 2) = 2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 + δ) / c₀ ^ 2 := by ring
    linarith only [hcast, hMX_le, hMY_le, hs_le, hsum]
  have hMneg_R : (M_neg : ℝ) ≤ 2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 - δ) / c₀ ^ 2 := by
    have hcast : (M_neg : ℝ) = (M_X : ℝ) + (M_Y : ℝ) - 2 * (s : ℝ) - 2 := by exact_mod_cast hMneg_eq
    have hsum : 2 * ((n : ℝ) * t / c₀) ^ 2 + 2 * ((n : ℝ) * u / c₀) ^ 2 -
        2 * (δ * (n : ℝ) ^ 2 / c₀ ^ 2) = 2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 - δ) / c₀ ^ 2 := by ring
    linarith only [hcast, hMX_le, hMY_le, hs_gt, hsum]
  -- Quadratic upper bounds for `M_X + 1`, `M_pos + 1`, `M_neg + 1`
  have hMX1_quad : (M_X + 1 : ℝ) ≤ C_quad * (n : ℝ) ^ 2 := by
    have h1 : 2 * ((n : ℝ) * t / c₀) ^ 2 ≤ 4 * (t ^ 2 + u ^ 2) / c₀ ^ 2 * (n : ℝ) ^ 2 := by
      have : 4 * (t ^ 2 + u ^ 2) / c₀ ^ 2 * (n : ℝ) ^ 2 - 2 * ((n : ℝ) * t / c₀) ^ 2 =
          (2 * t ^ 2 + 4 * u ^ 2) * (n : ℝ) ^ 2 / c₀ ^ 2 := by ring
      have hpos : 0 ≤ (2 * t ^ 2 + 4 * u ^ 2) * (n : ℝ) ^ 2 / c₀ ^ 2 := by positivity
      linarith only [this, hpos]
    have h2 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith only [hn1]
    dsimp only [C_quad]; linarith only [hMX_le, h1, h2]
  have hMpos1_quad : (M_pos + 1 : ℝ) ≤ C_quad * (n : ℝ) ^ 2 := by
    have h1 : 2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 + δ) / c₀ ^ 2 ≤
        4 * (t ^ 2 + u ^ 2) / c₀ ^ 2 * (n : ℝ) ^ 2 := by
      have hlt : t ^ 2 + u ^ 2 + δ ≤ 2 * (t ^ 2 + u ^ 2) := by linarith only [(abs_lt.mp hδ).2]
      have hfac : 0 ≤ 2 * (n : ℝ) ^ 2 / c₀ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hlt hfac
      have hl : 2 * (n : ℝ) ^ 2 / c₀ ^ 2 * (t ^ 2 + u ^ 2 + δ) =
          2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 + δ) / c₀ ^ 2 := by ring
      have hr : 2 * (n : ℝ) ^ 2 / c₀ ^ 2 * (2 * (t ^ 2 + u ^ 2)) =
          4 * (t ^ 2 + u ^ 2) / c₀ ^ 2 * (n : ℝ) ^ 2 := by ring
      linarith only [this, hl, hr]
    have h2 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith only [hn1]
    dsimp only [C_quad]; linarith only [hMpos_R, h1, h2]
  have hMneg1_quad : (M_neg + 1 : ℝ) ≤ C_quad * (n : ℝ) ^ 2 := by
    have h1 : 2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 - δ) / c₀ ^ 2 ≤
        4 * (t ^ 2 + u ^ 2) / c₀ ^ 2 * (n : ℝ) ^ 2 := by
      have hlt : t ^ 2 + u ^ 2 - δ ≤ 2 * (t ^ 2 + u ^ 2) := by linarith only [(abs_lt.mp hδ).1]
      have hfac : 0 ≤ 2 * (n : ℝ) ^ 2 / c₀ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hlt hfac
      have hl : 2 * (n : ℝ) ^ 2 / c₀ ^ 2 * (t ^ 2 + u ^ 2 - δ) =
          2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 - δ) / c₀ ^ 2 := by ring
      have hr : 2 * (n : ℝ) ^ 2 / c₀ ^ 2 * (2 * (t ^ 2 + u ^ 2)) =
          4 * (t ^ 2 + u ^ 2) / c₀ ^ 2 * (n : ℝ) ^ 2 := by ring
      linarith only [this, hl, hr]
    have h2 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith only [hn1]
    dsimp only [C_quad]; linarith only [hMneg_R, h1, h2]
  -- Construct dimensions `qX, qY, Rpos, Rneg`
  let qX : ℕ := Fintype.card (Family m M_X)
  let qY : ℕ := strictPartDim d_Y
  let Rpos : ℕ := Fintype.card (IdxPos M_X M_pos)
  let Rneg : ℕ := Fintype.card (IdxNeg M_X M_neg)
  have hqX_pos : 0 < qX := by
    by_contra h0; push Not at h0
    have hq0 : qX = 0 := by omega
    change strictPartDim d_X ≤ M_X * qX at hpig
    rw [hq0, mul_zero] at hpig; omega
  have hqY_pos : 0 < qY := by omega
  have hRpos_eq : Rpos = (M_X + 1) ^ 3 * ∑ d : Fin (M_pos + 1), strictPartDim d.1 := by
    dsimp only [Rpos, IdxPos]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma, strictPartDim]
    ring
  have hRneg_eq : Rneg = (M_X + 1) ^ 3 * ∑ d : Fin (M_neg + 1), strictPartDim d.1 := by
    dsimp only [Rneg, IdxNeg]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma, strictPartDim]
    ring
  have hRpos_pos : 0 < Rpos := by
    rw [hRpos_eq]; exact Nat.mul_pos (by positivity) (sum_strictPartDim_pos M_pos)
  have hRneg_pos : 0 < Rneg := by
    rw [hRneg_eq]; exact Nat.mul_pos (by positivity) (sum_strictPartDim_pos M_neg)
  -- Verify the four log bounds!
  have hlog_qX : (n : ℝ) * (t - ε) ≤ Real.log (qX : ℝ) := by
    have hMX_posR : (0 : ℝ) < (M_X : ℝ) := by exact_mod_cast hMX_ge_M0.2
    have hqX_posR : (0 : ℝ) < (qX : ℝ) := by exact_mod_cast hqX_pos
    have hdX_posR : (0 : ℝ) < (strictPartDim d_X : ℝ) := by exact_mod_cast (by omega : 0 < strictPartDim d_X)
    have hleR : (strictPartDim d_X : ℝ) ≤ (M_X : ℝ) * (qX : ℝ) := by exact_mod_cast hpig
    have hlog_le : Real.log (strictPartDim d_X : ℝ) ≤ Real.log (M_X : ℝ) + Real.log (qX : ℝ) := by
      rw [← Real.log_mul (ne_of_gt hMX_posR) (ne_of_gt hqX_posR)]
      exact Real.log_le_log hdX_posR hleR
    have hlog_MX : Real.log (M_X : ℝ) ≤ (n : ℝ) * (ε / 2) := by
      have h4 := hN_log n (M_X : ℝ) hn_log hMX_posR (by linarith only [hMX1_quad])
      have hnn : 0 ≤ Real.log (M_X : ℝ) := Real.log_nonneg (by exact_mod_cast hMX_ge_M0.2)
      linarith only [h4, hnn]
    nlinarith only [hdX_log_pos, hlog_le, hlog_MX, hε1_le, hn_pos]
  have hlog_qY : (n : ℝ) * (u - ε) ≤ Real.log (qY : ℝ) := by
    dsimp only [qY]
    nlinarith only [hdY_log_pos, hε1_le, hn_pos, hε]
  have hlog_Rpos : Real.log (Rpos : ℝ) ≤ (n : ℝ) * (Real.sqrt (t ^ 2 + u ^ 2 + δ) + ε) := by
    have hRpos_R : (Rpos : ℝ) ≤
        ((M_X + 1 : ℝ) ^ 3 * (M_pos + 1 : ℝ)) * Real.exp (c₀ * Real.sqrt ((M_pos : ℝ) / 2)) := by
      rw [hRpos_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have hsum := sum_strictPartDim_le M_pos
      have hcast : ((M_pos + 1 : ℕ) : ℝ) = (M_pos : ℝ) + 1 := by push_cast; rfl
      rw [hcast] at hsum
      have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((M_X : ℝ) + 1) ^ 3)
      linarith only [h1]
    have hpos_R : (0 : ℝ) < (Rpos : ℝ) := by exact_mod_cast hRpos_pos
    have hy_pos : (0 : ℝ) < max (M_X + 1 : ℝ) (M_pos + 1 : ℝ) := by positivity
    have hy_quad : max (M_X + 1 : ℝ) (M_pos + 1 : ℝ) ≤ C_quad * (n : ℝ) ^ 2 :=
      max_le hMX1_quad hMpos1_quad
    have hpow_le : (M_X + 1 : ℝ) ^ 3 * (M_pos + 1 : ℝ) ≤
        (max (M_X + 1 : ℝ) (M_pos + 1 : ℝ)) ^ 4 := by
      have h1 : (M_X + 1 : ℝ) ≤ max (M_X + 1 : ℝ) (M_pos + 1 : ℝ) := le_max_left _ _
      have h2 : (M_pos + 1 : ℝ) ≤ max (M_X + 1 : ℝ) (M_pos + 1 : ℝ) := le_max_right _ _
      have h3 : (M_X + 1 : ℝ) ^ 3 ≤ (max (M_X + 1 : ℝ) (M_pos + 1 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      calc (M_X + 1 : ℝ) ^ 3 * (M_pos + 1 : ℝ)
          ≤ (max (M_X + 1 : ℝ) (M_pos + 1 : ℝ)) ^ 3 * max (M_X + 1 : ℝ) (M_pos + 1 : ℝ) :=
            mul_le_mul h3 h2 (by positivity) (by positivity)
        _ = (max (M_X + 1 : ℝ) (M_pos + 1 : ℝ)) ^ 4 := by ring
    have hRpos_le2 : (Rpos : ℝ) ≤
        (max (M_X + 1 : ℝ) (M_pos + 1 : ℝ)) ^ 4 * Real.exp (c₀ * Real.sqrt ((M_pos : ℝ) / 2)) :=
      le_trans hRpos_R (mul_le_mul_of_nonneg_right hpow_le (le_of_lt (Real.exp_pos _)))
    have hlog1 := Real.log_le_log hpos_R hRpos_le2
    rw [Real.log_mul (ne_of_gt (pow_pos hy_pos 4)) (ne_of_gt (Real.exp_pos _)),
      Real.log_pow, Real.log_exp] at hlog1
    have h4log := hN_log n (max (M_X + 1 : ℝ) (M_pos + 1 : ℝ)) hn_log hy_pos hy_quad
    have hsqrt_ub : c₀ * Real.sqrt ((M_pos : ℝ) / 2) ≤ (n : ℝ) * Real.sqrt (t ^ 2 + u ^ 2 + δ) := by
      have h1 : (M_pos : ℝ) / 2 ≤ ((n : ℝ) / c₀) ^ 2 * (t ^ 2 + u ^ 2 + δ) := by
        have : 2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 + δ) / c₀ ^ 2 / 2 =
            ((n : ℝ) / c₀) ^ 2 * (t ^ 2 + u ^ 2 + δ) := by ring
        linarith only [hMpos_R, this]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hc0)
      have h4 : c₀ * ((n : ℝ) / c₀ * Real.sqrt (t ^ 2 + u ^ 2 + δ)) =
          (n : ℝ) * Real.sqrt (t ^ 2 + u ^ 2 + δ) := by field_simp [ne_of_gt hc0]
      linarith only [h3, h4]
    push_cast at hlog1
    nlinarith only [hlog1, h4log, hsqrt_ub, hn_pos, hε]
  have hlog_Rneg : Real.log (Rneg : ℝ) ≤ (n : ℝ) * (Real.sqrt (t ^ 2 + u ^ 2 - δ) + ε) := by
    have hRneg_R : (Rneg : ℝ) ≤
        ((M_X + 1 : ℝ) ^ 3 * (M_neg + 1 : ℝ)) * Real.exp (c₀ * Real.sqrt ((M_neg : ℝ) / 2)) := by
      rw [hRneg_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have hsum := sum_strictPartDim_le M_neg
      have hcast : ((M_neg + 1 : ℕ) : ℝ) = (M_neg : ℝ) + 1 := by push_cast; rfl
      rw [hcast] at hsum
      have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((M_X : ℝ) + 1) ^ 3)
      linarith only [h1]
    have hpos_R : (0 : ℝ) < (Rneg : ℝ) := by exact_mod_cast hRneg_pos
    have hy_pos : (0 : ℝ) < max (M_X + 1 : ℝ) (M_neg + 1 : ℝ) := by positivity
    have hy_quad : max (M_X + 1 : ℝ) (M_neg + 1 : ℝ) ≤ C_quad * (n : ℝ) ^ 2 :=
      max_le hMX1_quad hMneg1_quad
    have hpow_le : (M_X + 1 : ℝ) ^ 3 * (M_neg + 1 : ℝ) ≤
        (max (M_X + 1 : ℝ) (M_neg + 1 : ℝ)) ^ 4 := by
      have h1 : (M_X + 1 : ℝ) ≤ max (M_X + 1 : ℝ) (M_neg + 1 : ℝ) := le_max_left _ _
      have h2 : (M_neg + 1 : ℝ) ≤ max (M_X + 1 : ℝ) (M_neg + 1 : ℝ) := le_max_right _ _
      have h3 : (M_X + 1 : ℝ) ^ 3 ≤ (max (M_X + 1 : ℝ) (M_neg + 1 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      calc (M_X + 1 : ℝ) ^ 3 * (M_neg + 1 : ℝ)
          ≤ (max (M_X + 1 : ℝ) (M_neg + 1 : ℝ)) ^ 3 * max (M_X + 1 : ℝ) (M_neg + 1 : ℝ) :=
            mul_le_mul h3 h2 (by positivity) (by positivity)
        _ = (max (M_X + 1 : ℝ) (M_neg + 1 : ℝ)) ^ 4 := by ring
    have hRneg_le2 : (Rneg : ℝ) ≤
        (max (M_X + 1 : ℝ) (M_neg + 1 : ℝ)) ^ 4 * Real.exp (c₀ * Real.sqrt ((M_neg : ℝ) / 2)) :=
      le_trans hRneg_R (mul_le_mul_of_nonneg_right hpow_le (le_of_lt (Real.exp_pos _)))
    have hlog1 := Real.log_le_log hpos_R hRneg_le2
    rw [Real.log_mul (ne_of_gt (pow_pos hy_pos 4)) (ne_of_gt (Real.exp_pos _)),
      Real.log_pow, Real.log_exp] at hlog1
    have h4log := hN_log n (max (M_X + 1 : ℝ) (M_neg + 1 : ℝ)) hn_log hy_pos hy_quad
    have hsqrt_ub : c₀ * Real.sqrt ((M_neg : ℝ) / 2) ≤ (n : ℝ) * Real.sqrt (t ^ 2 + u ^ 2 - δ) := by
      have h1 : (M_neg : ℝ) / 2 ≤ ((n : ℝ) / c₀) ^ 2 * (t ^ 2 + u ^ 2 - δ) := by
        have : 2 * (n : ℝ) ^ 2 * (t ^ 2 + u ^ 2 - δ) / c₀ ^ 2 / 2 =
            ((n : ℝ) / c₀) ^ 2 * (t ^ 2 + u ^ 2 - δ) := by ring
        linarith only [hMneg_R, this]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hc0)
      have h4 : c₀ * ((n : ℝ) / c₀ * Real.sqrt (t ^ 2 + u ^ 2 - δ)) =
          (n : ℝ) * Real.sqrt (t ^ 2 + u ^ 2 - δ) := by field_simp [ne_of_gt hc0]
      linarith only [h3, h4]
    push_cast at hlog1
    nlinarith only [hlog1, h4log, hsqrt_ub, hn_pos, hε]
  -- Obtain the coordinate factorization and transport along `Fintype.equivFin`
  obtain ⟨A, B, C, D, hfac⟩ := wire_crossing_fixed (m := m) (M_X := M_X) (M_Y := M_Y)
    (d_Y := d_Y) (M_pos := M_pos) (M_neg := M_neg) s hm1 hdY_le (le_of_eq hMpos_eq.symm)
    (le_of_eq hMneg_eq.symm)
  let eX : Family m M_X ≃ Fin qX := Fintype.equivFin (Family m M_X)
  let eY : StrictPart d_Y ≃ Fin qY := Fintype.equivFin (StrictPart d_Y)
  let eP : IdxPos M_X M_pos ≃ Fin Rpos := Fintype.equivFin (IdxPos M_X M_pos)
  let eN : IdxNeg M_X M_neg ≃ Fin Rneg := Fintype.equivFin (IdxNeg M_X M_neg)
  refine ⟨qX, qY, Rpos, Rneg, hqX_pos, hqY_pos, hRpos_pos, hRneg_pos,
    hlog_qX, hlog_qY, hlog_Rpos, hlog_Rneg,
    fun r x y => A (eP.symm r) (eX.symm x) (eY.symm y),
    fun r x y => B (eP.symm r) (eX.symm x) (eY.symm y),
    fun r x y => C (eN.symm r) (eX.symm x) (eY.symm y),
    fun r x y => D (eN.symm r) (eX.symm x) (eY.symm y), ?_⟩
  intro x₁ x₂ y₁ y₂
  rw [Equiv.sum_comp eP.symm (fun r => A r (eX.symm x₁) (eY.symm y₁) * B r (eX.symm x₂) (eY.symm y₂)),
    Equiv.sum_comp eN.symm (fun r => C r (eX.symm x₁) (eY.symm y₂) * D r (eX.symm x₂) (eY.symm y₁)),
    hfac (eX.symm x₁) (eX.symm x₂) (eY.symm y₁) (eY.symm y₂)]
  simp [eX.symm.injective.eq_iff, eY.symm.injective.eq_iff]

end SimpleOmega94.WireCrossing

end

theorem solution (t u δ ε : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hδ : |δ| < t ^ 2 + u ^ 2) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (qX qY Rpos Rneg : ℕ),
        0 < qX ∧ 0 < qY ∧ 0 < Rpos ∧ 0 < Rneg ∧
        (n : ℝ) * (t - ε) ≤ Real.log (qX : ℝ) ∧
        (n : ℝ) * (u - ε) ≤ Real.log (qY : ℝ) ∧
        Real.log (Rpos : ℝ) ≤ (n : ℝ) * (Real.sqrt (t ^ 2 + u ^ 2 + δ) + ε) ∧
        Real.log (Rneg : ℝ) ≤ (n : ℝ) * (Real.sqrt (t ^ 2 + u ^ 2 - δ) + ε) ∧
        ∃ (A B : Fin Rpos → Fin qX → Fin qY → ℤ)
          (C D : Fin Rneg → Fin qX → Fin qY → ℤ),
          ∀ (x₁ x₂ : Fin qX) (y₁ y₂ : Fin qY),
            (∑ r : Fin Rpos, A r x₁ y₁ * B r x₂ y₂) +
            (∑ r : Fin Rneg, C r x₁ y₂ * D r x₂ y₁) =
            if x₁ = x₂ ∧ y₁ = y₂ then 1 else 0 := by
  obtain ⟨N₀, hN⟩ := SimpleOmega94.WireCrossing.wire_crossing_proof t u δ ε ht hu hδ hε
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨qX, qY, Rpos, Rneg, h1, h2, h3, h4, h5, h6, h7, h8, A, B, C, D, hEq⟩ := hN n hn
  refine ⟨qX, qY, Rpos, Rneg, h1, h2, h3, h4, h5, h6, h7, h8, A, B, C, D, fun x₁ x₂ y₁ y₂ => ?_⟩
  exact (hEq x₁ x₂ y₁ y₂).trans (by by_cases h : x₁ = x₂ ∧ y₁ = y₂ <;> simp [h])
