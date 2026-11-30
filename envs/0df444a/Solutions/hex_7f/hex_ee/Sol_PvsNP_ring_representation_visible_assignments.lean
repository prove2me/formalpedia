-- Prove2me | solution 1 for PvsNP.ring_representation_visible_assignments
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T10:02:00.132141+00:00
-- url     : https://prove2.me/submissions/ae6744f3-e171-473e-850d-88e63ff44f9e

import Mathlib

set_option autoImplicit false

namespace ArithmeticVisibleProof

/-- Orthogonal nonzero idempotents encode different subsets as distinct
ring elements. Consequently \(r\) such idempotents need \(2^r\) states. -/
theorem orthogonal_idempotents_require_states {Index R : Type}
    [Fintype Index] [DecidableEq Index] [Fintype R] [CommRing R]
    (e : Index → R) (nonzero : ∀ i, e i ≠ 0)
    (idem : ∀ i, e i * e i = e i)
    (orthogonal : ∀ {i j}, i ≠ j → e i * e j = 0) :
    2 ^ Fintype.card Index ≤ Fintype.card R := by
  let encode := fun a : Index → Bool => ∑ i, if a i then e i else 0
  have isolate (a : Index → Bool) (i : Index) :
      e i * encode a = if a i then e i else 0 := by
    dsimp [encode]
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · cases a i <;> simp [idem]
    · intro j _ hij
      cases a j <;> simp [orthogonal (Ne.symm hij)]
    · simp
  have inj : Function.Injective encode := by
    intro a b equal
    funext i
    have same := congrArg (e i * ·) equal
    rw [isolate, isolate] at same
    cases ha : a i <;> cases hb : b i
    · rfl
    · exact False.elim (nonzero i (by simpa [ha, hb] using same.symm))
    · exact False.elim (nonzero i (by simpa [ha, hb] using same))
    · rfl
  have bound := Fintype.card_le_of_injective encode inj
  simpa using bound

/-- Ring evaluation of the usual product formula indicating a single
Boolean assignment. -/
def booleanRingIndicator {Coord R : Type} [Fintype Coord] [CommRing R]
    (value : Coord → R) (assignment : Coord → Bool) : R :=
  ∏ i, if assignment i then value i else 1 - value i

private theorem boolean_ring_indicator_idem {Coord R : Type} [Fintype Coord] [CommRing R]
    (value : Coord → R) (idem : ∀ i, value i * value i = value i)
    (assignment : Coord → Bool) :
    booleanRingIndicator value assignment * booleanRingIndicator value assignment =
      booleanRingIndicator value assignment := by
  simp only [booleanRingIndicator, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : assignment i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sub_mul, mul_sub, one_mul, mul_sub, mul_one, idem]
    simp
  · simpa [h] using idem i

private theorem boolean_ring_indicator_orthogonal {Coord R : Type}
    [Fintype Coord] [CommRing R] (value : Coord → R)
    (idem : ∀ i, value i * value i = value i)
    {a b : Coord → Bool} (different : a ≠ b) :
    booleanRingIndicator value a * booleanRingIndicator value b = 0 := by
  classical
  have unequal : ∃ i, a i ≠ b i := by
    by_contra! same
    exact different (funext same)
  rcases unequal with ⟨i, bad⟩
  simp only [booleanRingIndicator, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have zero : value i * (1 - value i) = 0 := by rw [mul_sub, mul_one, idem, sub_self]
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at bad ⊢
  · rwa [mul_comm]
  · exact zero

/-- The number of singleton assignments with nonzero arithmetic encoding
is logarithmically bounded by the number of available ring states. -/
theorem ring_singleton_capacity {Coord R : Type} [Fintype Coord] [DecidableEq Coord]
    [Fintype R] [DecidableEq R] [CommRing R]
    (value : Coord → R) (idem : ∀ i, value i * value i = value i) :
    2 ^ (Finset.univ.filter fun a : Coord → Bool => booleanRingIndicator value a ≠ 0).card ≤
      Fintype.card R := by
  let live := Finset.univ.filter fun a : Coord → Bool => booleanRingIndicator value a ≠ 0
  have capacity := orthogonal_idempotents_require_states
    (fun a : live => booleanRingIndicator value a.val)
    (fun a => (Finset.mem_filter.mp a.prop).2)
    (fun a => boolean_ring_indicator_idem value idem a.val)
    (fun {a b} different =>
      boolean_ring_indicator_orthogonal value idem (fun same => different (Subtype.ext same)))
  simpa only [Fintype.card_coe] using capacity

section Semantics

variable {Coord R : Type} [Fintype Coord] [CommRing R]

/-- Summing the singleton encodings gives the unit of the ambient ring. -/
theorem boolean_ring_indicator_partition [DecidableEq Coord] (value : Coord → R) :
    (∑ a : Coord → Bool, booleanRingIndicator value a) = 1 := by
  unfold booleanRingIndicator
  rw [← Fintype.prod_sum (κ := fun _ : Coord => Bool)
    (fun i b => if b then value i else 1 - value i)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp

/-- Multiplying by a singleton indicator decodes a represented Boolean
function at that singleton whenever its indicator is nonzero. -/
def RingRepresents (value : Coord → R) (f : (Coord → Bool) → Bool) (code : R) : Prop :=
  ∀ a, booleanRingIndicator value a * code = if f a then booleanRingIndicator value a else 0

theorem ringRepresents_false (value : Coord → R) :
    RingRepresents value (fun _ => false) 0 := fun _ => mul_zero _

theorem ringRepresents_true (value : Coord → R) :
    RingRepresents value (fun _ => true) 1 := fun _ => mul_one _

theorem ringRepresents_input (value : Coord → R) (idem : ∀ i, value i * value i = value i)
    (i : Coord) : RingRepresents value (fun a => a i) (value i) := by
  classical
  intro a
  let factors (j : Coord) := if a j then value j else 1 - value j
  have split : factors i * (∏ j ∈ (Finset.univ : Finset Coord).erase i, factors j) =
      booleanRingIndicator value a := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  rw [← split]
  cases bit : a i
  · simp only [factors, bit, Bool.false_eq_true, if_false]
    rw [mul_right_comm, sub_mul, one_mul, idem, sub_self, zero_mul]
  · simp only [factors, bit, if_true]
    rw [mul_right_comm, idem]

theorem RingRepresents.and {value : Coord → R} {f g : (Coord → Bool) → Bool} {x y : R}
    (first : RingRepresents value f x) (second : RingRepresents value g y) :
    RingRepresents value (fun a => f a && g a) (x*y) := by
  intro a
  rw [← mul_assoc, first a]
  cases h : f a <;> cases j : g a <;> simp [h, j, second a]

theorem RingRepresents.not {value : Coord → R} {f : (Coord → Bool) → Bool} {x : R}
    (rep : RingRepresents value f x) :
    RingRepresents value (fun a => !(f a)) (1-x) := by
  intro a
  rw [mul_sub, mul_one, rep a]
  cases h : f a <;> simp [h]

theorem RingRepresents.or {value : Coord → R} {f g : (Coord → Bool) → Bool} {x y : R}
    (first : RingRepresents value f x) (second : RingRepresents value g y) :
    RingRepresents value (fun a => f a || g a) (x+y-x*y) := by
  intro a
  rw [mul_sub, mul_add, ← mul_assoc, first a, second a]
  cases h : f a <;> cases j : g a <;> simp [h, j, second a]

/-- Every Boolean function has its coefficientwise representation in the
singleton indicators for an idempotent input tuple. -/
theorem exists_ring_representation (value : Coord → R)
    (idem : ∀ i, value i * value i = value i) (f : (Coord → Bool) → Bool) :
    ∃ code, RingRepresents value f code := by
  classical
  refine ⟨∑ a : Coord → Bool, if f a then booleanRingIndicator value a else 0, fun a => ?_⟩
  rw [Finset.mul_sum, Finset.sum_eq_single a]
  · cases f a <;> simp [boolean_ring_indicator_idem value idem a]
  · intro b _ different
    cases f b <;> simp [boolean_ring_indicator_orthogonal value idem different.symm]
  · simp

/-- Exact arithmetic comparison of Boolean functions sees precisely the
ordinary assignments with nonzero singleton indicators. -/
theorem ring_representation_eq_iff {value : Coord → R} {f g : (Coord → Bool) → Bool} {x y : R}
    (first : RingRepresents value f x) (second : RingRepresents value g y) :
    x = y ↔ ∀ a, booleanRingIndicator value a ≠ 0 → f a = g a := by
  classical
  constructor
  · intro eq a nonzero
    have same := congrArg (booleanRingIndicator value a * ·) eq
    rw [first a, second a] at same
    cases h : f a <;> cases j : g a
    · rfl
    · exact (nonzero (by simpa [h, j] using same.symm)).elim
    · exact (nonzero (by simpa [h, j] using same)).elim
    · rfl
  · intro agrees
    calc
      x = (∑ a : Coord → Bool, booleanRingIndicator value a) * x := by
        rw [boolean_ring_indicator_partition, one_mul]
      _ = (∑ a : Coord → Bool, booleanRingIndicator value a) * y := by
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [first a, second a]
        by_cases zero : booleanRingIndicator value a = 0
        · simp [zero]
        · rw [agrees a zero]
      _ = y := by rw [boolean_ring_indicator_partition, one_mul]

/-- A finite ring state used for semantics-preserving Boolean evaluation
can distinguish only a bounded set of ordinary input assignments. -/
theorem ring_representation_visible_assignments [DecidableEq Coord] [Fintype R] [DecidableEq R]
    (value : Coord → R) (idem : ∀ i, value i * value i = value i) :
    ∃ visible : Finset (Coord → Bool), 2 ^ visible.card ≤ Fintype.card R ∧
      ∀ (f g : (Coord → Bool) → Bool) (x y : R),
        RingRepresents value f x → RingRepresents value g y →
        (x = y ↔ ∀ a ∈ visible, f a = g a) := by
  refine ⟨Finset.univ.filter fun a => booleanRingIndicator value a ≠ 0,
    ring_singleton_capacity value idem, ?_⟩
  intro f g x y first second
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    ring_representation_eq_iff first second

end Semantics

end ArithmeticVisibleProof

theorem solution {Coord R : Type} [Fintype Coord] [CommRing R] [DecidableEq Coord] [Fintype R] [DecidableEq R]
    (value : Coord → R) (idem : ∀ i, value i * value i = value i) :
    ∃ visible : Finset (Coord → Bool), 2 ^ visible.card ≤ Fintype.card R ∧
      ∀ (f g : (Coord → Bool) → Bool) (x y : R),
        (∀ a : Coord → Bool, (∏ i, if a i then value i else 1 - value i) * x =
          if f a then (∏ i, if a i then value i else 1 - value i) else 0) →
        (∀ a : Coord → Bool, (∏ i, if a i then value i else 1 - value i) * y =
          if g a then (∏ i, if a i then value i else 1 - value i) else 0) →
        (x = y ↔ ∀ a ∈ visible, f a = g a) := by
  exact ArithmeticVisibleProof.ring_representation_visible_assignments value idem
