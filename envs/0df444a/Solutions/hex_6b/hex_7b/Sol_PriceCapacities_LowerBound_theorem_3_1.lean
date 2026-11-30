-- Prove2me | solution 1 for PriceCapacities.LowerBound.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:37:20.992302+00:00
-- url     : https://prove2.me/submissions/1f3a0bdb-a419-48fa-baa8-d1ca5112cd5f

import Definitions.hex_3b.hex_a3.Def_PriceCapacities_LowerBound_WeightedSubsetModel
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
section
noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u

namespace WeightedPointSet

variable {X : Type u}

@[simp] theorem mem_support (P : WeightedPointSet X) (x : X) :
    x ∈ P.support ↔ 0 < P.weight x := by
  simp only [support, Finsupp.mem_support_iff]
  exact ⟨fun hx => lt_of_le_of_ne (P.nonneg x) (Ne.symm hx), ne_of_gt⟩

@[simp] theorem weight_eq_zero (P : WeightedPointSet X) (x : X) :
    P.weight x = 0 ↔ x ∉ P.support := by
  simp only [support, Finsupp.notMem_support_iff]

@[simp] theorem mass_eq_sum (P : WeightedPointSet X) :
    P.mass = ∑ x ∈ P.support, P.weight x := by
  simp [mass, sum]

theorem sum_nonneg (P : WeightedPointSet X) {f : X → ℝ}
    (hf : ∀ x ∈ P.support, 0 ≤ f x) : 0 ≤ P.sum f := by
  exact Finset.sum_nonneg fun x hx => mul_nonneg (P.nonneg x) (hf x hx)

theorem mass_nonneg (P : WeightedPointSet X) : 0 ≤ P.mass :=
  P.sum_nonneg (by intros; norm_num)

theorem weight_le_mass (P : WeightedPointSet X) (x : X) :
    P.weight x ≤ P.mass := by
  classical
  by_cases hx : x ∈ P.support
  · rw [mass_eq_sum]
    exact Finset.single_le_sum (fun y _ => P.nonneg y) hx
  · rw [(P.weight_eq_zero x).2 hx]
    exact P.mass_nonneg

theorem weight_zero_of_mass_zero (P : WeightedPointSet X) (h : P.mass = 0) (x : X) :
    P.weight x = 0 := by
  have := P.weight_le_mass x
  have := P.nonneg x
  linarith

@[simp] theorem ofFinset_weight (s : Finset X) (x : X) :
    (ofFinset s).weight x = if x ∈ s then 1 else 0 := rfl

@[simp] theorem ofFinset_support (s : Finset X) : (ofFinset s).support = s := by
  classical
  ext x
  simp only [mem_support, ofFinset_weight]
  split_ifs <;> simp_all

theorem ofFinset_sum (s : Finset X) (f : X → ℝ) :
    (ofFinset s).sum f = ∑ x ∈ s, f x := by
  classical
  simp [sum, ofFinset_weight]

end WeightedPointSet

def dot {I : Type*} [Fintype I] (x y : I → ℝ) : ℝ := ∑ i, x i * y i

def normSq {I : Type*} [Fintype I] (x : I → ℝ) : ℝ := dot x x

theorem squaredDistance_nonneg {I : Type*} [Fintype I] (x y : I → ℝ) :
    0 ≤ squaredDistance x y := Finset.sum_nonneg (by intros; exact sq_nonneg _)

end CapacitatedCoresets
end
end

section
noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u}

namespace Assignment

variable {P : WeightedPointSet X} {k : ℕ} {h : Fin k → ℝ}

theorem cost_nonneg (a : Assignment P h) {c : X → Fin k → ℝ}
    (hc : ∀ x i, 0 ≤ c x i) : 0 ≤ a.cost c := by
  exact Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (a.nonneg x i) (hc x i)

theorem loads_feasible (a : Assignment P h) : FeasibleLoad P.mass h := by
  constructor
  · intro i
    rw [← a.col_sum i]
    exact Finset.sum_nonneg fun x _ => a.nonneg x i
  · simp_rw [← a.col_sum]
    rw [Finset.sum_comm]
    simp_rw [a.row_sum]
    simp [WeightedPointSet.mass_eq_sum, Finset.sum_attach]

end Assignment

theorem assignment_exists (P : WeightedPointSet X) {k : ℕ} {h : Fin k → ℝ}
    (hh : FeasibleLoad P.mass h) : Nonempty (Assignment P h) := by
  classical
  by_cases hn : P.mass = 0
  · have hw (x : P.support) : P.weight x = 0 := P.weight_zero_of_mass_zero hn x
    have hhz (i : Fin k) : h i = 0 := by
      have hle : h i ≤ ∑ j, h j :=
        Finset.single_le_sum (fun j _ => hh.1 j) (Finset.mem_univ i)
      rw [hh.2, hn] at hle
      exact le_antisymm hle (hh.1 i)
    exact ⟨{
      entry := fun _ _ => 0
      nonneg := by intros; exact le_rfl
      row_sum := by intro x; simp [hw x]
      col_sum := by intro i; simp [hhz i] }⟩
  · have hnpos : 0 < P.mass := lt_of_le_of_ne P.mass_nonneg (Ne.symm hn)
    refine ⟨{
      entry := fun x i => P.weight x * h i / P.mass
      nonneg := fun x i => div_nonneg (mul_nonneg (P.nonneg x) (hh.1 i)) P.mass_nonneg
      row_sum := ?_
      col_sum := ?_ }⟩
    · intro x
      rw [← Finset.sum_div, ← Finset.mul_sum, hh.2]
      exact mul_div_cancel_right₀ _ hn
    · intro i
      rw [← Finset.sum_div, ← Finset.sum_mul]
      have hmass : (∑ x : P.support, P.weight x) = P.mass := by
        simp [WeightedPointSet.mass_eq_sum, Finset.sum_attach]
      rw [hmass]
      exact mul_div_cancel_left₀ _ hn

theorem transportCost_le_assignment (P : WeightedPointSet X) {k : ℕ}
    {h : Fin k → ℝ} {c : X → Fin k → ℝ} (hc : ∀ x i, 0 ≤ c x i)
    (a : Assignment P h) : transportCost P c h ≤ a.cost c := by
  apply csInf_le
  · exact ⟨0, by rintro r ⟨b, rfl⟩; exact b.cost_nonneg hc⟩
  · exact ⟨a, rfl⟩

theorem le_transportCost (P : WeightedPointSet X) {k : ℕ}
    {h : Fin k → ℝ} (hh : FeasibleLoad P.mass h) (c : X → Fin k → ℝ)
    {r : ℝ} (hr : ∀ a : Assignment P h, r ≤ a.cost c) :
    r ≤ transportCost P c h := by
  letI := assignment_exists P hh
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨a, rfl⟩
  exact hr a

theorem euclideanCost_nonneg {d k : ℕ} (z : ℝ) (C : Fin k → Euclidean d)
    (x : Euclidean d) (i : Fin k) : 0 ≤ euclideanCost z C x i :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

end CapacitatedCoresets
end
end

section
noncomputable section

namespace CapacitatedCoresets

def baselineRate (k : ℕ) (ε : ℝ) : ℝ := (k : ℝ) * ε ^ (-2 : ℝ)

def Theorem3_1Statement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    SubsetCapacitatedHardInstance k ε (c * warmupRate k ε)

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

structure EuclideanEmbedding (r d : ℕ) where
  toFun : Euclidean r → Euclidean d
  map_add : ∀ v w, toFun (v + w) = toFun v + toFun w
  map_smul : ∀ (a : ℝ) v, toFun (a • v) = a • toFun v
  normSq_map : ∀ v, normSq (toFun v) = normSq v

instance {r d : ℕ} : CoeFun (EuclideanEmbedding r d)
    (fun _ => Euclidean r → Euclidean d) := ⟨EuclideanEmbedding.toFun⟩

variable {I : Type*} [Fintype I]

theorem squaredDistance_eq (x y : I → ℝ) :
    squaredDistance x y = normSq x + normSq y - 2 * dot x y := by
  unfold squaredDistance normSq dot
  calc
    ∑ i, (x i - y i) ^ 2 = ∑ i, (x i * x i + y i * y i - 2 * (x i * y i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {V : Type*} [Fintype V]

variable {R B : Type*} [Fintype R] [Fintype B]

def warmPoint (t : ℝ) (i : R) (j : B) : R ⊕ B → ℝ
  | .inl r => if r = i then 1 else 0
  | .inr b => if b = j then t else 0

def warmCenter (t : ℝ) (i : R) (σ : B → ℝ) : R ⊕ B → ℝ
  | .inl r => if r = i then 3 * t else 0
  | .inr b => σ b

theorem warmPoint_normSq (t : ℝ) (i : R) (j : B) :
    normSq (warmPoint t i j) = 1 + t ^ 2 := by
  simp [normSq, dot, warmPoint, Fintype.sum_sum_type, ite_mul, mul_ite, pow_two]

theorem warmCenter_normSq (t : ℝ) (i : R) (σ : B → ℝ)
    (hσ : ∀ b, σ b ^ 2 = 1) :
    normSq (warmCenter t i σ) = 9 * t ^ 2 + Fintype.card B := by
  have hσ' (b : B) : σ b * σ b = 1 := by simpa [pow_two] using hσ b
  simp [normSq, dot, warmCenter, Fintype.sum_sum_type, ite_mul, mul_ite, hσ']
  <;> ring

theorem warmPoint_dot_center (t : ℝ) (i r : R) (j : B) (σ : B → ℝ) :
    dot (warmPoint t i j) (warmCenter t r σ) =
      (if i = r then 3 * t else 0) + t * σ j := by
  simp [dot, warmPoint, warmCenter, Fintype.sum_sum_type, ite_mul, mul_ite, eq_comm]

theorem warm_squared_distance (t : ℝ) (i r : R) (j : B) (σ : B → ℝ)
    (hσ : ∀ b, σ b ^ 2 = 1) :
    squaredDistance (warmPoint t i j) (warmCenter t r σ) =
      10 * t ^ 2 + Fintype.card B + 1 -
        2 * ((if i = r then 3 * t else 0) + t * σ j) := by
  rw [squaredDistance_eq, warmPoint_normSq, warmCenter_normSq _ _ _ hσ,
    warmPoint_dot_center]
  ring

theorem warm_omitted_distance (t : ℝ) (i : R) (j : B) (σ : B → ℝ)
    (hσ : ∀ b, σ b ^ 2 = 1) (hj : σ j = 1) :
    squaredDistance (warmPoint t i j) (warmCenter t i σ) =
      10 * t ^ 2 + Fintype.card B + 1 - 8 * t := by
  rw [warm_squared_distance _ _ _ _ _ hσ]
  simp [hj]
  <;> ring

theorem warm_retained_distance (t : ℝ) (i : R) (j : B) (σ : B → ℝ)
    (hσ : ∀ b, σ b ^ 2 = 1) (hj : σ j = -1) :
    squaredDistance (warmPoint t i j) (warmCenter t i σ) =
      10 * t ^ 2 + Fintype.card B + 1 - 4 * t := by
  rw [warm_squared_distance _ _ _ _ _ hσ]
  simp [hj]
  <;> ring

theorem warm_other_row_distance (t : ℝ) (i r : R) (j : B) (σ : B → ℝ)
    (hσ : ∀ b, σ b ^ 2 = 1) (hir : i ≠ r) :
    squaredDistance (warmPoint t i j) (warmCenter t r σ) =
      10 * t ^ 2 + Fintype.card B + 1 - 2 * t * σ j := by
  rw [warm_squared_distance _ _ _ _ _ hσ]
  simp [hir]
  <;> ring

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {k : ℕ}

def inducedLoads (P : WeightedPointSet X) (choose : X → Fin k) : Fin k → ℝ :=
  fun i => ∑ x : P.support, if choose x = i then P.weight x else 0

def deterministicAssignment (P : WeightedPointSet X) (choose : X → Fin k) :
    Assignment P (inducedLoads P choose) where
  entry := fun x i => if choose x = i then P.weight x else 0
  nonneg := by
    intro x i
    split_ifs
    · exact P.nonneg x
    · exact le_rfl
  row_sum := by intro x; simp
  col_sum := by intro i; rfl

theorem deterministicAssignment_cost (P : WeightedPointSet X) (choose : X → Fin k)
    (c : X → Fin k → ℝ) :
    (deterministicAssignment P choose).cost c = P.sum (fun x => c x (choose x)) := by
  unfold Assignment.cost
  calc
    (∑ x : P.support, ∑ i, (deterministicAssignment P choose).entry x i * c x i) =
        ∑ x : P.support, P.weight x * c x (choose x) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [deterministicAssignment, ite_mul]
    _ = _ := Finset.sum_coe_sort P.support (fun x => P.weight x * c x (choose x))

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u v

namespace WeightedPointSet

variable {X : Type u} {I : Type v} [Fintype I]

def indexedSites (p : I → X) : Finset X := Finset.univ.image p

@[simp] theorem mem_indexedSites (p : I → X) (x : X) :
    x ∈ indexedSites p ↔ ∃ i, p i = x := by simp [indexedSites]

def retainedIndices (Q : WeightedPointSet X) (p : I → X) : Finset I :=
  Finset.univ.filter (fun i => p i ∈ Q.support)

@[simp] theorem mem_retainedIndices (Q : WeightedPointSet X) (p : I → X) (i : I) :
    i ∈ Q.retainedIndices p ↔ p i ∈ Q.support := by simp [retainedIndices]

theorem retainedIndices_image (Q : WeightedPointSet X) (p : I → X)
    (h : Q.support ⊆ indexedSites p) :
    (Q.retainedIndices p).image p = Q.support := by
  ext x
  constructor
  · rintro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (Q.mem_retainedIndices p i).mp hi
  · intro hx
    obtain ⟨i, rfl⟩ := (mem_indexedSites p x).mp (h hx)
    exact Finset.mem_image.mpr ⟨i, (Q.mem_retainedIndices p i).mpr hx, rfl⟩

theorem retainedIndices_card (Q : WeightedPointSet X) (p : I → X)
    (hp : Function.Injective p) (h : Q.support ⊆ indexedSites p) :
    (Q.retainedIndices p).card = Q.supportSize := by
  rw [supportSize, ← Q.retainedIndices_image p h,
    Finset.card_image_of_injective _ hp]

theorem ofIndexed_sum (p : I → X) (hp : Function.Injective p) (f : X → ℝ) :
    (ofFinset (indexedSites p)).sum f = ∑ i, f (p i) := by
  rw [ofFinset_sum, indexedSites]
  exact Finset.sum_image (fun i _ j _ hij => hp hij)

end WeightedPointSet

variable {I : Type u} [Fintype I]

def toCoordinates (x : I → ℝ) : Euclidean (Fintype.card I) :=
  fun i => x ((Fintype.equivFin I).symm i)

theorem toCoordinates_injective : Function.Injective (@toCoordinates I _) := by
  intro x y h
  funext i
  have hi := congrFun h ((Fintype.equivFin I) i)
  simpa [toCoordinates] using hi

@[simp] theorem squaredDistance_toCoordinates (x y : I → ℝ) :
    squaredDistance (toCoordinates x) (toCoordinates y) = squaredDistance x y := by
  exact (Fintype.equivFin I).symm.sum_comp (fun i => (x i - y i) ^ 2)

theorem euclideanCost_two_coordinates {m : ℕ} (C : Fin m → I → ℝ)
    (x : I → ℝ) (i : Fin m) :
    euclideanCost 2 (fun j => toCoordinates (C j)) (toCoordinates x) i =
      squaredDistance x (C i) := by
  unfold euclideanCost euclideanDistance
  rw [Real.rpow_two, Real.sq_sqrt (squaredDistance_nonneg _ _),
    squaredDistance_toCoordinates]

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {k : ℕ}

theorem Assignment.column_lower_bound {P : WeightedPointSet X} {h : Fin k → ℝ}
    (a : Assignment P h) (c : X → Fin k → ℝ) (lower : Fin k → ℝ)
    (hlower : ∀ x : P.support, ∀ i, lower i ≤ c x i) :
    (∑ i, h i * lower i) ≤ a.cost c := by
  calc
    (∑ i, h i * lower i) = ∑ i, ∑ x : P.support, a.entry x i * lower i := by
      simp_rw [← a.col_sum, Finset.sum_mul]
    _ = ∑ x : P.support, ∑ i, a.entry x i * lower i := Finset.sum_comm
    _ ≤ a.cost c := by
      apply Finset.sum_le_sum
      intro x hx
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hlower x i) (a.nonneg x i)

theorem transportCost_column_lower_bound (P : WeightedPointSet X)
    (c : X → Fin k → ℝ) (h lower : Fin k → ℝ) (hh : FeasibleLoad P.mass h)
    (hlower : ∀ x : P.support, ∀ i, lower i ≤ c x i) :
    (∑ i, h i * lower i) ≤ transportCost P c h :=
  le_transportCost P hh c (fun a => a.column_lower_bound c lower hlower)

theorem warmup_numerical_gap (ε t S H A : ℝ)
    (hε : 0 ≤ ε) (ht : 0 < t) (hS : 0 < S)
    (hεt : ε * t ≤ 1 / 100) (hH : S / 2 ≤ H) (hA : A ≤ 13 * S * t ^ 2) :
    ε * A < 4 * t * H := by
  have h₁ := mul_le_mul_of_nonneg_left hA hε
  have h₂ := mul_le_mul_of_nonneg_right hεt (show 0 ≤ 13 * S * t by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hH (show 0 ≤ 4 * t by positivity)
  have hp : 0 < S * t := mul_pos hS ht
  nlinarith

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u v w

theorem finite_squared_exact_load_test
    {V : Type u} {I : Type v} {J : Type w}
    [Fintype V] [Fintype I] [Fintype J] [Nonempty J]
    (p : I → V → ℝ) (hp : Function.Injective p)
    (Q : WeightedPointSet (Euclidean (Fintype.card V))) {k : ℕ} {ε : ℝ}
    (hsub : Q.support ⊆ WeightedPointSet.indexedSites (fun i => toCoordinates (p i)))
    (hcore : IsCapacitatedCoreset
      (WeightedPointSet.ofFinset (WeightedPointSet.indexedSites
        (fun i => toCoordinates (p i)))) Q k 2 ε)
    (hJ : Fintype.card J ≤ k) (hε : 0 ≤ ε)
    (C : J → V → ℝ) (choose : I → J) (lower : J → ℝ)
    (hlower : ∀ i, toCoordinates (p i) ∈ Q.support →
      ∀ j, lower j ≤ squaredDistance (p i) (C j)) :
    (∑ i, lower (choose i)) ≤
      (1 + ε) * (∑ i, squaredDistance (p i) (C (choose i))) := by
  classical
  let p' : I → Euclidean (Fintype.card V) := fun i => toCoordinates (p i)
  have hp' : Function.Injective p' := toCoordinates_injective.comp hp
  let P := WeightedPointSet.ofFinset (WeightedPointSet.indexedSites p')
  let e := Fintype.equivFin J
  let C' : Fin (Fintype.card J) → Euclidean (Fintype.card V) :=
    fun j => toCoordinates (C (e.symm j))
  let choose' : Euclidean (Fintype.card V) → Fin (Fintype.card J) :=
    Function.extend p' (fun i => e (choose i)) (fun _ => e (Classical.choice inferInstance))
  have hchoose (i : I) : choose' (p' i) = e (choose i) :=
    hp'.extend_apply _ _ i
  let h := inducedLoads P choose'
  let a := deterministicAssignment P choose'
  have hhP : FeasibleLoad P.mass h := a.loads_feasible
  have hhQ : FeasibleLoad Q.mass h := by rw [hcore.1]; exact hhP
  have hA : a.cost (euclideanCost 2 C') =
      ∑ i, squaredDistance (p i) (C (choose i)) := by
    rw [deterministicAssignment_cost, WeightedPointSet.ofIndexed_sum p' hp']
    apply Finset.sum_congr rfl
    intro i hi
    rw [hchoose]
    simpa only [C', e.symm_apply_apply] using
      euclideanCost_two_coordinates (fun j => C (e.symm j)) (p i) (e (choose i))
  have hL : (∑ j, h j * lower (e.symm j)) = ∑ i, lower (choose i) := by
    calc
      (∑ j, h j * lower (e.symm j)) =
          a.cost (fun _ j => lower (e.symm j)) := by
        unfold Assignment.cost
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        change h j * lower (e.symm j) =
          ∑ x : P.support, a.entry x j * lower (e.symm j)
        rw [← Finset.sum_mul, a.col_sum]
      _ = P.sum (fun x => lower (e.symm (choose' x))) :=
        deterministicAssignment_cost P choose' _
      _ = ∑ i, lower (choose i) := by
        rw [WeightedPointSet.ofIndexed_sum p' hp']
        simp only [hchoose, e.symm_apply_apply]
  have hQL : (∑ i, lower (choose i)) ≤ capacitatedCost Q 2 C' h := by
    rw [← hL]
    apply transportCost_column_lower_bound Q _ _ _ hhQ
    intro x j
    obtain ⟨i, hi⟩ := (WeightedPointSet.mem_indexedSites p' x).mp (hsub x.property)
    have hxi : p' i ∈ Q.support := hi ▸ x.property
    have hl := hlower i hxi (e.symm j)
    have heq : euclideanCost 2 C' (p' i) j =
        squaredDistance (p i) (C (e.symm j)) :=
      euclideanCost_two_coordinates (fun j => C (e.symm j)) (p i) j
    calc
      lower (e.symm j) ≤ squaredDistance (p i) (C (e.symm j)) := hl
      _ = euclideanCost 2 C' x j := by rw [← hi]; exact heq.symm
  have hPA : capacitatedCost P 2 C' h ≤
      ∑ i, squaredDistance (p i) (C (choose i)) :=
    (transportCost_le_assignment P (euclideanCost_nonneg 2 C') a).trans_eq hA
  have hquery := hcore.2 (Fintype.card J) (Fintype.card_pos) hJ C' h hhP
  have hupper := (abs_le.mp hquery).2
  have hmul := mul_le_mul_of_nonneg_left hPA (show 0 ≤ 1 + ε by linarith)
  linarith

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {I : Type u}

theorem exists_top_subset (s : Finset I) (f : I → ℝ) (q : ℕ) (hq : q ≤ s.card) :
    ∃ t ⊆ s, t.card = q ∧
      ∀ i ∈ t, ∀ j ∈ s, j ∉ t → f j ≤ f i := by
  classical
  induction q generalizing s with
  | zero => exact ⟨∅, Finset.empty_subset s, rfl, by simp⟩
  | succ q ih =>
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image f hs
    have hq' : q ≤ (s.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨t, hts, ht, htop⟩ := ih (s.erase a) hq'
    have hat : a ∉ t := fun h => (Finset.mem_erase.mp (hts h)).1 rfl
    refine ⟨insert a t, Finset.insert_subset ha (hts.trans (Finset.erase_subset _ _)),
      by simp [hat, ht], ?_⟩
    intro i hi j hj hjt
    obtain rfl | hi := Finset.mem_insert.mp hi
    · exact hmax j hj
    · exact htop i hi j (Finset.mem_erase.mpr
        ⟨by intro h; exact hjt (Finset.mem_insert.mpr (Or.inl h)), hj⟩)
        (fun h => hjt (Finset.mem_insert_of_mem h))

theorem exists_large_sum_subset (s : Finset I) (f : I → ℝ) (q : ℕ)
    (hq : q ≤ s.card) :
    ∃ t ⊆ s, t.card = q ∧
      (q : ℝ) * (∑ i ∈ s, f i) ≤ (s.card : ℝ) * (∑ i ∈ t, f i) := by
  classical
  obtain ⟨t, hts, ht, htop⟩ := exists_top_subset s f q hq
  refine ⟨t, hts, ht, ?_⟩
  have hpair : (∑ i ∈ t, ∑ j ∈ s \ t, f j) ≤
      ∑ i ∈ t, ∑ j ∈ s \ t, f i := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact htop i hi j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
  have hsum : (∑ i ∈ t, f i) + (∑ i ∈ s \ t, f i) = ∑ i ∈ s, f i :=
    by simpa only [add_comm] using (Finset.sum_sdiff (f := f) hts)
  have hcard : t.card + (s \ t).card = s.card := by
    simpa [add_comm] using Finset.card_sdiff_add_card_eq_card hts
  have hcard' : (t.card : ℝ) + ((s \ t).card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast hcard
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hpair
  rw [ht] at hpair hcard'
  rw [← hsum, ← hcard']
  nlinarith

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {R B : Type*} [Fintype R] [Fintype B]

theorem warmPoint_injective {t : ℝ} (ht : t ≠ 0) :
    Function.Injective (fun ij : R × B => warmPoint t ij.1 ij.2) := by
  intro ij ab h
  have hrow : ij.1 = ab.1 := by
    by_contra hn
    have hi := congrFun h (Sum.inl ij.1)
    simpa [warmPoint, hn] using hi
  have hcol : ij.2 = ab.2 := by
    by_contra hn
    have hi := congrFun h (Sum.inr ij.2)
    have : t = 0 := by simpa [warmPoint, hn] using hi
    exact ht this
  exact Prod.ext hrow hcol

def warmBaseline (t : ℝ) (j : B) : R ⊕ B → ℝ
  | .inl _ => 0
  | .inr b => if b = j then t else 0

theorem warm_baseline_distance (t : ℝ) (i : R) (j : B) :
    squaredDistance (warmPoint t i j) (warmBaseline t j) = 1 := by
  simp [squaredDistance, warmPoint, warmBaseline, Fintype.sum_sum_type]

theorem warm_baseline_lower (t : ℝ) (i : R) (j b : B) :
    1 ≤ squaredDistance (warmPoint t i j) (warmBaseline t b) := by
  have h : 0 ≤ ∑ c : B, ((if c = j then t else 0) -
      (if c = b then t else 0)) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  simpa [squaredDistance, warmPoint, warmBaseline, Fintype.sum_sum_type] using
    (show 1 ≤ 1 + ∑ c : B, ((if c = j then t else 0) -
      (if c = b then t else 0)) ^ 2 by linarith)

theorem indicator_sum_card {I : Type*} (s : Finset I) (p : I → Prop) [DecidablePred p] :
    (∑ i ∈ s, if p i then (1 : ℝ) else 0) = ((s.filter p).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

def omittedIndicator {I X : Type*} (p : I → X) (Q : WeightedPointSet X) (i : I) : ℝ :=
  if p i ∉ Q.support then 1 else 0

theorem omitted_sum_add_support {I X : Type*} [Fintype I]
    (p : I → X) (hp : Function.Injective p) (Q : WeightedPointSet X)
    (hsub : Q.support ⊆ WeightedPointSet.indexedSites p) :
    (∑ i, omittedIndicator p Q i) + (Q.supportSize : ℝ) =
      Fintype.card I := by
  have hret : (∑ i, if p i ∈ Q.support then (1 : ℝ) else 0) =
      (Q.supportSize : ℝ) := by
    change (∑ i ∈ (Finset.univ : Finset I), if p i ∈ Q.support then (1 : ℝ) else 0) = _
    rw [indicator_sum_card (Finset.univ : Finset I) (fun i => p i ∈ Q.support)]
    exact_mod_cast Q.retainedIndices_card p hp hsub
  rw [← hret, ← Finset.sum_add_distrib]
  simp only [omittedIndicator]
  simp only [show ∀ i, (if p i ∉ Q.support then (1 : ℝ) else 0) +
      (if p i ∈ Q.support then 1 else 0) = 1 by intro i; split_ifs <;> simp_all]
  simp

def warmGridSites (R B : ℕ) (t : ℝ) :
    Finset (Euclidean (Fintype.card (Fin R ⊕ Fin B))) :=
  WeightedPointSet.indexedSites
    (fun ij : Fin R × Fin B => toCoordinates (warmPoint t ij.1 ij.2))

theorem warmup_grid_support_bound (R B q k : ℕ) (t ε : ℝ)
    (hq : 0 < q) (hB : 0 < B) (hqR : q ≤ R) (hbudget : B + q ≤ k)
    (ht : 1 ≤ t) (hBt : (B : ℝ) ≤ t ^ 2)
    (hR : (R : ℝ) ≤ 2 * q * t ^ 2) (hε : 0 ≤ ε) (hεt : ε * t ≤ 1 / 100)
    (Q : WeightedPointSet (Euclidean (Fintype.card (Fin R ⊕ Fin B))))
    (hcore : IsSubsetCapacitatedCoreset
      (WeightedPointSet.ofFinset (warmGridSites R B t)) Q k 2 ε) :
    (R * B : ℝ) / 2 < (Q.supportSize : ℝ) := by
  classical
  by_contra hn
  have hsmall : (Q.supportSize : ℝ) ≤ (R * B : ℝ) / 2 := le_of_not_gt hn
  have htpos : 0 < t := by linarith
  let p : Fin R × Fin B → (Fin R ⊕ Fin B) → ℝ :=
    fun ij => warmPoint t ij.1 ij.2
  let p' : Fin R × Fin B → Euclidean (Fintype.card (Fin R ⊕ Fin B)) :=
    fun ij => toCoordinates (p ij)
  have hp : Function.Injective p := warmPoint_injective (ne_of_gt htpos)
  have hp' : Function.Injective p' := toCoordinates_injective.comp hp
  have hsub : Q.support ⊆ WeightedPointSet.indexedSites p' := by
    simpa only [WeightedPointSet.ofFinset_support, warmGridSites, p', p] using hcore.1
  let o : Fin R → ℝ := fun i => ∑ j : Fin B, omittedIndicator p' Q (i, j)
  have homit : (R * B : ℝ) / 2 ≤ ∑ i, o i := by
    have hcount := omitted_sum_add_support p' hp' Q hsub
    simp only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul] at hcount
    change (∑ i, o i) + (Q.supportSize : ℝ) = (R * B : ℝ) at hcount
    linarith only [hcount, hsmall]
  obtain ⟨S, _, hSq, hSsum⟩ := exists_large_sum_subset
    (Finset.univ : Finset (Fin R)) o q (by simpa using hqR)
  let H : ℝ := ∑ i ∈ S, o i
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le hq hqR)
  have hH : (q : ℝ) * B / 2 ≤ H := by
    simp only [Finset.card_univ, Fintype.card_fin] at hSsum
    have hmul := mul_le_mul_of_nonneg_left homit (show 0 ≤ (q : ℝ) by positivity)
    have hcancel : (R : ℝ) * ((q : ℝ) * B / 2) ≤ R * H := by
      dsimp [H]
      nlinarith
    exact le_of_mul_le_mul_left hcancel hRpos
  have ho (i : Fin R) : 0 ≤ o i ∧ o i ≤ (B : ℝ) := by
    constructor
    · exact Finset.sum_nonneg (by intro j hj; dsimp [omittedIndicator]; split_ifs <;> norm_num)
    · calc
        o i ≤ ∑ _j : Fin B, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          dsimp [omittedIndicator]
          split_ifs <;> norm_num
        _ = B := by simp
  have hHupper : H ≤ (q : ℝ) * B := by
    calc
      H ≤ ∑ _i ∈ S, (B : ℝ) := Finset.sum_le_sum (fun i _ => (ho i).2)
      _ = (q : ℝ) * B := by simp [hSq]
  let σ : Fin R → Fin B → ℝ :=
    fun i j => if p' (i, j) ∉ Q.support then 1 else -1
  have hσ (i : Fin R) (j : Fin B) : σ i j ^ 2 = 1 := by
    dsimp [σ]; split_ifs <;> norm_num
  let J := Fin B ⊕ {i // i ∈ S}
  let C : J → (Fin R ⊕ Fin B) → ℝ
    | .inl j => warmBaseline t j
    | .inr i => warmCenter t i.1 (σ i.1)
  let M : Fin R × Fin B → Prop := fun ij => ij.1 ∈ S ∧ p' ij ∉ Q.support
  let choose : Fin R × Fin B → J := fun ij =>
    if hm : M ij then Sum.inr ⟨ij.1, hm.1⟩ else Sum.inl ij.2
  let Dmiss := 10 * t ^ 2 + B + 1 - 8 * t
  let Dkeep := 10 * t ^ 2 + B + 1 - 4 * t
  let lower : J → ℝ
    | .inl _ => 1
    | .inr _ => Dkeep
  have hcost (ij : Fin R × Fin B) :
      squaredDistance (p ij) (C (choose ij)) = if M ij then Dmiss else 1 := by
    by_cases hm : M ij
    · simp only [choose, dif_pos hm, C, if_pos hm]
      have hs : σ ij.1 ij.2 = 1 := if_pos hm.2
      simpa only [p, Dmiss, Fintype.card_fin] using
        warm_omitted_distance t ij.1 ij.2 (σ ij.1) (hσ ij.1) hs
    · simp only [choose, dif_neg hm, C, if_neg hm]
      exact warm_baseline_distance t ij.1 ij.2
  have hlowerchoose (ij : Fin R × Fin B) :
      lower (choose ij) = if M ij then Dkeep else 1 := by
    by_cases hm : M ij <;> simp [choose, lower, hm]
  have hM : (∑ ij, if M ij then (1 : ℝ) else 0) = H := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ i : Fin R, ∑ j : Fin B, if M (i, j) then (1 : ℝ) else 0) =
          ∑ i : Fin R, if i ∈ S then o i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hs : i ∈ S <;> simp [M, hs, o, omittedIndicator]
      _ = H := by simp [← Finset.sum_filter, H]
  have hcostsum : (∑ ij, squaredDistance (p ij) (C (choose ij))) =
      (R * B : ℝ) + H * (Dmiss - 1) := by
    simp_rw [hcost]
    calc
      (∑ ij, if M ij then Dmiss else (1 : ℝ)) =
          ∑ ij, (1 + (if M ij then (1 : ℝ) else 0) * (Dmiss - 1)) := by
        apply Finset.sum_congr rfl
        intro ij hij
        split_ifs <;> ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hM]; simp
  have hlowersum : (∑ ij, lower (choose ij)) =
      (R * B : ℝ) + H * (Dkeep - 1) := by
    simp_rw [hlowerchoose]
    calc
      (∑ ij, if M ij then Dkeep else (1 : ℝ)) =
          ∑ ij, (1 + (if M ij then (1 : ℝ) else 0) * (Dkeep - 1)) := by
        apply Finset.sum_congr rfl
        intro ij hij
        split_ifs <;> ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hM]; simp
  have hretained (ij : Fin R × Fin B) (hij : p' ij ∈ Q.support) (j : J) :
      lower j ≤ squaredDistance (p ij) (C j) := by
    cases j with
    | inl b => exact warm_baseline_lower t ij.1 ij.2 b
    | inr i =>
      change Dkeep ≤ squaredDistance (warmPoint t ij.1 ij.2) (warmCenter t i.1 (σ i.1))
      by_cases hi : ij.1 = i.1
      · have hs : σ i.1 ij.2 = -1 := by
          simp only [σ]
          have hn : ¬ p' (i.1, ij.2) ∉ Q.support := by
            simpa only [← hi, not_not, Prod.eta] using hij
          exact if_neg hn
        rw [hi, warm_retained_distance t i.1 ij.2 _ (hσ i.1) hs]
        simp only [Dkeep, Fintype.card_fin, le_refl]
      · rw [warm_other_row_distance t ij.1 i.1 ij.2 _ (hσ i.1) hi]
        have hs : σ i.1 ij.2 ≤ 1 := by dsimp [σ]; split_ifs <;> norm_num
        dsimp [Dkeep]
        simp only [Fintype.card_fin]
        nlinarith
  letI : Nonempty J := ⟨Sum.inl ⟨0, hB⟩⟩
  have hJ : Fintype.card J ≤ k := by simpa [J, hSq] using hbudget
  have htest := finite_squared_exact_load_test p hp Q hsub hcore.2 hJ hε C choose lower hretained
  rw [hcostsum, hlowersum] at htest
  let A := (R * B : ℝ) + H * (Dmiss - 1)
  have hA : A ≤ 13 * ((q : ℝ) * B) * t ^ 2 := by
    have hHnonneg : 0 ≤ H := Finset.sum_nonneg (fun i _ => (ho i).1)
    have hbase : (R * B : ℝ) ≤ 2 * q * B * t ^ 2 := by
      have := mul_le_mul_of_nonneg_right hR (show 0 ≤ (B : ℝ) by positivity)
      nlinarith
    have hmiss : Dmiss - 1 ≤ 11 * t ^ 2 := by dsimp [Dmiss]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hmiss hHnonneg
    have hmul' := mul_le_mul_of_nonneg_right hHupper (show 0 ≤ 11 * t ^ 2 by positivity)
    dsimp [A]
    nlinarith
  have hgap := warmup_numerical_gap ε t ((q : ℝ) * B) H A hε htpos
    (by positivity) hεt hH hA
  have hdiff : Dkeep - Dmiss = 4 * t := by dsimp [Dkeep, Dmiss]; ring
  dsimp [A] at hgap
  nlinarith

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {I : Type*} [Fintype I]

def basisPoint (i : I) : I → ℝ := fun r => if r = i then 1 else 0

theorem basisPoint_injective : Function.Injective (basisPoint (I := I)) := by
  intro i j h
  by_contra hij
  have h' := congrFun h i
  simp [basisPoint, hij] at h'

theorem basisPoint_normSq (i : I) : normSq (basisPoint i) = 1 := by
  simp [normSq, dot, basisPoint, ite_mul, mul_ite]

theorem basisPoint_dot (i : I) (x : I → ℝ) : dot (basisPoint i) x = x i := by
  simp [dot, basisPoint, ite_mul]

theorem basisPoint_distance (i : I) (x : I → ℝ) :
    squaredDistance (basisPoint i) x = 1 + normSq x - 2 * x i := by
  rw [squaredDistance_eq, basisPoint_normSq, basisPoint_dot]

def subsetBasisSites (k n : ℕ) : Finset (Euclidean (Fintype.card (Fin k × Fin n))) :=
  WeightedPointSet.indexedSites
    (fun i : Fin k × Fin n => toCoordinates (basisPoint i))

theorem subset_basis_support_bound (k n : ℕ) (hk : 0 < k) (hn : 0 < n)
    (ε : ℝ) (hε : 0 ≤ ε) (hscale : 2 * ε * Real.sqrt n < 1)
    (Q : WeightedPointSet (Euclidean (Fintype.card (Fin k × Fin n))))
    (hcore : IsSubsetCapacitatedCoreset
      (WeightedPointSet.ofFinset (subsetBasisSites k n)) Q k 2 ε) :
    (k * n : ℝ) / 2 < (Q.supportSize : ℝ) := by
  classical
  by_contra hnot
  have hsmall : (Q.supportSize : ℝ) ≤ (k * n : ℝ) / 2 := le_of_not_gt hnot
  let p : (Fin k × Fin n) → (Fin k × Fin n) → ℝ := basisPoint
  let p' : (Fin k × Fin n) → Euclidean (Fintype.card (Fin k × Fin n)) :=
    fun i => toCoordinates (p i)
  have hp : Function.Injective p := basisPoint_injective
  have hp' : Function.Injective p' := toCoordinates_injective.comp hp
  have hsub : Q.support ⊆ WeightedPointSet.indexedSites p' := by
    simpa only [WeightedPointSet.ofFinset_support, subsetBasisSites, p', p] using hcore.1
  let r := Real.sqrt (n : ℝ)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < r := Real.sqrt_pos.mpr hnreal
  have hrsq : r ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnreal)
  let M : ℝ := ∑ i : Fin k × Fin n, omittedIndicator p' Q i
  have hM : (k * n : ℝ) / 2 ≤ M := by
    have hcount := omitted_sum_add_support p' hp' Q hsub
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hcount
    change M + (Q.supportSize : ℝ) = (k * n : ℝ) at hcount
    linarith
  let C : Fin k → (Fin k × Fin n) → ℝ := fun j i =>
    if i.1 = j then (if p' i ∉ Q.support then 1 / r else 0) else 0
  have hnorm (j : Fin k) : normSq (C j) ≤ 1 := by
    have hbound : normSq (C j) ≤ ∑ i : Fin k × Fin n,
        if i.1 = j then (1 / r) ^ 2 else 0 := by
      unfold normSq dot
      apply Finset.sum_le_sum
      intro i hi
      dsimp [C]
      split_ifs <;> simp only [pow_two, zero_mul] <;> nlinarith [sq_nonneg (1 / r)]
    have hsum : (∑ i : Fin k × Fin n,
        if i.1 = j then (1 / r) ^ 2 else 0) = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      rw [one_div_pow, ← hrsq]
      field_simp [ne_of_gt hr]
    exact hbound.trans_eq hsum
  let lower : Fin k → ℝ := fun j => 1 + normSq (C j)
  have hretained (i : Fin k × Fin n) (hi : p' i ∈ Q.support) (j : Fin k) :
      lower j ≤ squaredDistance (p i) (C j) := by
    rw [basisPoint_distance]
    have hc : C j i = 0 := by
      simp only [C, if_neg (not_not.mpr hi), ite_self]
    simp only [hc, mul_zero, sub_zero, lower, le_refl]
  have hown (i : Fin k × Fin n) :
      squaredDistance (p i) (C i.1) = lower i.1 -
        (2 / r) * omittedIndicator p' Q i := by
    rw [basisPoint_distance, omittedIndicator]
    dsimp only [lower]
    have hc : C i.1 i = if p' i ∉ Q.support then 1 / r else 0 := by
      simp only [C, if_pos rfl]
    rw [hc]
    by_cases hm : p' i ∉ Q.support
    · simp only [if_pos hm]; ring
    · simp only [if_neg hm]; ring
  let L : ℝ := ∑ i : Fin k × Fin n, lower i.1
  let A : ℝ := ∑ i : Fin k × Fin n, squaredDistance (p i) (C i.1)
  have hdiff : L - A = (2 / r) * M := by
    dsimp only [A, L]
    simp_rw [hown]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ i : Fin k × Fin n, lower i.1) -
      ((∑ i : Fin k × Fin n, lower i.1) - (2 / r) * M) = (2 / r) * M
    ring
  have hL : L ≤ 2 * k * n := by
    calc
      L ≤ ∑ _i : Fin k × Fin n, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp [lower]
        linarith [hnorm i.1]
      _ = 2 * k * n := by simp; ring
  have hAnonneg : 0 ≤ A := Finset.sum_nonneg (fun _ _ => squaredDistance_nonneg _ _)
  have hA : A ≤ 2 * k * n := by
    have hMnonneg : 0 ≤ M := Finset.sum_nonneg
      (by intro i hi; dsimp [omittedIndicator]; split_ifs <;> norm_num)
    have hprod : 0 ≤ (2 / r) * M := mul_nonneg (by positivity) hMnonneg
    linarith
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have htest := finite_squared_exact_load_test (J := Fin k) p hp Q hsub hcore.2 (by simp) hε
    C Prod.fst lower hretained
  change L ≤ (1 + ε) * A at htest
  have hkn : 0 < (k * n : ℝ) := by positivity
  have hgap : (k * n : ℝ) / r ≤ (2 / r) * M := by
    apply (div_le_iff₀ hr).mpr
    have hm := mul_le_mul_of_nonneg_right hM (show 0 ≤ (2 : ℝ) by norm_num)
    field_simp
    nlinarith
  have hstrict : ε * (2 * k * n) < (k * n : ℝ) / r := by
    apply (lt_div_iff₀ hr).mpr
    have hs : 2 * ε * r < 1 := hscale
    have := mul_lt_mul_of_pos_right hs hkn
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hA hε
  linarith

theorem subset_baseline_lower_bound (k : ℕ) (hk : 1 ≤ k) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) :
    SubsetCapacitatedHardInstance k ε ((1 / 128) * baselineRate k ε) := by
  classical
  let n := Nat.ceil (1 / (64 * ε ^ 2))
  have hx : 0 < 1 / (64 * ε ^ 2) := by positivity
  have hn : 0 < n := Nat.ceil_pos.mpr hx
  have hnlower : 1 / (64 * ε ^ 2) ≤ (n : ℝ) := Nat.le_ceil _
  have hnupper : (n : ℝ) < 1 / (64 * ε ^ 2) + 1 := Nat.ceil_lt_add_one (le_of_lt hx)
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε₀
  have hscale : 2 * ε * Real.sqrt n < 1 := by
    have hnprod : ε ^ 2 * n < 1 / 64 + ε ^ 2 := by
      have := (mul_lt_mul_of_pos_left hnupper hεsq)
      have heq : ε ^ 2 * (1 / (64 * ε ^ 2) + 1) = 1 / 64 + ε ^ 2 := by
        field_simp
        <;> ring
      simpa only [heq] using this
    have hroot : (Real.sqrt (n : ℝ)) ^ 2 = n := Real.sq_sqrt (by positivity)
    have hnonneg : 0 ≤ ε * Real.sqrt n := mul_nonneg (le_of_lt hε₀) (Real.sqrt_nonneg _)
    nlinarith
  refine ⟨Fintype.card (Fin k × Fin n), subsetBasisSites k n, ?_⟩
  intro Q hcore
  have hhalf := subset_basis_support_bound k n (by omega) hn ε (le_of_lt hε₀) hscale Q hcore
  have hrpow : ε ^ (-2 : ℝ) = (ε ^ (2 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hε₀), Real.rpow_two]
  have hcount : (1 / 128) * baselineRate k ε ≤ (k * n : ℝ) / 2 := by
    have hm := mul_le_mul_of_nonneg_left hnlower (show 0 ≤ (k : ℝ) / 2 by positivity)
    calc
      (1 / 128) * baselineRate k ε = (k / 2 : ℝ) * (1 / (64 * ε ^ 2)) := by
        dsimp [baselineRate]
        rw [hrpow]
        field_simp
        <;> ring
      _ ≤ (k / 2 : ℝ) * n := hm
      _ = _ := by ring
  exact hcount.trans (le_of_lt hhalf)

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem warmupRate_factor (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    warmupRate k ε = (k : ℝ) * ε ^ (-2 : ℝ) * min (k : ℝ) (ε ^ (-2 : ℝ)) := by
  have hp : ε ^ (-4 : ℝ) = (ε ^ (-2 : ℝ)) ^ (2 : ℕ) := by
    convert Real.rpow_mul_natCast hε (-2 : ℝ) 2 using 1 <;> norm_num
  have hk : 0 ≤ (k : ℝ) * ε ^ (-2 : ℝ) := by positivity
  by_cases hkr : (k : ℝ) ≤ ε ^ (-2 : ℝ)
  · rw [min_eq_left hkr]
    unfold warmupRate
    rw [hp, min_eq_right]
    · ring
    · have := mul_le_mul_of_nonneg_left hkr hk
      nlinarith
  · have hrk := le_of_lt (lt_of_not_ge hkr)
    rw [min_eq_right hrk]
    unfold warmupRate
    rw [hp, min_eq_left]
    · ring
    · have := mul_le_mul_of_nonneg_left hrk hk
      nlinarith

theorem warmup_small_precision (k : ℕ) (hk : 4 ≤ k) (ε : ℝ)
    (hε₀ : 0 < ε) (hεsmall : ε ≤ 1 / 100) :
    SubsetCapacitatedHardInstance k ε ((1 / 12800000000) * warmupRate k ε) := by
  classical
  let t : ℝ := 1 / (100 * ε)
  let q := k / 2
  let b := min ((k : ℝ) / 4) (t ^ 2)
  let B := ⌊b⌋₊
  let R := ⌈(q : ℝ) * t ^ 2⌉₊
  have ht : 1 ≤ t := (le_div_iff₀ (by positivity : 0 < 100 * ε)).2 (by linarith)
  have ht₂ : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have hkreal : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : 1 ≤ b := le_min (by linarith) ht₂
  have hB : 0 < B := (Nat.one_le_floor_iff _).2 hb
  have hBreal : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hfloor : (B : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hfloor' : b < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hBt := hfloor.trans (min_le_right ((k : ℝ) / 4) (t ^ 2))
  have hq : 0 < q := by dsimp [q]; omega
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqlo : (k : ℝ) / 4 ≤ q := by
    have : k ≤ 4 * q := by dsimp [q]; omega
    exact (div_le_iff₀ (by norm_num)).2 (by exact_mod_cast (by omega : k ≤ q * 4))
  have hqhi : q ≤ k / 2 := le_rfl
  have hbudget : B + q ≤ k := by
    have hbk := hfloor.trans (min_le_left ((k : ℝ) / 4) (t ^ 2))
    have : B * 4 ≤ k := by exact_mod_cast (le_div_iff₀ (by norm_num)).1 hbk
    omega
  have hceil : (q : ℝ) * t ^ 2 ≤ R := Nat.le_ceil _
  have hqt : (q : ℝ) ≤ (q : ℝ) * t ^ 2 := le_mul_of_one_le_right (by positivity) ht₂
  have hqR : q ≤ R := by exact_mod_cast hqt.trans hceil
  have hR : (R : ℝ) ≤ 2 * q * t ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (q : ℝ) * t ^ 2 by positivity)
    change (R : ℝ) < (q : ℝ) * t ^ 2 + 1 at this
    linarith
  have hεt : ε * t = 1 / 100 := by dsimp [t]; field_simp
  let r := ε ^ (-2 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hε₀ _
  have hscale : t ^ 2 = r / 10000 := by
    dsimp [t, r]
    rw [Real.rpow_neg hε₀.le, Real.rpow_two]
    ring
  have hbmin : min (k : ℝ) r / 10000 ≤ b := by
    apply le_min
    · linarith [min_le_left (k : ℝ) r]
    · rw [hscale]
      linarith [min_le_right (k : ℝ) r]
  have hminB : min (k : ℝ) r / 20000 ≤ B := by linarith
  have hRlo : (k : ℝ) / 4 * (r / 10000) ≤ R := by
    rw [← hscale]
    exact (mul_le_mul_of_nonneg_right hqlo (sq_nonneg t)).trans hceil
  have hcount : (1 / 12800000000) * warmupRate k ε ≤ (R * B : ℝ) / 2 := by
    rw [warmupRate_factor k ε hε₀.le]
    change (1 / 12800000000) * ((k : ℝ) * r * min (k : ℝ) r) ≤ _
    have hmin : 0 ≤ min (k : ℝ) r := le_min (by positivity) hr.le
    have hprod := mul_le_mul hRlo hminB (by positivity) (Nat.cast_nonneg R)
    have hnonneg : 0 ≤ (k : ℝ) * r * min (k : ℝ) r := by positivity
    linarith
  refine ⟨Fintype.card (Fin R ⊕ Fin B), warmGridSites R B t, ?_⟩
  intro Q hcore
  exact hcount.trans (warmup_grid_support_bound R B q k t ε hq hB hqR
    hbudget ht hBt hR hε₀.le hεt.le Q hcore).le

theorem theorem3_1 : Theorem3_1Statement := by
  refine ⟨1 / 12800000000, by norm_num, ?_⟩
  intro k hk ε hε₀ hε₁
  by_cases hmain : 4 ≤ k ∧ ε ≤ 1 / 100
  · exact warmup_small_precision k hmain.1 ε hε₀ hmain.2
  · obtain ⟨d, P, hP⟩ := subset_baseline_lower_bound k hk ε hε₀ hε₁
    refine ⟨d, P, ?_⟩
    intro Q hcore
    apply le_trans _ (hP Q hcore)
    have hr : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε₀ _
    have hkreal : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hk)
    have hw := warmupRate_factor k ε (le_of_lt hε₀)
    rw [hw]
    unfold baselineRate
    by_cases hk₄ : 4 ≤ k
    · have hεlarge : 1 / 100 < ε := lt_of_not_ge (fun h => hmain ⟨hk₄, h⟩)
      have hrbound : ε ^ (-2 : ℝ) ≤ 10000 := by
        rw [Real.rpow_neg (le_of_lt hε₀), Real.rpow_two]
        apply (inv_le_comm₀ (by positivity : 0 < ε ^ 2) (by norm_num : 0 < (10000 : ℝ))).mpr
        nlinarith
      have hmin := min_le_right (k : ℝ) (ε ^ (-2 : ℝ))
      have hmul := mul_le_mul_of_nonneg_left (hmin.trans hrbound)
        (show 0 ≤ (k : ℝ) * ε ^ (-2 : ℝ) by positivity)
      nlinarith
    · have hkbound : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
      have hmin := min_le_left (k : ℝ) (ε ^ (-2 : ℝ))
      have hmul := mul_le_mul_of_nonneg_left (hmin.trans hkbound)
        (show 0 ≤ (k : ℝ) * ε ^ (-2 : ℝ) by positivity)
      nlinarith

end CapacitatedCoresets
end
end

open CapacitatedCoresets
theorem solution :
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    SubsetCapacitatedHardInstance k ε (c * warmupRate k ε) := CapacitatedCoresets.theorem3_1
