-- Prove2me | solution 1 for PriceCapacities.LowerBound.lemma_10_2
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T17:37:13.136682+00:00
-- url     : https://prove2.me/submissions/08256a72-faaf-4187-8a5d-b8cdd311d562

import Theorems.hex_23.hex_1d.Thm_PriceCapacities_LowerBound_lemma_10_7
import Definitions.hex_2e.hex_73.Def_PriceCapacities_LowerBound_HardInstance
import Definitions.hex_be.hex_d8.Def_PriceCapacities_LowerBound_CapacitatedCoreset
namespace SiteGeometryProof
/-- The data set can select a different rotation at every signed pattern site. -/
class CirclePhases where
  offset : ∀ {B q D r : ℕ}, ((Fin D → Bool) × Fin q × Fin B) → (Fin r → Bool) → Bool → ℝ



section

noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u

structure WeightedPointSet (X : Type u) where
  weight : X →₀ ℝ
  nonneg : ∀ x, 0 ≤ weight x

namespace WeightedPointSet

variable {X : Type u}

def support (P : WeightedPointSet X) : Finset X := P.weight.support

def supportSize (P : WeightedPointSet X) : ℕ := P.support.card

def sum (P : WeightedPointSet X) (f : X → ℝ) : ℝ :=
  ∑ x ∈ P.support, P.weight x * f x

def mass (P : WeightedPointSet X) : ℝ := P.sum (fun _ => 1)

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

theorem sum_mono (P : WeightedPointSet X) {f g : X → ℝ}
    (h : ∀ x ∈ P.support, f x ≤ g x) : P.sum f ≤ P.sum g := by
  exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (P.nonneg x)

theorem sum_sub (P : WeightedPointSet X) (f g : X → ℝ) :
    P.sum (fun x => f x - g x) = P.sum f - P.sum g := by
  simp [sum, mul_sub, Finset.sum_sub_distrib]

theorem sum_const_mul (P : WeightedPointSet X) (c : ℝ) (f : X → ℝ) :
    P.sum (fun x => c * f x) = c * P.sum f := by
  simp [sum, ← Finset.mul_sum, mul_left_comm]

@[simp] theorem sum_const (P : WeightedPointSet X) (c : ℝ) :
    P.sum (fun _ => c) = P.mass * c := by
  simp [sum, ← Finset.sum_mul]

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

/-- The distinct, unit-weight input convention used in Theorem 10.1. -/
def ofFinset (s : Finset X) : WeightedPointSet X := by
  classical
  refine ⟨Finsupp.onFinset s (fun x => if x ∈ s then 1 else 0) ?_, ?_⟩
  · intro x hx
    by_contra hn
    simp [hn] at hx
  · intro x
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> norm_num

@[simp] theorem ofFinset_weight (s : Finset X) (x : X) :
    (ofFinset s).weight x = if x ∈ s then 1 else 0 := rfl

@[simp] theorem ofFinset_support (s : Finset X) : (ofFinset s).support = s := by
  classical
  ext x
  simp only [mem_support, ofFinset_weight]
  split_ifs <;> simp_all

@[simp] theorem ofFinset_mass (s : Finset X) : (ofFinset s).mass = (s.card : ℝ) := by
  classical
  simp [mass_eq_sum, ofFinset_weight]

def restrict (P : WeightedPointSet X) (s : Set X) : WeightedPointSet X := by
  classical
  refine ⟨P.weight.filter (fun x => x ∈ s), ?_⟩
  intro x
  simp only [Finsupp.filter_apply]
  split_ifs
  · exact P.nonneg x
  · exact le_rfl

@[simp] theorem restrict_weight (P : WeightedPointSet X) (s : Set X) (x : X) :
    (P.restrict s).weight x = if x ∈ s then P.weight x else 0 := rfl

@[simp] theorem restrict_support (P : WeightedPointSet X) (s : Set X) :
    (P.restrict s).support = P.support.filter (fun x => x ∈ s) := rfl

theorem restrict_sum (P : WeightedPointSet X) (s : Set X) (f : X → ℝ) :
    (P.restrict s).sum f = ∑ x ∈ P.support, if x ∈ s then P.weight x * f x else 0 := by
  classical
  simp only [sum, restrict_support, Finset.sum_filter, restrict_weight, ite_mul]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hs : x ∈ s <;> simp [hs]

end WeightedPointSet

/-- Coordinates on R^d. Costs use the explicit L2 formula in `squaredDistance`,
never the default function-space (supremum) metric. -/
abbrev Euclidean (d : ℕ) := Fin d → ℝ

def dot {I : Type*} [Fintype I] (x y : I → ℝ) : ℝ := ∑ i, x i * y i

def normSq {I : Type*} [Fintype I] (x : I → ℝ) : ℝ := dot x x

def squaredDistance {I : Type*} [Fintype I] (x y : I → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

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

/-- A finite minimum. Its value at an empty index type is irrelevant to queries. -/
def finiteMin {I : Type*} [Fintype I] (f : I → ℝ) : ℝ := sInf (Set.range f)

theorem finiteMin_le {I : Type*} [Fintype I] (f : I → ℝ) (i : I) :
    finiteMin f ≤ f i := by
  exact csInf_le (Set.finite_range f).bddBelow ⟨i, rfl⟩

theorem le_finiteMin {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) (a : ℝ) (h : ∀ i, a ≤ f i) : a ≤ finiteMin f := by
  apply le_csInf (Set.range_nonempty f)
  rintro _ ⟨i, rfl⟩
  exact h i

theorem finiteMin_attained {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    ∃ i, f i = finiteMin f := by
  exact (Set.range_nonempty f).csInf_mem (Set.finite_range f)

def FeasibleLoad {k : ℕ} (n : ℝ) (h : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ h i) ∧ ∑ i, h i = n

structure Assignment (P : WeightedPointSet X) {k : ℕ} (h : Fin k → ℝ) where
  entry : P.support → Fin k → ℝ
  nonneg : ∀ x i, 0 ≤ entry x i
  row_sum : ∀ x, ∑ i, entry x i = P.weight x
  col_sum : ∀ i, ∑ x, entry x i = h i

namespace Assignment

variable {P : WeightedPointSet X} {k : ℕ} {h : Fin k → ℝ}

def cost (a : Assignment P h) (c : X → Fin k → ℝ) : ℝ :=
  ∑ x, ∑ i, a.entry x i * c x i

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

/-- The exact-load transportation objective, for an arbitrary nonnegative cost matrix. -/
def transportCost (P : WeightedPointSet X) {k : ℕ}
    (c : X → Fin k → ℝ) (h : Fin k → ℝ) : ℝ :=
  sInf (Set.range (fun a : Assignment P h => a.cost c))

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

/-- Real exponents cover Section 11; integer z is imposed only in Theorem 10.1. -/
def euclideanDistance {d : ℕ} (x y : Euclidean d) : ℝ :=
  Real.sqrt (squaredDistance x y)

def euclideanCost {d k : ℕ} (z : ℝ) (C : Fin k → Euclidean d)
    (x : Euclidean d) (i : Fin k) : ℝ := euclideanDistance x (C i) ^ z

theorem euclideanCost_nonneg {d k : ℕ} (z : ℝ) (C : Fin k → Euclidean d)
    (x : Euclidean d) (i : Fin k) : 0 ≤ euclideanCost z C x i :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

def capacitatedCost {d k : ℕ} (P : WeightedPointSet (Euclidean d)) (z : ℝ)
    (C : Fin k → Euclidean d) (h : Fin k → ℝ) : ℝ :=
  transportCost P (euclideanCost z C) h

def ordinaryCost (P : WeightedPointSet X) {k : ℕ} (c : X → Fin k → ℝ) : ℝ :=
  P.sum (fun x => finiteMin (c x))

def IsCapacitatedCoreset {d : ℕ} (P Q : WeightedPointSet (Euclidean d))
    (k : ℕ) (z ε : ℝ) : Prop :=
  Q.mass = P.mass ∧ ∀ m, 0 < m → m ≤ k → ∀ C : Fin m → Euclidean d,
    ∀ h : Fin m → ℝ, FeasibleLoad P.mass h →
      |capacitatedCost Q z C h - capacitatedCost P z C h| ≤
        ε * capacitatedCost P z C h

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

/-- A fixed linear, norm-preserving inclusion of a pattern coordinate block.
Keeping this explicit prevents a measurement theorem from accidentally
quantifying over all ambient directions. -/
structure EuclideanEmbedding (r d : ℕ) where
  toFun : Euclidean r → Euclidean d
  map_add : ∀ v w, toFun (v + w) = toFun v + toFun w
  map_smul : ∀ (a : ℝ) v, toFun (a • v) = a • toFun v
  normSq_map : ∀ v, normSq (toFun v) = normSq v

instance {r d : ℕ} : CoeFun (EuclideanEmbedding r d)
    (fun _ => Euclidean r → Euclidean d) := ⟨EuclideanEmbedding.toFun⟩

variable {I : Type*} [Fintype I]

theorem dot_comm (x y : I → ℝ) : dot x y = dot y x := by
  simp [dot, mul_comm]

theorem dot_add_right (x y z : I → ℝ) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_smul_right (c : ℝ) (x y : I → ℝ) : dot x (c • y) = c * dot x y := by
  simp [dot, ← Finset.mul_sum, mul_left_comm]

theorem normSq_nonneg (x : I → ℝ) : 0 ≤ normSq x := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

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

structure InterpolationCertificate (α K₀ C : ℝ) (M : ℕ) where
  level : Fin M → ℝ
  coefficient : Fin M → ℝ
  level_lower : ∀ l, K₀ ≤ level l
  level_upper : ∀ l, level l ≤ K₀ * (M : ℝ) ^ 2
  cost_bound : ∑ l, |coefficient l| * level l ^ α ≤ C * K₀ * (M : ℝ) ^ 2
  mass_bound : ∑ l, |coefficient l| ≤ C * K₀ ^ (1 - α) * (M : ℝ) ^ 2
  derivative_bound : ∑ l, |coefficient l| * level l ^ (α - 1) ≤ C * (M : ℝ)
  recovery : ∀ h u : ℝ, 0 ≤ u → |h| ≤ K₀ / 4 → |h - u| ≤ K₀ / 4 →
    |(∑ l, coefficient l * ((level l + h) ^ α - (level l + h - u) ^ α)) - u| ≤
      C * (2 : ℝ) ^ (-(M : ℝ)) * u

/-- Constants are uniform in K0 and M, and may depend only on alpha. -/
def InterpolationAt (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K₀ : ℝ, 0 < K₀ →
    ∀ M : ℕ, 1 ≤ M → Nonempty (InterpolationCertificate α K₀ C M)

def Lemma10_7Statement : Prop := ∀ α : ℝ, 0 < α → InterpolationAt α

end CapacitatedCoresets
end
end

section

noncomputable section

namespace CapacitatedCoresets

def logScale (k : ℕ) (ε : ℝ) : ℝ := 1 + Real.log ((k : ℝ) / ε)

theorem logScale_pos (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    0 < logScale k ε := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hratio : (1 : ℝ) ≤ (k : ℝ) / ε := (le_div_iff₀ hε₀).2 (by linarith)
  have hlog := Real.log_nonneg hratio
  unfold logScale
  linarith

theorem logScale_eq_paper (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    logScale k ε = Real.log (Real.exp 1 * k / ε) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hε' : ε ≠ 0 := ne_of_gt hε
  rw [show Real.exp 1 * k / ε = Real.exp 1 * ((k : ℝ) / ε) by ring]
  rw [Real.log_mul (Real.exp_ne_zero _) (div_ne_zero hk' hε'), Real.log_exp]
  rfl

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {V : Type*} [Fintype V]

theorem dot_add_left (x y z : V → ℝ) : dot (x + y) z = dot x z + dot y z := by
  rw [dot_comm (x + y) z, dot_add_right, dot_comm z x, dot_comm z y]

theorem dot_smul_left (c : ℝ) (x y : V → ℝ) : dot (c • x) y = c * dot x y := by
  rw [dot_comm (c • x) y, dot_smul_right, dot_comm y x]

theorem normSq_add (x y : V → ℝ) :
    normSq (x + y) = normSq x + normSq y + 2 * dot x y := by
  unfold normSq
  rw [dot_add_right, dot_add_left, dot_add_left, dot_comm y x]
  ring

theorem normSq_smul (c : ℝ) (x : V → ℝ) : normSq (c • x) = c ^ 2 * normSq x := by
  unfold normSq
  rw [dot_smul_right, dot_smul_left]
  ring

theorem squaredDistance_eq_normSq_sub (x y : V → ℝ) :
    squaredDistance x y = normSq (x - y) := by
  unfold squaredDistance normSq dot
  apply Finset.sum_congr rfl
  intro i hi
  simp [pow_two]

/-- Orthogonal circle displacements add a common squared radius. -/
theorem orthogonal_perturbation_distance (p b c : V → ℝ) (h : dot (p - b) c = 0) :
    squaredDistance (p + c) b = squaredDistance p b + normSq c := by
  have heq : p + c - b = (p - b) + c := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [squaredDistance_eq_normSq_sub, heq, normSq_add, h,
    ← squaredDistance_eq_normSq_sub]
  ring

variable {R B : Type*} [Fintype R] [Fintype B]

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

theorem ordinary_le_assignment (P : WeightedPointSet X) (c : X → Fin k → ℝ)
    {h : Fin k → ℝ} (a : Assignment P h) : ordinaryCost P c ≤ a.cost c := by
  calc
    ordinaryCost P c = ∑ x : P.support, P.weight x * finiteMin (c x) := by
      exact (Finset.sum_coe_sort P.support (fun x => P.weight x * finiteMin (c x))).symm
    _ ≤ ∑ x : P.support, ∑ i, a.entry x i * c x i := by
      apply Finset.sum_le_sum
      intro x hx
      calc
        P.weight x * finiteMin (c x) = ∑ i, a.entry x i * finiteMin (c x) := by
          rw [← Finset.sum_mul, a.row_sum]
        _ ≤ ∑ i, a.entry x i * c x i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (finiteMin_le _ i) (a.nonneg x i)
    _ = a.cost c := rfl

def minimizingChoice [Nonempty (Fin k)] (c : X → Fin k → ℝ) (x : X) : Fin k :=
  Classical.choose (finiteMin_attained (c x))

theorem minimizingChoice_spec [Nonempty (Fin k)] (c : X → Fin k → ℝ) (x : X) :
    c x (minimizingChoice c x) = finiteMin (c x) :=
  Classical.choose_spec (finiteMin_attained (c x))

theorem exists_minimizing_assignment [Nonempty (Fin k)]
    (P : WeightedPointSet X) (c : X → Fin k → ℝ) :
    ∃ h : Fin k → ℝ, ∃ a : Assignment P h,
      FeasibleLoad P.mass h ∧ a.cost c = ordinaryCost P c := by
  let a := deterministicAssignment P (minimizingChoice c)
  refine ⟨inducedLoads P (minimizingChoice c), a, a.loads_feasible, ?_⟩
  rw [deterministicAssignment_cost]
  apply Finset.sum_congr rfl
  intro x hx
  exact congrArg (fun v => P.weight x * v) (minimizingChoice_spec c x)

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem squaredDistance_eq_zero_iff {d : ℕ} (x y : Euclidean d) :
    squaredDistance x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : (x i - y i) ^ 2 ≤ squaredDistance x y :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i)
    rw [h] at hi
    have hz : (x i - y i) ^ 2 = 0 := le_antisymm hi (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · rintro rfl
    simp [squaredDistance]

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def l2Equiv (d : ℕ) : Euclidean d ≃ EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm

theorem euclideanDistance_eq_dist {d : ℕ} (x y : Euclidean d) :
    euclideanDistance x y = dist (l2Equiv d x) (l2Equiv d y) := by
  rw [EuclideanSpace.dist_eq]
  simp only [l2Equiv, WithLp.equiv_symm_apply, PiLp.toLp_apply, Real.dist_eq, sq_abs]
  rfl

theorem euclideanDistance_nonneg {d : ℕ} (x y : Euclidean d) :
    0 ≤ euclideanDistance x y := Real.sqrt_nonneg _

theorem euclideanDistance_comm {d : ℕ} (x y : Euclidean d) :
    euclideanDistance x y = euclideanDistance y x := by
  simp only [euclideanDistance_eq_dist, dist_comm]

theorem euclideanDistance_triangle {d : ℕ} (x y z : Euclidean d) :
    euclideanDistance x z ≤ euclideanDistance x y + euclideanDistance y z := by
  simp only [euclideanDistance_eq_dist]
  exact dist_triangle _ _ _

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset

/-- The tangent bound for a positive-radius power cost, after the normalization
of Section 10.4. It also covers z = 1 and zero query distance. -/
theorem localization_power_tangent (z ρ R : ℝ) (hz : 1 ≤ z) (hρ : 0 < ρ) (hR : 0 ≤ R) :
    z * (ρ*R-ρ^2) ≤ ρ^(2-z) * (R^z-ρ^z) := by
  have hh := one_add_mul_self_le_rpow_one_add
    (s := R/ρ-1) (by linarith [div_nonneg hR hρ.le]) hz
  rw [show 1+(R/ρ-1) = R/ρ by ring, Real.div_rpow hR hρ.le] at hh
  have hp := mul_le_mul_of_nonneg_left hh (sq_nonneg ρ)
  have hpow : ρ^(2-z) = ρ^2 / ρ^z := by rw [Real.rpow_sub hρ, Real.rpow_two]
  rw [hpow]
  have hpos := Real.rpow_pos_of_pos hρ z
  field_simp [hpos.ne', hρ.ne'] at hp ⊢
  nlinarith only [hp]

private theorem branch_tangent (ρ R u s : ℝ) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hd : R^2 = ρ^2 + 2*s + u^2) (hcs : s^2 ≤ ρ^2*u^2) :
    0 ≤ ρ*R-ρ^2-s := by
  have hh : (ρ^2+s)^2 ≤ (ρ*R)^2 := by
    rw [mul_pow,hd]
    nlinarith only [hcs]
  have h := (sq_le_sq.mp hh).trans_eq (abs_of_nonneg (mul_nonneg hρ.le hR))
  linarith only [(le_abs_self (ρ^2+s)).trans h]

/-- The baseline's height-one coordinate supplies a dimension-free positive
remainder, quadratic in the unit ball and linear beyond it, as in (28). -/
theorem localization_height_one (ρ R u s : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 3)
    (hR : 0 ≤ R) (hu : 0 ≤ u) (hd : R^2 = ρ^2 + 2*s + u^2)
    (hcs : s^2 ≤ (ρ^2-1)*u^2) :
    min (u^2) u / 24 ≤ ρ*R-ρ^2-s := by
  have hcs' : s^2 ≤ ρ^2*u^2 := by nlinarith only [hcs,sq_nonneg u]
  have hs : s ≤ ρ*u := by
    rw [← mul_pow] at hcs'
    have := (sq_le_sq.mp hcs').trans_eq (abs_of_nonneg (mul_nonneg hρ.le hu))
    exact (le_abs_self s).trans this
  have hR' : R ≤ ρ+u := by
    have h : R^2 ≤ (ρ+u)^2 := by nlinarith only [hs,hd]
    simpa only [abs_of_nonneg hR,abs_of_nonneg (add_nonneg hρ.le hu)] using sq_le_sq.mp h
  let B := ρ*R-ρ^2-s
  have hB : 0 ≤ B := branch_tangent _ _ _ _ hρ hR hd hcs'
  have hprod : u^2 ≤ B * (ρ*R+ρ^2+s) := by
    dsimp [B]
    calc
      u^2 ≤ ρ^2*u^2-s^2 := by nlinarith only [hcs]
      _ = _ := by linear_combination -(ρ^2)*hd
  have hden : ρ*R+ρ^2+s ≤ 6*(3+u) := by
    have h₁ := mul_le_mul_of_nonneg_left hR' hρ.le
    have h₂ := mul_le_mul_of_nonneg_right hρ' (add_nonneg hρ.le hu)
    have h₃ := mul_le_mul_of_nonneg_left hρ' (by norm_num : (0:ℝ)≤3)
    dsimp only [B] at hB
    nlinarith only [hB,h₁,h₂,h₃]
  have h := hprod.trans (mul_le_mul_of_nonneg_left hden hB)
  change min _ _ / 24 ≤ B
  by_cases hsmall : u ≤ 1
  · apply (div_le_iff₀ (by norm_num)).2
    apply (min_le_left _ _).trans
    nlinarith only [h,mul_nonneg hB (sub_nonneg.mpr hsmall)]
  · have hlarge : 1 ≤ u := le_of_not_ge hsmall
    have hpos : 0 < u := by linarith
    apply (div_le_iff₀ (by norm_num)).2
    apply (min_le_right _ _).trans
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [h,mul_nonneg hB (sub_nonneg.mpr hlarge)]

/-- Growth of any fixed branch. The barycenter identity is expressed by the
vanishing of its first variation in the displacement direction. -/
theorem localization_fixed_branch {L : Type*} [Fintype L] (o : L)
    (weight ρ R s : L → ℝ) (z u : ℝ) (hz : 1 ≤ z) (hu : 0 ≤ u)
    (hw : ∀ l, 0 ≤ weight l) (hw₀ : 1/2 ≤ weight o) (hρ : ∀ l, 0 < ρ l)
    (hρ₀ : ρ o ≤ 3) (hR : ∀ l, 0 ≤ R l)
    (hd : ∀ l, (R l)^2 = (ρ l)^2 + 2*s l + u^2)
    (hcs : ∀ l, (s l)^2 ≤ (ρ l)^2 * u^2)
    (hheight : (s o)^2 ≤ ((ρ o)^2-1)*u^2)
    (hbary : ∑ l, weight l * s l = 0) :
    z/48 * min (u^2) u ≤ ∑ l, weight l * (ρ l)^(2-z) * ((R l)^z-(ρ l)^z) := by
  classical
  let B l := ρ l * R l - (ρ l)^2 - s l
  have hB l : 0 ≤ B l := branch_tangent _ _ _ _ (hρ l) (hR l) (hd l) (hcs l)
  have hBo : min (u^2) u / 24 ≤ B o :=
    localization_height_one _ _ _ _ (hρ o) hρ₀ (hR o) hu (hd o) hheight
  have hz' : 0 ≤ z := by linarith
  have hsum : weight o * B o ≤ ∑ l, weight l * B l :=
    single_le_sum (fun l _ => mul_nonneg (hw l) (hB l)) (mem_univ o)
  have ht l := mul_le_mul_of_nonneg_left (localization_power_tangent z (ρ l) (R l) hz
    (hρ l) (hR l)) (hw l)
  calc
    _ ≤ z * (weight o * B o) := by
      have hg := mul_le_mul hw₀ hBo (by positivity : 0 ≤ min (u^2) u/24) (hw o)
      nlinarith only [mul_le_mul_of_nonneg_left hg hz']
    _ ≤ z * ∑ l, weight l * B l := mul_le_mul_of_nonneg_left hsum hz'
    _ = ∑ l, weight l * (z * (ρ l * R l - (ρ l)^2)) := by
      have he : ∑ l, weight l * B l = ∑ l, weight l * (ρ l * R l - (ρ l)^2) := by
        calc
          _ = ∑ l, (weight l * (ρ l*R l-(ρ l)^2) - weight l*s l) := by
            apply sum_congr rfl
            intro l _
            dsimp [B]
            ring
          _ = _ := by rw [sum_sub_distrib, hbary, sub_zero]
      rw [he, mul_sum]
      apply sum_congr rfl
      intro l _
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro l _
      simpa only [mul_assoc] using ht l

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {V L : Type*} [Fintype V] [Fintype L]

/-- Center with projected coordinates c and orthogonal height h, evaluated
on the data hyperplane. -/
def liftedRadius (p c : V → ℝ) (h : ℝ) : ℝ := Real.sqrt (squaredDistance p c + h^2)

theorem liftedRadius_sq (p c : V → ℝ) (h : ℝ) :
    liftedRadius p c h ^ 2 = squaredDistance p c + h^2 :=
  Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg h))

private theorem branch_distance_square (p y c : V → ℝ) (h : ℝ) :
    liftedRadius y c h ^ 2 = liftedRadius p c h ^ 2 +
      2 * dot (y-p) (p-c) + squaredDistance y p := by
  rw [liftedRadius_sq, liftedRadius_sq]
  unfold dot squaredDistance
  rw [Finset.mul_sum, add_right_comm _ (h^2), add_right_comm _ (h^2)]
  congr 1
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

private theorem projection_cauchy (p y c : V → ℝ) :
    dot (y-p) (p-c)^2 ≤ squaredDistance p c * squaredDistance y p := by
  simpa only [dot,squaredDistance,Pi.sub_apply,mul_comm] using
    sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun i => y i-p i) (fun i => p i-c i)

private theorem branch_barycenter_cancellation (weight : L → ℝ) (p y : V → ℝ)
    (c : L → V → ℝ) (hweight : ∑ l, weight l = 1)
    (hp : ∀ i, ∑ l, weight l * c l i = p i) :
    ∑ l, weight l * dot (y-p) (p-c l) = 0 := by
  unfold dot
  simp only [Pi.sub_apply, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  calc
    _ = (y i-p i) * (p i * (∑ l, weight l) - ∑ l, weight l*c l i) := by
      rw [mul_sum,mul_sub,mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro l _
      ring
    _ = 0 := by rw [hweight,hp]; ring

def localizationBranch (weight height : L → ℝ) (c : L → V → ℝ)
    (z : ℝ) (p y : V → ℝ) : ℝ :=
  ∑ l, weight l * (liftedRadius p (c l) (height l))^(2-z) *
    ((liftedRadius y (c l) (height l))^z - (liftedRadius p (c l) (height l))^z)

/-- A height-one baseline and the projected barycenter give (28) for each
branch. All radii in the potential are the actual distances of its centers
from their common minimizing point. -/
theorem localizationBranch_growth (o : L) (weight height : L → ℝ) (c : L → V → ℝ)
    (z : ℝ) (p y : V → ℝ) (hz : 1 ≤ z) (hweight : ∑ l, weight l = 1)
    (hw : ∀ l, 0 ≤ weight l) (hw₀ : 1/2 ≤ weight o)
    (hp : ∀ i, ∑ l, weight l * c l i = p i)
    (hheight : height o = 1) (hρ : ∀ l, 0 < liftedRadius p (c l) (height l))
    (hbase : liftedRadius p (c o) (height o) ≤ 3) :
    z/48 * min (squaredDistance y p) (Real.sqrt (squaredDistance y p)) ≤
      localizationBranch weight height c z p y := by
  let u := Real.sqrt (squaredDistance y p)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu₂ : u^2 = squaredDistance y p := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  nth_rw 1 [← hu₂]
  change z/48 * min (u^2) u ≤ _
  apply localization_fixed_branch o weight
    (fun l => liftedRadius p (c l) (height l)) (fun l => liftedRadius y (c l) (height l))
    (fun l => dot (y-p) (p-c l)) z u hz hu hw hw₀ hρ hbase (fun _ => Real.sqrt_nonneg _)
  · intro l
    rw [hu₂]
    exact branch_distance_square p y (c l) _
  · intro l
    rw [liftedRadius_sq, hu₂]
    exact (projection_cauchy p y (c l)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _))
  · rw [liftedRadius_sq, hheight, one_pow, add_sub_cancel_right, hu₂]
    exact projection_cauchy p y (c o)
  · exact branch_barycenter_cancellation weight p y c hweight hp

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {L : Type*} [Fintype L]

theorem weighted_sum_sum (P : WeightedPointSet X) (f : L → X → ℝ) :
    P.sum (fun x => ∑ l, f l x) = ∑ l, P.sum (f l) := by
  unfold WeightedPointSet.sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem restrict_sum_le (P : WeightedPointSet X) (s : Set X) (f : X → ℝ)
    (hf : ∀ x ∈ P.support, 0 ≤ f x) : (P.restrict s).sum f ≤ P.sum f := by
  rw [WeightedPointSet.restrict_sum]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hs : x ∈ s
  · simp [hs]
  · simp only [hs, if_false]
    exact mul_nonneg (P.nonneg x) (hf x hx)

/-- The mass consequence of coercivity, used to pass from (28) to (29). -/
theorem mass_localization_from_potential (Q : WeightedPointSet X) (far : Set X)
    (Ψ : X → ℝ) (c budget : ℝ) (hc : 0 < c)
    (hΨ : ∀ y ∈ Q.support, 0 ≤ Ψ y)
    (hfar : ∀ y ∈ Q.support, y ∈ far → c ≤ Ψ y)
    (hbudget : Q.sum Ψ ≤ budget) :
    (Q.restrict far).mass ≤ budget / c := by
  have hnear : (Q.restrict far).sum (fun _ => c) ≤ (Q.restrict far).sum Ψ := by
    apply WeightedPointSet.sum_mono
    intro y hy
    have hy' : y ∈ Q.support ∧ y ∈ far := by
      simpa only [WeightedPointSet.restrict_support, Finset.mem_filter] using hy
    exact hfar y hy'.1 hy'.2
  rw [WeightedPointSet.sum_const] at hnear
  apply (le_div_iff₀ hc).2
  exact hnear.trans ((restrict_sum_le Q far Ψ hΨ).trans hbudget)

def queryPotential (coeff : L → ℝ) (g : L → X → ℝ) (a : L → ℝ) (x : X) : ℝ :=
  ∑ l, coeff l * (g l x - a l)

theorem queryPotential_sum (P : WeightedPointSet X)
    (coeff : L → ℝ) (g : L → X → ℝ) (a : L → ℝ) :
    P.sum (queryPotential coeff g a) = ∑ l, coeff l * (P.sum (g l) - P.mass * a l) := by
  change P.sum (fun x => ∑ l, coeff l * (g l x - a l)) = _
  rw [weighted_sum_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [WeightedPointSet.sum_const_mul, WeightedPointSet.sum_sub, WeightedPointSet.sum_const]

/-- Constants in the potential cancel because capacitated coresets have exact mass. -/
theorem queryPotential_comparison (P Q : WeightedPointSet X)
    (hmass : Q.mass = P.mass) (coeff : L → ℝ) (g : L → X → ℝ) (a e : L → ℝ)
    (hcoeff : ∀ l, 0 ≤ coeff l)
    (hcompare : ∀ l, |Q.sum (g l) - P.sum (g l)| ≤ e l) :
    |Q.sum (queryPotential coeff g a) - P.sum (queryPotential coeff g a)| ≤
      ∑ l, coeff l * e l := by
  have heq : Q.sum (queryPotential coeff g a) - P.sum (queryPotential coeff g a) =
      ∑ l, coeff l * (Q.sum (g l) - P.sum (g l)) := by
    rw [queryPotential_sum, queryPotential_sum, ← Finset.sum_sub_distrib, hmass]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [heq]
  calc
    |∑ l, coeff l * (Q.sum (g l) - P.sum (g l))| ≤
        ∑ l, |coeff l * (Q.sum (g l) - P.sum (g l))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, coeff l * e l := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul, abs_of_nonneg (hcoeff l)]
      exact mul_le_mul_of_nonneg_left (hcompare l) (hcoeff l)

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

def priceSum (h β : Fin k → ℝ) : ℝ := ∑ i, h i * β i

def pricedCost (P : WeightedPointSet X) (c : X → Fin k → ℝ)
    (β : Fin k → ℝ) (γ : ℝ) : ℝ :=
  ordinaryCost P (fun x i => γ * c x i + β i)

theorem Assignment.cost_affine {P : WeightedPointSet X} {h : Fin k → ℝ}
    (a : Assignment P h) (c : X → Fin k → ℝ) (β : Fin k → ℝ) (γ : ℝ) :
    a.cost (fun x i => γ * c x i + β i) = γ * a.cost c + priceSum h β := by
  have hprice : (∑ x : P.support, ∑ i, a.entry x i * β i) = priceSum h β := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, a.col_sum]
    rfl
  have hrow (x : P.support) :
      (∑ i, a.entry x i * (γ * c x i + β i)) =
        γ * (∑ i, a.entry x i * c x i) + ∑ i, a.entry x i * β i := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold Assignment.cost
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hprice]

theorem priced_le_transport_add [Nonempty (Fin k)] (P : WeightedPointSet X)
    (c : X → Fin k → ℝ) (β : Fin k → ℝ) (γ : ℝ) (hγ : 0 < γ)
    {h : Fin k → ℝ} (hh : FeasibleLoad P.mass h) :
    pricedCost P c β γ ≤ γ * transportCost P c h + priceSum h β := by
  have hb : (pricedCost P c β γ - priceSum h β) / γ ≤ transportCost P c h := by
    apply le_transportCost P hh c
    intro a
    have ha := ordinary_le_assignment P (fun x i => γ * c x i + β i) a
    rw [a.cost_affine] at ha
    apply (div_le_iff₀ hγ).2
    change pricedCost P c β γ ≤ _ at ha
    linarith
  have hb' := (div_le_iff₀ hγ).1 hb
  linarith

theorem exists_priced_assignment [Nonempty (Fin k)] (P : WeightedPointSet X)
    (c : X → Fin k → ℝ) (β : Fin k → ℝ) (γ : ℝ) :
    ∃ h : Fin k → ℝ, ∃ a : Assignment P h,
      FeasibleLoad P.mass h ∧ pricedCost P c β γ = γ * a.cost c + priceSum h β := by
  obtain ⟨h, a, hh, ha⟩ := exists_minimizing_assignment P (fun x i => γ * c x i + β i)
  refine ⟨h, a, hh, ?_⟩
  rw [a.cost_affine] at ha
  exact ha.symm

/-- The sandwich `V_P(1-eps) <= V_Q(1) <= V_P(1+eps)` from the paper. -/
theorem priced_sandwich [Nonempty (Fin k)] (P Q : WeightedPointSet X)
    (c : X → Fin k → ℝ) (hc : ∀ x i, 0 ≤ c x i)
    (β : Fin k → ℝ) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hmass : Q.mass = P.mass)
    (hcore : ∀ h, FeasibleLoad P.mass h →
      |transportCost Q c h - transportCost P c h| ≤ ε * transportCost P c h) :
    pricedCost P c β (1 - ε) ≤ pricedCost Q c β 1 ∧
      pricedCost Q c β 1 ≤ pricedCost P c β (1 + ε) := by
  constructor
  · obtain ⟨h, a, hhQ, ha⟩ := exists_priced_assignment Q c β 1
    have hhP : FeasibleLoad P.mass h := by rw [← hmass]; exact hhQ
    have hp := priced_le_transport_add P c β (1 - ε) (sub_pos.mpr hε₁) hhP
    have hlow := (abs_le.mp (hcore h hhP)).1
    have hupper := transportCost_le_assignment Q hc a
    linarith
  · obtain ⟨h, a, hhP, ha⟩ := exists_priced_assignment P c β (1 + ε)
    have hhQ : FeasibleLoad Q.mass h := by rw [hmass]; exact hhP
    have hp := priced_le_transport_add Q c β 1 (by norm_num) hhQ
    have hupper := (abs_le.mp (hcore h hhP)).2
    have ha' := transportCost_le_assignment P hc a
    have hmul := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 1 + ε by linarith)
    linarith

theorem finiteMin_backward_increment [Nonempty (Fin k)]
    (a b : Fin k → ℝ) (ε : ℝ) (j : Fin k)
    (hj : (1 - ε) * a j + b j = finiteMin (fun i => (1 - ε) * a i + b i)) :
    finiteMin (fun i => a i + b i) -
      finiteMin (fun i => (1 - ε) * a i + b i) ≤ ε * a j := by
  have h := finiteMin_le (fun i => a i + b i) j
  rw [← hj]
  linarith

/-- The slope of the lower envelope of affine functions decreases. -/
theorem finiteMin_forward_increment [Nonempty (Fin k)]
    (a b : Fin k → ℝ) (ε : ℝ) (hε : 0 < ε) (j : Fin k)
    (hj : (1 - ε) * a j + b j = finiteMin (fun i => (1 - ε) * a i + b i)) :
    finiteMin (fun i => (1 + ε) * a i + b i) -
      finiteMin (fun i => a i + b i) ≤ ε * a j := by
  obtain ⟨i, hi⟩ := finiteMin_attained (fun i => a i + b i)
  have hminus := finiteMin_le (fun i => (1 - ε) * a i + b i) i
  have hone := finiteMin_le (fun i => a i + b i) j
  rw [← hj] at hminus
  rw [← hi] at hone
  have hcost : a i ≤ a j := by nlinarith
  have hplus := finiteMin_le (fun i => (1 + ε) * a i + b i) i
  rw [← hi]
  have hscaled := mul_le_mul_of_nonneg_left hcost (le_of_lt hε)
  linarith

/-- The generic finite-cost version of Lemma 10.5. -/
theorem priced_comparison [Nonempty (Fin k)] (P Q : WeightedPointSet X)
    (c : X → Fin k → ℝ) (hc : ∀ x i, 0 ≤ c x i)
    (β : Fin k → ℝ) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hmass : Q.mass = P.mass)
    (hcore : ∀ h, FeasibleLoad P.mass h →
      |transportCost Q c h - transportCost P c h| ≤ ε * transportCost P c h)
    (choose : X → Fin k)
    (hchoose : ∀ x ∈ P.support,
      (1 - ε) * c x (choose x) + β (choose x) =
        finiteMin (fun i => (1 - ε) * c x i + β i)) :
    |pricedCost Q c β 1 - pricedCost P c β 1| ≤
      ε * P.sum (fun x => c x (choose x)) := by
  have hs := priced_sandwich P Q c hc β ε (le_of_lt hε₀) hε₁ hmass hcore
  have hback : pricedCost P c β 1 - pricedCost P c β (1 - ε) ≤
      ε * P.sum (fun x => c x (choose x)) := by
    have h := P.sum_mono (fun x hx =>
      finiteMin_backward_increment (c x) β ε (choose x) (hchoose x hx))
    simpa [pricedCost, ordinaryCost, one_mul,
      WeightedPointSet.sum_sub, WeightedPointSet.sum_const_mul] using h
  have hforward : pricedCost P c β (1 + ε) - pricedCost P c β 1 ≤
      ε * P.sum (fun x => c x (choose x)) := by
    have h := P.sum_mono (fun x hx =>
      finiteMin_forward_increment (c x) β ε hε₀ (choose x) (hchoose x hx))
    simpa [pricedCost, ordinaryCost, one_mul,
      WeightedPointSet.sum_sub, WeightedPointSet.sum_const_mul] using h
  exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Lemma 10.5, for the Euclidean coreset definition in this project. -/
theorem lemma10_5_priced_comparison {d K m : ℕ}
    {P Q : WeightedPointSet (Euclidean d)} {z ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hcore : IsCapacitatedCoreset P Q K z ε)
    (hm : 0 < m) (hmK : m ≤ K) (C : Fin m → Euclidean d) (β : Fin m → ℝ)
    (choose : Euclidean d → Fin m)
    (hchoose : ∀ x ∈ P.support,
      (1 - ε) * euclideanCost z C x (choose x) + β (choose x) =
        finiteMin (fun i => (1 - ε) * euclideanCost z C x i + β i)) :
    |pricedCost Q (euclideanCost z C) β 1 - pricedCost P (euclideanCost z C) β 1| ≤
      ε * P.sum (fun x => euclideanCost z C x (choose x)) := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact priced_comparison P Q _ (euclideanCost_nonneg z C) β ε hε₀ hε₁ hcore.1
    (hcore.2 m hm hmK C) choose hchoose

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq L] {J : L → Type*}
    [∀ l, Fintype (J l)] [∀ l, Nonempty (J l)]

def familyRadius (c : ∀ l, J l → V → ℝ) (height : L → ℝ) (l : L) (y : V → ℝ) :=
  finiteMin (fun j => liftedRadius y (c l j) (height l))

def localizationPotential (c : ∀ l, J l → V → ℝ) (height weight ρ : L → ℝ)
    (z : ℝ) (y : V → ℝ) :=
  ∑ l, weight l * ρ l ^ (2-z) * ((familyRadius c height l y)^z - (ρ l)^z)

/-- Equation (28) after minimizing independently over the center families.
Here p assigns the projected barycenter to each tuple of centers. -/
theorem localizationPotential_growth (o : L) (c : ∀ l, J l → V → ℝ)
    (height weight ρ : L → ℝ) (p : (∀ l, J l) → V → ℝ) (z : ℝ) (hz : 1 ≤ z)
    (hw : ∀ l, 0 ≤ weight l) (hw₀ : 1/2 ≤ weight o) (hweightSum : ∑ l, weight l = 1)
    (hρ : ∀ l, 0 < ρ l) (hρ₀ : ρ o ≤ 3) (hheight : height o = 1)
    (hbar : ∀ a i, ∑ l, weight l * c l (a l) i = p a i)
    (hrad : ∀ a l, liftedRadius (p a) (c l (a l)) (height l) = ρ l)
    (y : V → ℝ) :
    let D := finiteMin (fun a => Real.sqrt (squaredDistance y (p a)))
    z/48 * min (D^2) D ≤ localizationPotential c height weight ρ z y := by
  classical
  let D := finiteMin (fun a => Real.sqrt (squaredDistance y (p a)))
  have hn : 0 ≤ D := le_finiteMin _ _ (fun _ => Real.sqrt_nonneg _)
  choose a ha using fun l => finiteMin_attained (fun j => liftedRadius y (c l j) (height l))
  have hD : D ≤ Real.sqrt (squaredDistance y (p a)) := finiteMin_le _ a
  have hs : D^2 ≤ squaredDistance y (p a) :=
    (pow_le_pow_left₀ hn hD 2).trans_eq (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))
  change z/48 * min (D^2) D ≤ _
  calc
    _ ≤ z/48 * min (squaredDistance y (p a)) (Real.sqrt (squaredDistance y (p a))) :=
      mul_le_mul_of_nonneg_left (min_le_min hs hD) (by positivity)
    _ ≤ localizationBranch weight height (fun l => c l (a l)) z (p a) y :=
      localizationBranch_growth o weight height _ z _ _ hz hweightSum hw hw₀ (hbar a) hheight
        (fun l => (hrad a l).symm ▸ hρ l) ((hrad a o).symm ▸ hρ₀)
    _ = _ := by
      unfold localizationBranch localizationPotential familyRadius
      simp_rw [hrad a, ha]

/-- The scalar cost of a circle perturbation. -/
theorem localization_circle_upper (z ρ R τ : ℝ) (hz : 1 ≤ z)
    (hρ : 1 ≤ ρ) (hτ : τ^2 ≤ 1) (hR : 0 ≤ R) (hR₂ : R^2 ≤ ρ^2 + τ^2) :
    ρ^(2-z) * (R^z-ρ^z) ≤ (2^z-1)*τ^2 := by
  have hp : 0 < ρ := by linarith
  have hp₂ : 0 < ρ^2 := by positivity
  let s := τ^2 / ρ^2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := (div_le_one₀ hp₂).mpr (by nlinarith)
  have hquot : R/ρ ≤ 1+s := by
    rw [div_le_iff₀ hp]
    have he : (1+s)*ρ = (ρ^2+τ^2)/ρ := by dsimp [s]; field_simp <;> ring
    rw [he,le_div_iff₀ hp]
    nlinarith [sq_nonneg (R-ρ),sq_nonneg τ]
  have hconv := (convexOn_rpow hz).2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (sub_nonneg.mpr hs₁) hs
    (show 1-s+s=1 by ring)
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at hconv
  rw [show 1-s+s*2=1+s by ring] at hconv
  have hR' := (Real.rpow_le_rpow (div_nonneg hR hp.le) hquot (by linarith : 0 ≤ z)).trans hconv
  rw [Real.div_rpow hR hp.le] at hR'
  have h := mul_le_mul_of_nonneg_left hR' hp₂.le
  have he : ρ^(2-z) = ρ^2/ρ^z := by rw [Real.rpow_sub hp,Real.rpow_two]
  rw [he]
  dsimp only [s] at h
  field_simp [hp.ne',(Real.rpow_pos_of_pos hp z).ne'] at h ⊢
  nlinarith only [h]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset

/-- Lemma 10.5 at zero prices. Every input tie gives the same unpriced cost. -/
theorem localization_nearest_comparison {d k m : ℕ} {z ε : ℝ}
    {P Q : WeightedPointSet (Euclidean d)} (he : 0 < ε) (h₁ : ε < 1)
    (hc : IsCapacitatedCoreset P Q k z ε) (hm : 0 < m) (hmk : m ≤ k)
    (C : Fin m → Euclidean d) :
    let g := fun x => finiteMin (euclideanCost z C x)
    |Q.sum g - P.sum g| ≤ ε * P.sum g := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  choose a ha using fun x => finiteMin_attained (euclideanCost z C x)
  have hf (x : Euclidean d) :
      (1-ε)*euclideanCost z C x (a x) + (0:Fin m → ℝ) (a x) =
        finiteMin (fun i => (1-ε)*euclideanCost z C x i + (0:Fin m → ℝ) i) := by
    simp only [Pi.zero_apply, add_zero]
    apply le_antisymm
    · apply le_finiteMin
      intro i
      rw [ha x]
      exact mul_le_mul_of_nonneg_left (finiteMin_le _ i) (by linarith)
    · exact finiteMin_le _ (a x)
  have h := lemma10_5_priced_comparison he h₁ hc hm hmk C 0 a (fun x _ => hf x)
  simpa only [pricedCost, ordinaryCost, Pi.zero_apply, one_mul, add_zero, ha] using h

/-- Summing the zero-price estimates for the localization potential gives
its budget on Q in terms of its value on P and the ideal squared radii. -/
theorem localization_weighted_budget {X L : Type*} [Fintype L]
    (P Q : WeightedPointSet X) (weight ρ : L → ℝ) (g : L → X → ℝ)
    (z ε : ℝ) (hmass : Q.mass = P.mass) (hweight : ∀ l, 0 ≤ weight l)
    (hρ : ∀ l, 0 < ρ l)
    (hcompare : ∀ l, |Q.sum (g l)-P.sum (g l)| ≤ ε * P.sum (g l)) :
    let Ψ := queryPotential (fun l => weight l * ρ l ^ (2-z)) g (fun l => ρ l^z)
    Q.sum Ψ ≤ (1+ε)*P.sum Ψ + ε*P.mass*∑ l, weight l*(ρ l)^2 := by
  let a l := weight l * ρ l^(2-z)
  have ha l : 0 ≤ a l := mul_nonneg (hweight l) (Real.rpow_nonneg (hρ l).le _)
  let Ψ := queryPotential a g (fun l => ρ l^z)
  have h := (abs_le.mp (queryPotential_comparison P Q hmass a g (fun l => (ρ l)^z) (fun l => ε*P.sum (g l)) ha hcompare)).2
  change Q.sum Ψ - P.sum Ψ ≤ _ at h
  have hsplit : ∑ l, a l * (ε*P.sum (g l)) =
      ε*(P.sum Ψ + P.mass * ∑ l, weight l*(ρ l)^2) := by
    dsimp only [Ψ]
    rw [queryPotential_sum, mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro l _
    have hr : ρ l^(2-z) * ρ l^z = (ρ l)^2 := by
      rw [← Real.rpow_add (hρ l),sub_add_cancel,Real.rpow_two]
    dsimp only [a]
    linear_combination ε*P.mass*weight l*hr
  rw [hsplit] at h
  change Q.sum Ψ ≤ (1+ε)*P.sum Ψ + _
  linarith

/-- Equations (28)–(29), with explicit constants. The two distance
conditions concern actual input and coreset support points. -/
theorem localization_mass_from_growth {X L : Type*} [Fintype L]
    (P Q : WeightedPointSet X) (far : Set X) (D : X → ℝ)
    (weight ρ : L → ℝ) (g : L → X → ℝ) (z ε η τ : ℝ)
    (hz : 1 ≤ z) (he : 0 < ε) (h₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hτ : τ^2 ≤ ε) (hmass : Q.mass = P.mass) (hweightSum : ∑ l, weight l = 1)
    (hw : ∀ l, 0 ≤ weight l) (hρ : ∀ l, 1 ≤ ρ l)
    (hcompare : ∀ l, |Q.sum (g l)-P.sum (g l)| ≤ ε * P.sum (g l))
    (hcircle : ∀ l x, x ∈ P.support → ∃ R : ℝ, 0 ≤ R ∧
      R^2 ≤ (ρ l)^2 + τ^2 ∧ g l x ≤ R^z)
    (hD : ∀ x, 0 ≤ D x) (hfar : ∀ x ∈ Q.support, x ∈ far → 3*η/4 ≤ D x)
    (hgrowth : ∀ x ∈ Q.support, z/48*min ((D x)^2) (D x) ≤
      queryPotential (fun l => weight l * ρ l ^ (2-z)) g (fun l => ρ l^z) x) :
    (Q.restrict far).mass ≤ ε * P.mass * (2*(2^z-1) + ∑ l, weight l*(ρ l)^2) /
      (z/48 * (3*η/4)^2) := by
  let Ψ := queryPotential (fun l => weight l * ρ l^(2-z)) g (fun l => ρ l^z)
  have hz' : 0 < z := by linarith
  have hpow : 0 ≤ (2:ℝ)^z-1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hz'.le)
  have hpoint (x : X) (hx : x ∈ P.support) : Ψ x ≤ (2^z-1)*τ^2 := by
    calc
      _ ≤ ∑ l, weight l * ((2^z-1)*τ^2) := by
        apply sum_le_sum
        intro l _
        obtain ⟨R,hR,hR₂,hl⟩ := hcircle l x hx
        have h := localization_circle_upper z (ρ l) R τ hz (hρ l) (hτ.trans h₁) hR hR₂
        have hc : 0 ≤ ρ l^(2-z) := Real.rpow_nonneg (by linarith [hρ l]) _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (sub_le_sub_right hl _) hc).trans h) (hw l)
      _ = _ := by rw [← sum_mul, hweightSum,one_mul]
  have hP := P.sum_mono (f := Ψ) (g := fun _ => (2^z-1)*τ^2) hpoint
  rw [WeightedPointSet.sum_const] at hP
  have hQ := localization_weighted_budget P Q weight ρ g z ε hmass hw
    (fun l => by linarith [hρ l]) hcompare
  change Q.sum Ψ ≤ (1+ε)*P.sum Ψ + _ at hQ
  apply mass_localization_from_potential Q far Ψ _ _ (by positivity)
  · intro x hx
    exact (mul_nonneg (by positivity) (le_min (sq_nonneg _) (hD x))).trans (hgrowth x hx)
  · intro x hx hf
    have ht := hfar x hx hf
    have hs : 0 ≤ 3*η/4 := by positivity
    have hsmall : 3*η/4 ≤ 1 := by linarith
    apply le_trans _ (hgrowth x hx)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_min (pow_le_pow_left₀ hs ht 2) (by nlinarith only [ht,mul_nonneg hs (sub_nonneg.mpr hsmall)])
  · have hn := P.mass_nonneg
    have h := hP.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hτ hpow) hn)
    have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+ε by linarith)
    have hconst := mul_nonneg (sub_nonneg.mpr h₁) (mul_nonneg hn (mul_nonneg hpow he.le))
    nlinarith only [hQ,hb,hconst]

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def cubeSign (b : Bool) : ℝ := if b then 1 else -1

theorem cubeSign_sq (b : Bool) : cubeSign b ^ 2 = 1 := by
  cases b <;> norm_num [cubeSign]

theorem cubeSign_injective : Function.Injective cubeSign := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · norm_num [cubeSign] at hab
  · norm_num [cubeSign] at hab
  · rfl

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset

/-- Five mutually orthogonal coordinate blocks: cluster, row, copy, pattern
and the unused coordinates (which include the circle and the reserve). -/
abbrev GridAxis (B q D d : ℕ) (E : Type*) := Fin B ⊕ (Fin q ⊕ (Fin D ⊕ (Fin d ⊕ E)))
abbrev GridFamily (D d : ℕ) := Bool ⊕ (Fin D ⊕ Fin d)
abbrev GridChoices (B q D d : ℕ) : GridFamily D d → Type
  | .inl false => Fin B
  | .inl true => Fin q
  | .inr _ => Bool

instance (B q D d : ℕ) (l : GridFamily D d) : Fintype (GridChoices B q D d l) := by
  cases l with
  | inl b => cases b <;> exact inferInstanceAs (Fintype (Fin _))
  | inr _ => exact inferInstanceAs (Fintype Bool)
instance (B q D d : ℕ) [NeZero B] [NeZero q] (l : GridFamily D d) :
    Nonempty (GridChoices B q D d l) := by
  cases l with
  | inl b => cases b
             · exact ⟨(0 : Fin B)⟩
             · exact ⟨(0 : Fin q)⟩
  | inr _ => exact ⟨false⟩

def gridBlocks {B q D d : ℕ} {E : Type*}
    (b : Fin B → ℝ) (i : Fin q → ℝ) (a : Fin D → ℝ) (s : Fin d → ℝ) (v : E → ℝ) :
    GridAxis B q D d E → ℝ := Sum.elim b (Sum.elim i (Sum.elim a (Sum.elim s v)))

def spike {I : Type*} [DecidableEq I] (i : I) (t : ℝ) (j : I) := if j= i then t else 0

theorem grid_dot {B q D d : ℕ} {E : Type*} [Fintype E]
    (b b' : Fin B → ℝ) (i i' : Fin q → ℝ) (a a' : Fin D → ℝ)
    (s s' : Fin d → ℝ) (v v' : E → ℝ) :
    dot (gridBlocks b i a s v) (gridBlocks b' i' a' s' v') =
      dot b b' + (dot i i' + (dot a a' + (dot s s' + dot v v'))) := by
  simp [dot, gridBlocks, Fintype.sum_sum_type]

theorem dot_spike_right {I : Type*} [Fintype I] [DecidableEq I]
    (y : I → ℝ) (i : I) (t : ℝ) : dot y (spike i t) = y i*t := by
  simp [dot,spike,mul_ite]
theorem spike_norm_sq {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (t : ℝ) : dot (spike i t) (spike i t) = t^2 := by
  rw [dot_spike_right]; simp [spike,pow_two]

def gridSigns {d : ℕ} (x : Fin d → Bool) (r : ℝ) (i : Fin d) :=
  r * cubeSign (x i) / Real.sqrt d

theorem gridSigns_norm_sq {d : ℕ} [NeZero d] (x : Fin d → Bool) (r : ℝ) :
    dot (gridSigns x r) (gridSigns x r) = r^2 := by
  have h : ∀ i, gridSigns x r i * gridSigns x r i = r^2/(d:ℝ) := by
    intro i
    dsimp only [gridSigns]
    rw [← sq, div_pow, mul_pow, cubeSign_sq, Real.sq_sqrt (Nat.cast_nonneg d), mul_one]
  simp only [dot,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [NeZero.ne d]

variable {B q D d : ℕ} {E : Type*}
abbrev GridTuple (B q D d : ℕ) := ∀ l, GridChoices B q D d l

/-- The ideal location (22) associated with a tuple of centers. -/
def gridIdeal (t ξ : ℝ) (a : GridTuple B q D d) : GridAxis B q D d E → ℝ :=
  gridBlocks (spike (a (.inl false)) t) (spike (a (.inl true)) 1)
    (gridSigns (fun r => a (.inr (.inl r))) 1)
    (gridSigns (fun r => a (.inr (.inr r))) ξ) 0

def gridWeight (T ξ : ℝ) : GridFamily D d → ℝ
  | .inl false => 1 - (1+Real.sqrt D+ξ*Real.sqrt d)/T
  | .inl true => 1/T
  | .inr (.inl _) => 1/(T*Real.sqrt D)
  | .inr (.inr _) => ξ/(T*Real.sqrt d)

def gridHeight : GridFamily D d → ℝ
  | .inl false => 1
  | _ => 0

def gridCenter (T t ξ : ℝ) (l : GridFamily D d) (j : GridChoices B q D d l) :
    GridAxis B q D d E → ℝ := match l, j with
  | .inl false, b => gridBlocks (spike b (t / gridWeight (D:=D) (d:=d) T ξ (.inl false))) 0 0 0 0
  | .inl true, i => gridBlocks 0 (spike i T) 0 0 0
  | .inr (.inl r), s => gridBlocks 0 0 (spike r (T*cubeSign s)) 0 0
  | .inr (.inr r), s => gridBlocks 0 0 0 (spike r (T*cubeSign s)) 0

def gridLocalizationT (D d : ℕ) (t ξ : ℝ) := 8*t*(1+Real.sqrt D+ξ*Real.sqrt d)

theorem grid_base_weight (t ξ : ℝ) (ht : 2 ≤ t) (hξ : 0 ≤ ξ) :
    gridWeight (D:=D) (d:=d) (gridLocalizationT D d t ξ) ξ (.inl false) = 1-1/(8*t) := by
  have hp : 0 < 1+Real.sqrt D+ξ*Real.sqrt d := by positivity
  unfold gridLocalizationT gridWeight
  field_simp

theorem grid_weight_sum [NeZero D] [NeZero d] (T ξ : ℝ) (hT : 0 < T) :
    ∑ l : GridFamily D d, gridWeight T ξ l = 1 := by
  have hD : 0 < Real.sqrt (D:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D))
  have hd : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  simp only [Fintype.sum_sum_type,Fintype.sum_bool,gridWeight,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hs (m : ℕ) (h : 0 < Real.sqrt (m:ℝ)) (v : ℝ) :
      (m:ℝ)*(v/(T*Real.sqrt m)) = v*Real.sqrt m/T := by
    field_simp
    linear_combination -v*Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)
  rw [hs D hD, hs d hd]
  ring

theorem grid_barycenter [NeZero D] [NeZero d] (T t ξ : ℝ) (hT : 0 < T)
    (hbase : 0 < gridWeight (D:=D) (d:=d) T ξ (.inl false))
    (a : GridTuple B q D d) (v : GridAxis B q D d E) :
    ∑ l : GridFamily D d, gridWeight T ξ l * gridCenter T t ξ l (a l) v =
      gridIdeal t ξ a v := by
  have hD : 0 < Real.sqrt (D:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D))
  have hd : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  rcases v with b|i|r|s|e
  all_goals simp only [Fintype.sum_sum_type,Fintype.sum_bool,gridCenter,gridIdeal,gridBlocks,
    Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,zero_add]
  · unfold spike
    split <;> simp_all [hbase.ne'] <;> field_simp
  · simp [gridWeight,spike,mul_ite,hT.ne']
  · simp [gridWeight,spike,gridSigns,mul_ite,hT.ne',hD.ne',eq_comm]
    <;> field_simp <;> ring
  · simp [gridWeight,spike,gridSigns,mul_ite,hT.ne',hd.ne',eq_comm]
    <;> field_simp <;> ring

theorem gridIdeal_norm_sq [NeZero D] [NeZero d] [Fintype E] (t ξ : ℝ)
    (a : GridTuple B q D d) : normSq (gridIdeal (E:=E) t ξ a) = t^2 + 2 + ξ^2 := by
  simp only [normSq,gridIdeal,grid_dot,spike_norm_sq,gridSigns_norm_sq]
  have hz : dot (0:E → ℝ) 0 = 0 := by simp [dot]
  rw [hz]; ring

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D d : ℕ} {E : Type*} [Fintype E]

theorem grid_dot_zero {I : Type*} [Fintype I] (x : I → ℝ) : dot x 0 = 0 := by simp [dot]

def gridCenterScale (T t ξ : ℝ) : GridFamily D d → ℝ
  | .inl false => t / gridWeight (D:=D) (d:=d) T ξ (.inl false)
  | _ => T
def gridAlignment (T t ξ : ℝ) : GridFamily D d → ℝ
  | .inl false => t * gridCenterScale (D:=D) (d:=d) T t ξ (.inl false)
  | .inl true => T
  | .inr (.inl _) => T/Real.sqrt D
  | .inr (.inr _) => ξ*T/Real.sqrt d

private theorem gridCenter_norm_sq (T t ξ : ℝ) (l : GridFamily D d) (j : GridChoices B q D d l) :
    normSq (gridCenter (E:=E) T t ξ l j) = gridCenterScale T t ξ l ^ 2 := by
  rcases l with b|r|s
  · cases b <;> simp [normSq,gridCenter,grid_dot,grid_dot_zero,spike_norm_sq,gridCenterScale] <;> simp [dot,spike,ite_mul,mul_ite,pow_two]
  · simp [normSq,gridCenter,grid_dot,grid_dot_zero,spike_norm_sq,gridCenterScale,mul_pow,cubeSign_sq]
  · simp [normSq,gridCenter,grid_dot,grid_dot_zero,spike_norm_sq,gridCenterScale,mul_pow,cubeSign_sq]

private theorem gridIdeal_dot_center (T t ξ : ℝ) (l : GridFamily D d) (a : GridTuple B q D d) :
    dot (gridIdeal (E:=E) t ξ a) (gridCenter T t ξ l (a l)) = gridAlignment T t ξ l := by
  rcases l with b|r|s
  · cases b <;> simp [gridIdeal,gridCenter,grid_dot,grid_dot_zero,dot_spike_right,spike,
      gridAlignment,gridCenterScale] <;> simp [dot,spike,ite_mul,mul_ite]
  · cases h : (a (.inr (.inl r)) : Bool) <;>
      simp [gridIdeal,gridCenter,grid_dot,grid_dot_zero,dot_spike_right,gridSigns,gridAlignment,h,cubeSign]
      <;> ring
  · cases h : (a (.inr (.inr s)) : Bool) <;>
      simp [gridIdeal,gridCenter,grid_dot,grid_dot_zero,dot_spike_right,gridSigns,gridAlignment,h,cubeSign]
      <;> ring

def gridRadius (T t ξ : ℝ) (l : GridFamily D d) : ℝ :=
  Real.sqrt (t^2+2+ξ^2 + gridCenterScale T t ξ l^2 - 2*gridAlignment T t ξ l + gridHeight l^2)

theorem gridRadius_realized [NeZero D] [NeZero d] (T t ξ : ℝ) (a : GridTuple B q D d)
    (l : GridFamily D d) :
    liftedRadius (gridIdeal (E:=E) t ξ a) (gridCenter T t ξ l (a l)) (gridHeight l) =
      gridRadius T t ξ l := by
  simp only [liftedRadius, squaredDistance_eq, gridIdeal_norm_sq, gridCenter_norm_sq,
    gridIdeal_dot_center,gridRadius]

theorem grid_sqrt_ge_one (n : ℕ) [NeZero n] : 1 ≤ Real.sqrt (n:ℝ) := by
  rw [Real.one_le_sqrt]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)

theorem gridRadius_bounds [NeZero D] [NeZero d] (t ξ : ℝ) (ht : 2 ≤ t)
    (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) :
    let T := gridLocalizationT D d t ξ
    let ρ := gridRadius (D:=D) (d:=d) T t ξ
    (∀ l, 1 ≤ ρ l) ∧ ρ (.inl false) ≤ 3 ∧
    (∀ l, l ≠ .inl false → (ρ l)^2 ≤ 4*T^2) := by
  let T := gridLocalizationT D d t ξ
  let w := gridWeight (D:=D) (d:=d) T ξ (.inl false)
  have hw : w = 1-1/(8*t) := grid_base_weight _ _ ht hξ
  have ht' : 0 < t := by linarith
  have hw₀ : 1/2 ≤ w := by rw [hw]; have h := (div_le_iff₀ (by positivity : 0 < 8*t)).2
                                              (show 1 ≤ (1/2)*(8*t) by linarith); linarith
  have hw' : 0 < w := by linarith
  have hwt : t-w*t = 1/8 := by rw [hw]; field_simp <;> ring
  have hgap : t/w-t = (1/8)/w := by field_simp; linarith
  have hg₀ : 0 ≤ t/w-t := by rw [hgap]; positivity
  have hg₁ : t/w-t ≤ 2 := by rw [hgap]; exact (div_le_iff₀ hw').2 (by linarith)
  have hbase : gridRadius (D:=D) (d:=d) T t ξ (.inl false) =
      Real.sqrt (3+ξ^2+(t/w-t)^2) := by
    unfold gridRadius gridHeight gridCenterScale gridAlignment
    change Real.sqrt _ = Real.sqrt _
    congr 1
    dsimp [w,gridCenterScale]
    ring
  have hD := grid_sqrt_ge_one D
  have hd := grid_sqrt_ge_one d
  have hT₀ : 8*t ≤ T := by
    dsimp [T,gridLocalizationT]
    apply le_mul_of_one_le_right (by positivity)
    linarith [mul_nonneg hξ (Real.sqrt_nonneg (d:ℝ)), Real.sqrt_nonneg (D:ℝ)]
  have hT : 0 ≤ T := by linarith
  have hs (l : GridFamily D d) (hl : l ≠ .inl false) :
      gridCenterScale (D:=D) (d:=d) T t ξ l = T ∧ gridHeight l = 0 ∧
      0 ≤ gridAlignment T t ξ l ∧ gridAlignment T t ξ l ≤ T := by
    rcases l with b|r|s
    · cases b <;> simp_all [gridCenterScale,gridHeight,gridAlignment]
    · simp only [gridCenterScale,gridHeight,gridAlignment,true_and]
      exact ⟨by positivity, div_le_self hT hD⟩
    · simp only [gridCenterScale,gridHeight,gridAlignment,true_and]
      exact ⟨by positivity,(div_le_self (mul_nonneg hξ hT) hd).trans (mul_le_of_le_one_left hT hξ₁)⟩
  have hnonbase (l : GridFamily D d) (hl : l ≠ .inl false) :
      1 ≤ (gridRadius T t ξ l)^2 ∧ (gridRadius T t ξ l)^2 ≤ 4*T^2 := by
    obtain ⟨hS,hh,ha,hb⟩ := hs l hl
    have hlo : 1 ≤ t^2+2+ξ^2+T^2-2*gridAlignment T t ξ l := by nlinarith [sq_nonneg (T-1),sq_nonneg t,sq_nonneg ξ]
    rw [gridRadius,hS,hh,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sq_sqrt (by linarith)]
    constructor
    · exact hlo
    · have hcmp := pow_le_pow_left₀ (by positivity : 0 ≤ 8*t) hT₀ 2
      nlinarith [mul_nonneg (sub_nonneg.mpr hξ₁) (by linarith : 0 ≤ 1+ξ),
        mul_nonneg (by linarith : 0 ≤ t-2) (by linarith : 0 ≤ t+2)]
  refine ⟨fun l => ?_, ?_, fun l hl => (hnonbase l hl).2⟩
  · by_cases h : l = .inl false
    · rw [h,hbase,Real.one_le_sqrt]
      nlinarith [sq_nonneg ξ,sq_nonneg (t/w-t)]
    · have h := (hnonbase l h).1
      change 1 ≤ gridRadius T t ξ l
      have hn : 0 ≤ gridRadius T t ξ l := Real.sqrt_nonneg _
      exact (sq_le_sq₀ zero_le_one hn).mp (by simpa only [one_pow] using h)
  · rw [hbase, Real.sqrt_le_left (by norm_num)]
    nlinarith [pow_le_pow_left₀ hg₀ hg₁ 2, pow_le_pow_left₀ hξ hξ₁ 2]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
theorem grid_weight_nonneg {D d : ℕ} (t ξ : ℝ) (ht : 2 ≤ t) (hξ : 0 ≤ ξ) :
    ∀ l : GridFamily D d, 0 ≤ gridWeight (gridLocalizationT D d t ξ) ξ l := by
  have ht₀ : 0 ≤ t := by linarith
  intro l
  rcases l with b|r|s
  · cases b
    · rw [grid_base_weight _ _ ht hξ]
      have ht' : 0 < t := by linarith
      have h := (div_le_one₀ (by positivity : 0 < 8*t)).2 (by linarith : 1 ≤ 8*t)
      linarith
    · dsimp [gridWeight,gridLocalizationT]
      positivity
  · dsimp [gridWeight,gridLocalizationT]
    positivity
  · dsimp [gridWeight,gridLocalizationT]
    positivity

/-- The ideal input budget of the center table in the proof of (29). -/
theorem grid_radii_budget (D d : ℕ) [NeZero D] [NeZero d] (t ξ : ℝ)
    (ht : 2 ≤ t) (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hξd : ξ*Real.sqrt d ≤ 1) :
    let T := gridLocalizationT D d t ξ
    ∑ l : GridFamily D d, gridWeight T ξ l * gridRadius T t ξ l ^ 2 ≤ 300*t*D := by
  let A := 1+Real.sqrt D+ξ*Real.sqrt d
  let T := gridLocalizationT D d t ξ
  let w := gridWeight (D:=D) (d:=d) T ξ
  let ρ := gridRadius (D:=D) (d:=d) T t ξ
  let o : GridFamily D d := .inl false
  have ht' : 0 < t := by linarith
  have hD := grid_sqrt_ge_one D
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne D)
  have ha : 0 < A := by dsimp [A]; positivity
  have hT : 0 < T := by change 0 < 8*t*A; positivity
  have hw := grid_weight_nonneg (D:=D) (d:=d) t ξ ht hξ
  have hsum : ∑ l, w l = 1 := grid_weight_sum T ξ hT
  obtain ⟨hpos,ho,hr⟩ := gridRadius_bounds (D:=D) (d:=d) t ξ ht hξ hξ₁
  have ho' : ρ o ^ 2 ≤ 9 := by
    have h := pow_le_pow_left₀ (by linarith [hpos o] : 0 ≤ ρ o) ho 2
    norm_num at h; exact h
  have henergy : ∑ l, w l * ρ l ^ 2 ≤ w o*9+(1-w o)*(4*T^2) := by
    calc
      _ ≤ ∑ l, (w l*(4*T^2) + if l= o then w o*(9-4*T^2) else 0) := by
        apply sum_le_sum
        intro l _
        by_cases hl : l= o
        · subst l; rw [if_pos rfl]; nlinarith only [mul_le_mul_of_nonneg_left ho' (hw o)]
        · rw [if_neg hl,add_zero]
          exact mul_le_mul_of_nonneg_left (hr l hl) (hw l)
      _ = _ := by rw [sum_add_distrib,← sum_mul,hsum]; simp; ring
  have hbase : w o = 1-1/(8*t) := grid_base_weight _ _ ht hξ
  have hbound : A ≤ 3*Real.sqrt D := by dsimp only [A]; linarith
  have hA := pow_le_pow_left₀ ha.le hbound 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg D)] at hA
  have he : (1-w o)*(4*T^2) = 32*t*A^2 := by
    rw [hbase]; change _ *(4*(8*t*A)^2)=_; field_simp <;> ring
  rw [he] at henergy
  have hw₁ : w o ≤ 1 := by rw [hbase]; linarith [show 0 ≤ 1/(8*t) by positivity]
  change ∑ l, w l * ρ l ^ 2 ≤ _
  nlinarith only [henergy,hw₁,mul_le_mul_of_nonneg_left hA ht'.le,
    mul_le_mul_of_nonneg_left hD' ht'.le,ht]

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

end WeightedPointSet

variable {I : Type u} [Fintype I]

/-- Reindex an arbitrary finite orthogonal coordinate block by `Fin d`. -/
def toCoordinates (x : I → ℝ) : Euclidean (Fintype.card I) :=
  fun i => x ((Fintype.equivFin I).symm i)

theorem toCoordinates_injective : Function.Injective (@toCoordinates I _) := by
  intro x y h
  funext i
  have hi := congrFun h ((Fintype.equivFin I) i)
  simpa [toCoordinates] using hi

@[simp] theorem dot_toCoordinates (x y : I → ℝ) :
    dot (toCoordinates x) (toCoordinates y) = dot x y := by
  exact (Fintype.equivFin I).symm.sum_comp (fun i => x i * y i)

@[simp] theorem normSq_toCoordinates (x : I → ℝ) :
    normSq (toCoordinates x) = normSq x := dot_toCoordinates x x

@[simp] theorem squaredDistance_toCoordinates (x y : I → ℝ) :
    squaredDistance (toCoordinates x) (toCoordinates y) = squaredDistance x y := by
  exact (Fintype.equivFin I).symm.sum_comp (fun i => (x i - y i) ^ 2)

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Real

/-- The m equally spaced angles, chosen in the injectivity interval (−π,π]. -/
def regularAngle {m : ℕ} (j : Fin m) := 2*π*((j:ℝ)+1)/m-π
def regularCircle {m : ℕ} (τ : ℝ) (j : Fin m) : Fin 2 → ℝ :=
  ![τ*cos (regularAngle j), τ*sin (regularAngle j)]

theorem regularCircle_norm_sq {m : ℕ} (τ : ℝ) (j : Fin m) : normSq (regularCircle τ j) = τ^2 := by
  simp only [normSq,dot,Fin.sum_univ_two,regularCircle,Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  nlinarith only [congrArg (fun x : ℝ => τ^2*x) (sin_sq_add_cos_sq (regularAngle j))]

theorem regularCircle_injective (m : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    Function.Injective (@regularCircle m τ) := by
  intro i j hij
  have hcos := congrFun hij (0:Fin 2)
  have hsin := congrFun hij (1:Fin 2)
  change τ*cos (regularAngle i) = τ*cos (regularAngle j) at hcos
  change τ*sin (regularAngle i) = τ*sin (regularAngle j) at hsin
  have he : Complex.exp ((regularAngle i:ℂ)*Complex.I) =
      Complex.exp ((regularAngle j:ℂ)*Complex.I) := by
    simp only [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
      mul_left_cancel₀ hτ.ne' hcos,mul_left_cancel₀ hτ.ne' hsin]
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have bounds (a : Fin m) : -π < regularAngle a ∧ regularAngle a ≤ π := by
    have ha : (a:ℝ)+1 ≤ m := by exact_mod_cast a.isLt
    unfold regularAngle
    constructor
    · have h : 0 < 2*π*((a:ℝ)+1)/m := by positivity
      linarith
    · have h := (div_le_iff₀ hm).2 (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*π))
      linarith
  have hb (a : Fin m) : (((regularAngle a:ℂ)*Complex.I)).im = regularAngle a := by simp
  have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa only [hb] using (bounds i).1)
    (by simpa only [hb] using (bounds i).2) (by simpa only [hb] using (bounds j).1)
    (by simpa only [hb] using (bounds j).2) he
  have hh := congrArg Complex.im h
  rw [hb,hb] at hh
  unfold regularAngle at hh
  have hcast : (i:ℝ) = (j:ℝ) := by
    field_simp at hh
    nlinarith [Real.pi_pos]
  exact Fin.ext (by exact_mod_cast hcast)

def phaseCircle {m : ℕ} (δ τ : ℝ) (j : Fin m) : Fin 2 → ℝ :=
  ![τ*cos (δ+regularAngle j), τ*sin (δ+regularAngle j)]

theorem phaseCircle_sq {m : ℕ} (δ τ : ℝ) (j : Fin m) :
    normSq (phaseCircle δ τ j) = τ^2 := by
  simp only [normSq,dot,Fin.sum_univ_two,phaseCircle,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  nlinarith only [congrArg (fun a : ℝ => τ^2*a) (sin_sq_add_cos_sq (δ+regularAngle j))]

theorem phaseCircle_inj (m : ℕ) (δ τ : ℝ) (hτ : 0 < τ) :
    Function.Injective (@phaseCircle m δ τ) := by
  intro i j he
  have hc := congrFun he (0:Fin 2)
  have hs := congrFun he (1:Fin 2)
  change τ*cos (δ+regularAngle i) = τ*cos (δ+regularAngle j) at hc
  change τ*sin (δ+regularAngle i) = τ*sin (δ+regularAngle j) at hs
  rw [Real.cos_add,Real.cos_add] at hc
  rw [Real.sin_add,Real.sin_add] at hs
  apply regularCircle_injective m τ hτ
  funext v
  fin_cases v
  · change τ*cos (regularAngle i) = τ*cos (regularAngle j)
    linear_combination cos δ * hc + sin δ * hs + τ*(cos (regularAngle j)-cos (regularAngle i)) * (sin_sq_add_cos_sq δ)
  · change τ*sin (regularAngle i) = τ*sin (regularAngle j)
    linear_combination -sin δ * hc + cos δ * hs + τ*(sin (regularAngle j)-sin (regularAngle i)) * (sin_sq_add_cos_sq δ)

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem normSq_eq_zero_iff {d : ℕ} (x : Euclidean d) : normSq x = 0 ↔ x = 0 := by
  simpa only [squaredDistance_eq_normSq_sub, sub_zero] using squaredDistance_eq_zero_iff x 0

def orthogonalityMap {I : Type*} [Fintype I] {d : ℕ} (v : I → Euclidean d) :
    Euclidean d →ₗ[ℝ] (I → ℝ) where
  toFun := fun e i => dot e (v i)
  map_add' := by
    intro x y
    funext i
    exact dot_add_left x y (v i)
  map_smul' := by
    intro c x
    funext i
    exact dot_smul_left c x (v i)

/-- Fewer than d homogeneous inner-product constraints leave a unit vector. -/
theorem exists_unit_orthogonal {I : Type*} [Fintype I] {d : ℕ}
    (v : I → Euclidean d) (hcard : Fintype.card I < d) :
    ∃ e : Euclidean d, normSq e = 1 ∧ ∀ i, dot e (v i) = 0 := by
  let L := orthogonalityMap v
  have hdim : Module.finrank ℝ (I → ℝ) < Module.finrank ℝ (Euclidean d) := by
    simpa only [Euclidean, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hcard
  have hker : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hn : 0 < normSq x := lt_of_le_of_ne (normSq_nonneg x)
    (Ne.symm (fun h => hx₀ ((normSq_eq_zero_iff x).mp h)))
  have hs : 0 < Real.sqrt (normSq x) := Real.sqrt_pos.mpr hn
  refine ⟨(1 / Real.sqrt (normSq x)) • x, ?_, ?_⟩
  · rw [normSq_smul, one_div_pow, Real.sq_sqrt (le_of_lt hn)]
    field_simp
  · intro i
    rw [dot_smul_left]
    have hz : L x = 0 := hx
    have hi := congrFun hz i
    change dot x (v i) = 0 at hi
    rw [hi, mul_zero]

def fromCoordinates {V : Type*} [Fintype V] (x : Euclidean (Fintype.card V)) : V → ℝ :=
  fun i => x (Fintype.equivFin V i)

theorem toCoordinates_fromCoordinates {V : Type*} [Fintype V]
    (x : Euclidean (Fintype.card V)) : toCoordinates (fromCoordinates (V := V) x) = x := by
  funext i
  simp only [toCoordinates, fromCoordinates, Equiv.apply_symm_apply]

theorem dot_toCoordinates_left {V : Type*} [Fintype V] (x : V → ℝ)
    (y : Euclidean (Fintype.card V)) :
    dot (toCoordinates x) y = dot x (fromCoordinates (V := V) y) := by
  calc
    dot (toCoordinates x) y = dot (toCoordinates x)
        (toCoordinates (fromCoordinates (V := V) y)) :=
      congrArg (fun w => dot (toCoordinates x) w) (toCoordinates_fromCoordinates y).symm
    _ = _ := dot_toCoordinates _ _

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {d : ℕ} {A I J T : Type*}
variable [Fintype A] [Fintype I] [Fintype J] [Fintype T]

def pointNeighborhood (s : Finset (Euclidean d)) (η : ℝ) : Set (Euclidean d) :=
  {y | ∃ p ∈ s, euclideanDistance y p ≤ η}

def farFromInput (s : Finset (Euclidean d)) (η : ℝ) : Set (Euclidean d) :=
  {y | ∀ p ∈ s, η < euclideanDistance y p}

structure GroupGeometry (d : ℕ) (A I J : Type*)
    [Fintype A] [Fintype I] [Fintype J] where
  input : Finset (Euclidean d)
  group : A → I → J → Finset (Euclidean d)
  subset_input : ∀ a i j, group a i j ⊆ input
  covers_input : ∀ p ∈ input, ∃ a i j, p ∈ group a i j
  radius : ℝ
  radius_pos : 0 < radius
  disjoint_neighborhoods : ∀ p q : A × (I × J), p ≠ q →
    Disjoint (pointNeighborhood (group p.1 p.2.1 p.2.2) radius)
      (pointNeighborhood (group q.1 q.2.1 q.2.2) radius)

namespace GroupGeometry

def farMeasure (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d)) :
    WeightedPointSet (Euclidean d) := Q.restrict (farFromInput G.input G.radius)

end GroupGeometry

end CapacitatedCoresets
end
end

section

noncomputable section

open scoped BigOperators

namespace CapacitatedCoresets

variable {d r : ℕ} {A I J : Type*} [Fintype A] [Fintype I] [Fintype J]

/-- Lemma 10.2's printed tilde-O bound; disjointness is already part of G. -/
def Lemma10_2At (G : GroupGeometry d A I J) (k z : ℕ)
    (ε t C : ℝ) (logDegree : ℕ) : Prop :=
  ∀ Q : WeightedPointSet (Euclidean d),
    IsCapacitatedCoreset (WeightedPointSet.ofFinset G.input) Q k z ε →
    Q.supportSize < G.input.card →
      (G.farMeasure Q).mass ≤ C * ε * t * G.input.card * logScale k ε ^ logDegree

/-- The more explicit estimate (29), before absorbing logarithmic factors. -/
def LocalizationEstimate29 (G : GroupGeometry d A I J) (k z D : ℕ) (ε t C : ℝ) : Prop :=
  ∀ Q : WeightedPointSet (Euclidean d),
    IsCapacitatedCoreset (WeightedPointSet.ofFinset G.input) Q k z ε →
    Q.supportSize < G.input.card →
      (G.farMeasure Q).mass ≤ C * ε * G.input.card * t * D / G.radius ^ 2

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators

namespace CapacitatedCoresets
open Finset
abbrev GridGroup (B q D : ℕ) := (Fin D → Bool) × Fin q × Fin B
abbrev PatternSite (r : ℕ) (m : (Fin r → Bool) → ℕ) := Σ x : Fin r → Bool, Bool × Fin (m x)
abbrev RealizedGridAxis (B q D r s : ℕ) := GridAxis B q D (r+1) (Fin 2 ⊕ Fin s)

def signedPattern {r : ℕ} (b : Bool) (x : Fin r → Bool) : Fin (r+1) → Bool :=
  Fin.cons b (fun i => if b then x i else !(x i))
def patternTail {r : ℕ} (x : Fin (r+1) → Bool) : Fin r → Bool :=
  fun i => if x 0 then x i.succ else !(x i.succ)

theorem signedPattern_tail {r : ℕ} (x : Fin (r+1) → Bool) :
    signedPattern (x 0) (patternTail x) = x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases h : x 0 <;> simp [signedPattern,patternTail,h]

theorem patternTail_signed {r : ℕ} (b : Bool) (x : Fin r → Bool) :
    patternTail (signedPattern b x) = x := by
  funext i; cases b <;> simp [signedPattern,patternTail]

def gridTupleOf {B q D d : ℕ} (g : GridGroup B q D) (s : Fin d → Bool) : GridTuple B q D d
  | .inl false => g.2.2
  | .inl true => g.2.1
  | .inr (.inl r) => g.1 r
  | .inr (.inr r) => s r
def tupleGroup {B q D d : ℕ} (a : GridTuple B q D d) : GridGroup B q D :=
  ⟨fun r => a (.inr (.inl r)),a (.inl true),a (.inl false)⟩

theorem gridTupleOf_eta {B q D d : ℕ} (a : GridTuple B q D d) :
    gridTupleOf (tupleGroup a) (fun r => a (.inr (.inr r))) = a := by
  funext l; rcases l with b|r|r
  · cases b <;> rfl
  · rfl
  · rfl

def gridPerturbation {B q D r s m : ℕ} (δ τ : ℝ) (v : Fin m) : RealizedGridAxis B q D r s → ℝ :=
  gridBlocks 0 0 0 0 (Sum.elim (phaseCircle δ τ v) 0)

def gridSite [p2mPhase : CirclePhases] {B q D r s : ℕ} {m : (Fin r → Bool) → ℕ}
    (t ξ τ : ℝ) (g : GridGroup B q D) (v : PatternSite r m) : RealizedGridAxis B q D r s → ℝ :=
  gridIdeal t ξ (gridTupleOf g (signedPattern v.2.1 v.1)) + gridPerturbation (CirclePhases.offset g v.1 v.2.1) τ v.2.2

def gridGroupPoints [p2mPhase : CirclePhases] {B q D r : ℕ} (s : ℕ) (m : (Fin r → Bool) → ℕ)
    (t ξ τ : ℝ) (g : GridGroup B q D) : Finset (Euclidean (Fintype.card (RealizedGridAxis B q D r s))) :=
  univ.image fun v : PatternSite r m => toCoordinates (gridSite t ξ τ g v)

def gridInput [p2mPhase : CirclePhases] {B q D r : ℕ} (s : ℕ) (m : (Fin r → Bool) → ℕ) (t ξ τ : ℝ) :
    Finset (Euclidean (Fintype.card (RealizedGridAxis B q D r s))) :=
  univ.biUnion (gridGroupPoints s m t ξ τ)

theorem gridPerturbation_sq {B q D r s m : ℕ} (δ τ : ℝ) (v : Fin m) :
    normSq (gridPerturbation (B:=B) (q:=q) (D:=D) (r:=r) (s:=s) δ τ v) = τ^2 := by
  have he : dot (Sum.elim (phaseCircle δ τ v) (0 : Fin s → ℝ))
      (Sum.elim (phaseCircle δ τ v) (0 : Fin s → ℝ)) = τ^2 := by
    change (∑ i, _) = _
    rw [Fintype.sum_sum_type]
    simpa [normSq,dot] using phaseCircle_sq δ τ v
  simp only [normSq,gridPerturbation,grid_dot,grid_dot_zero,he,zero_add]

def extraAxis {B q D d : ℕ} {E : Type*} (v : E) : GridAxis B q D d E :=
  .inr (.inr (.inr (.inr v)))

theorem gridIdeal_extra {B q D d : ℕ} {E : Type*} (t ξ : ℝ) (a : GridTuple B q D d) (v : E) :
    gridIdeal t ξ a (extraAxis v) = 0 := rfl
theorem gridCenter_extra {B q D d : ℕ} {E : Type*} (T t ξ : ℝ)
    (l : GridFamily D d) (j : GridChoices B q D d l) (v : E) :
    gridCenter T t ξ l j (extraAxis v) = 0 := by
  rcases l with b|r|r
  · cases b <;> rfl
  · rfl
  · rfl

theorem gridPerturbation_orthogonal {B q D r s m : ℕ} (δ τ : ℝ) (v : Fin m)
    (p : RealizedGridAxis B q D r s → ℝ) (h : ∀ i, p (extraAxis i) = 0) :
    dot p (gridPerturbation δ τ v) = 0 := by
  unfold dot
  apply sum_eq_zero
  intro i _
  rcases i with b|a|g|d|j
  · exact mul_zero _
  · exact mul_zero _
  · exact mul_zero _
  · exact mul_zero _
  · change p (extraAxis j) * _ = 0
    rw [h,zero_mul]

theorem gridSite_circle_distance [p2mPhase : CirclePhases] {B q D r s : ℕ} {m : (Fin r → Bool) → ℕ}
    (t ξ τ : ℝ) (g : GridGroup B q D) (v : PatternSite r m)
    (c : RealizedGridAxis B q D r s → ℝ) (hc : ∀ i, c (extraAxis i)=0) :
    squaredDistance (gridSite t ξ τ g v) c =
      squaredDistance (gridIdeal t ξ (gridTupleOf g (signedPattern v.2.1 v.1))) c + τ^2 := by
  rw [gridSite,orthogonal_perturbation_distance,gridPerturbation_sq]
  apply gridPerturbation_orthogonal
  intro i
  simp only [Pi.sub_apply,gridIdeal_extra,hc,sub_zero]

theorem gridIdeal_near_input [p2mPhase : CirclePhases] {B q D r : ℕ} (s : ℕ) (m : (Fin r → Bool) → ℕ)
    (hm : ∀ x, 0 < m x) (t ξ τ : ℝ) (hτ : 0 ≤ τ) (a : GridTuple B q D (r+1)) :
    ∃ x ∈ gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ,
      euclideanDistance x (toCoordinates (gridIdeal t ξ a)) = τ := by
  let x : Fin (r+1) → Bool := fun k => a (.inr (.inr k))
  let v : PatternSite r m := ⟨patternTail x, x 0, ⟨0,hm _⟩⟩
  have hv : gridTupleOf (tupleGroup a) (signedPattern v.2.1 v.1) = a :=
    (congrArg (gridTupleOf (tupleGroup a)) (signedPattern_tail x)).trans (gridTupleOf_eta a)
  refine ⟨toCoordinates (gridSite (s:=s) t ξ τ (tupleGroup a) v), ?_, ?_⟩
  · exact mem_biUnion.mpr ⟨_,mem_univ _,mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩
  · rw [euclideanDistance, squaredDistance_toCoordinates,
      gridSite_circle_distance _ _ _ _ _ _ (gridIdeal_extra _ _ _), hv]
    simp [squaredDistance,Real.sqrt_sq hτ]

end CapacitatedCoresets

namespace CapacitatedCoresets
open Finset

theorem weighted_sum_congr {X : Type*} (P : WeightedPointSet X) {f g : X → ℝ}
    (h : ∀ x ∈ P.support, f x = g x) : P.sum f = P.sum g := by
  apply sum_congr rfl
  intro x hx
  rw [h x hx]

/-- Realizing a family's heights gives an actual zero-price query on the
common data hyperplane. The coreset hypothesis allows any family of size at most k. -/
theorem familyRadius_comparison {N k : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    {P Q : WeightedPointSet (Euclidean N)} (z ε : ℝ) (hz : 0 ≤ z) (he : 0 < ε)
    (h₁ : ε < 1) (hc : IsCapacitatedCoreset P Q k z ε) (hcard : Fintype.card J ≤ k)
    (c : J → Euclidean N) (h : ℝ) (e : Euclidean N) (he₁ : normSq e = 1)
    (hcₑ : ∀ i, dot (c i) e = 0) (hP : ∀ x ∈ P.support, dot x e=0)
    (hQ : ∀ x ∈ Q.support, dot x e=0) :
    let g := fun x => (finiteMin (fun j => liftedRadius x (c j) h))^z
    |Q.sum g-P.sum g| ≤ ε*P.sum g := by
  classical
  let C : Fin (Fintype.card J) → Euclidean N := fun i => c ((Fintype.equivFin J).symm i) + h • e
  let g := fun x => (finiteMin (fun j => liftedRadius x (c j) h))^z
  have hd (x : Euclidean N) (hx : dot x e=0) (j : J) :
      euclideanDistance x (c j+h•e) = liftedRadius x (c j) h := by
    unfold euclideanDistance liftedRadius
    congr 1
    rw [squaredDistance_eq, squaredDistance_eq, normSq_add,normSq_smul,dot_smul_right,
      dot_add_right,dot_smul_right,hcₑ,he₁,hx]
    ring
  have hfun (x : Euclidean N) (hx : dot x e=0) :
      finiteMin (euclideanCost z C x) = g x := by
    let f := fun j => liftedRadius x (c j) h
    have hf (j : J) : 0 ≤ f j := Real.sqrt_nonneg _
    have hmin : 0 ≤ finiteMin f := le_finiteMin _ _ hf
    have hterm (i : Fin (Fintype.card J)) :
        euclideanCost z C x i = (f ((Fintype.equivFin J).symm i))^z := by
      exact congrArg (fun v : ℝ => v^z) (hd x hx _)
    obtain ⟨j,hj⟩ := finiteMin_attained f
    apply le_antisymm
    · apply (finiteMin_le _ ((Fintype.equivFin J) j)).trans
      rw [hterm, Equiv.symm_apply_apply, hj]
    · apply le_finiteMin
      intro i
      rw [hterm]
      exact Real.rpow_le_rpow hmin (finiteMin_le _ _) hz
  have hcomp := localization_nearest_comparison he h₁ hc Fintype.card_pos hcard C
  simpa only [weighted_sum_congr P (fun x hx => hfun x (hP x hx)),
    weighted_sum_congr Q (fun x hx => hfun x (hQ x hx))] using hcomp

def gridReserve {B q D r s : ℕ} (v : Fin s → ℝ) : RealizedGridAxis B q D r s → ℝ :=
  gridBlocks 0 0 0 0 (Sum.elim 0 v)

theorem gridReserve_dot {B q D r s : ℕ} (v : Fin s → ℝ) (x : RealizedGridAxis B q D r s → ℝ) :
    dot (gridReserve v) x = dot v (fun i => x (extraAxis (.inr i))) := by
  simp [dot,gridReserve,gridBlocks,extraAxis,Fintype.sum_sum_type]

theorem grid_reserve_direction [p2mPhase : CirclePhases] {B q D r s : ℕ} (m : (Fin r → Bool) → ℕ) (t ξ τ T : ℝ)
    (Q : WeightedPointSet (Euclidean (Fintype.card (RealizedGridAxis B q D r s)))) (hQ : Q.supportSize < s) :
    ∃ e, normSq e = 1 ∧ (∀ x ∈ gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ, dot x e=0) ∧
      (∀ y ∈ Q.support, dot y e=0) ∧
      ∀ (l : GridFamily D (r+1)) (j : GridChoices B q D (r+1) l),
        dot (toCoordinates (gridCenter (E:=Fin 2 ⊕ Fin s) T t ξ l j)) e=0 := by
  classical
  let v (y : Q.support) (i : Fin s) := fromCoordinates (V:=RealizedGridAxis B q D r s) y.1 (extraAxis (.inr i))
  obtain ⟨e,he,horth⟩ := exists_unit_orthogonal v (by simpa [WeightedPointSet.supportSize] using hQ)
  refine ⟨toCoordinates (gridReserve e), ?_, ?_, ?_, ?_⟩
  · rw [normSq_toCoordinates]
    change dot (gridReserve e) (gridReserve e) = _
    rw [gridReserve_dot]
    exact he
  · intro x hx
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    rw [dot_toCoordinates, dot_comm,gridReserve_dot]
    simp [dot,gridSite,gridIdeal,gridPerturbation,gridBlocks,extraAxis]
  · intro y hy
    rw [dot_comm,dot_toCoordinates_left,gridReserve_dot]
    exact horth ⟨y,hy⟩
  · intro l j
    rw [dot_toCoordinates,dot_comm,gridReserve_dot]
    simp [dot, gridCenter_extra]

end CapacitatedCoresets

namespace CapacitatedCoresets
open Finset

private theorem two_coordinates_lower {I : Type*} [Fintype I] (x y : I → ℝ)
    (i j : I) (h : i ≠ j) :
    (x i-y i)^2 + (x j-y j)^2 ≤ squaredDistance x y := by
  classical
  calc
    _ = ∑ k ∈ ({i,j}:Finset I), (x k-y k)^2 := by simp [h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Distinct triples have the group separation quoted after (29),
including after the distinct-site circle realization. -/
theorem gridSite_separation [p2mPhase : CirclePhases] {B q D r s : ℕ} [NeZero D] {m : (Fin r → Bool) → ℕ}
    (t ξ τ : ℝ) (ht : 2 ≤ t) (g h : GridGroup B q D) (hne : g ≠ h)
    (v w : PatternSite r m) :
    min 2 (4 / (D:ℝ)) ≤ squaredDistance (gridSite (s:=s) t ξ τ g v) (gridSite t ξ τ h w) := by
  let x := gridSite (s:=s) t ξ τ g v
  let y := gridSite (s:=s) t ξ τ h w
  change _ ≤ squaredDistance x y
  by_cases hb : g.2.2 = h.2.2
  · by_cases hi : g.2.1 = h.2.1
    · have ha : g.1 ≠ h.1 := fun e => hne (Prod.ext e (Prod.ext hi hb))
      obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
      let i : RealizedGridAxis B q D r s := .inr (.inr (.inl j))
      apply (min_le_right _ _).trans
      have hc : (x i-y i)^2 ≤ squaredDistance x y :=
        single_le_sum (fun k _ => sq_nonneg (x k-y k)) (mem_univ i)
      have he : (x i-y i)^2 = 4/(D:ℝ) := by
        change (gridSigns g.1 1 j+0-(gridSigns h.1 1 j+0))^2 = _
        cases hp : g.1 j <;> cases hq : h.1 j <;> simp_all only [gridSigns,cubeSign,
          Bool.false_eq_true,if_false,if_true,add_zero,one_mul]
        all_goals first | exact False.elim (hj rfl) | rw [← sub_div,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)] <;> norm_num
      exact he ▸ hc
    · let i : RealizedGridAxis B q D r s := .inr (.inl g.2.1)
      let j : RealizedGridAxis B q D r s := .inr (.inl h.2.1)
      have hpair := two_coordinates_lower x y i j (by simpa [i,j] using hi)
      change (spike g.2.1 1 g.2.1+0-(spike h.2.1 1 g.2.1+0))^2 +
        (spike g.2.1 1 h.2.1+0-(spike h.2.1 1 h.2.1+0))^2 ≤ _ at hpair
      apply (min_le_left _ _).trans
      norm_num [spike,hi,Ne.symm hi] at hpair
      exact hpair
  · let i : RealizedGridAxis B q D r s := .inl g.2.2
    let j : RealizedGridAxis B q D r s := .inl h.2.2
    have hpair := two_coordinates_lower x y i j (by simpa [i,j] using hb)
    change (spike g.2.2 t g.2.2+0-(spike h.2.2 t g.2.2+0))^2 +
      (spike g.2.2 t h.2.2+0-(spike h.2.2 t h.2.2+0))^2 ≤ _ at hpair
    simp only [spike,if_pos rfl,if_neg hb,if_neg (Ne.symm hb),add_zero,sub_zero,
      zero_sub,neg_sq,ite_true] at hpair
    apply (min_le_left _ _).trans
    nlinarith only [hpair,mul_nonneg (by linarith : 0 ≤ t-2) (by linarith : 0 ≤ t+2)]

def gridGeometry [p2mPhase : CirclePhases] {B q D r : ℕ} [NeZero D] (s : ℕ) (m : (Fin r → Bool) → ℕ)
    (t ξ τ η : ℝ) (ht : 2 ≤ t) (hη : 0 < η)
    (hsep : (2*η)^2 < min 2 (4/(D:ℝ))) :
    GroupGeometry (Fintype.card (RealizedGridAxis B q D r s)) (Fin D → Bool) (Fin q) (Fin B) where
  input := gridInput s m t ξ τ
  group a i j := gridGroupPoints s m t ξ τ (a,i,j)
  subset_input a i j p hp := mem_biUnion.mpr ⟨_,mem_univ (a,i,j),hp⟩
  covers_input p hp := by
    obtain ⟨⟨a,i,j⟩,_,h⟩ := mem_biUnion.mp hp
    exact ⟨a,i,j,h⟩
  radius := η
  radius_pos := hη
  disjoint_neighborhoods g h hne := by
    apply Set.disjoint_left.mpr
    rintro x ⟨p,hp,hxp⟩ ⟨p',hp',hxp'⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    obtain ⟨w,_,rfl⟩ := mem_image.mp hp'
    have htriangle := euclideanDistance_triangle (toCoordinates (gridSite (s:=s) t ξ τ g v))
      x (toCoordinates (gridSite t ξ τ h w))
    rw [euclideanDistance_comm _ x] at htriangle
    have hd : euclideanDistance (toCoordinates (gridSite (s:=s) t ξ τ g v))
        (toCoordinates (gridSite t ξ τ h w)) ≤ 2*η := by linarith
    have hsq := pow_le_pow_left₀ (euclideanDistance_nonneg _ _) hd 2
    rw [euclideanDistance,squaredDistance_toCoordinates,Real.sq_sqrt (squaredDistance_nonneg _ _)] at hsq
    exact hsep.not_ge ((gridSite_separation t ξ τ ht g h hne v w).trans hsq)

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
/-- Cardinality of each family in the localization table. -/
private theorem gridFamily_card_bound {B q D d k : ℕ} (hb : B ≤ k) (hq : q ≤ k)
    (hk : 2 ≤ k) (l : GridFamily D d) : Fintype.card (GridChoices B q D d l) ≤ k := by
  rcases l with b|r|s
  · cases b
    · simpa [GridChoices] using hb
    · simpa [GridChoices] using hq
  · simpa [GridChoices] using hk
  · simpa [GridChoices] using hk

/-- Equation (29) for the realized grid, against arbitrary nonnegative weighted
coresets, with the finite support cutoff needed for the reserved direction. -/
theorem grid_localization_29 [p2mPhase : CirclePhases] {B q D r k s : ℕ} [NeZero B] [NeZero q] [NeZero D]
    (m : (Fin r → Bool) → ℕ) (hm : ∀ x, 0 < m x)
    (ε t ξ τ η z : ℝ) (he : 0 < ε) (he₁ : ε < 1) (ht : 2 ≤ t)
    (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hξd : ξ*Real.sqrt (r+1:ℕ) ≤ 1)
    (hτ : 0 ≤ τ) (hτη : τ ≤ η/4) (hτε : τ^2 ≤ ε) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hz : 1 ≤ z) (hb : B ≤ k) (hq : q ≤ k) (hk : 2 ≤ k)
    (Q : WeightedPointSet (Euclidean (Fintype.card (RealizedGridAxis B q D r s))))
    (hc : IsCapacitatedCoreset (WeightedPointSet.ofFinset (gridInput s m t ξ τ)) Q k z ε)
    (hs : Q.supportSize < s) :
    (Q.restrict (farFromInput (gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ) η)).mass ≤
      (100*(2^z+300)) * ε * (gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ).card *
        t * D / η^2 := by
  classical
  let S := gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ
  let P := WeightedPointSet.ofFinset S
  let T := gridLocalizationT D (r+1) t ξ
  let w := gridWeight (D:=D) (d:=r+1) T ξ
  let ρ := gridRadius (D:=D) (d:=r+1) T t ξ
  let height := @gridHeight D (r+1)
  let c (l : GridFamily D (r+1)) (j : GridChoices B q D (r+1) l) :=
    toCoordinates (gridCenter (E:=Fin 2 ⊕ Fin s) T t ξ l j)
  let p (a : GridTuple B q D (r+1)) := toCoordinates (gridIdeal (E:=Fin 2 ⊕ Fin s) t ξ a)
  let g l y := (familyRadius c height l y)^z
  let δ y := finiteMin (fun a => euclideanDistance y (p a))
  have ht₀ : 0 < t := by linarith
  have hT : 0 < T := by dsimp [T,gridLocalizationT]; positivity
  have hw := grid_weight_nonneg (D:=D) (d:=r+1) t ξ ht hξ
  have hw₀ : 1/2 ≤ w (.inl false) := by
    rw [show w (.inl false) = 1-1/(8*t) from grid_base_weight _ _ ht hξ]
    have h := (div_le_iff₀ (by positivity : 0 < 8*t)).2 (show 1 ≤ (1/2)*(8*t) by linarith)
    linarith
  have hwSum := grid_weight_sum (D:=D) (d:=r+1) T ξ hT
  obtain ⟨hr,hr₀,_⟩ := gridRadius_bounds (D:=D) (d:=r+1) t ξ ht hξ hξ₁
  have hrad (a : GridTuple B q D (r+1)) (l : GridFamily D (r+1)) :
      liftedRadius (p a) (c l (a l)) (height l) = ρ l := by
    simpa only [p,c,height,liftedRadius,squaredDistance_toCoordinates] using
      gridRadius_realized (E:=Fin 2 ⊕ Fin s) T t ξ a l
  have hcomparison l : |Q.sum (g l)-P.sum (g l)| ≤ ε*P.sum (g l) := by
    obtain ⟨e,he₀,hP,hQ,hec⟩ := grid_reserve_direction m t ξ τ T Q hs
    exact familyRadius_comparison z ε (by linarith) he he₁ hc (gridFamily_card_bound hb hq hk l)
      (c l) (height l) e he₀ (hec l) (by simpa [P,S] using hP) hQ
  have hcircle l y (hy : y ∈ P.support) : ∃ R : ℝ, 0 ≤ R ∧ R^2 ≤ (ρ l)^2+τ^2 ∧ g l y ≤ R^z := by
    change y ∈ (WeightedPointSet.ofFinset S).support at hy
    rw [WeightedPointSet.ofFinset_support] at hy
    obtain ⟨group,_,hg⟩ := mem_biUnion.mp hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    let a := gridTupleOf group (signedPattern v.2.1 v.1)
    let y := toCoordinates (gridSite (s:=s) t ξ τ group v)
    let R := liftedRadius y (c l (a l)) (height l)
    refine ⟨R, Real.sqrt_nonneg _, ?_, ?_⟩
    · have hid := liftedRadius_sq (p a) (c l (a l)) (height l)
      rw [hrad] at hid
      change (ρ l)^2 = squaredDistance (toCoordinates _) (toCoordinates _) + _ at hid
      rw [squaredDistance_toCoordinates] at hid
      change liftedRadius (toCoordinates _) (toCoordinates _) _ ^ 2 ≤ _
      rw [liftedRadius_sq,squaredDistance_toCoordinates,gridSite_circle_distance _ _ _ _ _ _
        (gridCenter_extra _ _ _ _ _)]
      linarith only [hid]
    · apply Real.rpow_le_rpow _ (finiteMin_le _ (a l)) (by linarith)
      exact le_finiteMin _ _ fun _ => Real.sqrt_nonneg _
  have hg y : z/48*min ((δ y)^2) (δ y) ≤ queryPotential (fun l => w l * ρ l^(2-z)) g
      (fun l => (ρ l)^z) y := by
    apply localizationPotential_growth (.inl false) c height w ρ p z hz hw hw₀ hwSum
      (fun l => lt_of_lt_of_le zero_lt_one (hr l)) hr₀ rfl _ hrad y
    intro a i
    exact grid_barycenter T t ξ hT (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hw₀) a _
  have hfar y (hy : y ∈ farFromInput S η) : 3*η/4 ≤ δ y := by
    apply le_finiteMin
    intro a
    obtain ⟨x,hx,hd⟩ := gridIdeal_near_input (B:=B) (q:=q) (D:=D) s m hm t ξ τ hτ a
    have hyx := hy x hx
    have htri := euclideanDistance_triangle y (p a) x
    rw [euclideanDistance_comm (p a) x] at htri
    change euclideanDistance x (p a)=τ at hd
    linarith
  have h := localization_mass_from_growth P Q (farFromInput S η) δ w ρ g z ε η τ hz he he₁.le hη hη₁
    hτε hc.1 hwSum hw hr hcomparison hcircle (fun _ => le_finiteMin _ _ fun _ => Real.sqrt_nonneg _)
    (fun y _ => hfar y) (fun y _ => hg y)
  have hn : P.mass = S.card := WeightedPointSet.ofFinset_mass S
  rw [hn] at h
  have hn₀ : 0 ≤ ε * (S.card:ℝ) := by positivity
  have hz₀ : 0 < z := by linarith
  have hD : (1:ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne D)
  have htD : 2 ≤ t*(D:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hD ht₀.le]
  have hbudget := grid_radii_budget D (r+1) t ξ ht hξ hξ₁ hξd
  have hcost : 2*(2^z-1) + ∑ l, w l*ρ l^2 ≤ (2^z+300)*(t*D) := by
    change ∑ l, w l*ρ l^2 ≤ 300*t*D at hbudget
    nlinarith only [hbudget,mul_le_mul_of_nonneg_left htD (by positivity : 0 ≤ (2:ℝ)^z)]
  apply h.trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have ha := mul_le_mul_of_nonneg_left hcost hn₀
  have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg η)
  have hbig : 0 ≤ ε * S.card * ((2:ℝ)^z+300) * (t*D) * η^2 := by positivity
  change _ ≤ 100*(2^z+300)*ε*(S.card:ℝ)*t*D*(z/48*(3*η/4)^2)
  nlinarith only [hb,hbig,mul_nonneg (sub_nonneg.mpr hz) hbig]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
theorem gridSite_injective_group [p2mPhase : CirclePhases] {B q D r s : ℕ} {m : (Fin r → Bool) → ℕ}
    (t ξ τ : ℝ) (hξ : 0 < ξ) (hτ : 0 < τ) (g : GridGroup B q D) :
    Function.Injective (gridSite (s:=s) (m:=m) t ξ τ g) := by
  rintro ⟨x,b,i⟩ ⟨y,c,j⟩ he
  have hd : 0 < Real.sqrt (r+1:ℕ) := by positivity
  have hxy : signedPattern b x = signedPattern c y := by
    funext k
    have h := congrFun he (.inr (.inr (.inr (.inl k))))
    change ξ*cubeSign (signedPattern b x k)/Real.sqrt (r+1:ℕ)+0 =
      ξ*cubeSign (signedPattern c y k)/Real.sqrt (r+1:ℕ)+0 at h
    apply cubeSign_injective
    simp only [add_zero,div_left_inj' hd.ne',mul_right_inj' hξ.ne'] at h
    exact h
  have htail := congrArg patternTail hxy
  rw [patternTail_signed,patternTail_signed] at htail
  subst y
  have hbc := congrFun hxy 0
  change b= c at hbc
  subst c
  have hij : i= j := by
    apply phaseCircle_inj _ (CirclePhases.offset g x b) _ hτ
    funext u
    have h := congrFun he (extraAxis (.inl u))
    change 0 + phaseCircle (CirclePhases.offset g x b) τ i u = 0+phaseCircle (CirclePhases.offset g x b) τ j u at h
    simpa using h
  subst j
  rfl

def gridIndexCount (B q D r : ℕ) (m : (Fin r → Bool) → ℕ) :=
  Fintype.card (GridGroup B q D × PatternSite r m)

theorem gridInput_eq_image [p2mPhase : CirclePhases] {B q D r : ℕ} (s : ℕ) (m : (Fin r → Bool) → ℕ) (t ξ τ : ℝ) :
    gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ =
      univ.image (fun x : GridGroup B q D × PatternSite r m =>
        toCoordinates (gridSite (s:=s) t ξ τ x.1 x.2)) := by
  ext p
  simp only [gridInput,mem_biUnion,mem_univ,true_and,gridGroupPoints,mem_image,Prod.exists]

theorem gridInput_card [p2mPhase : CirclePhases] {B q D r : ℕ} [NeZero D] (s : ℕ) (m : (Fin r → Bool) → ℕ)
    (t ξ τ : ℝ) (ht : 2 ≤ t) (hξ : 0 < ξ) (hτ : 0 < τ) :
    (gridInput (B:=B) (q:=q) (D:=D) s m t ξ τ).card = gridIndexCount B q D r m := by
  classical
  rw [gridInput_eq_image,card_image_of_injective]
  · exact card_univ
  · rintro ⟨g,v⟩ ⟨h,w⟩ he
    have he' := toCoordinates_injective he
    change gridSite (s:=s) t ξ τ g v = gridSite t ξ τ h w at he'
    have hgroup : g= h := by
      by_contra hn
      have h := gridSite_separation (s:=s) t ξ τ ht g h hn v w
      rw [he'] at h
      simp only [squaredDistance,sub_self,zero_pow (by decide : 2≠0),sum_const_zero] at h
      have hd : (0:ℝ)< D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
      exact h.not_gt (lt_min (by norm_num) (by positivity))
    subst h
    exact Prod.ext rfl (gridSite_injective_group t ξ τ hξ hτ g he')

theorem gridIndexCount_eq (B q D r : ℕ) (m : (Fin r → Bool) → ℕ) :
    gridIndexCount B q D r m = 2^D*q*B*(2*∑ x, m x) := by
  simp [gridIndexCount,GridGroup,PatternSite,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_pi,mul_sum,mul_assoc]

end CapacitatedCoresets

namespace CapacitatedCoresets
open Finset

def gridNeighborhoodRadius (D d M : ℕ) (κ : ℝ) := κ/((D:ℝ)*M*(d:ℝ)^2)

theorem gridNeighborhood_bounds {D d M : ℕ} [NeZero D] [NeZero d] [NeZero M]
    (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ ≤ 1/4) :
    let η := gridNeighborhoodRadius D d M κ
    0 < η ∧ η ≤ 1 ∧ (2*η)^2 < min 2 (4/(D:ℝ)) := by
  have hpos (n : ℕ) [NeZero n] : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hD := hpos D
  have hd := hpos d
  have hM := hpos M
  let η := gridNeighborhoodRadius D d M κ
  have hη : 0 < η := by dsimp [η,gridNeighborhoodRadius]; positivity
  have hden : 1 ≤ (M:ℝ)*(d:ℝ)^2 := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hd)
  have hprod : η*(D:ℝ) ≤ 1/4 := by
    change κ/((D:ℝ)*M*d^2)*D ≤ _
    field_simp
    linarith only [hden,hκ₁]
  have hη' : η ≤ 1/4 := by nlinarith only [hprod,mul_le_mul_of_nonneg_left hD hη.le]
  refine ⟨hη,by linarith,lt_min ?_ ?_⟩
  · nlinarith only [pow_le_pow_left₀ hη.le hη' 2]
  · apply (lt_div_iff₀ (by linarith : 0 < (D:ℝ))).2
    nlinarith only [mul_le_mul_of_nonneg_right hprod hη.le,hη']

/-- The radius and the distinct unweighted input are fixed before the coreset. -/
def section10GridGeometry [p2mPhase : CirclePhases] {B q D r M : ℕ} [NeZero D] [NeZero M]
    (m : (Fin r → Bool) → ℕ) (t ξ τ κ : ℝ) (ht : 2 ≤ t)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1/4) :=
  gridGeometry (B:=B) (q:=q) (gridIndexCount B q D r m + 1) m t ξ τ
    (gridNeighborhoodRadius D (r+1) M κ) ht
    (gridNeighborhood_bounds κ hκ hκ₁).1 (gridNeighborhood_bounds κ hκ hκ₁).2.2

/-- Lemma 10.2 for the choices from (23). Its explicit logarithmic degree is
9, from D³ M² d⁴. The constant is independent of k, ε, t and the coreset. -/
theorem lemma10_2 [p2mPhase : CirclePhases] {B q D r M k z : ℕ} [NeZero B] [NeZero q] [NeZero D] [NeZero M]
    (m : (Fin r → Bool) → ℕ) (hm : ∀ x, 0 < m x) (t ε ξ τ κ K : ℝ)
    (hk : 2 ≤ k) (hB : B ≤ k) (hq : q ≤ k) (hz : 1 ≤ z) (ht : 2 ≤ t)
    (he : 0 < ε) (he₁ : ε < 1) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hξd : ξ*Real.sqrt (r+1:ℕ) ≤ 1)
    (hτ : 0 < τ) (hτε : τ^2 ≤ ε) (hτη : τ ≤ gridNeighborhoodRadius D (r+1) M κ /4)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1/4) (hK : 0 < K)
    (hD : (D:ℝ) ≤ K*logScale k ε) (hd : ((r+1:ℕ):ℝ) ≤ K*logScale k ε)
    (hM : (M:ℝ) ≤ K*logScale k ε) :
    let G := section10GridGeometry (B:=B) (q:=q) (D:=D) (M:=M) m t ξ τ κ ht hκ hκ₁
    LocalizationEstimate29 G k z D ε t (100*(2^(z:ℝ)+300)) ∧
    Lemma10_2At G k z ε t (100*(2^(z:ℝ)+300)*K^9/κ^2) 9 := by
  let n := gridIndexCount B q D r m
  let G := section10GridGeometry (B:=B) (q:=q) (D:=D) (M:=M) m t ξ τ κ ht hκ hκ₁
  let η := gridNeighborhoodRadius D (r+1) M κ
  let C := 100*((2:ℝ)^(z:ℝ)+300)
  obtain ⟨hη,hη₁,_⟩ := gridNeighborhood_bounds (D:=D) (d:=r+1) (M:=M) κ hκ hκ₁
  have h29 : LocalizationEstimate29 G k z D ε t C := by
    intro Q hcore hsize
    have hcut : Q.supportSize < n+1 := by
      have hn : G.input.card = n := gridInput_card _ _ _ _ _ ht hξ hτ
      omega
    exact grid_localization_29 m hm ε t ξ τ η z he he₁ ht hξ.le hξ₁ hξd hτ.le hτη hτε
      hη hη₁ (by exact_mod_cast hz) hB hq hk Q hcore hcut
  refine ⟨h29,?_⟩
  intro Q hcore hsize
  apply (h29 Q hcore hsize).trans
  let L := logScale k ε
  have hL : 0 < L := logScale_pos k (by omega) ε he he₁.le
  have hfac : (D:ℝ)^3*(M:ℝ)^2*((r+1:ℕ):ℝ)^4 ≤ K^9*L^9 := by
    calc
      _ ≤ (K*L)^3*(K*L)^2*(K*L)^4 := by gcongr
      _ = _ := by ring
  have hn : 0 ≤ C*ε*(G.input.card:ℝ)*t := by dsimp [C]; positivity
  change C*ε*(G.input.card:ℝ)*t*D/η^2 ≤ C*K^9/κ^2 * ε*t*G.input.card*L^9
  have hDr : (0:ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hMr : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  calc
    _ = (C*ε*(G.input.card:ℝ)*t/κ^2) * ((D:ℝ)^3*(M:ℝ)^2*((r+1:ℕ):ℝ)^4) := by
      dsimp only [η,gridNeighborhoodRadius]
      field_simp <;> ring
    _ ≤ (C*ε*(G.input.card:ℝ)*t/κ^2) * (K^9*L^9) :=
      mul_le_mul_of_nonneg_left hfac (div_nonneg hn (sq_nonneg _))
    _ = _ := by ring

end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Filter Real
open scoped Topology

/-- Minimal copy dimension in (23), with uniform logarithmic upper bound. -/
theorem select_copy_dimension (z : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ t L : ℝ, 2 ≤ t → 1 ≤ L → t ≤ exp L →
      ∃ D : ℕ, 1 ≤ D ∧ C*(t*D)^z ≤ (2:ℝ)^D ∧
        (∀ i : ℕ, 1 ≤ i → i < D → (2:ℝ)^i < C*(t*i)^z) ∧
        (D:ℝ) ≤ K*L ∧ (2:ℝ)^D ≤ 2*C*(t*D)^z := by
  let b := sqrt 2
  have hb : 1 < b := by dsimp [b]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have hb₀ := zero_lt_one.trans hb
  have hl := Real.log_pos hb
  have hC' : 0 < C := by linarith
  have hev := (tendsto_pow_const_div_const_pow_of_one_lt z hb).eventually_lt_const
    (show (0:ℝ) < 1/C by positivity)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hev
  let K := (n₀:ℝ) + z/log b + 3
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro t L ht hL htL
  let a := (z:ℝ)*L/log b
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let j := n₀+⌈a⌉₊+1
  have hj : n₀ ≤ j := by dsimp [j]; omega
  have hja : a ≤ (j:ℝ) := by
    apply (Nat.le_ceil a).trans
    exact_mod_cast (show ⌈a⌉₊ ≤ j by dsimp [j]; omega)
  have hjL : (j:ℝ) ≤ K*L := by
    have hc := Nat.ceil_lt_add_one ha
    have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n₀) (sub_nonneg.mpr hL)
    dsimp only [j,K,a] at *
    push_cast
    rw [show ((n₀:ℝ)+z/log b+3)*L = n₀*L+(z:ℝ)*L/log b+3*L by ring]
    linarith only [hc,h₁,hL]
  have ht₀ : 0 ≤ t := by linarith
  have hpart : t^z ≤ b^j := by
    calc
      _ ≤ (exp L)^z := pow_le_pow_left₀ ht₀ htL z
      _ = exp ((z:ℝ)*L) := (exp_nat_mul L z).symm
      _ ≤ exp ((j:ℝ)*log b) := exp_le_exp.mpr ((div_le_iff₀ hl).mp hja)
      _ = _ := by rw [exp_nat_mul,exp_log hb₀]
  have hpart' : C*(j:ℝ)^z ≤ b^j := by
    have h := (div_lt_iff₀ (pow_pos hb₀ j)).mp (hn₀ j hj)
    field_simp at h
    linarith
  let P (n:ℕ) := 1 ≤ n ∧ C*(t*n)^z ≤ (2:ℝ)^n
  have hbj : b^j*b^j = (2:ℝ)^j := by
    rw [← mul_pow,← sq,show b^2=2 from Real.sq_sqrt (by norm_num)]
  have hgood : P j := by
    refine ⟨by dsimp [j]; omega,?_⟩
    calc
      _ = (C*(j:ℝ)^z)*t^z := by rw [mul_pow]; ring
      _ ≤ b^j*b^j := mul_le_mul hpart' hpart (by positivity) (by positivity)
      _ = _ := hbj
  have he : ∃ n, P n := ⟨j,hgood⟩
  let D := Nat.find he
  have hd := Nat.find_spec he
  change 1 ≤ D ∧ C*(t*D)^z ≤ (2:ℝ)^D at hd
  have hmin (i : ℕ) (hi : 1 ≤ i) (hiD : i< D) : (2:ℝ)^i < C*(t*i)^z := by
    exact lt_of_not_ge fun h => Nat.find_min he hiD ⟨hi,h⟩
  have hDj : D ≤ j := Nat.find_min' he hgood
  refine ⟨D,hd.1,hd.2,hmin,(by exact_mod_cast hDj : (D:ℝ) ≤ j) |>.trans hjL,?_⟩
  have hD₀ : (1:ℝ) ≤ D := by exact_mod_cast hd.1
  by_cases h : D = 1
  · rw [h]; simp only [pow_one,Nat.cast_one,mul_one]
    nlinarith [mul_le_mul hC (one_le_pow₀ (by linarith : 1 ≤ t) (n:=z)) zero_le_one hC'.le]
  · have hp : 1 ≤ D-1 := by omega
    have hpred := hmin (D-1) hp (by omega)
    have hmono := pow_le_pow_left₀ (mul_nonneg ht₀ (Nat.cast_nonneg (D-1)))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le D 1 : ((D-1:ℕ):ℝ) ≤ D) ht₀) z
    have hlast : (2:ℝ)^D = 2^(D-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hd.1]
    rw [hlast]; nlinarith only [hpred,mul_le_mul_of_nonneg_left hmono hC'.le]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real

end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Real
def section10PatternRadius (d : ℕ) : ℝ := (1/1024)/(d:ℝ)
def section10CircleRadius (η ε : ℝ) := min (η/8) (Real.sqrt ε/2)

/-- Circle and neighborhood radii are fixed before the coreset. -/
theorem grid_small_radii {D M d : ℕ} [NeZero D] [NeZero M] [NeZero d] (κ ε : ℝ)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1/1000000) (he : 0 < ε) :
    let ξ := section10PatternRadius d
    let η := κ/((D:ℝ)*M*(d:ℝ)^2)
    let τ := section10CircleRadius η ε
    0<ξ ∧ ξ^2≤1 ∧ ξ*sqrt d ≤ 1 ∧ 0<η ∧ η≤1 ∧ η*D≤1/1000000 ∧ ξ+η≤1/64 ∧
      η*D*M ≤ κ ∧ 0<τ ∧ τ^2≤1 ∧ τ^2≤ε ∧ τ≤η/4 := by
  intro ξ η τ
  have one (k : ℕ) [NeZero k] : (1:ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hD := one D
  have hM := one M
  have hd := one d
  have hξ : 0<ξ := by dsimp [ξ,section10PatternRadius]; positivity
  have hξ' : ξ ≤ 1/1024 := div_le_self (by norm_num) hd
  have hd' := one_le_pow₀ hd (n:=2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hcancel : η*(D:ℝ)*M=κ/(d:ℝ)^2 := by dsimp [η]; field_simp
  have hηM : η*D*M ≤ κ := by rw [hcancel]; exact div_le_self hκ.le hd'
  have hηD : η*D ≤ κ := (le_mul_of_one_le_right (by positivity) hM).trans hηM
  have hη₁ : η ≤ κ := (le_mul_of_one_le_right hη.le hD).trans hηD
  have hsqrt : sqrt (d:ℝ) ≤ (d:ℝ) := (Real.sqrt_le_iff).2 ⟨hd.trans' zero_le_one,by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg (α:=ℝ) d)]⟩
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ₁ : τ≤η/4 := (min_le_left _ _).trans (by linarith)
  have hτε : τ^2 ≤ ε := by
    have h := pow_le_pow_left₀ hτ.le (min_le_right (η/8) (sqrt ε/2)) 2
    nlinarith only [h,Real.sq_sqrt he.le,he]
  refine ⟨hξ,?_,?_,hη,by linarith,hηD.trans hκ₁,by linarith,hηM,hτ,?_,hτε,hτ₁⟩
  · exact (pow_le_pow_left₀ hξ.le (by linarith : ξ ≤ 1) 2).trans_eq (one_pow _)
  · have h := mul_le_mul_of_nonneg_left hsqrt hξ.le
    dsimp only [ξ,section10PatternRadius] at h
    rw [div_mul_cancel₀ _ (by linarith)] at h
    exact h.trans (by norm_num)
  · exact (pow_le_pow_left₀ hτ.le (by linarith : τ ≤ 1) 2).trans_eq (one_pow _)

end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Real Set

/-- At all sufficiently close relative levels the power increments differ
from the derivative at the central level by a factor of at most two. -/
theorem measurementPowerWindow (α : ℝ) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ K a b : ℝ, 0 < K → a ≤ b →
      (1-δ)*K ≤ a → b ≤ (1+δ)*K →
      (α*K^(α-1)/2)*(b-a) ≤ b^α-a^α ∧
        b^α-a^α ≤ (2*α*K^(α-1))*(b-a) := by
  have hc : ContinuousAt (fun x : ℝ => x^(α-1)) 1 :=
    Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  obtain ⟨ρ,hρ,hclose⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
  let δ := min (ρ/2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ ≤ 1/2 := min_le_right _ _
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro K a b hK hab ha hb
  have ha₀ : 0 < a := lt_of_lt_of_le (mul_pos (by linarith) hK) ha
  rcases hab.eq_or_lt with he|hl
  · simp [he]
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x^α)
    (fun x => α*x^(α-1)) hl (Real.continuous_rpow_const hα.le).continuousOn
    (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (ha₀.trans hx.1))))
  have hlo := (le_div_iff₀ hK).2 (ha.trans hc.1.le)
  have hhi := (div_le_iff₀ hK).2 (hc.2.le.trans hb)
  have hrel : |c/K-1| < ρ := by
    have hh := min_le_left (ρ/2) (1/2:ℝ)
    change δ ≤ ρ/2 at hh
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hc' := hclose (show dist (c/K) 1 < ρ by simpa [Real.dist_eq] using hrel)
  simp only [Real.dist_eq,Real.one_rpow] at hc'
  have hlo' := (abs_lt.mp hc').1
  have hhi' := (abs_lt.mp hc').2
  have hcp : 0 < c := ha₀.trans hc.1
  have hpow : c^(α-1) = (c/K)^(α-1)*K^(α-1) := by
    rw [← Real.mul_rpow (div_nonneg hcp.le hK.le) hK.le,div_mul_cancel₀ _ hK.ne']
  have hfactor := mul_pos hα (Real.rpow_pos_of_pos hK (α-1))
  have hs := (eq_div_iff (sub_ne_zero.mpr hl.ne')).mp he
  rw [hpow] at hs
  change α*((c/K)^(α-1)*K^(α-1))*(b-a) = b^α-a^α at hs
  rw [← hs]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hl.le)
    nlinarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ (c/K)^(α-1) by linarith) hfactor.le]
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hl.le)
    nlinarith only [mul_le_mul_of_nonneg_left (show (c/K)^(α-1) ≤ 2 by linarith) hfactor.le]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real

end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Real

def measurementWindowRadius (α : ℝ) := if h : 0 < α then (measurementPowerWindow α h).choose else 0

theorem measurementWindowRadius_spec {α : ℝ} (hα : 0 < α) :
    0 < measurementWindowRadius α ∧ measurementWindowRadius α ≤ 1/2 ∧
    ∀ K a b : ℝ, 0 < K → a ≤ b → (1-measurementWindowRadius α)*K ≤ a → b ≤ (1+measurementWindowRadius α)*K →
      (α*K^(α-1)/2)*(b-a) ≤ b^α-a^α ∧ b^α-a^α ≤ (2*α*K^(α-1))*(b-a) := by
  simpa only [measurementWindowRadius,dif_pos hα] using (measurementPowerWindow α hα).choose_spec

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real

/-- Ceiling choice of the number of interpolation levels. -/
theorem select_measurement_levels (L ε : ℝ) (hL : 1 ≤ L) (he : 0 < ε) (heL : 1/ε ≤ exp L) :
    let c := 1/log 2+1
    let M := ⌈c*L⌉₊
    1 ≤ M ∧ (M:ℝ) ≤ (c+1)*L ∧ (2:ℝ)^(-(M:ℝ)) ≤ ε := by
  intro c M
  have hp := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hc : 1 ≤ c := by dsimp [c]; linarith [one_div_pos.mpr hp]
  have hM₀ := Nat.le_ceil (c*L)
  change c*L ≤ (M:ℝ) at hM₀
  have hML : 1 ≤ c*L := one_le_mul_of_one_le_of_one_le hc hL
  have hMr := hML.trans hM₀
  have hM : 1 ≤ M := by exact_mod_cast hMr
  refine ⟨hM,?_,?_⟩
  · have h := Nat.ceil_lt_add_one (zero_le_one.trans hML)
    change (M:ℝ) < c*L+1 at h
    nlinarith
  · have hlog : L/log 2 ≤ M := by
      apply le_trans _ hM₀
      rw [show c*L= L/log 2+L by dsimp [c]; ring]
      linarith
    have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hp).mp hlog)
    have h := heL.trans hexp
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at h
    rw [Real.rpow_neg (by norm_num),Real.rpow_natCast]
    apply (inv_le_comm₀ (by positivity) he).2
    simpa only [one_div] using h

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real

def measurementRateConstant (α C C₀ Cfar U κ : ℝ) :=
  64*4^α*C*C₀*U^3+128*α*C*Cfar/κ^2*U^9+4*C

end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Real
/-- The constants here depend only on the exponent. The copy dimension
is minimal, and the number of interpolation levels is rounded upwards. -/
structure GridScaleConstants (z : ℕ) where
  level : ℝ
  dimension : ℝ
  neighborhood : ℝ
  precision : ℝ
  level_large : 20000 ≤ level
  level_window : 512 ≤ measurementWindowRadius ((z:ℝ)/2)*level
  dimension_large : 1 ≤ dimension
  dimension_pattern : 2/log 2+1 ≤ dimension
  dimension_levels : (1/log 2+1)+1 ≤ dimension
  neighborhood_pos : 0 < neighborhood
  neighborhood_small : neighborhood ≤ 1/1000000
  neighborhood_margin : 2*(2*((z:ℝ)/2)*3^(2*((z:ℝ)/2)-1))*sqrt level*neighborhood ≤ 1
  precision_pos : 0 < precision
  precision_small : precision ≤ 1
  precision_margin : precision*(level*dimension^4*2^((z:ℝ)/2)) ≤ (z:ℝ)/2
  copies : ∀ t L : ℝ, 2 ≤ t → 1 ≤ L → t ≤ exp L →
    ∃ D : ℕ, 1 ≤ D ∧ level^((z:ℝ)/2)*(t*D)^z ≤ (2:ℝ)^D ∧
      (∀ i : ℕ, 1 ≤ i → i < D → (2:ℝ)^i < level^((z:ℝ)/2)*(t*i)^z) ∧
      (D:ℝ) ≤ dimension*L ∧ (2:ℝ)^D ≤ 2*level^((z:ℝ)/2)*(t*D)^z

theorem grid_scale_constants (z : ℕ) (hz : 1 ≤ z) : Nonempty (GridScaleConstants z) := by
  let α := (z:ℝ)/2
  have hα : 0 < α := by
    dsimp [α]
    have h : (1:ℝ) ≤ z := by exact_mod_cast hz
    linarith
  let δ := measurementWindowRadius α
  have hδ : 0<δ := (measurementWindowRadius_spec hα).1
  let C₀ := max 20000 (512/δ)
  have hc : 20000 ≤ C₀ := le_max_left _ _
  have hC₀ : 1 ≤ C₀ := by linarith
  have hC := Real.one_le_rpow hC₀ hα.le
  obtain ⟨K,hK,hcopy⟩ := select_copy_dimension z _ hC
  let U := max K (max 1 (max (2/log 2+1) ((1/log 2+1)+1)))
  have huK : K ≤ U := le_max_left _ _
  have hu : max 1 (max (2/log 2+1) ((1/log 2+1)+1)) ≤ U := le_max_right _ _
  have hu' : 1 ≤ U := (le_max_left _ _).trans hu
  have hu'' := (le_max_right 1 _).trans hu
  let F := 2*(2*α*3^(2*α-1))*sqrt C₀
  let G := C₀*U^4*2^α
  have hf : 0 < F := by dsimp [F]; positivity
  have hg : 0 < G := by dsimp [G]; positivity
  let η := min (1/1000000) (1/F)
  let κ := min 1 (α/G)
  refine ⟨⟨C₀,U,η,κ,hc,?_,hu',(le_max_left _ _).trans hu'',(le_max_right _ _).trans hu'',
    lt_min (by norm_num) (by positivity),min_le_left _ _,?_,lt_min zero_lt_one (div_pos hα hg),
    min_le_left _ _,?_,?_⟩⟩
  · have h := (div_le_iff₀ hδ).mp (le_max_right 20000 (512/δ))
    simpa only [mul_comm,C₀,δ] using h
  · change F*η ≤ 1
    simpa only [mul_one_div_cancel hf.ne'] using mul_le_mul_of_nonneg_left (min_le_right (1/1000000:ℝ) (1/F)) hf.le
  · exact (le_div_iff₀ hg).mp (min_le_right 1 (α/G))
  · intro t L ht hL htl
    obtain ⟨D,hD,hlo,hmin,hdim,hhi⟩ := hcopy t L ht hL htl
    exact ⟨D,hD,hlo,hmin,hdim.trans (mul_le_mul_of_nonneg_right huK (by linarith)),hhi⟩

theorem grid_log_exp {k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (he : 0<ε) : 1/ε ≤ exp (logScale k ε) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ)/ε := by positivity
  calc
    _ ≤ (k:ℝ)/ε := div_le_div_of_nonneg_right hk' he.le
    _ = exp (log ((k:ℝ)/ε)) := (exp_log hp).symm
    _ ≤ _ := exp_le_exp.mpr (by dsimp [logScale]; linarith)

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real

def gridRows (k : ℕ) := k/4
def gridColumns (k : ℕ) (t : ℝ) := min (gridRows k) ⌊t^2⌋₊

theorem grid_rows_columns (k : ℕ) (t : ℝ) (hk : 4≤ k) (ht : 2≤ t) :
    let q := gridRows k
    let B := gridColumns k t
    1 ≤ q ∧ 1 ≤ B ∧ B+2*q+1≤ k ∧ (B:ℝ) ≤ t^2 ∧
      (k:ℝ)/8 ≤ q ∧ min (k:ℝ) (t^2)/8 ≤ B := by
  intro q B
  have hq : 1 ≤ q := by dsimp [q,gridRows]; omega
  have hqk : k ≤ 8*q := by dsimp [q,gridRows]; omega
  have hqr : (k:ℝ)/8 ≤ q := by
    have h : (k:ℝ) ≤ 8*(q:ℝ) := by exact_mod_cast hqk
    linarith
  have hfloor := Nat.floor_le (sq_nonneg t)
  have hfloor' := Nat.lt_floor_add_one (t^2)
  have ht₂ : 2 ≤ t^2 := by nlinarith [sq_nonneg (t-1)]
  have hlo : t^2/2 ≤ (⌊t^2⌋₊:ℝ) := by linarith
  have hB : 1 ≤ ⌊t^2⌋₊ := by exact_mod_cast (show (1:ℝ) ≤ (⌊t^2⌋₊:ℝ) by linarith)
  have hbcut : B ≤ ⌊t^2⌋₊ := min_le_right _ _
  refine ⟨hq,le_min hq hB,?_,(by exact_mod_cast hbcut : (B:ℝ) ≤ (⌊t^2⌋₊:ℝ)).trans hfloor,hqr,?_⟩
  · have hb : B ≤ q := min_le_left _ _
    dsimp [q,gridRows] at *
    omega
  · change _ ≤ ((min q ⌊t^2⌋₊ : ℕ):ℝ)
    rw [Nat.cast_min]
    exact le_min ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans hqr)
      ((div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans (by linarith))
end CapacitatedCoresets
namespace CapacitatedCoresets
open Real

end CapacitatedCoresets
end
end


end SiteGeometryProof

namespace SiteGeometryProof
local instance : CirclePhases := ⟨fun _ _ _ => 0⟩
namespace CapacitatedCoresets
/-- Apply the proved interpolation lemma with a positive uniform constant. -/
theorem lemma10_7 : Lemma10_7Statement := by
  intro α hα
  obtain ⟨C, hC⟩ := PriceCapacities.LowerBound.lemma_10_7 α hα
  let B := max 1 C
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hCB : C ≤ B := le_max_right _ _
  refine ⟨B, hB, ?_⟩
  intro K₀ hK M hM
  obtain ⟨K, γ, hlevels, hrec, hcost, hmass, hder⟩ := hC K₀ hK M hM
  refine ⟨⟨K, γ, fun l => (hlevels l).1, fun l => (hlevels l).2, ?_, ?_, ?_, ?_⟩⟩
  · exact hcost.trans (by gcongr)
  · exact hmass.trans (by gcongr)
  · exact hder.trans (by gcongr)
  · intro h u hu hh hhu
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    exact (hrec u h hu hh hhu).trans (by gcongr)

end CapacitatedCoresets

namespace CapacitatedCoresets
abbrev PatternIndex (r : ℕ) := Fin r → Bool
theorem logScale_ge_one (k : ℕ) (hk : 1 ≤ k) (ε : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) : 1 ≤ logScale k ε := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hratio : (1 : ℝ) ≤ (k : ℝ) / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hh := Real.log_nonneg hratio
  dsimp only [logScale]
  linarith
def GroupGeometry.near {d : ℕ} {A I J : Type*} [Fintype A] [Fintype I] [Fintype J]
    (G : GroupGeometry d A I J) (a : A) (i : I) (j : J) : Set (Euclidean d) :=
  pointNeighborhood (G.group a i j) G.radius
end CapacitatedCoresets
noncomputable section
open PriceCapacities.LowerBound
open Real
namespace HardParameters

private def patternSet (c : HardConsts) (z k : ℕ) (ε t : ℝ) : Set ℕ :=
  {d | Even d ∧ 2 ≤ d ∧ c.d0 ≤ d ∧
    (2:ℝ)^(d-1) < c.κN / (ε*t*PriceCapacities.LowerBound.logScale k ε^(z+20))^2}

theorem dimension (c : HardConsts) (z k : ℕ) (ε t : ℝ)
    (hzero : c.d0 = 2) (hκ : c.κN = 1) (ht : 2 ≤ t) (he : 0 < ε)
    (hL : 1 ≤ PriceCapacities.LowerBound.logScale k ε)
    (hlog : 1 / ε ≤ exp (PriceCapacities.LowerBound.logScale k ε))
    (hs : ε*t*PriceCapacities.LowerBound.logScale k ε^(z+20) ≤ 1/4) :
    let d := patternDim c z k ε t
    2 ≤ d ∧ (d:ℝ) ≤ (2 / log 2 + 1)*PriceCapacities.LowerBound.logScale k ε := by
  classical
  intro d
  let L := PriceCapacities.LowerBound.logScale k ε
  let a := ε*t*L^(z+20)
  have ht' : 0 < t := by linarith
  have hL' : 0 < L := by change 0 < PriceCapacities.LowerBound.logScale k ε;linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have has : a ≤ 1/4 := hs
  have haε : ε ≤ a := by
    have hu := one_le_pow₀ hL (n := z+20)
    change ε ≤ ε*t*L^(z+20)
    exact (le_mul_of_one_le_right he.le (by linarith : 1 ≤ t)).trans
      (le_mul_of_one_le_right (mul_nonneg he.le ht'.le) hu)
  have hsmall : 2 < 1/a^2 := by
    apply (lt_div_iff₀ (sq_pos_of_pos ha)).2
    nlinarith [mul_self_le_mul_self ha.le has]
  let A := patternSet c z k ε t
  have h2 : 2 ∈ A := by
    refine ⟨by decide,by decide,by omega,?_⟩
    simpa [hκ,a,L] using hsmall
  have hupper (j : ℕ) (hj : j ∈ A) : (j:ℝ) ≤ (2 / log 2 + 1)*L := by
    obtain ⟨_,hj₂,_,hj⟩ := hj
    have hp : (2:ℝ)^(j-1) < 1/a^2 := by simpa [hκ,a,L] using hj
    have he1 : 1/a ≤ exp L := (one_div_le_one_div_of_le he haε).trans hlog
    have hexp : (2:ℝ)^(j-1) ≤ exp (2*L) := hp.le.trans (by
      rw [two_mul,exp_add,← sq,← one_div_pow]
      exact pow_le_pow_left₀ (by positivity) he1 2)
    have h := Real.log_le_log (by positivity) hexp
    rw [Real.log_pow,Real.log_exp] at h
    have hj' : ((j-1:ℕ):ℝ) = (j:ℝ)-1 := by rw [Nat.cast_sub (by omega)];norm_num
    rw [hj'] at h
    have hu := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2 h
    calc
      (j:ℝ) ≤ (2*L)/log 2+1 := by linarith
      _ = (2/log 2)*L+1 := by ring
      _ ≤ (2/log 2+1)*L := by rw [add_mul,one_mul];gcongr
  have hb : BddAbove A := ⟨⌈(2/log 2+1)*L⌉₊,fun j hj => by
    exact_mod_cast (hupper j hj).trans (Nat.le_ceil _)⟩
  have hd : d ∈ A := Nat.sSup_mem ⟨2,h2⟩ hb
  exact ⟨hd.2.1,hupper d hd⟩
end HardParameters
end

noncomputable section
open PriceCapacities.LowerBound
open Real
namespace HardParameters

private structure Calibration (z : ℕ) where
  base : CapacitatedCoresets.GridScaleConstants z
  constants : HardConsts
  cPos : 0 < constants.Cz
  xi : constants.κξ = 1/1024
  eta : constants.κη = base.neighborhood
  Nval : constants.κN = 1
  dmin : constants.d0 = 2
  tol : 0 < constants.κt
  quarter : constants.κt ≤ 1/4
  prec : constants.κt ≤ base.precision
  levels : 1/log 2+1 ≤ constants.Cz
  scale : base.level^((z:ℝ)/2) ≤ constants.Cz
  sizeM : constants.Cz+1 ≤ base.dimension
  copy : ∀ t L : ℝ, 2 ≤ t → 1 ≤ L → t ≤ exp L → ∃ D : ℕ,
    1 ≤ D ∧ constants.Cz*(t*D)^z ≤ (2:ℝ)^D ∧ (D:ℝ) ≤ base.dimension*L

private theorem calibrate (z : ℕ) (hz : 1 ≤ z) : Nonempty (Calibration z) := by
  obtain ⟨b⟩ := CapacitatedCoresets.grid_scale_constants z hz
  let α := (z:ℝ)/2
  have hα : 0 < α := by dsimp [α]; exact div_pos (by exact_mod_cast (by omega : 0 < z)) (by norm_num)
  let C := max (1/log 2+1) (b.level^α)
  have hC : 1 ≤ C := by
    apply le_trans _ (le_max_left _ _)
    have hlog : 0 < log 2 := Real.log_pos (by norm_num)
    linarith [one_div_pos.mpr hlog]
  obtain ⟨K,hK,hcopy⟩ := CapacitatedCoresets.select_copy_dimension z C hC
  let U := max b.dimension (max K (C+1))
  have hbu : b.dimension ≤ U := le_max_left _ _
  have hku : K ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hcu : C+1 ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have hU : 0 < U := hK.trans_le hku
  have hlev : 0 < b.level := by linarith [b.level_large]
  let G := b.level * U^4 * (2:ℝ)^α
  have hG : 0 < G := by dsimp [G];positivity
  let p := min b.precision (α/G)
  have hp : 0 < p := lt_min b.precision_pos (div_pos hα hG)
  let b' : CapacitatedCoresets.GridScaleConstants z := { b with
    dimension := U
    precision := p
    dimension_large := b.dimension_large.trans hbu
    dimension_pattern := b.dimension_pattern.trans hbu
    dimension_levels := b.dimension_levels.trans hbu
    precision_pos := hp
    precision_small := (min_le_left _ _).trans b.precision_small
    precision_margin := (le_div_iff₀ hG).1 (min_le_right _ _)
    copies := by
      intro t L ht hL htL
      obtain ⟨D,hd,hh,hm,hsize,hl⟩ := b.copies t L ht hL htL
      exact ⟨D,hd,hh,hm,hsize.trans (mul_le_mul_of_nonneg_right hbu (by linarith)),hl⟩ }
  let c : HardConsts := ⟨C,1/1024,b.neighborhood,1,min (1/4) p,2⟩
  refine ⟨⟨b',c,zero_lt_one.trans_le hC,rfl,rfl,rfl,rfl,lt_min (by norm_num) hp,
    min_le_left _ _,min_le_right _ _,le_max_left _ _,le_max_right _ _,hcu,?_⟩⟩
  intro t L ht hL htL
  obtain ⟨D,hpos,hlo,_,hsize,_⟩ := hcopy t L ht hL htL
  exact ⟨D,hpos,hlo,hsize.trans (mul_le_mul_of_nonneg_right hku (by linarith))⟩

private theorem values {z k : ℕ} (a : Calibration z) (hk : 4 ≤ k) (ε t : ℝ)
    (he : 0 < ε) (he' : ε < 1/4) (ht : 2 ≤ t)
    (hp : ε*t*logScale k ε^(z+20) ≤ a.constants.κt) :
    let c := a.constants
    let D := copyDim c z t
    let d := patternDim c z k ε t
    let M := interpM c k ε
    let L := logScale k ε
    1 ≤ D ∧ 2 ≤ d ∧ 1 ≤ M ∧ (D:ℝ) ≤ a.base.dimension*L ∧
    (d:ℝ) ≤ a.base.dimension*L ∧ (M:ℝ) ≤ a.base.dimension*L ∧
    c.Cz*(t*D)^z ≤ (2:ℝ)^D ∧ (2:ℝ)^(-(M:ℝ)) ≤ ε := by
  intro c D d M L
  have hl := CapacitatedCoresets.logScale_eq_paper k (by omega) ε he
  have hL : 1 ≤ L := by
    rw [show L = CapacitatedCoresets.logScale k ε from hl.symm]
    exact CapacitatedCoresets.logScale_ge_one k (by omega) ε he (by linarith)
  have hlog : 1/ε ≤ exp L := by
    rw [show L = CapacitatedCoresets.logScale k ε from hl.symm]
    exact CapacitatedCoresets.grid_log_exp (by omega) he
  have htol : ε*t*L^(z+20) ≤ 1/4 := hp.trans a.quarter
  have he'': ε*t ≤ 1/4 := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL (n := z+20))).trans htol
  have htL : t ≤ exp L := (show t ≤ 1/ε from (le_div_iff₀ he).2 (by linarith)).trans hlog
  obtain ⟨D',hpos,hlo,hu⟩ := a.copy t L ht hL htL
  let S := {i : ℕ | 1 ≤ i ∧ c.Cz*(t*i)^z ≤ (2:ℝ)^i}
  have hin : D' ∈ S := ⟨hpos,hlo⟩
  have hD : D ∈ S := Nat.sInf_mem ⟨D',hin⟩
  have hDD : D ≤ D' := Nat.sInf_le hin
  obtain ⟨hd,hd'⟩ := dimension c z k ε t a.dmin a.Nval ht he hL hlog htol
  have hMlo : ⌈(1/log 2+1)*L⌉₊ ≤ M :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right a.levels (by linarith))
  obtain ⟨hm,_,hdec⟩ := CapacitatedCoresets.select_measurement_levels L ε hL he hlog
  have hU := Nat.ceil_lt_add_one (mul_nonneg a.cPos.le (by linarith : 0 ≤ L))
  refine ⟨hD.1,hd,hm.trans hMlo,(by exact_mod_cast hDD : (D:ℝ) ≤ D').trans hu,
    hd'.trans (mul_le_mul_of_nonneg_right a.base.dimension_pattern (by linarith)),?_,hD.2,?_⟩
  · have hh := mul_le_mul_of_nonneg_right a.sizeM (by linarith : 0 ≤ L)
    change (⌈c.Cz*L⌉₊:ℝ) ≤ _
    calc
      _ ≤ c.Cz*L+1 := hU.le
      _ ≤ (c.Cz+1)*L := by linarith
      _ ≤ _ := hh
  · apply le_trans _ hdec
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact neg_le_neg (by exact_mod_cast hMlo)

end HardParameters
end

noncomputable section
open PriceCapacities.LowerBound
open scoped BigOperators NNReal
namespace CoresetTransfer

private theorem zeroColumn {X : Type} (P : WeightedSet X) {n : ℕ} {h : Fin n → ℝ}
    {a : X → Fin (n + 1) → ℝ} (ha : IsLoadAssignment P (Fin.cons 0 h) a)
    {x : X} (hx : x ∈ P.support) : a x 0 = 0 := by
  have H := ha.2.2 0
  have B := Finset.single_le_sum (f := fun y => a y 0) (fun y _ => ha.1 y 0) hx
  exact le_antisymm (B.trans_eq H) (ha.1 x 0)

private theorem zeroLoadCost {X : Type} [PseudoMetricSpace X] {m : ℕ} (P : WeightedSet X)
    (z : ℝ) (p : X) (C : Fin m → X) (h : Fin m → ℝ) :
    capCost z P (Fin.cons p C) (Fin.cons 0 h) = capCost z P C h := by
  classical
  unfold capCost
  congr 1
  ext v
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨fun x i => a x i.succ, ⟨fun x i => ha.1 x i.succ, ?_, fun i => ha.2.2 i.succ⟩, ?_⟩
    · intro x hx
      simpa only [Fin.sum_univ_succ, zeroColumn P ha hx, zero_add] using ha.2.1 x hx
    · apply Finset.sum_congr rfl
      intro x hx
      simp only [Fin.sum_univ_succ, zeroColumn P ha hx, zero_mul, zero_add, Fin.cons_succ]
  · rintro ⟨a,ha,rfl⟩
    refine ⟨fun x => Fin.cons 0 (a x), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x i
      exact Fin.cases (by simp) (ha.1 x) i
    · intro x hx
      simpa [Fin.sum_univ_succ] using ha.2.1 x hx
    · intro i
      exact Fin.cases (by simp) (ha.2.2) i
    · apply Finset.sum_congr rfl
      intro x hx
      simp [Fin.sum_univ_succ]

private theorem fewerCenters {X : Type} [PseudoMetricSpace X] {P Q : WeightedSet X} {z ε : ℝ}
    {k m : ℕ} (hm : m ≤ k) (hc : IsCapacitatedCoreset k z ε P Q) :
    IsCapacitatedCoreset m z ε P Q := by
  induction hm with
  | refl => exact hc
  | @step k h ih =>
    apply ih
    refine ⟨hc.1, ?_⟩
    intro C h hh
    by_cases hpos : 0 < k
    · let a := C ⟨0,hpos⟩
      have hh' : IsFeasibleLoad (totalWeight P) (Fin.cons 0 h) :=
        ⟨fun i => Fin.cases (by simp) hh.1 i, by simpa [Fin.sum_univ_succ] using hh.2⟩
      simpa only [zeroLoadCost] using hc.2 (Fin.cons a C) (Fin.cons 0 h) hh'
    · have hk : k = 0 := by omega
      subst k
      have hv (W : WeightedSet X) : capCost z W C h = 0 := by
        unfold capCost
        have hsub : {c : ℝ | ∃ a, IsLoadAssignment W h a ∧ c = assignmentCost z W C a} ⊆ {0} := by
          rintro c ⟨a,_,rfl⟩
          simp [assignmentCost]
        rcases Set.subset_singleton_iff_eq.mp hsub with H|H <;> rw [H] <;> simp
      simp [hv]

open CapacitatedCoresets (Euclidean WeightedPointSet l2Equiv)

variable {d : ℕ} {X : Type} [PseudoMetricSpace X] (E : Euclidean d ≃ X)

-- Real weights on coordinate functions corresponding to a platform weighted set.
private def weights (S : WeightedSet X) :
    WeightedPointSet (Euclidean d) := by
  classical
  let e := E
  refine ⟨Finsupp.onFinset (S.support.map e.symm.toEmbedding) (fun x => (S (e x) : ℝ)) ?_, fun _ => NNReal.coe_nonneg _⟩
  intro x hx
  simpa [Finset.mem_map_equiv, Finsupp.mem_support_iff] using hx

private theorem weightAt (S : WeightedSet X) (x : Euclidean d) :
    (weights E S).weight x = (S (E x) : ℝ) := rfl

private theorem carrier (S : WeightedSet X) :
    (weights E S).support = S.support.map E.symm.toEmbedding := by
  classical
  ext x
  simp [WeightedPointSet.support, Finsupp.mem_support_iff, weightAt]

private theorem sumCarrier (S : WeightedSet X) (f : Euclidean d → ℝ) :
    ∑ x : (weights E S).support, f x = ∑ y ∈ S.support, f (E.symm y) := by
  rw [Finset.sum_coe_sort,carrier,Finset.sum_map]
  rfl

private theorem mass (S : WeightedSet X) :
    (weights E S).mass = totalWeight S := by
  simp [WeightedPointSet.mass_eq_sum, carrier, weightAt, totalWeight, wsum]

private theorem mappedInput (P : Finset (Euclidean d)) :
    weights E (unweighted (P.map E.toEmbedding)) = WeightedPointSet.ofFinset P := by
  classical
  have extW {X : Type} (A B : WeightedPointSet X) (h : A.weight = B.weight) : A = B := by
    cases A; cases B; congr
  apply extW
  ext x
  by_cases hx : x ∈ P <;> simp [hx, weightAt, WeightedPointSet.ofFinset_weight, unweighted, Finsupp.finset_sum_apply,
    Finsupp.single_apply]

private theorem sameCost (hE : ∀ x y, CapacitatedCoresets.euclideanDistance x y = dist (E x) (E y)) {m : ℕ} (S : WeightedSet X) (z : ℝ)
    (C : Fin m → Euclidean d) (h : Fin m → ℝ) :
    CapacitatedCoresets.capacitatedCost (weights E S) z C h =
      capCost z S (fun i => E (C i)) h := by
  classical
  let e := E
  have hmem (y : X) :
      e.symm y ∈ (weights E S).support ↔ y ∈ S.support := by simp [carrier,e]
  have hsum (f : (weights E S).support → ℝ) :
      ∑ x, f x = ∑ y ∈ S.support, if hy : y ∈ S.support then f ⟨e.symm y,(hmem y).mpr hy⟩ else 0 := by
    let F (x : Euclidean d) := if hx : x ∈ (weights E S).support then f ⟨x,hx⟩ else 0
    calc
      _ = ∑ x : (weights E S).support, F x := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [F, dif_pos x.property]
      _ = _ := by
        rw [sumCarrier]
        apply Finset.sum_congr rfl
        intro y hy
        have hx : E.symm y ∈ (weights E S).support := (hmem y).mpr hy
        simp only [F, dif_pos hy, dif_pos hx]
        rfl
  unfold CapacitatedCoresets.capacitatedCost CapacitatedCoresets.transportCost capCost
  congr 1
  ext v
  constructor
  · rintro ⟨a,rfl⟩
    let b (y : X) (i : Fin m) :=
      if hy : y ∈ S.support then a.entry ⟨e.symm y,(hmem y).mpr hy⟩ i else 0
    refine ⟨b, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro y i
      dsimp [b]; split <;> first | apply a.nonneg | exact le_rfl
    · intro y hy
      simpa only [b,dif_pos hy,weightAt,e,Equiv.apply_symm_apply] using a.row_sum ⟨e.symm y,(hmem y).mpr hy⟩
    · intro i
      exact (hsum (fun x => a.entry x i)).symm.trans (a.col_sum i)
    · unfold CapacitatedCoresets.Assignment.cost assignmentCost
      dsimp only
      rw [hsum (fun x => ∑ i, a.entry x i * CapacitatedCoresets.euclideanCost z C x i)]
      apply Finset.sum_congr rfl
      intro y hy
      simp only [b,dif_pos hy,CapacitatedCoresets.euclideanCost,hE,e,Equiv.apply_symm_apply]
  · rintro ⟨b,hb,rfl⟩
    let a : CapacitatedCoresets.Assignment (weights E S) h := {
      entry := fun x => b (e x)
      nonneg := fun x i => hb.1 _ _
      row_sum := fun x => hb.2.1 _ ((hmem (e x)).mp (by simpa using x.property))
      col_sum := fun i => by
        rw [sumCarrier E S (fun x => b (e x) i)]; simpa only [e,Equiv.apply_symm_apply] using hb.2.2 i }
    refine ⟨a, ?_⟩
    unfold CapacitatedCoresets.Assignment.cost assignmentCost
    dsimp only [a]
    rw [sumCarrier E S (fun x => ∑ i, b (e x) i * CapacitatedCoresets.euclideanCost z C x i)]
    simp [CapacitatedCoresets.euclideanCost,hE,e]

theorem coreTransfer (hE : ∀ x y, CapacitatedCoresets.euclideanDistance x y = dist (E x) (E y))
    {k : ℕ} {z ε : ℝ} (P : Finset (Euclidean d)) (Q : WeightedSet X)
    (hc : IsCapacitatedCoreset k z ε (unweighted (P.map E.toEmbedding)) Q) :
    CapacitatedCoresets.IsCapacitatedCoreset (WeightedPointSet.ofFinset P) (weights E Q) k z ε := by
  rw [← mappedInput E]
  refine ⟨by simpa only [mass] using hc.1, ?_⟩
  intro m hm hmk C h hh
  have hsmall := fewerCenters hmk hc
  simpa only [sameCost E hE] using hsmall.2 (fun i => E (C i)) h
    (by simpa only [mass] using (show IsFeasibleLoad _ h from hh))

theorem weightsRestrict (Q : WeightedSet X) (s : Set X) :
    weights E (PriceCapacities.LowerBound.restrict Q s) =
    (weights E Q).restrict (E ⁻¹' s) := by
  classical
  have extW {A B : WeightedPointSet (Euclidean d)} (h : A.weight = B.weight) : A = B := by
    cases A; cases B; congr
  apply extW
  ext x
  by_cases hx : E x ∈ s <;>
    simp [weightAt,PriceCapacities.LowerBound.restrict,Finsupp.filter_apply,
      WeightedPointSet.restrict_weight,Set.mem_preimage,hx]

theorem sumTransfer (Q : WeightedSet X) (f : X → ℝ) :
    (weights E Q).sum (fun x => f (E x)) = wsum Q f := by
  classical
  simp [WeightedPointSet.sum,carrier,weightAt,wsum]

theorem nhTransfer (hE : ∀ x y, CapacitatedCoresets.euclideanDistance x y = dist (E x) (E y))
    (P : Finset (Euclidean d)) (hn : P.Nonempty) (η : ℝ) (x : Euclidean d) :
    Metric.infDist (E x) (P.map E.toEmbedding : Set X) ≤ η ↔
    x ∈ CapacitatedCoresets.pointNeighborhood P η := by
  classical
  have ne : (P.map E.toEmbedding : Set X).Nonempty := by simpa using (hn.map : (P.map E.toEmbedding).Nonempty)
  constructor
  · intro hh
    obtain ⟨y,hy,he⟩ := (P.map E.toEmbedding).finite_toSet.isCompact.exists_infDist_eq_dist ne (E x)
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hy
    exact ⟨u,hu,(hE x u).le.trans (he ▸ hh)⟩
  · rintro ⟨u,hu,h⟩
    apply (Metric.infDist_le_dist_of_mem (Finset.mem_map.mpr ⟨u,hu,rfl⟩ : E u ∈ P.map E.toEmbedding)).trans
    rwa [← hE]

end CoresetTransfer
end
open scoped BigOperators
noncomputable section
open PriceCapacities.LowerBound
open CapacitatedCoresets
namespace PaperGrid

private def signUnit (b : Bool) : ℤˣ := if b then 1 else -1
private def signEquiv (D : ℕ) : (Fin D → Bool) ≃ Cube D where
  toFun a := fun i => signUnit (a i)
  invFun a := fun i => decide (a i = 1)
  left_inv a := by funext i;cases h : a i <;> simp [signUnit,h]
  right_inv a := by funext i;rcases Int.units_eq_one_or (a i) with h | h <;> simp [signUnit,h]

private def pat (r : ℕ) : PatternIndex r ≃ PatternIdx (r+1) where
  toFun x := ⟨Fin.cons 1 (signEquiv r x),by intro i h;have hi : i=0 := Fin.ext h;subst i;rfl⟩
  invFun x := (signEquiv r).symm (Fin.tail x.1)
  left_inv x := by
    change (signEquiv r).symm (fun j => Fin.cons (α := fun _ : Fin (r+1) => ℤˣ) 1 (signEquiv r x) j.succ) = x
    simp
  right_inv x := by
    apply Subtype.ext
    change Fin.cons 1 ((signEquiv r) ((signEquiv r).symm (Fin.tail x.1))) = x.1
    rw [Equiv.apply_symm_apply]
    funext i
    exact Fin.cases (x.2 0 rfl).symm (fun _ => rfl) i

private theorem signEq (b : Bool) : sgn (signUnit b) = cubeSign b := by
  cases b <;> simp [sgn,signUnit,cubeSign]

private def groups (B q D : ℕ) : GridGroup B q D ≃ Cube D × Fin q × Fin B :=
  (signEquiv D).prodCongr (Equiv.refl _)

variable {B q D r : ℕ}
private abbrev Phase (B q D r : ℕ) :=
  (Cube D × Fin q × Fin B) → PatternIdx (r+1) → Bool → ℝ

private abbrev data (t ξ τ : ℝ) (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r) :
    InstanceData := ⟨D,B,q,r+1,t,ξ,τ,m,φ⟩

private abbrev mult (m : PatternIdx (r+1) → ℕ) := fun x => m (pat r x)
private abbrev localN (B q D : ℕ) (m : PatternIdx (r+1) → ℕ) := gridIndexCount B q D r (mult m)

private theorem count (t ξ τ : ℝ) (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r) :
    (data t ξ τ m φ).n = localN B q D m := by
  classical
  change 2*2^D*q*B*(∑ x : PatternIdx (r+1),m x) = gridIndexCount B q D r (mult m)
  rw [gridIndexCount_eq,← (pat r).sum_comp (fun x => m x)]
  dsimp only [mult]
  ring

private def phases (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r) : CirclePhases where
  offset := fun {B' q' D' r'} g x σ => by
    classical
    by_cases b : B' = B
    · subst B'
      by_cases hq : q' = q
      · subst q'
        by_cases hd : D' = D
        · subst D'
          by_cases h : r' = r
          · subst r'
            exact φ (groups B q D g) (pat r x) σ - 2*Real.pi / (m (pat r x)) + Real.pi
          · exact 0
        · exact 0
      · exact 0
    · exact 0

private theorem offset (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r)
    (g : GridGroup B q D) (x : PatternIndex r) (σ : Bool) :
    (phases m φ).offset g x σ =
      φ (groups B q D g) (pat r x) σ - 2*Real.pi / m (pat r x) + Real.pi := by
  unfold phases
  dsimp
  simp

private abbrev Axis (B q D : ℕ) (m : PatternIdx (r+1) → ℕ) :=
  RealizedGridAxis B q D r (localN B q D m + 1)

private def axis (t ξ τ : ℝ) (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r) :
    (data t ξ τ m φ).Coord ≃ Axis B q D m where
  toFun
    | .inl i => .inr (.inr (.inl i))
    | .inr (.inl j) => .inl j
    | .inr (.inr (.inl i)) => .inr (.inl i)
    | .inr (.inr (.inr (.inl l))) => .inr (.inr (.inr (.inl l)))
    | .inr (.inr (.inr (.inr (.inl l)))) => .inr (.inr (.inr (.inr (.inl l))))
    | .inr (.inr (.inr (.inr (.inr l)))) =>
      .inr (.inr (.inr (.inr (.inr (Fin.cast (congrArg (·+1) (count t ξ τ m φ)) l)))))
  invFun
    | .inl j => .inr (.inl j)
    | .inr (.inl i) => .inr (.inr (.inl i))
    | .inr (.inr (.inl i)) => .inl i
    | .inr (.inr (.inr (.inl l))) => .inr (.inr (.inr (.inl l)))
    | .inr (.inr (.inr (.inr (.inl l)))) => .inr (.inr (.inr (.inr (.inl l))))
    | .inr (.inr (.inr (.inr (.inr l)))) =>
      .inr (.inr (.inr (.inr (.inr (Fin.cast (congrArg (·+1) (count t ξ τ m φ)).symm l)))))
  left_inv := by rintro (i|j|l|x|a|s) <;> rfl
  right_inv := by rintro (i|j|l|x|a|s) <;> rfl

private def coords (t ξ τ : ℝ) (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r) :
    Euclidean (Fintype.card (Axis B q D m)) ≃ (data t ξ τ m φ).Space :=
  let p := (axis t ξ τ m φ).trans (Fintype.equivFin (Axis B q D m))
  (p.symm.arrowCongr (Equiv.refl ℝ)).trans (WithLp.equiv 2 _).symm

private theorem coords_apply (t ξ τ : ℝ) (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r)
    (v : Axis B q D m → ℝ) (i) :
    coords t ξ τ m φ (toCoordinates v) i = v (axis t ξ τ m φ i) := by simp [coords,toCoordinates]

private theorem isometry (t ξ τ : ℝ) (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r)
    (v w : Euclidean (Fintype.card (Axis B q D m))) :
    euclideanDistance v w = dist (coords t ξ τ m φ v) (coords t ξ τ m φ w) := by
  rw [EuclideanSpace.dist_eq]
  unfold euclideanDistance squaredDistance
  congr 1
  let p := (axis t ξ τ m φ).trans (Fintype.equivFin (Axis B q D m))
  simpa [coords,p,Real.dist_eq,sq_abs] using (p.sum_comp (fun j => (v j-w j)^2)).symm

private theorem mappedSite (t ξ τ : ℝ) (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r)
    (g : GridGroup B q D) (x : PatternIndex r) (σ : Bool) (j : Fin (mult m x)) :
    letI := phases m φ
    coords t ξ τ m φ (toCoordinates (gridSite t ξ τ g (⟨x,σ,j⟩ : PatternSite r (mult m)))) =
    (data t ξ τ m φ).point (groups B q D g) (pat r x) σ j := by
  classical
  letI := phases m φ
  have hang : CirclePhases.offset g x σ + regularAngle j =
      φ (groups B q D g) (pat r x) σ + 2*Real.pi*j/m (pat r x) := by
    change (phases m φ).offset g x σ + regularAngle j = _
    rw [offset]
    unfold regularAngle
    dsimp only [mult];ring
  ext i
  rw [coords_apply]
  rcases i with l|l|l|l|l|l
  · change 1*cubeSign (g.1 l)/Real.sqrt D + 0 = sgn (signUnit (g.1 l))/Real.sqrt D
    rw [signEq,one_mul,add_zero]
  · change spike _ _ _ + (0:ℝ) = _
    rw [add_zero];rfl
  · change spike _ _ _ + (0:ℝ) = _
    rw [add_zero];rfl
  · change ξ*cubeSign (signedPattern σ x l)/Real.sqrt (r+1:ℕ) + 0 =
      (if σ then 1 else -1)*ξ*(sgn ((pat r x).1 l)/Real.sqrt (r+1:ℕ))
    refine Fin.cases ?_ (fun i => ?_) l
    · cases σ <;> simp [signedPattern,cubeSign,pat,sgn] <;> ring
    · cases σ <;> cases e : x i <;> simp [signedPattern,cubeSign,pat,sgn,signEquiv,signUnit,e] <;> ring
  · change 0 + phaseCircle (CirclePhases.offset g x σ) τ j l =
      (if (l:ℕ) = 0 then τ * Real.cos _ else τ * Real.sin _)
    fin_cases l <;> simp [phaseCircle,hang,data]
  · change (0:ℝ)+0=0
    exact add_zero 0

private theorem mappedGroup (t ξ τ : ℝ) (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r)
    (g : GridGroup B q D) :
    letI := phases m φ
    (gridGroupPoints (localN B q D m+1) (mult m) t ξ τ g).map (coords t ξ τ m φ).toEmbedding =
      (data t ξ τ m φ).group (groups B q D g) := by
  classical
  letI := phases m φ
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨⟨x,b,i⟩,_,rfl⟩ := Finset.mem_image.mp hu
    apply Finset.mem_biUnion.mpr
    refine ⟨pat r x,Finset.mem_univ _,Finset.mem_image.mpr ⟨(b,i),Finset.mem_univ _,?_⟩⟩
    exact (mappedSite t ξ τ m φ g x b i).symm
  · intro hv
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨s,rfl⟩ := (pat r).surjective x
    obtain ⟨⟨b,i⟩,_,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_map.mpr
    refine ⟨_,Finset.mem_image.mpr ⟨(⟨s,b,i⟩ : PatternSite r (mult m)),Finset.mem_univ _,rfl⟩,?_⟩
    exact mappedSite t ξ τ m φ g s b i

private theorem mappedInput (t ξ τ : ℝ) (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r) :
    letI := phases m φ
    (gridInput (B:=B) (q:=q) (D:=D) (localN B q D m+1) (mult m) t ξ τ).map
      (coords t ξ τ m φ).toEmbedding = (data t ξ τ m φ).points := by
  classical
  letI := phases m φ
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hu
    apply Finset.mem_biUnion.mpr
    exact ⟨_,Finset.mem_univ _,(mappedGroup t ξ τ m φ g) ▸ Finset.mem_map.mpr ⟨u,hg,rfl⟩⟩
  · intro hv
    obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨h,rfl⟩ := (groups B q D).surjective g
    rw [← mappedGroup t ξ τ m φ h] at hg
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hg
    exact Finset.mem_map.mpr ⟨u,Finset.mem_biUnion.mpr ⟨h,Finset.mem_univ _,hu⟩,rfl⟩

private theorem localGroupNE (t ξ τ : ℝ) (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r)
    (hm : ∀ x, 0 < m x) (g : GridGroup B q D) :
    letI := phases m φ
    (gridGroupPoints (localN B q D m+1) (mult m) t ξ τ g).Nonempty := by
  classical
  letI := phases m φ
  let x : PatternIndex r := fun _ => true
  let v : PatternSite r (mult m) := ⟨x,true,⟨0,hm _⟩⟩
  exact ⟨_,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩

private theorem positiveMult (I : InstanceData) (hm : IsPatternMultiplicity I.m)
    (hp : 0 < I.points.card) : ∀ x, 0 < I.m x := by
  classical
  obtain ⟨W,w,hw,he⟩ := hm
  have hW : 0 < W := by
    by_contra! h
    have hzero : ∀ x, I.m x = 0 := by
      intro x
      have hc := he x
      rw [show W = 0 by omega] at hc
      simpa using hc
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hp
    obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨⟨b,j⟩,_,_⟩ := Finset.mem_image.mp hx
    have := j.isLt
    have hz := hzero x
    omega
  intro x
  have hw' := (hw x).1
  have hh : (0:ℝ) < (I.m x:ℝ) := by
    rw [he]
    have : (0:ℝ) < (patternCount I.d : ℕ) := by unfold patternCount; positivity
    positivity
  exact_mod_cast hh

private def Loc (I : InstanceData) (k z : ℕ) (ε t η C Λ : ℝ) : Prop :=
  (∀ g h : I.GroupIdx, g ≠ h → Disjoint (I.nbhd η (I.group g)) (I.nbhd η (I.group h))) ∧
  ∀ Q : WeightedSet I.Space, PriceCapacities.LowerBound.IsCapacitatedCoreset k (z:ℝ) ε (unweighted I.points) Q →
    size Q < I.points.card → totalWeight (I.far Q η) ≤ C*ε*t*I.points.card*Λ^9

private def Meas (I : InstanceData) (k z : ℕ) (ε t η C Λ : ℝ) : Prop :=
  ∀ Q : WeightedSet I.Space, PriceCapacities.LowerBound.IsCapacitatedCoreset k (z:ℝ) ε (unweighted I.points) Q →
    size Q < I.points.card → ∃ good : Finset (Cube I.D),
      9*(2:ℝ)^I.D ≤ 10*good.card ∧ ∀ a ∈ good,
      ∀ (J : Fin I.q → Finset (Fin I.B)) (θ : Fin I.q → EuclideanSpace ℝ (Fin I.d)),
      (∀ i, ‖θ i‖ = 1) → |∑ i, ∑ j ∈ J i, I.projErr Q η (a,i,j) (θ i)| ≤
        C*ε*I.points.card/t^(z-1)*Λ^10

private theorem toLoc {k z : ℕ} (t ξ τ ε η C : ℝ) (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r)
    (hm : ∀ x, 0 < m x) (hn : (data t ξ τ m φ).points.Nonempty)
    (G : GroupGeometry (Fintype.card (Axis B q D m)) (Fin D → Bool) (Fin q) (Fin B))
    (hP : G.input.map (coords t ξ τ m φ).toEmbedding = (data t ξ τ m φ).points)
    (hg : ∀ g : GridGroup B q D, (G.group g.1 g.2.1 g.2.2).map (coords t ξ τ m φ).toEmbedding =
      (data t ξ τ m φ).group (groups B q D g))
    (hη : G.radius = η) (hc : Lemma10_2At G k z ε t C 9) :
    Loc (data t ξ τ m φ) k z ε t η C (CapacitatedCoresets.logScale k ε) := by
  classical
  let I := data t ξ τ m φ
  let E := coords t ξ τ m φ
  have hE := isometry t ξ τ m φ
  have hnG : G.input.Nonempty := by
    simpa only [← hP, Finset.map_nonempty] using hn
  have groupne (g : GridGroup B q D) : (G.group g.1 g.2.1 g.2.2).Nonempty := by
    have h := localGroupNE t ξ τ m φ hm g
    letI := phases m φ
    have heq := (hg g).trans (mappedGroup t ξ τ m φ g).symm
    exact (Finset.map_nonempty.mp (heq.symm ▸ h.map))
  have near (g : GridGroup B q D) (x : Euclidean _) :
      E x ∈ I.nbhd η (I.group (groups B q D g)) ↔ x ∈ G.near g.1 g.2.1 g.2.2 := by
    change Metric.infDist (E x) (I.group _ : Set _) ≤ η ↔ _
    rw [← hg g,← hη]
    exact CoresetTransfer.nhTransfer E hE _ (groupne g) _ x
  constructor
  · intro g h hne
    obtain ⟨g,rfl⟩ := (groups B q D).surjective g
    obtain ⟨h,rfl⟩ := (groups B q D).surjective h
    apply Set.disjoint_left.mpr
    intro v ha hb
    obtain ⟨u,rfl⟩ := E.surjective v
    exact Set.disjoint_left.mp (G.disjoint_neighborhoods g h (fun hh => hne (hh ▸ rfl)))
      ((near g u).mp ha) ((near h u).mp hb)
  · intro Q hcore hs
    have hC := CoresetTransfer.coreTransfer E hE G.input Q (hP.symm ▸ hcore)
    have hcard : G.input.card = I.points.card := by rw [← hP,Finset.card_map]
    have hs' : (CoresetTransfer.weights E Q).supportSize < G.input.card := by
      simpa only [WeightedPointSet.supportSize,CoresetTransfer.carrier,Finset.card_map,hcard,size] using hs
    have hh := hc _ hC hs'
    have hf : E ⁻¹' {y | η < Metric.infDist y (I.points : Set _)} = farFromInput G.input G.radius := by
      ext u
      change η < Metric.infDist (E u) (I.points : Set _) ↔ _
      rw [← hP, ← hη,← not_le, CoresetTransfer.nhTransfer E hE _ hnG]
      simp [pointNeighborhood,farFromInput]
    have hm := CoresetTransfer.mass E (I.far Q η)
    rw [← hm]
    change (CoresetTransfer.weights E (PriceCapacities.LowerBound.restrict Q _)).mass ≤ _
    rw [CoresetTransfer.weightsRestrict, hf]
    simpa only [GroupGeometry.farMeasure,hcard] using hh


open HardParameters
private def farConstant (z : ℕ) := 100*((2:ℝ)^(z:ℝ)+300)
private def locConstant {z : ℕ} (a : Calibration z) :=
  farConstant z*a.base.dimension^9/a.base.neighborhood^2
private def measConstant {z : ℕ} (a : Calibration z) (C : ℝ) :=
  5*measurementRateConstant ((z:ℝ)/2) C a.base.level (farConstant z) a.base.dimension a.base.neighborhood

private theorem analyze {z k M : ℕ} (a : Calibration z) (hz : 1 ≤ z) (hk : 4 ≤ k)
    (ε t τ C : ℝ) (he : 0 < ε) (he' : ε < 1/4) (ht : 2 ≤ t)
    (m : PatternIdx (r+1) → ℕ) (φ : Phase B q D r) (hm : ∀ x, 0 < m x)
    (hb : 1 ≤ B) (hq : 1 ≤ q) (hB : B+2*q+1 ≤ k) (htB : (B:ℝ) ≤ t^2)
    (hDpos : 1 ≤ D) (hMpos : 1 ≤ M)
    (hD : (D:ℝ) ≤ a.base.dimension*CapacitatedCoresets.logScale k ε)
    (hd : ((r+1:ℕ):ℝ) ≤ a.base.dimension*CapacitatedCoresets.logScale k ε)
    (hM : (M:ℝ) ≤ a.base.dimension*CapacitatedCoresets.logScale k ε)
    (hcopy : a.constants.Cz*(t*D)^z ≤ (2:ℝ)^D) (hres : (2:ℝ)^(-(M:ℝ)) ≤ ε)
    (hp : ε*t*CapacitatedCoresets.logScale k ε^(z+20) ≤ a.base.precision)
    (hτ : 0 < τ) (hτe : τ^2 ≤ ε)
    (hτη : τ ≤ gridNeighborhoodRadius D (r+1) M a.base.neighborhood / 4)
    (hC : 0 < C) (hcert : ∀ K : ℝ, 0 < K → ∀ j : ℕ, 1 ≤ j → Nonempty (InterpolationCertificate ((z:ℝ)/2) K C j)) :
    let I := data t (section10PatternRadius (r+1)) τ m φ
    let η := gridNeighborhoodRadius D (r+1) M a.base.neighborhood
    Loc I k z ε t η (locConstant a) (CapacitatedCoresets.logScale k ε) := by
  classical
  intro I η
  letI := phases m φ
  letI : NeZero B := ⟨by omega⟩
  letI : NeZero q := ⟨by omega⟩
  letI : NeZero D := ⟨by omega⟩
  letI : NeZero M := ⟨by omega⟩
  let ξ := section10PatternRadius (r+1)
  let K := a.base.level*t^2*(D:ℝ)^2
  have hl := CapacitatedCoresets.logScale_ge_one k (by omega) ε he (by linarith)
  have κpos := a.base.neighborhood_pos
  have κsm := a.base.neighborhood_small
  have κsmall : a.base.neighborhood ≤ 1/4 := by linarith
  have uPos := zero_lt_one.trans_le a.base.dimension_large
  have hlev : 1 ≤ a.base.level := by linarith [a.base.level_large]
  have ht' : 0 < t := by linarith
  have hD' : (0:ℝ)< D := by exact_mod_cast hDpos
  have hK : 0 < K := by dsimp [K];positivity
  obtain ⟨hξ,hsq,hξd,_⟩ := grid_small_radii (D:=D) (d:=r+1) (M:=M) a.base.neighborhood ε κpos κsm he
  let G := section10GridGeometry (B:=B) (q:=q) (D:=D) (M:=M) (mult m) t ξ τ a.base.neighborhood ht κpos κsmall
  have hP : G.input.map (coords t ξ τ m φ).toEmbedding = I.points := mappedInput t ξ τ m φ
  have hg (g : GridGroup B q D) : (G.group g.1 g.2.1 g.2.2).map (coords t ξ τ m φ).toEmbedding =
        I.group (groups B q D g) := mappedGroup t ξ τ m φ g
  have hmg (x) : 0 < mult m x := hm _
  have hNon : I.points.Nonempty := by
    let g : GridGroup B q D := (fun _ => true,⟨0,hq⟩,⟨0,hb⟩)
    have hgn : (I.group (groups B q D g)).Nonempty := (hg g) ▸ (localGroupNE t ξ τ m φ hm g).map
    obtain ⟨u,hu⟩ := hgn
    exact ⟨u,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hu⟩⟩
  apply toLoc t ξ τ ε η _ m φ hm hNon G hP hg rfl
  exact (lemma10_2 (B:=B) (q:=q) (mult m) hmg t ε ξ τ a.base.neighborhood a.base.dimension
      (by omega) (by omega) (by omega) hz ht he (by linarith) hξ (by nlinarith [sq_nonneg (ξ-1)])
      hξd hτ hτe hτη κpos κsmall uPos hD hd hM).2

open PriceCapacities.LowerBound
open HardParameters
private def raw (B q D d : ℕ) (t ξ τ : ℝ) (m : PatternIdx d → ℕ)
    (φ : (Cube D × Fin q × Fin B) → PatternIdx d → Bool → ℝ) :
    InstanceData := ⟨D,B,q,d,t,ξ,τ,m,φ⟩

private theorem atInstance {z : ℕ} (hz : 1 ≤ z) (a : Calibration z) (C : ℝ)
    (hC : 0 < C) (hcert : ∀ K : ℝ, 0 < K → ∀ M : ℕ, 1 ≤ M → Nonempty (InterpolationCertificate ((z:ℝ)/2) K C M))
    {k : ℕ} (hk : 4 ≤ k) {ε t : ℝ} (he : 0 < ε) (he' : ε < 1/4) (ht : 2 ≤ t)
    (hp : ε*t*PriceCapacities.LowerBound.logScale k ε^(z+20) ≤ a.constants.κt) :
    let c := a.constants
    2 ≤ patternDim c z k ε t ∧ 0 < etaPar c z k ε t ∧
    ∀ m : PatternIdx (patternDim c z k ε t) → ℕ, IsPatternMultiplicity m →
    ∀ τ : ℝ, 0 < τ → τ ≤ etaPar c z k ε t / 4 → τ ^ 2 ≤ ε →
    ∀ φ, (k:ℝ)/ε ≤ ((hardData c z k ε t m τ φ).points.card : ℝ) →
      Loc (hardData c z k ε t m τ φ) k z ε t (etaPar c z k ε t) (locConstant a) (PriceCapacities.LowerBound.logScale k ε) := by
  classical
  intro c
  let D := copyDim c z t
  let M := interpM c k ε
  let B := numCols k t
  let q := numRows k
  obtain ⟨hD,hd,hM,hD',hd',hM',hcopy,hres⟩ := values a hk ε t he he' ht hp
  have hlog := CapacitatedCoresets.logScale_eq_paper k (by omega) ε he
  have hcan : CapacitatedCoresets.logScale k ε = PriceCapacities.LowerBound.logScale k ε := hlog
  have hη : etaPar c z k ε t = gridNeighborhoodRadius D (patternDim c z k ε t) M a.base.neighborhood := by
    unfold etaPar gridNeighborhoodRadius;rw [show c.κη = _ from a.eta]
  have hξ : xiPar c z k ε t = section10PatternRadius (patternDim c z k ε t) := by
    unfold xiPar section10PatternRadius;rw [show c.κξ = _ from a.xi]
  have ηpos : 0 < etaPar c z k ε t := by
    rw [hη];unfold gridNeighborhoodRadius
    exact div_pos a.base.neighborhood_pos (by
      have h1 : (0:ℝ)< D := by exact_mod_cast hD
      have h2 : (0:ℝ)< M := by exact_mod_cast hM
      have h3 : (0:ℝ)< patternDim c z k ε t := by exact_mod_cast ((by decide : 0 < 2).trans_le hd)
      positivity)
  refine ⟨hd,ηpos,?_⟩
  have hbq := grid_rows_columns k t hk ht
  obtain ⟨hq,hb,hbudget,hcols,_,_⟩ := hbq
  unfold hardData
  rw [hη,hξ]
  generalize hh : patternDim c z k ε t = n at ⊢
  have hd0 : 2 ≤ n := hh ▸ hd
  cases n with
  | zero => omega
  | succ r =>
    intro m hm τ hτ hτη hτε φ hsize
    let I := data t (section10PatternRadius (r+1)) τ m φ
    have hcard : 0 < I.points.card := by
      have hk' : (0:ℝ)< k := by exact_mod_cast (by omega : 0 < k)
      have htcard := (div_pos hk' he).trans_le hsize
      exact_mod_cast htcard
    have hm' := positiveMult I hm hcard
    have h := analyze (D:=D) (M:=M) a hz hk ε t τ C he he' ht m φ hm' hb hq hbudget hcols hD hM
      (by rw [hcan];exact hD') (by rw [← hh,hcan]; exact hd') (by rw [hcan];exact hM') hcopy hres
      (by rw [hcan];exact hp.trans a.prec) hτ hτε hτη hC hcert
    simpa only [hcan] using h

private theorem allConstants {z : ℕ} (hz : 1 ≤ z) (a : Calibration z) {C : ℝ} (hC : 0 < C) :
    0 < a.constants.Cz ∧ 0 < a.constants.κξ ∧ 0 < a.constants.κη ∧ 0 < a.constants.κN ∧ 0 < a.constants.κt ∧
    0 < locConstant a ∧ 0 < measConstant a C := by
  have hl : 0 < a.base.level := by linarith [a.base.level_large]
  have hu := zero_lt_one.trans_le a.base.dimension_large
  have he := a.base.neighborhood_pos
  have hα : 0<(z:ℝ)/2 := div_pos (by exact_mod_cast (by omega : 0 < z)) (by norm_num)
  refine ⟨a.cPos,(by rw [a.xi]; norm_num),(by rw [a.eta]; exact he),(by rw [a.Nval]; norm_num),a.tol,?_,?_⟩
  · unfold locConstant farConstant;positivity
  · unfold measConstant measurementRateConstant farConstant; positivity

end PaperGrid
end
end SiteGeometryProof
open SiteGeometryProof
open SiteGeometryProof.HardParameters
open SiteGeometryProof.PaperGrid
open PriceCapacities.LowerBound
theorem solution (z : ℕ) (hz : 1 ≤ z) :
    ∃ c : HardConsts, 0 < c.Cz ∧ 0 < c.κξ ∧ 0 < c.κη ∧ 0 < c.κN ∧ 0 < c.κt ∧
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℕ,
      ∀ k : ℕ, 4 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ t : ℝ, 2 ≤ t →
        ε * t * logScale k ε ^ (z + 20) ≤ c.κt →
        2 ≤ patternDim c z k ε t ∧ 0 < etaPar c z k ε t ∧
        ∀ m : PatternIdx (patternDim c z k ε t) → ℕ, IsPatternMultiplicity m →
        ∀ τ : ℝ, 0 < τ → τ ≤ etaPar c z k ε t / 4 → τ ^ 2 ≤ ε →
        ∀ φ : (Cube (copyDim c z t) × Fin (numRows k) × Fin (numCols k t)) →
            PatternIdx (patternDim c z k ε t) → Bool → ℝ,
          (k : ℝ) / ε ≤ ((hardData c z k ε t m τ φ).points.card : ℝ) →
          (∀ g g' : (hardData c z k ε t m τ φ).GroupIdx, g ≠ g' →
            Disjoint ((hardData c z k ε t m τ φ).nbhd (etaPar c z k ε t)
                ((hardData c z k ε t m τ φ).group g))
              ((hardData c z k ε t m τ φ).nbhd (etaPar c z k ε t)
                ((hardData c z k ε t m τ φ).group g'))) ∧
          ∀ Q : WeightedSet (hardData c z k ε t m τ φ).Space,
            IsCapacitatedCoreset k (z : ℝ) ε (unweighted (hardData c z k ε t m τ φ).points) Q →
            size Q < (hardData c z k ε t m τ φ).points.card →
            totalWeight ((hardData c z k ε t m τ φ).far Q (etaPar c z k ε t))
              ≤ C * ε * t * ((hardData c z k ε t m τ φ).points.card : ℝ) * logScale k ε ^ L := by
  obtain ⟨a⟩ := calibrate z hz
  have hα : 0<(z:ℝ)/2 := div_pos (by exact_mod_cast (by omega : 0 < z)) (by norm_num)
  obtain ⟨C,hC,hcert⟩ := SiteGeometryProof.CapacitatedCoresets.lemma10_7 _ hα
  obtain ⟨hc,hξ,hη,hN,ht,hL,hM⟩ := allConstants hz a hC
  refine ⟨a.constants,hc,hξ,hη,hN,ht,locConstant a,hL,9,?_⟩
  intro k hk ε he he' t hsep hp
  obtain ⟨hd,hη',H⟩ := atInstance hz a C hC hcert hk he he' hsep hp
  refine ⟨hd,hη',?_⟩
  intro m hm τ hτ hτη hτε φ hn
  exact H m hm τ hτ hτη hτε φ hn
