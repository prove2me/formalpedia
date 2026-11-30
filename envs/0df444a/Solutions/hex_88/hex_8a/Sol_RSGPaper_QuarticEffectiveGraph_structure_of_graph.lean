-- Prove2me | solution 1 for RSGPaper.QuarticEffectiveGraph.structure_of_graph
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:19:09.558338+00:00
-- url     : https://prove2.me/submissions/5d13e80c-dcf0-4f27-9df4-7afa64a8916c

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_33.hex_38.Thm_RSGPaper_QuarticCanonicalGuards_raw_equation
import Theorems.hex_21.hex_42.Thm_RSGPaper_QuarticEffectiveGraph_shape
import Theorems.hex_a2.hex_b3.Thm_RSGPaper_QuarticGraphReduction_full_iff
import Theorems.hex_db.hex_8c.Thm_RSGPaper_QuarticPrimaryLayout_graph_properties
import Mathlib
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Theorems.hex_f4.hex_37.Thm_RSGPaper_thm_3_2_supporting_subgroup_criterion

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSystem

open EIGAmbientLabel
open EIGLinearSolve
open EIGSiteChecks
open scoped BigOperators

theorem basis_sum {n : ℕ} (a : Bits n) : (∑ i : Fin n, a i • basis i) = a := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basis]
  · intro i _ different
    simp [basis, Pi.single_eq_of_ne different.symm]
  · simp

theorem apply_basis {n : ℕ} (f : Bits n →ₗ[Bit] Bit) (a : Bits n) :
    f a = ∑ i : Fin n, f (basis i) * a i := by
  conv_lhs => rw [← basis_sum a]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

end RSGPaper.EIGLinearSystem

end

section

set_option autoImplicit false

namespace RSGPaper.BooleanMonomials

variable {k : ℕ}

def support (x : Cube k) : Finset (Fin k) := Finset.univ.filter fun i => x i = 1

def cubeEquiv (k : ℕ) : Finset (Fin k) ≃ Cube k where
  toFun := indicator
  invFun := support
  left_inv := by
    intro A
    ext i
    by_cases hi : i ∈ A <;> simp [support, indicator, hi]
  right_inv := by
    intro x
    funext i
    have binary : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
    rcases binary (x i) with no | yes
    · simp [indicator, support, no]
    · simp [indicator, support, yes]

theorem eval_sub (a b : Coefficients k) (x : Cube k) :
    eval (a - b) x = eval a x - eval b x := by
  simp [eval, sub_mul, Finset.sum_sub_distrib]

theorem coefficients_zero (coeff : Coefficients k) (evaluates : ∀ x, eval coeff x = 0) :
    ∀ A, coeff A = 0 := by
  classical
  have claim (n : ℕ) : ∀ A : Finset (Fin k), A.card = n → coeff A = 0 := by
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      intro A nEq
      have zero := evaluates (indicator A)
      rw [eval_indicator] at zero
      rw [Finset.sum_eq_single A] at zero
      · exact zero
      · intro B takes different
        have subset : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp takes,different⟩
        have card : B.card < A.card := Finset.card_lt_card subset
        exact smaller B.card (nEq ▸ card) B rfl
      · intro fact
        exact (fact (Finset.mem_powerset.mpr (Finset.Subset.refl _))).elim
  intro A
  exact claim A.card A rfl

theorem eval_injective (k : ℕ) : Function.Injective (@eval k) := by
  intro a b equal
  have zero (x : Cube k) : eval (a - b) x = 0 := by rw [eval_sub, congrFun equal x, sub_self]
  funext A
  exact sub_eq_zero.mp (coefficients_zero (a - b) zero A)

theorem eval_bijective (k : ℕ) : Function.Bijective (@eval k) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨eval_injective k, Fintype.card_congr (Equiv.arrowCongr (cubeEquiv k) (Equiv.refl Bit))⟩

noncomputable def coefficients (f : Cube k → Bit) : Coefficients k :=
  (Equiv.ofBijective (@eval k) (eval_bijective k)).symm f

@[simp] theorem eval_coefficients (f : Cube k → Bit) : eval (coefficients f) = f :=
  (Equiv.ofBijective (@eval k) (eval_bijective k)).apply_symm_apply f

@[simp] theorem coefficients_eval (f : Coefficients k) : coefficients (eval f) = f :=
  (Equiv.ofBijective (@eval k) (eval_bijective k)).symm_apply_apply f

theorem coefficient_flip (f : Cube k → Bit) (j : Fin k) :
    coefficients (fun x => f (flip j x) + f x) = derivative j (coefficients f) := by
  apply eval_injective k
  funext x
  rw [eval_coefficients, derivative_eval, eval_coefficients]

end RSGPaper.BooleanMonomials

end

section

set_option autoImplicit false

namespace RSGPaper.ChartTransporters

open RSGRecognition

theorem add_self {A : Type} [AddCommGroup A] [Module (ZMod 2) A] (a : A) : a + a = 0 := by
  have two : (2 : ZMod 2) = 0 := by decide
  rw [← two_smul (ZMod 2), two, zero_smul]

theorem add_cancel_right {A : Type} [AddCommGroup A] [Module (ZMod 2) A] (a b : A) :
    a + b + b = a := by rw [add_assoc, add_self, add_zero]

section Relation

variable {A : Type} [AddCommGroup A] [Module (ZMod 2) A]

end Relation

variable {d r : ℕ}

def chartAction (a : Pos d) (f : Profile d r) : Equiv.Perm (Pos d × Lab r) where
  toFun p := (p.1 + a, p.2 + f p.1)
  invFun p := (p.1 + a, p.2 + f (p.1 + a))
  left_inv p := by
    change (p.1 + a + a, p.2 + f p.1 + f (p.1 + a + a)) = p
    rw [add_cancel_right, add_cancel_right]
  right_inv p := by
    change (p.1 + a + a, p.2 + f (p.1 + a) + f (p.1 + a)) = p
    rw [add_cancel_right, add_cancel_right]

def perm {V : Type} (ch : BinaryChart V) (a : Pos ch.d) (f : Profile ch.d ch.r) : Equiv.Perm V :=
  ch.coord.trans ((chartAction a f).trans ch.coord.symm)

@[simp] theorem coords {V : Type} (ch : BinaryChart V) (a : Pos ch.d) (f : Profile ch.d ch.r) (x : V) :
    ch.coord (perm ch a f x) = ((ch.coord x).1 + a, (ch.coord x).2 + f (ch.coord x).1) := by
  change ch.coord (ch.coord.symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem inChart_iff {V : Type} (ch : BinaryChart V) (g : Equiv.Perm V) :
    InChart ch g ↔ ∃ a f, g = perm ch a f := by
  constructor
  · rintro ⟨a, f, h⟩
    refine ⟨a, f, Equiv.ext fun x => ch.coord.injective ?_⟩
    rw [coords, ← h (ch.coord x), Equiv.symm_apply_apply]
  · rintro ⟨a, f, rfl⟩
    exact ⟨a, f, fun p => by simp⟩

end RSGPaper.ChartTransporters

end

section

set_option autoImplicit false

namespace RSGPaper.ChartActions

open RSGRecognition
open ChartTransporters

variable {V : Type} (ch : BinaryChart V)

def shiftProfile (a : Pos ch.d) (f : Profile ch.d ch.r) : Profile ch.d ch.r := fun x => f (x + a)

theorem comp (a b : Pos ch.d) (f g : Profile ch.d ch.r) :
    perm ch a f * perm ch b g = perm ch (a + b) (g + shiftProfile ch b f) := by
  apply Equiv.ext
  intro x
  apply ch.coord.injective
  change ch.coord (perm ch a f (perm ch b g x)) = _
  rw [coords, coords, coords]
  apply Prod.ext
  · change (ch.coord x).1 + b + a = (ch.coord x).1 + (a + b)
    rw [add_assoc, add_comm b a]
  · change (ch.coord x).2 + g (ch.coord x).1 + f ((ch.coord x).1 + b) =
      (ch.coord x).2 + (g (ch.coord x).1 + f ((ch.coord x).1 + b))
    rw [add_assoc]

theorem identity : perm ch 0 0 = 1 := by
  apply Equiv.ext
  intro x
  apply ch.coord.injective
  rw [coords]
  simp

theorem perm_inj {a b : Pos ch.d} {f g : Profile ch.d ch.r} (eq : perm ch a f = perm ch b g) :
    a = b ∧ f = g := by
  have all (p : Pos ch.d) :
      (p + a, f p) = (p + b, g p) := by
    have h := congrArg (fun v : Equiv.Perm V => ch.coord (v (ch.coord.symm (p, 0)))) eq
    simpa only [coords, Equiv.apply_symm_apply, zero_add] using h
  refine ⟨?_, funext (fun p => congrArg Prod.snd (all p))⟩
  have h := congrArg Prod.fst (all 0)
  simpa only [zero_add] using h

theorem centralizes_iff (a : Pos ch.d) (f h : Profile ch.d ch.r) :
    perm ch a f * perm ch 0 h = perm ch 0 h * perm ch a f ↔ delta a h = 0 := by
  rw [comp, comp, add_zero, zero_add]
  have unchanged : shiftProfile ch 0 f = f := by funext x; simp [shiftProfile]
  rw [unchanged]
  have eq : h + f = f + shiftProfile ch a h ↔ h = shiftProfile ch a h := by
    rw [add_comm h f, add_right_inj]
  have derivative : delta a h = h + shiftProfile ch a h := rfl
  rw [derivative, ← add_self (shiftProfile ch a h), add_left_inj]
  refine ⟨fun h => eq.mp (perm_inj ch h).2, fun h => ?_⟩
  exact congrArg (perm ch a) (eq.mpr h)

theorem moves_iff (a : Pos ch.d) (f : Profile ch.d ch.r) (x y : V) :
    perm ch a f x = y ↔ (ch.coord y).1 = (ch.coord x).1 + a ∧
      f (ch.coord x).1 = (ch.coord x).2 + (ch.coord y).2 := by
  rw [← ch.coord.injective.eq_iff, coords, Prod.ext_iff]
  have label : (ch.coord x).2 + f (ch.coord x).1 = (ch.coord y).2 ↔
      f (ch.coord x).1 = (ch.coord x).2 + (ch.coord y).2 := by
    constructor
    · intro h
      rw [← h, ← add_assoc, add_self, zero_add]
    · intro h
      rw [h, ← add_assoc, add_self, zero_add]
  rw [label, eq_comm (a := (ch.coord x).1 + a)]

theorem inverse (a : Pos ch.d) (f : Profile ch.d ch.r) :
    (perm ch a f)⁻¹ = perm ch a (shiftProfile ch a f) := by
  have one : perm ch a f * perm ch a (shiftProfile ch a f) = 1 := by
    rw [comp, add_self, add_self, identity]
  calc
    _ = (perm ch a f)⁻¹ * (perm ch a f * perm ch a (shiftProfile ch a f)) := by rw [one, mul_one]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel, one_mul]

theorem commutation (a : Pos ch.d) (f h : Profile ch.d ch.r) :
    perm ch a f * perm ch 0 h = perm ch 0 (shiftProfile ch a h) * perm ch a f := by
  rw [comp, comp, add_zero, zero_add]
  have fixed : shiftProfile ch 0 f = f := by funext p; simp [shiftProfile]
  have twice : shiftProfile ch a (shiftProfile ch a h) = h := by
    funext p
    simp only [shiftProfile, add_cancel_right]
  rw [fixed, twice, add_comm]

theorem conjugation (a : Pos ch.d) (f h : Profile ch.d ch.r) :
    perm ch a f * perm ch 0 h * (perm ch a f)⁻¹ = perm ch 0 (shiftProfile ch a h) := by
  rw [commutation, mul_assoc, mul_inv_cancel, mul_one]

def allowed : Subgroup (Equiv.Perm V) where
  carrier := {g | ∃ a f, g = perm ch a f}
  one_mem' := ⟨0, 0, (identity ch).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a,f,rfl⟩ ⟨b,g,rfl⟩
    exact ⟨a+b,g + shiftProfile ch b f, comp ch a b f g⟩
  inv_mem' := by
    rintro _ ⟨a,f,rfl⟩
    exact ⟨a,shiftProfile ch a f,inverse ch a f⟩

theorem allowed_iff (g : Equiv.Perm V) : g ∈ allowed ch ↔ InChart ch g := (inChart_iff ch g).symm

end RSGPaper.ChartActions

end

section

set_option autoImplicit false

namespace RSGPaper.ColorRemovalRigidity

open RSGRecognition

variable {t : ℕ}

theorem cancel_twice (u v : Pos t) : u + (u + v) = v := by rw [← add_assoc, add_self, zero_add]

end RSGPaper.ColorRemovalRigidity

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.ColorRemovalWitnesses

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))
variable (H : Subgroup (Equiv.Perm U)) (coloredH : H ≤ colored B)

theorem colored_base : colored B ≤ GraphAut (baseGraph B) := by
  intro g preserves u v
  change (∃ i, B.color (g u) (g v) = some i) ↔ ∃ i, B.color u v = some i
  rw [preserves u v]

end RSGPaper.ColorRemovalWitnesses

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.ColorRemovalWitnesses

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms
open ColorRemovalRigidity

variable {V : Type}

theorem valid_swap (G : SimpleGraph V) {u v : V} (adj : G.Adj u v)
    (f : GraphAut G) (square : f*f = 1) (forward : f.val u = v) (backward : f.val v = u) :
    ValidAt G (.inr ⟨s(u,v),adj⟩) f := by
  refine ⟨square, ?_, ?_⟩
  · intro identity
    have same := congrArg (fun h : GraphAut G => h.val u) identity
    exact (G.ne_of_adj adj) (same.symm.trans forward)
  · intro a b pair
    rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨forward,backward⟩
    · exact ⟨backward,forward⟩

variable {U : Type} {c t : ℕ} (B : Palette U c) (S : Fin c → Finset (Pos t))
variable (H : Subgroup (Equiv.Perm U)) (coloredH : H ≤ colored B)

end RSGPaper.ColorRemovalWitnesses

end

section

set_option autoImplicit false

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def Stable (f : Cube k → Cube k) : Prop :=
  ∀ a x, scalar a f x = scalar a f 0

theorem dot_single (j : Fin k) (v : Cube k) : dot (indicator {j}) v = v j := by
  rw [dot, Finset.sum_eq_single j]
  · simp [indicator]
  · intro i _ other
    simp [indicator, other]
  · simp

theorem scalar_single (f : Cube k → Cube k) (j : Fin k) (x : Cube k) :
    scalar (indicator {j}) f x = direction (indicator {j}) (fun y => f y j) x := by
  rw [scalar, dot_single]
  rfl

private def constantCoefficients (r : Bit) : Coefficients k := fun A => if A = ∅ then r else 0

private theorem eval_constant (r : Bit) : eval (constantCoefficients (k := k) r) = fun _ => r := by
  classical
  funext x
  rw [eval, Finset.sum_eq_single ∅]
  · simp [constantCoefficients, monomial]
  · intro A _ nonempty
    simp [constantCoefficients, nonempty]
  · simp

theorem coefficient_const (r : Bit) (A : Finset (Fin k)) (nonzero : A ≠ ∅) :
    coefficients (fun _ : Cube k => r) A = 0 := by
  rw [← eval_constant r, coefficients_eval]
  simp [constantCoefficients, nonzero]

theorem singleton_forces_zero (f : Cube k → Cube k) (stable : Stable f) (j : Fin k)
    (A : Finset (Fin k)) (nonempty : A ≠ ∅) (outside : j ∉ A) :
    coefficients (coordinate f j) (insert j A) = 0 := by
  have fixed : (fun x => (coordinate f j) (BooleanMonomials.flip j x) + (coordinate f j) x) =
      (fun _ : Cube k => scalar (indicator {j}) f 0) := by
    funext x
    rw [← show scalar (indicator {j}) f x = coordinate f j (BooleanMonomials.flip j x) + coordinate f j x
      from scalar_single f j x]
    exact stable _ _
  have target := coefficient_const (scalar (indicator {j}) f 0) A nonempty
  rw [← fixed, coefficient_flip] at target
  simpa [derivative,outside] using target

theorem no_diagonal_coefficient (f : Cube k → Cube k) (stable : Stable f) (j : Fin k)
    (A : Finset (Fin k)) (large : 2 ≤ A.card) (inside : j ∈ A) :
    coefficients (coordinate f j) A = 0 := by
  have length := Finset.card_erase_add_one inside
  have nonempty : A.erase j ≠ ∅ := by
    intro h
    rw [h, Finset.card_empty] at length
    omega
  have zero := singleton_forces_zero f stable j (A.erase j) nonempty (Finset.notMem_erase j A)
  rwa [Finset.insert_erase inside] at zero

theorem eval_add (a b : Coefficients k) (x : Cube k) :
    eval (a+b) x = eval a x + eval b x := by simp [eval, add_mul, Finset.sum_add_distrib]

theorem coefficients_add (f g : Cube k → Bit) :
    coefficients (f+g) = coefficients f + coefficients g := by
  apply eval_injective k
  funext x
  rw [eval_coefficients, eval_add, eval_coefficients, eval_coefficients]
  rfl

theorem scalar_add_coords (a : Cube k) (f g : Cube k → Bit) :
    direction a (f+g) = direction a f + direction a g := by
  funext x
  change f (x+a) + g (x+a) + (f x + g x) = (f (x+a) + f x) + (g (x+a) + g x)
  abel

theorem joined_directions (a b : Cube k) (f : Cube k → Bit) :
    direction (a+b) f = direction a f + direction b f + direction a (direction b f) := by
  have twice : ∀ v : Bit, v + v = 0 := by decide
  funext x
  have reorder : x + a + b = x + (a+b) := add_assoc x a b
  change f (x+(a+b)) + f x = (f (x+a) + f x) + (f (x+b) + f x) +
    ((f ((x+a)+b) + f (x+a)) + (f (x+b) + f x))
  rw [reorder]
  calc
    _ = f (x+(a+b)) + f x + (f (x+a) + f (x+a)) + (f (x+b) + f (x+b)) + (f x + f x) := by
      rw [twice,twice,twice,add_zero,add_zero,add_zero]
    _ = _ := by abel

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

abbrev partialDirection (i : Fin k) (g : Cube k → Bit) : Cube k → Bit := direction (e i) g
noncomputable abbrev C (f : Cube k → Cube k) (i : Fin k) := coefficients (coordinate f i)

theorem indicator_insert (i : Fin k) {A : Finset (Fin k)} (outside : i ∉ A) :
    indicator (insert i A) = e i + indicator A := by
  funext j
  by_cases same : j = i
  · subst j
    simp [indicator, outside]
  · simp [indicator, same]

theorem scalar_on (A : Finset (Fin k)) (f : Cube k → Cube k) :
    (fun x => scalar (indicator A) f x) =
      ∑ i ∈ A, direction (indicator A) (coordinate f i) := by
  classical
  funext x
  simp only [scalar, dot, indicator, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.sum_apply, Pi.add_apply, coordinate, direction]
  congr 1
  ext i
  simp

theorem coeff_scalar_zero (A T : Finset (Fin k)) (f : Cube k → Cube k)
    (stable : Stable f) (nonempty : T ≠ ∅) :
    coefficients (fun x => scalar (indicator A) f x) T = 0 := by
  rw [show (fun x => scalar (indicator A) f x) = (fun _ => scalar (indicator A) f 0)
    from funext (stable (indicator A))]
  exact coefficient_const _ T nonempty

theorem coeff_partial (i : Fin k) (g : Cube k → Bit) (A : Finset (Fin k)) :
    coefficients (partialDirection i g) A = if i ∈ A then 0 else coefficients g (insert i A) := by
  exact congrFun (coefficient_flip g i) A

theorem coeff_double (i j : Fin k) (g : Cube k → Bit) (A : Finset (Fin k))
    (outsideI : i ∉ A) (outsideJ : j ∉ A) (distinct : j ≠ i) :
    coefficients (partialDirection i (partialDirection j g)) A = coefficients g (insert j (insert i A)) := by
  rw [coeff_partial, if_neg outsideI, coeff_partial]
  simp [Finset.mem_insert, distinct, outsideJ]

private theorem pair_scalar (f : Cube k → Cube k) (i j : Fin k) (ij : i ≠ j) :
    (fun x => scalar (indicator {i,j}) f x) =
      direction (e i + e j) (coordinate f i) + direction (e i + e j) (coordinate f j) := by
  rw [scalar_on, Finset.sum_insert (by simpa using ij), Finset.sum_singleton,
    indicator_insert i (by simpa using ij)]

theorem pair_coefficients (f : Cube k → Cube k) (stable : Stable f)
    (i j : Fin k) (ij : i ≠ j) (A : Finset (Fin k)) (nonempty : A ≠ ∅)
    (outsideI : i ∉ A) (outsideJ : j ∉ A) :
    C f i (insert j A) = C f j (insert i A) := by
  have h := coeff_scalar_zero {i,j} A f stable nonempty
  rw [pair_scalar f i j ij, joined_directions, joined_directions] at h
  simp only [coefficients_add, Pi.add_apply, coeff_partial i (coordinate f _) A,
    coeff_partial j (coordinate f _) A, if_neg outsideI, if_neg outsideJ,
    coeff_double i j _ A outsideI outsideJ (Ne.symm ij)] at h
  change C f i (insert i A) + C f i (insert j A) + C f i (insert j (insert i A)) +
    (C f j (insert i A) + C f j (insert j A) + C f j (insert j (insert i A))) = 0 at h
  have diag (l : Fin k) (T : Finset (Fin k)) (small : A ⊆ T) (inside : l ∈ T) (out : l ∉ A) :
      C f l T = 0 := by
    apply no_diagonal_coefficient f stable l T _ inside
    have card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨small, fun eq => out (eq ▸ inside)⟩)
    have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nonempty)
    omega
  rw [diag i _ (Finset.subset_insert _ _) (Finset.mem_insert_self _ _) outsideI,
    diag j _ (Finset.subset_insert _ _) (Finset.mem_insert_self _ _) outsideJ,
    diag i _ ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) outsideI,
    diag j _ ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      (Finset.mem_insert_self _ _) outsideJ, zero_add, add_zero, add_zero, add_zero] at h
  have z : ∀ a b : Bit, a+b = 0 → a=b := by decide
  exact z _ _ h

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

private theorem diag (f : Cube k → Cube k) (stable : Stable f)
    {i : Fin k} {A T : Finset (Fin k)} (nonempty : A ≠ ∅)
    (subset : A ⊆ T) (inside : i ∈ T) (outside : i ∉ A) : C f i T = 0 := by
  apply no_diagonal_coefficient f stable i T _ inside
  have card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset,fun eq => outside (eq ▸ inside)⟩)
  have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nonempty)
  omega

private theorem one_contribution (f : Cube k → Cube k) (stable : Stable f)
    (i j l : Fin k) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (A : Finset (Fin k)) (nonempty : A ≠ ∅) (iA : i ∉ A) (jA : j ∉ A) (lA : l ∉ A) :
    coefficients (direction (indicator {i,j,l}) (coordinate f i)) A =
      C f i (insert j A) + C f i (insert l A) + C f i (insert l (insert j A)) := by
  have pairOutside : i ∉ ({j,l} : Finset (Fin k)) := by simp [ij,il]
  have singleOutside : j ∉ ({l} : Finset (Fin k)) := by simpa
  rw [indicator_insert i pairOutside, indicator_insert j singleOutside,
    joined_directions (e i) (e j + e l), joined_directions (e j) (e l),
    scalar_add_coords, scalar_add_coords]
  simp only [coefficients_add, Pi.add_apply, coeff_partial i (coordinate f i) A,
    coeff_partial j (coordinate f i) A, coeff_partial l (coordinate f i) A,
    if_neg iA, if_neg jA, if_neg lA,
    coeff_double i j _ A iA jA (Ne.symm ij),
    coeff_double i l _ A iA lA (Ne.symm il),
    coeff_double j l _ A jA lA (Ne.symm jl)]
  rw [coeff_partial l (coordinate f i) (insert j (insert i A))]
  have lOut : l ∉ insert j (insert i A) := by simp [Ne.symm jl, Ne.symm il, lA]
  rw [if_neg lOut]
  change C f i (insert i A) +
      (C f i (insert j A) + C f i (insert l A) + C f i (insert l (insert j A))) +
      (C f i (insert j (insert i A)) + C f i (insert l (insert i A)) +
        C f i (insert l (insert j (insert i A)))) = _
  have follows (T : Finset (Fin k)) (sub : A ⊆ T) (inside : i ∈ T) := diag f stable nonempty sub inside iA
  have ii : i ∈ insert i A := Finset.mem_insert_self _ _
  have sub : A ⊆ insert i A := Finset.subset_insert _ _
  rw [follows _ sub ii,
    follows _ (sub.trans (Finset.subset_insert _ _)) (Finset.mem_insert_of_mem ii),
    follows _ (sub.trans (Finset.subset_insert _ _)) (Finset.mem_insert_of_mem ii),
    follows _ ((sub.trans (Finset.subset_insert _ _)).trans (Finset.subset_insert _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ii))]
  abel

theorem triple_vanish (f : Cube k → Cube k) (stable : Stable f)
    (i j l : Fin k) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (A : Finset (Fin k)) (nonempty : A ≠ ∅) (iA : i ∉ A) (jA : j ∉ A) (lA : l ∉ A) :
    C f i (insert l (insert j A)) = 0 := by
  have h := coeff_scalar_zero {i,j,l} A f stable nonempty
  have pairOutside : i ∉ ({j,l} : Finset (Fin k)) := by simp [ij,il]
  have singleOutside : j ∉ ({l} : Finset (Fin k)) := by simpa
  rw [scalar_on, Finset.sum_insert pairOutside, Finset.sum_insert singleOutside, Finset.sum_singleton] at h
  simp only [coefficients_add, Pi.add_apply] at h
  have sameJ : ({i,j,l} : Finset (Fin k)) = {j,i,l} := by ext x; simp only [Finset.mem_insert]; tauto
  have sameL : ({i,j,l} : Finset (Fin k)) = {l,i,j} := by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hj := one_contribution f stable j i l (Ne.symm ij) jl il A nonempty jA iA lA
  have hl := one_contribution f stable l i j (Ne.symm il) (Ne.symm jl) ij A nonempty lA iA jA
  rw [← sameJ] at hj
  rw [← sameL] at hl
  rw [one_contribution f stable i j l ij il jl A nonempty iA jA lA, hj, hl] at h
  have ij₁ := pair_coefficients f stable i j ij A nonempty iA jA
  have il₁ := pair_coefficients f stable i l il A nonempty iA lA
  have jl₁ := pair_coefficients f stable j l jl A nonempty jA lA
  have ij₂ := pair_coefficients f stable i j ij (insert l A) (by simp)
    (by simp [il,iA]) (by simp [jl,jA])
  have il₂ := pair_coefficients f stable i l il (insert j A) (by simp)
    (by simp [ij,iA]) (by simp [Ne.symm jl,lA])
  rw [Finset.insert_comm j l A, Finset.insert_comm i l A] at ij₂
  rw [Finset.insert_comm i j A] at il₂
  rw [← ij₁, ← il₁, ← jl₁, ← ij₂, ← il₂] at h
  have twice : ∀ x : Bit, x+x = 0 := by decide
  have reordered :
      (C f i (insert j A) + C f i (insert l A) + C f i (insert l (insert j A))) +
        ((C f i (insert j A) + C f j (insert l A) + C f i (insert l (insert j A))) +
          (C f i (insert l A) + C f j (insert l A) + C f i (insert l (insert j A)))) =
      (C f i (insert j A) + C f i (insert j A)) +
        (C f i (insert l A) + C f i (insert l A)) +
        (C f j (insert l A) + C f j (insert l A)) +
        (C f i (insert l (insert j A)) + C f i (insert l (insert j A))) +
        C f i (insert l (insert j A)) := by abel
  rw [reordered] at h
  simpa only [twice, zero_add, add_zero] using h

theorem degree_at_most_two (f : Cube k → Cube k) (stable : Stable f)
    (i : Fin k) (T : Finset (Fin k)) (large : 3 ≤ T.card) : C f i T = 0 := by
  by_cases inside : i ∈ T
  · exact no_diagonal_coefficient f stable i T (by omega) inside
  · obtain ⟨j,jT,l,lT,jl⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
    have lT' : l ∈ T.erase j := Finset.mem_erase.mpr ⟨Ne.symm jl,lT⟩
    let A := (T.erase j).erase l
    have jA : j ∉ A := fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
    have iA : i ∉ A := fun h => inside (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have lA : l ∉ A := Finset.notMem_erase _ _
    have lengths := Finset.card_erase_add_one jT
    have more := Finset.card_erase_add_one lT'
    have nonempty : A ≠ ∅ := by
      intro h
      change A.card + 1 = (T.erase j).card at more
      rw [h, Finset.card_empty] at more
      omega
    have recovered : insert l (insert j A) = T := by
      rw [Finset.insert_comm, show insert l A = T.erase j from Finset.insert_erase lT', Finset.insert_erase jT]
    have ij : i ≠ j := fun h => inside (h ▸ jT)
    have il : i ≠ l := fun h => inside (h ▸ lT)
    rw [← recovered]
    exact triple_vanish f stable i j l ij il jl A nonempty iA jA lA

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def Cubic (c : Coefficients k) : Prop := ∀ T, T.card ≠ 3 → c T = 0

private theorem cubic_common (f : Cube k → Cube k) (stable : Stable f)
    (T : Finset (Fin k)) (size : T.card = 3) {i j : Fin k} (iT : i ∈ T) (jT : j ∈ T) :
    C f i (T.erase i) = C f j (T.erase j) := by
  by_cases eq : i = j
  · subst j
    rfl
  · let A := (T.erase i).erase j
    have jT' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm eq,jT⟩
    have tLen := Finset.card_erase_add_one iT
    have aLen := Finset.card_erase_add_one jT'
    have aNonempty : A ≠ ∅ := by
      intro empty
      change A.card + 1 = _ at aLen
      rw [empty, Finset.card_empty] at aLen
      omega
    have iA : i ∉ A := fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
    have jA : j ∉ A := Finset.notMem_erase _ _
    have left : insert j A = T.erase i := Finset.insert_erase jT'
    have right : insert i A = T.erase j := by
      change insert i ((T.erase i).erase j) = _
      rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨eq,iT⟩)]
    exact left ▸ right ▸ pair_coefficients f stable i j eq A aNonempty iA jA

def cubicCoefficients (f : Cube k → Cube k) (T : Finset (Fin k)) : Bit :=
  if h : T.card = 3 then
    let i := T.min' (Finset.card_pos.mp (by omega))
    C f i (T.erase i)
  else 0

theorem cubic_coefficients (f : Cube k → Cube k) : Cubic (cubicCoefficients f) := by
  intro T size
  simp [cubicCoefficients, size]

theorem cubic_read (f : Cube k → Cube k) (stable : Stable f)
    (T : Finset (Fin k)) (size : T.card = 3) (i : Fin k) (iT : i ∈ T) :
    cubicCoefficients f T = C f i (T.erase i) := by
  unfold cubicCoefficients
  rw [dif_pos size]
  exact cubic_common f stable T size (Finset.min'_mem _ _) iT

def affineCoefficients (f : Cube k → Cube k) (i : Fin k) (A : Finset (Fin k)) : Bit :=
  if A.card ≤ 1 then C f i A else 0

def linearPart (f : Cube k → Cube k) : Cube k →ₗ[Bit] Cube k :=
  LinearMap.pi fun i => ∑ j : Fin k, (C f i {j}) • LinearMap.proj j

def constantPart (f : Cube k → Cube k) : Cube k :=
  fun i => C f i ∅

private theorem small_sets : (Finset.univ.filter fun A : Finset (Fin k) => A.card ≤ 1) =
    insert ∅ ((Finset.univ : Finset (Fin k)).image fun j => ({j} : Finset (Fin k))) := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro small
    by_cases empty : A = ∅
    · exact Or.inl empty
    · have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
      exact Or.inr ⟨j,hj.symm⟩
  · rintro (rfl | ⟨j,rfl⟩) <;> simp

theorem affine_eval (f : Cube k → Cube k) (i : Fin k) (x : Cube k) :
    eval (affineCoefficients f i) x = linearPart f x i + constantPart f i := by
  classical
  simp only [eval, affineCoefficients, ite_mul, zero_mul]
  rw [← Finset.sum_filter, small_sets, Finset.sum_insert, Finset.sum_image]
  · simp [monomial, constantPart, linearPart, smul_eq_mul, add_comm]
  · intro a _ b _ eq
    simpa using eq
  · simp

theorem coefficient_decomposition (f : Cube k → Cube k) (stable : Stable f) (i : Fin k) :
    C f i = derivative i (cubicCoefficients f) + affineCoefficients f i := by
  funext A
  change C f i A = derivative i (cubicCoefficients f) A + affineCoefficients f i A
  by_cases small : A.card ≤ 1
  · have vanish : derivative i (cubicCoefficients f) A = 0 := by
      by_cases iA : i ∈ A
      · simp [derivative,iA]
      · rw [derivative, if_neg iA]
        apply cubic_coefficients
        rw [Finset.card_insert_of_notMem iA]
        omega
    rw [vanish, affineCoefficients, if_pos small, zero_add]
  · rw [affineCoefficients, if_neg small, add_zero]
    by_cases iA : i ∈ A
    · simpa [derivative,iA] using no_diagonal_coefficient f stable i A (by omega) iA
    · rw [derivative, if_neg iA]
      by_cases size : A.card = 2
      · rw [cubic_read f stable (insert i A) (by simp [Finset.card_insert_of_notMem iA,size])
          i (Finset.mem_insert_self _ _), Finset.erase_insert iA]
      · have no : (insert i A).card ≠ 3 := by rw [Finset.card_insert_of_notMem iA]; omega
        rw [cubic_coefficients f _ no]
        exact degree_at_most_two f stable i A (by omega)

theorem exists_cubic_affine (f : Cube k → Cube k) (stable : Stable f) :
    ∃ (c : Coefficients k) (A : Cube k →ₗ[Bit] Cube k) (b : Cube k), Cubic c ∧
      ∀ x, f x = gradient c x + A x + b := by
  refine ⟨cubicCoefficients f, linearPart f, constantPart f, cubic_coefficients f, ?_⟩
  intro x
  funext i
  have h := congrArg (fun cs => eval cs x) (coefficient_decomposition f stable i)
  rw [eval_add, affine_eval] at h
  have base := congrFun (eval_coefficients (coordinate f i)) x
  change eval (C f i) x = f x i at base
  rw [base] at h
  change f x i = eval (derivative i (cubicCoefficients f)) x + linearPart f x i + constantPart f i
  exact h.trans (add_assoc _ _ _).symm

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticDirectionSpan

open BooleanMonomials
open CubicGauge

variable {m : ℕ}

private theorem dot_comm (x y : Cube m) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem other (enough : 2 ≤ m) (j : Fin m) : ∃ i : Fin m, i ≠ j := by
  by_cases first : j.val = 0
  · exact ⟨⟨1,by omega⟩,fun same => by have h := congrArg Fin.val same; change 1 = j.val at h; omega⟩
  · exact ⟨⟨0,by omega⟩,fun same => first (congrArg Fin.val same).symm⟩

private theorem coordinate_sum (x : Cube m) : ∑ i, x i • e i = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [indicator]
  · intro i _ ne
    simp [indicator,Ne.symm ne]
  · simp

private def leftIn (m : ℕ) : Cube m →ₗ[Bit] Position m := LinearMap.inl _ _ _
private def rightIn (m : ℕ) : Cube m →ₗ[Bit] Position m :=
  (LinearMap.inr Bit (Cube m) (Cube m × Bit)).comp (LinearMap.inl Bit (Cube m) Bit)

theorem geometry_span (enough : 2 ≤ m) : Submodule.span Bit (geometry (m := m)) = ⊤ := by
  let S : Submodule Bit (Position m) := Submodule.span Bit geometry
  have diagonal (i : Fin m) : ((e i,e i,1) : Position m) ∈ S := by
    apply Submodule.subset_span
    change (1 : Bit) = 1 ∧ dot (e i) (e i) = 1
    rw [dot_single]
    simp [indicator]
  have leftStep (j : Fin m) : ((e j,0,0) : Position m) ∈ S := by
    obtain ⟨i,ne⟩ := other enough j
    have shifted : ((e i+e j,e i,1) : Position m) ∈ S := by
      apply Submodule.subset_span
      change (1 : Bit) = 1 ∧ dot (e i+e j) (e i) = 1
      rw [dot_comm, dot_single]
      simp [indicator,ne]
    have combined := S.add_mem (diagonal i) shifted
    have eq : ((e i,e i,1) : Position m) + (e i+e j,e i,1) = (e j,0,0) := by
      change (e i+(e i+e j), e i+e i, (1 : Bit)+1) = _
      rw [ColorRemovalRigidity.cancel_twice,ColorRemovalRigidity.add_self]
      rfl
    exact eq ▸ combined
  have rightStep (j : Fin m) : ((0,e j,0) : Position m) ∈ S := by
    obtain ⟨i,ne⟩ := other enough j
    have shifted : ((e i,e i+e j,1) : Position m) ∈ S := by
      apply Submodule.subset_span
      change (1 : Bit) = 1 ∧ dot (e i) (e i+e j) = 1
      rw [dot_single]
      simp [indicator,ne]
    have combined := S.add_mem (diagonal i) shifted
    have eq : ((e i,e i,1) : Position m) + (e i,e i+e j,1) = (0,e j,0) := by
      change (e i+e i,e i+(e i+e j),(1 : Bit)+1) = _
      rw [ColorRemovalRigidity.cancel_twice,ColorRemovalRigidity.add_self]
      rfl
    exact eq ▸ combined
  have leftAll (u : Cube m) : ((u,0,0) : Position m) ∈ S := by
    have eq : leftIn m u = ∑ i, u i • leftIn m (e i) := by
      calc
        _ = leftIn m (∑ i, u i • e i) := congrArg (leftIn m) (coordinate_sum u).symm
        _ = _ := by simp only [map_sum,map_smul]
    change leftIn m u ∈ S
    rw [eq]
    exact Submodule.sum_mem S (fun j _ => S.smul_mem _ (leftStep j))
  have rightAll (v : Cube m) : ((0,v,0) : Position m) ∈ S := by
    have eq : rightIn m v = ∑ i, v i • rightIn m (e i) := by
      calc
        _ = rightIn m (∑ i, v i • e i) := congrArg (rightIn m) (coordinate_sum v).symm
        _ = _ := by simp only [map_sum,map_smul]
    change rightIn m v ∈ S
    rw [eq]
    exact Submodule.sum_mem S (fun j _ => S.smul_mem _ (rightStep j))
  let i : Fin m := ⟨0,by omega⟩
  have wOne : ((0,0,1) : Position m) ∈ S := by
    have h := S.add_mem (S.add_mem (diagonal i) (leftStep i)) (rightStep i)
    have eq : ((e i,e i,1) : Position m) + (e i,0,0) + (0,e i,0) = (0,0,1) := by
      change (e i+e i+0,e i+0+e i,(1 : Bit)+0+0) = _
      simp only [add_zero,ColorRemovalRigidity.add_self]
    exact eq ▸ h
  apply top_unique
  rintro ⟨u,v,w⟩ _
  have mem := S.add_mem (S.add_mem (leftAll u) (rightAll v)) (S.smul_mem w wOne)
  have eq : ((u,0,0) : Position m) + (0,v,0) + w • ((0,0,1) : Position m) = (u,v,w) := by
    change (u+0+w•0,0+v+w•0,(0 : Bit)+0+w•(1 : Bit)) = _
    simp [smul_eq_mul]
  exact eq ▸ mem

end RSGPaper.QuarticDirectionSpan

end

section

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace RSGPaper.QuarticCayley

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalAction

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable {c : ℕ}

theorem translation_preserves (classify : V → Option (Fin c)) (loopless : classify 0 = none)
    (a : V) : translation a ∈ colored (palette classify loopless) := by
  intro u v
  change classify ((a+u)+(a+v)) = classify (u+v)
  congr 1
  calc
    _ = (a+a)+(u+v) := by abel
    _ = _ := by rw [double,zero_add]

end RSGPaper.QuarticCayley

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticFirstPolar

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan

variable {m : ℕ}

theorem geometry_offset (M : Cube m →ₗ[Bit] Cube m)
    (symmetric : ∀ u v, dot u (M v) = dot v (M u)) (a : Position m) (geom : a ∈ geometry) :
    pairing a (profile M a) = 1 := by
  rcases a with ⟨u,v,w⟩
  have hi : w=1 := geom.1
  have dotOne : dot u v = 1 := geom.2
  subst w
  change dot u (1•v+M v)+dot v (1•u+M u)+1*(dot u v+0) = 1
  simp only [one_smul,one_mul,add_zero,dot_right_add,dot_swap v u,← symmetric u v]
  calc
    _ = dot u v+(dot u v+dot u v)+(dot u (M v)+dot u (M v)) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero,dotOne]

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticFirstCorrection

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {m : ℕ}

@[simp] theorem pairing_u (i : Fin m) (x : Position m) : pairing (uAxis i) x = x.1 i := by
  change dot (e i) x.1 + dot 0 x.2.1 + 0 * x.2.2 = x.1 i
  rw [dot_single]
  simp [dot]

@[simp] theorem pairing_v (i : Fin m) (x : Position m) : pairing (vAxis i) x = x.2.1 i := by
  change dot 0 x.1 + dot (e i) x.2.1 + 0 * x.2.2 = x.2.1 i
  rw [dot_single]
  simp [dot]

@[simp] theorem pairing_w (x : Position m) : pairing (wAxis m) x = x.2.2 := by
  simp [wAxis,pairing,dot]

end RSGPaper.QuarticFirstCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticDerivatives

open RSGRecognition
open ColorRemovalRigidity

variable {d r : ℕ}

theorem read_delta (a : Pos d) (f : Profile d r) (p : Pos d) (i : Fin r) :
    delta a f p i = f p i + f (p+a) i := rfl

theorem delta_zero_direction (f : Profile d r) : delta (0 : Pos d) f = 0 := by
  funext p i
  rw [read_delta,add_zero]
  exact congrFun (add_self (f p)) i

theorem delta_square (a : Pos d) (f : Profile d r) : delta a (delta a f) = 0 := by
  funext p i
  rw [read_delta,read_delta,read_delta,add_assoc p a a,add_self a,add_zero]
  have twice : ∀ b : ZMod 2, b+b = 0 := by decide
  calc
    _ = (f p i+f p i) + (f (p+a) i+f (p+a) i) := by abel
    _ = _ := by simp only [twice,add_zero,Pi.zero_apply]

end RSGPaper.QuarticDerivatives

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticFactors

variable {I : Type} {A : I → Type}

def Fiber (j : I) (x y : ∀ i, A i) : Prop := ∀ i ≠ j, x i = y i

section Finite

variable [Fintype I] [DecidableEq I]

private def mix (use : Finset I) (x y : ∀ i, A i) : ∀ i, A i :=
  fun i => if i ∈ use then y i else x i

private theorem mix_step (j : I) (use : Finset I) (x y : ∀ i, A i) :
    Fiber j (mix use x y) (mix (insert j use) x y) := by
  intro i ne
  simp [mix, ne]

theorem coordinate_preserved (g : (∀ i, A i) → (∀ i, A i))
    (preserves : ∀ j x y, Fiber j x y → Fiber j (g x) (g y))
    (i : I) (x y : ∀ i, A i) (same : x i = y i) : g x i = g y i := by
  have steps (used : Finset I) (keeps : i ∉ used) : g x i = g (mix used x y) i := by
    induction used using Finset.induction_on with
    | empty =>
      have h : mix ∅ x y = x := funext fun j => by simp [mix]
      rw [h]
    | @insert j used _ ih =>
      have available : i ≠ j := fun eq => keeps (eq ▸ Finset.mem_insert_self j used)
      have smaller : i ∉ used := fun h => keeps (Finset.mem_insert_of_mem h)
      exact (ih smaller).trans (preserves j _ _ (mix_step j used x y) i available)
  have recovered : mix ((Finset.univ : Finset I).erase i) x y = y := by
    funext j
    by_cases hi : j = i
    · subst j
      simp [mix,same]
    · simp [mix,hi]
  have eq := steps ((Finset.univ : Finset I).erase i) (Finset.notMem_erase _ _)
  rwa [recovered] at eq

def component (base : ∀ i, A i) (g : (∀ i, A i) → (∀ i, A i)) (i : I) (a : A i) : A i :=
  g (Function.update base i a) i

theorem component_read (base : ∀ i, A i) (g : (∀ i, A i) → (∀ i, A i))
    (preserves : ∀ j x y, Fiber j x y → Fiber j (g x) (g y))
    (x : ∀ i, A i) (i : I) : component base g i (x i) = g x i :=
  coordinate_preserved g preserves i (Function.update base i (x i)) x (Function.update_self i _ _)

theorem inverse_preserves (g : Equiv.Perm (∀ i, A i))
    (preserves : ∀ j x y, Fiber j (g x) (g y) ↔ Fiber j x y)
    (j : I) (x y : ∀ i, A i) (h : Fiber j x y) : Fiber j (g.symm x) (g.symm y) := by
  apply (preserves j _ _).mp
  simpa only [Equiv.apply_symm_apply] using h

def factorAction (base : ∀ i, A i) (g : Equiv.Perm (∀ i, A i))
    (preserves : ∀ j x y, Fiber j (g x) (g y) ↔ Fiber j x y) (i : I) : Equiv.Perm (A i) where
  toFun := component base g i
  invFun := component base g.symm i
  left_inv a := by
    let x := Function.update base i a
    have h : component base g i a = g x i := rfl
    rw [h, component_read base g.symm (inverse_preserves g preserves),Equiv.symm_apply_apply]
    exact Function.update_self i _ _
  right_inv a := by
    let x := Function.update base i a
    have h : component base g.symm i a = g.symm x i := rfl
    rw [h,component_read base g (fun j x y => (preserves j x y).mpr),Equiv.apply_symm_apply]
    exact Function.update_self i _ _

theorem aut_coordinatewise (base : ∀ i, A i) (g : Equiv.Perm (∀ i, A i))
    (preserves : ∀ j x y, Fiber j (g x) (g y) ↔ Fiber j x y)
    (x : ∀ i, A i) (i : I) : g x i = factorAction base g preserves i (x i) :=
  (component_read base g (fun j x y => (preserves j x y).mpr) x i).symm

end Finite

end RSGPaper.QuarticFactors

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable section

namespace RSGPaper.QuarticProductChart

open RSGRecognition

variable {I : Type} [Fintype I]

theorem flatten_add (width : I → ℕ) (x y : (i : I) → Pos (width i)) :
    flatten width (x+y) = flatten width x+flatten width y := rfl

end RSGPaper.QuarticProductChart

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticStepUniqueness

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors

variable {d r : Channel → ℕ}

theorem compares_marker (j : Channel) (a : Pos (d j)) :
    comparison j a marker = (1 : Pos 1) := by
  simp [comparison,Pi.add_apply]

end RSGPaper.QuarticStepUniqueness

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable section

namespace RSGPaper.QuarticPalette

open QuarticGraphSteps
open QuarticGraphColors
open QuarticStepUniqueness
open ColorRemovalGraph
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

theorem same_step (R : Rules d r) (a b : Vertex d r) (s : Step d)
    (fits : Matches R a s) (same_color : rawColor R a = rawColor R b) : Matches R b s := by
  have known : rawColor R b ≠ none := by
    rw [← same_color]
    exact (raw_exists R a).mpr ⟨s,fits⟩
  obtain ⟨t,other⟩ := (raw_exists R b).mp known
  rw [raw_at R a s fits,raw_at R b t other] at same_color
  have step : s = t := position_injective R s t fits.1 other.1
    (fits.2.1.trans ((Prod.mk.inj (Option.some.inj same_color)).1.trans other.2.1.symm))
  simpa only [step] using other

theorem same_rows (R : Rules d r) (a b : Vertex d r) (s : Step d)
    (fits : Matches R a s) (same_color : rawColor R a = rawColor R b) : rows R s a.2 = rows R s b.2 := by
  have other := same_step R a b s fits same_color
  rw [raw_at R a s fits,raw_at R b s other] at same_color
  exact (Prod.mk.inj (Option.some.inj same_color)).2

theorem classify_color (R : Rules d r) (a b : Vertex d r) :
    classify R a = classify R b ↔ rawColor R a = rawColor R b := by
  by_cases ha : rawColor R a = none <;> by_cases hb : rawColor R b = none
  · simp [classify,ha,hb]
  · simp [classify,ha,hb,Ne.symm hb]
  · simp [classify,ha,hb]
  · simp [classify,ha,hb,colorIndex]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

end RSGPaper.QuarticPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticGeometry

open RSGRecognition
open ColorRemovalRigidity

variable {d r : ℕ}

def Direction (a : Pos d) (x y : Pos d × Lab r) : Prop := x.1 + a = y.1

theorem preserves_position (g : Equiv.Perm (Pos d × Lab r)) (a : Pos d)
    (keeps : ∀ x y, Direction a (g x) (g y) ↔ Direction a x y)
    (x y : Pos d × Lab r) (eq : x.1 = y.1) : (g x).1 = (g y).1 := by
  let z : Pos d × Lab r := (x.1+a,0)
  have first : Direction a (g x) (g z) := (keeps x z).mpr rfl
  have second : Direction a (g y) (g z) := (keeps y z).mpr (by simp only [Direction,z,eq])
  exact add_right_cancel (first.trans second.symm)

def position (g : Equiv.Perm (Pos d × Lab r)) (p : Pos d) : Pos d := (g (p,0)).1

theorem position_read (g : Equiv.Perm (Pos d × Lab r)) (a : Pos d)
    (keeps : ∀ x y, Direction a (g x) (g y) ↔ Direction a x y) (x : Pos d × Lab r) :
    (g x).1 = position g x.1 :=
  preserves_position g a keeps x (x.1,0) rfl

theorem position_commutes (g : Equiv.Perm (Pos d × Lab r)) (a p : Pos d)
    (keeps : ∀ x y, Direction a (g x) (g y) ↔ Direction a x y) :
    position g (p+a) = position g p + a :=
  ((keeps (p,0) (p+a,0)).mpr rfl).symm

theorem position_translation (g : Equiv.Perm (Pos d × Lab r)) (E : Set (Pos d))
    (basis : Submodule.span (ZMod 2) E = ⊤) (nonempty : E.Nonempty)
    (keeps : ∀ a ∈ E, ∀ x y, Direction a (g x) (g y) ↔ Direction a x y) :
    ∀ x, (g x).1 = x.1 + position g 0 := by
  let M : Submodule (ZMod 2) (Pos d) := {
    carrier := {a | ∀ p, position g (p+a) = position g p + a}
    zero_mem' := by intro p; rw [add_zero, add_zero]
    add_mem' := by
      intro a b ha hb p
      change ∀ p, position g (p+a) = position g p+a at ha
      change ∀ p, position g (p+b) = position g p+b at hb
      change position g (p+(a+b)) = position g p+(a+b)
      rw [← add_assoc, hb (p+a), ha p, add_assoc]
    smul_mem' := by
      intro c a ha p
      have binary : ∀ c : ZMod 2, c=0 ∨ c=1 := by decide
      change position g (p+c•a) = position g p+c•a
      rcases binary c with rfl | rfl
      · simp
      · simpa only [one_smul] using ha p
  }
  have inM : Submodule.span (ZMod 2) E ≤ M := Submodule.span_le.mpr fun a ha p =>
    position_commutes g a p (keeps a ha)
  rw [basis] at inM
  obtain ⟨a,ha⟩ := nonempty
  intro x
  have all : x.1 ∈ M := inM Submodule.mem_top
  have eq : position g (0+x.1) = position g 0 + x.1 := all 0
  rw [zero_add,add_comm] at eq
  exact (position_read g a (keeps a ha) x).trans eq

theorem label_translation (f : Lab r → Lab r) (E : Set (Module.Dual (ZMod 2) (Lab r)))
    (spans : Submodule.span (ZMod 2) E = ⊤)
    (row : ∀ ℓ ∈ E, ∀ x, ℓ (f x) = ℓ x + ℓ (f 0)) :
    ∀ x, f x = x + f 0 := by
  intro x
  let K : Submodule (ZMod 2) (Module.Dual (ZMod 2) (Lab r)) := {
    carrier := {ℓ | ℓ (f x) = ℓ (x+f 0)}
    zero_mem' := rfl
    add_mem' := by
      intro a b ha hb
      change a (f x) = a (x+f 0) at ha
      change b (f x) = b (x+f 0) at hb
      change a (f x) + b (f x) = a (x+f 0) + b (x+f 0)
      rw [ha,hb]
    smul_mem' := by
      intro c ℓ h
      change ℓ (f x) = ℓ (x+f 0) at h
      change c • ℓ (f x) = c • ℓ (x+f 0)
      rw [h]
  }
  have inK : Submodule.span (ZMod 2) E ≤ K := Submodule.span_le.mpr fun a ha => by
    change a (f x) = a (x+f 0)
    rw [map_add]
    exact row a ha x
  rw [spans] at inK
  funext j
  exact inK (Submodule.mem_top (x := (LinearMap.proj j : Module.Dual (ZMod 2) (Lab r))))

theorem independently_constant {P Q : Type} (f : P → ZMod 2) (g : Q → ZMod 2)
    (keeps : ∀ x y, f x+g y = 0) (p₀ : P) (q₀ : Q) :
    (∀ x, f x = f p₀) ∧ (∀ y, g y = g q₀) := by
  constructor
  · intro x
    exact add_right_cancel ((keeps x q₀).trans (keeps p₀ q₀).symm)
  · intro y
    exact add_left_cancel ((keeps p₀ y).trans (keeps p₀ q₀).symm)

end RSGPaper.QuarticGeometry

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticLane

open RSGRecognition
open ColorRemovalRigidity

variable {d r : ℕ}

def lane (E : Set (Pos d)) (nozero : 0 ∉ E) : SimpleGraph (Pos d × Lab r) where
  Adj x y := x.1+y.1 ∈ E
  symm := ⟨fun x y h => by simpa only [add_comm] using h⟩
  loopless := ⟨fun x h => by rw [add_self] at h; exact nozero h⟩

theorem span_is_steps (E : Set (Pos d)) {a : Pos d} (inSpan : a ∈ Submodule.span (ZMod 2) E) :
    ∃ w : List (Pos d), (∀ x ∈ w, x ∈ E) ∧ w.sum = a := by
  let S : Submodule (ZMod 2) (Pos d) := {
    carrier := {x | ∃ w : List (Pos d), (∀ a ∈ w, a ∈ E) ∧ w.sum = x}
    zero_mem' := ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl⟩
    add_mem' := by
      rintro x y ⟨u,withinU,valueU⟩ ⟨v,withinV,valueV⟩
      refine ⟨u++v,?_ ,?_⟩
      · intro z inside
        exact (List.mem_append.mp inside).elim (withinU z) (withinV z)
      · rw [List.sum_append,valueU,valueV]
    smul_mem' := by
      intro b x hx
      have two : ∀ c : ZMod 2, c=0 ∨ c=1 := by decide
      rcases two b with rfl | rfl
      · refine ⟨[],fun _ h => (List.not_mem_nil h).elim,?_⟩
        simp
      · simpa only [one_smul] using hx
  }
  have includes : Submodule.span (ZMod 2) E ≤ S := by
    apply Submodule.span_le.mpr
    intro x h
    refine ⟨[x],?_ ,?_⟩
    · intro a member
      simpa only [List.mem_singleton.mp member] using h
    · simp
  exact includes inSpan

theorem follows (E : Set (Pos d)) (nozero : 0 ∉ E) (w : List (Pos d))
    (all : ∀ a ∈ w, a ∈ E) (p : Pos d) (x : Lab r) :
    (lane (r := r) E nozero).Reachable (p,x) (p+w.sum,x) := by
  induction w generalizing p with
  | nil => simp
  | cons a steps ih =>
    have adjacency : (lane (r := r) E nozero).Adj (p,x) (p+a,x) := by
      change p+(p+a) ∈ E
      rw [cancel_twice]
      exact all a List.mem_cons_self
    have tail := ih (fun z mem => all z (List.mem_cons_of_mem a mem)) (p+a)
    rw [List.sum_cons,← add_assoc]
    exact adjacency.reachable.trans tail

theorem same_position (E : Set (Pos d)) (nozero : 0 ∉ E)
    {a : Pos d} (member : a ∈ E) (p : Pos d) (x y : Lab r) :
    (lane (r := r) E nozero).Reachable (p,x) (p,y) := by
  let mid : Pos d × Lab r := (p+a,0)
  have first : (lane (r := r) E nozero).Adj (p,x) mid := by
    change p+(p+a) ∈ E
    rwa [cancel_twice]
  have next : (lane (r := r) E nozero).Adj (p,y) mid := by
    change p+(p+a) ∈ E
    rwa [cancel_twice]
  exact first.reachable.trans next.symm.reachable

theorem lane_connected (E : Set (Pos d)) (nozero : 0 ∉ E) (spans : Submodule.span (ZMod 2) E = ⊤)
    (nonempty : E.Nonempty) : (lane (r := r) E nozero).Connected := by
  obtain ⟨a,ha⟩ := nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨(0,0),?_⟩
  rintro ⟨q,y⟩
  have inSpan : q ∈ Submodule.span (ZMod 2) E := by rw [spans]; exact Submodule.mem_top
  obtain ⟨w,all,sums⟩ := span_is_steps E inSpan
  have first := follows E nozero w all (0 : Pos d) (0 : Lab r)
  rw [sums,zero_add] at first
  exact first.trans (same_position E nozero ha q 0 y)

end RSGPaper.QuarticLane

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticFiberGraph

open QuarticFactors

variable {I : Type} {A : I → Type}

def cylinder (i : I) (S : SimpleGraph (A i)) : SimpleGraph ((j : I) → A j) where
  Adj x y := Fiber i x y ∧ S.Adj (x i) (y i)
  symm := ⟨fun _ _ yes => ⟨fun j ne => (yes.1 j ne).symm,S.adj_symm yes.2⟩⟩
  loopless := ⟨fun x yes => (S.ne_of_adj yes.2) (rfl : x i = x i)⟩

theorem reachable_implies_fiber (i : I) (S : SimpleGraph (A i)) {x y : (j : I) → A j}
    (path : (cylinder i S).Reachable x y) :
    Fiber i x y := by
  obtain ⟨p⟩ := path
  induction p with
  | nil => exact fun _ _ => rfl
  | cons edge tail ih => exact fun j ne => (edge.1 j ne).trans (ih j ne)

variable [DecidableEq I]

def place (i : I) (S : SimpleGraph (A i)) (x : (j : I) → A j) : S →g cylinder i S where
  toFun z := Function.update x i z
  map_rel' := by
    intro u v edge
    refine ⟨fun j ne => ?_,?_⟩
    · rw [Function.update_of_ne ne,Function.update_of_ne ne]
    · change S.Adj (Function.update x i u i) (Function.update x i v i)
      simpa only [Function.update_self] using edge

theorem fiber_implies_reachable (i : I) (S : SimpleGraph (A i)) (connected : S.Connected)
    {x y : (j : I) → A j} (fiber : Fiber i x y) :
    (cylinder i S).Reachable x y := by
  have lifted := (connected.preconnected (x i) (y i)).map (place i S x)
  have xEq : Function.update x i (x i) = x := by
    funext j
    by_cases eq : j=i
    · subst j
      simp
    · simp [Function.update_of_ne eq]
  have yEq : Function.update x i (y i) = y := by
    funext j
    by_cases eq : j=i
    · subst j
      simp
    · rw [Function.update_of_ne eq, fiber j eq]
  change (cylinder i S).Reachable (Function.update x i (x i)) (Function.update x i (y i)) at lifted
  rwa [xEq,yEq] at lifted

theorem reachable_iff (i : I) (S : SimpleGraph (A i)) (connected : S.Connected)
    (x y : (j : I) → A j) : (cylinder i S).Reachable x y ↔ Fiber i x y :=
  ⟨reachable_implies_fiber i S,fiber_implies_reachable i S connected⟩

theorem fiber_of_automorphism (i : I) (S : SimpleGraph (A i)) (connected : S.Connected)
    (g : Equiv.Perm ((j : I) → A j))
    (keeps : ∀ x y, (cylinder i S).Adj (g x) (g y) ↔ (cylinder i S).Adj x y)
    (x y : (j : I) → A j) :
    Fiber i (g x) (g y) ↔ Fiber i x y := by
  rw [← reachable_iff i S connected,← reachable_iff i S connected]
  let forward : cylinder i S →g cylinder i S := ⟨g,fun h => (keeps _ _).mpr h⟩
  let backward : cylinder i S →g cylinder i S := ⟨g.symm,fun {_ _} h => by
    apply (keeps _ _).mp
    simpa only [Equiv.apply_symm_apply] using h⟩
  exact ⟨fun path => by
    have back := path.map backward
    change (cylinder i S).Reachable (g.symm (g x)) (g.symm (g y)) at back
    rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at back,
    fun path => path.map forward⟩

end RSGPaper.QuarticFiberGraph

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticPaletteGeometry

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticFactors
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalAction
open QuarticStepUniqueness

variable {d r : Channel → ℕ}

def directions (R : Rules d r) (i : Factor) : Set (Pos (width d i)) :=
  match i with
  | .inl (j,_) => R.geometry j
  | .inr _ => {1}

theorem directions_nonzero (R : Rules d r) (i : Factor) : 0 ∉ directions R i := by
  rcases i with ⟨j,copy⟩ | extra
  · intro zero
    have high := R.geometry_high j 0 zero
    rw [map_zero] at high
    exact zero_ne_one high
  · exact show (0 : Pos 1) ∉ ({1} : Set (Pos 1)) from fun h =>
      zero_ne_one (congrFun (Set.mem_singleton_iff.mp h) 0)

theorem binary_span : Submodule.span Bit ({1} : Set (Pos 1)) = ⊤ := by
  apply top_unique
  intro x _
  have eq : x = x 0 • (1 : Pos 1) := by
    funext i
    have index : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton 1))

def factorGraph (R : Rules d r) (i : Factor) : SimpleGraph (Pos (width d i) × Lab (width r i)) :=
  QuarticLane.lane (directions R i) (directions_nonzero R i)

theorem factor_connected (R : Rules d r)
    (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
    (nonempty : ∀ j, (R.geometry j).Nonempty) (i : Factor) : (factorGraph R i).Connected := by
  apply QuarticLane.lane_connected
  · rcases i with ⟨j,copy⟩ | extra
    · exact spans j
    · exact binary_span
  · rcases i with ⟨j,copy⟩ | extra
    · exact nonempty j
    · exact ⟨1,Set.mem_singleton 1⟩

theorem match_geometry (R : Rules d r) (s : Step d) (i : Factor) (x y : Coordinates d r)
    (fiber : Fiber i x y) (valid : Valid R s)
    (at_i : position R s i = (x i).1 + (y i).1)
    (away : ∀ j ≠ i, position R s j = 0)
    (moves : position R s i ≠ 0) : Matches R (assemble x + assemble y) s := by
  refine ⟨valid,?_ ,?_⟩
  · funext j
    change position R s j = (x j).1+(y j).1
    by_cases eq : j = i
    · subst j
      exact at_i
    · rw [away j eq,fiber j eq,QuarticCayley.double]
  · intro j zero
    have ne : j ≠ i := fun eq => moves (eq ▸ zero)
    change (x j).2+(y j).2 = 0
    rw [fiber j ne,QuarticCayley.double]

theorem factor_has_step (R : Rules d r) (i : Factor) {x y : Coordinates d r}
    (adjacent : (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj x y) :
    ∃ s, Matches R (assemble x + assemble y) s ∧ position R s i ∈ directions R i ∧
      ∀ j ≠ i, position R s j = 0 := by
  have support : Fiber i x y := adjacent.1
  have allowed : (x i).1 + (y i).1 ∈ directions R i := adjacent.2
  rcases i with ⟨j,copy⟩ | extra
  · let a := (x (primary j copy)).1 + (y (primary j copy)).1
    let s : Step d := .primary j copy a
    have at_i : position R s (primary j copy) = a := primary_at j copy a
    have away (k : Factor) (ne : k ≠ primary j copy) : position R s k = 0 :=
      primary_away j copy a k ne
    have moves : position R s (primary j copy) ≠ 0 := by
      change primaryGeometry j copy a (primary j copy) ≠ 0
      rw [primary_at]
      exact high_nonzero (R.high j) (R.geometry_high j a allowed)
    exact ⟨s,match_geometry R s (primary j copy) x y support allowed at_i away moves,
      at_i.symm ▸ allowed,away⟩
  · let s : Step d := .binary extra
    have eq : (x (.inr extra)).1 + (y (.inr extra)).1 = 1 := Set.mem_singleton_iff.mp allowed
    have at_i : position R s (.inr extra) = (x (.inr extra)).1 + (y (.inr extra)).1 :=
      (binary_at extra).trans eq.symm
    have away (k : Factor) (ne : k ≠ .inr extra) : position R s k = 0 := binary_away extra k ne
    have moves : position R s (.inr extra) ≠ 0 := by
      change binaryGeometry (d := d) extra (.inr extra) ≠ 0
      rw [binary_at]
      intro zero
      exact one_ne_zero (congrFun zero 0)
    exact ⟨s,match_geometry R s (.inr extra) x y support trivial at_i away moves,
      at_i.symm ▸ allowed,away⟩

theorem step_in_factor (R : Rules d r) (i : Factor) (s : Step d) {x y : Coordinates d r}
    (fits : Matches R (assemble x + assemble y) s) (direction : position R s i ∈ directions R i)
    (away : ∀ j ≠ i, position R s j = 0) :
    (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj x y := by
  have position_read (j : Factor) : position R s j = (x j).1 + (y j).1 := congrFun fits.2.1 j
  refine ⟨fun j ne => ?_,?_⟩
  · have zero := away j ne
    have p := (position_read j).symm.trans zero
    have z : (x j).2 + (y j).2 = 0 := fits.2.2 j zero
    exact Prod.ext (add_right_cancel (p.trans (QuarticCayley.double (y j).1).symm))
      (add_right_cancel (z.trans (QuarticCayley.double (y j).2).symm))
  · change (x i).1 + (y i).1 ∈ directions R i
    rwa [← position_read i]

def coordinateAction (g : Equiv.Perm (QuarticGraphSteps.Vertex d r)) : Equiv.Perm (Coordinates d r) :=
  assemble.trans (g.trans assemble.symm)

theorem raw_preserved (R : Rules d r) (g : Equiv.Perm (QuarticGraphSteps.Vertex d r))
    (preserves : g ∈ colored (palette R)) (x y : Coordinates d r) :
    rawColor R (assemble (coordinateAction g x) + assemble (coordinateAction g y)) =
      rawColor R (assemble x + assemble y) := by
  apply (classify_color R _ _).mp
  have h := preserves (assemble x) (assemble y)
  change classify R (g (assemble x) + g (assemble y)) = classify R (assemble x + assemble y) at h
  simpa only [coordinateAction,Equiv.trans_apply,Equiv.apply_symm_apply] using h

theorem preserves_factor (R : Rules d r) (g : Equiv.Perm (QuarticGraphSteps.Vertex d r))
    (preserves : g ∈ colored (palette R)) (i : Factor) (x y : Coordinates d r) :
    let S := QuarticFiberGraph.cylinder i (factorGraph R i)
    S.Adj (coordinateAction g x) (coordinateAction g y) ↔ S.Adj x y := by
  have colors_equal := raw_preserved R g preserves x y
  constructor <;> intro edge
  · obtain ⟨s,fits,dir,away⟩ := factor_has_step R i edge
    exact step_in_factor R i s (same_step R _ _ s fits colors_equal) dir away
  · obtain ⟨s,fits,dir,away⟩ := factor_has_step R i edge
    exact step_in_factor R i s (same_step R _ _ s fits colors_equal.symm) dir away

end RSGPaper.QuarticPaletteGeometry

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticPositionAction

open RSGPaper
open RSGRecognition
open QuarticFactors
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem named_factor (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (i : Factor) (x y : Coordinates d r)
    (edge : (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj x y) :
    (coordinateAction g x i).1 + (coordinateAction g y i).1 = (x i).1 + (y i).1 := by
  obtain ⟨s,here,_,_⟩ := factor_has_step R i edge
  have raw := (raw_preserved R g keeps x y).symm
  have image := same_step R _ _ s here raw
  exact (congrFun image.2.1 i).symm.trans (congrFun here.2.1 i)

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

include R keeps spans nonempty in
theorem keeps_fibers (i : Factor) (x y : Coordinates d r) :
    Fiber i (coordinateAction g x) (coordinateAction g y) ↔ Fiber i x y :=
  QuarticFiberGraph.fiber_of_automorphism i (factorGraph R i)
    (factor_connected R spans nonempty i) (coordinateAction g) (preserves_factor R g keeps i) x y

def factorPerm (i : Factor) : Equiv.Perm (Pos (width d i) × Lab (width r i)) :=
  factorAction (fun _ => (0,0)) (coordinateAction g) (keeps_fibers R g keeps spans nonempty) i

theorem factor_read (x : Coordinates d r) (i : Factor) :
    coordinateAction g x i = factorPerm R g keeps spans nonempty i (x i) :=
  aut_coordinatewise _ _ (keeps_fibers R g keeps spans nonempty) x i

theorem named_direction (i : Factor) (a : Pos (width d i)) (allowed : a ∈ directions R i)
    (u v : Pos (width d i) × Lab (width r i)) :
    QuarticGeometry.Direction a (factorPerm R g keeps spans nonempty i u)
      (factorPerm R g keeps spans nonempty i v) ↔ QuarticGeometry.Direction a u v := by
  let base : Coordinates d r := fun _ => (0,0)
  let x := Function.update base i u
  let y := Function.update base i v
  have x_i : x i = u := Function.update_self i u base
  have y_i : y i = v := Function.update_self i v base
  have fibers : Fiber i x y := by
    intro j ne
    simp [x,y,Function.update_of_ne ne]
  have forward_fibers := (keeps_fibers R g keeps spans nonempty i x y).mpr fibers
  have gx_i : coordinateAction g x i = factorPerm R g keeps spans nonempty i u :=
    (factor_read R g keeps spans nonempty x i).trans (congrArg _ x_i)
  have gy_i : coordinateAction g y i = factorPerm R g keeps spans nonempty i v :=
    (factor_read R g keeps spans nonempty y i).trans (congrArg _ y_i)
  have direction_sum (z w : Pos (width d i) × Lab (width r i)) :
      QuarticGeometry.Direction a z w ↔ z.1 + w.1 = a := by
    change z.1+a=w.1 ↔ z.1+w.1=a
    constructor <;> intro e <;> rw [← e,QuarticCayley.cancel_twice]
  simp only [direction_sum]
  constructor
  · intro shift
    have edge : (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj
        (coordinateAction g x) (coordinateAction g y) := ⟨forward_fibers,by
      change (coordinateAction g x i).1+(coordinateAction g y i).1 ∈ directions R i
      rw [gx_i,gy_i,shift]
      exact allowed⟩
    have original := (preserves_factor R g keeps i x y).mp edge
    have read := named_factor R g keeps i x y original
    rw [x_i,y_i,gx_i,gy_i,shift] at read
    exact read.symm
  · intro shift
    have edge : (QuarticFiberGraph.cylinder i (factorGraph R i)).Adj x y := ⟨fibers,by
      change (x i).1+(y i).1 ∈ directions R i
      rw [x_i,y_i,shift]
      exact allowed⟩
    have read := named_factor R g keeps i x y edge
    rwa [x_i,y_i,gx_i,gy_i,shift] at read

theorem factor_positions (i : Factor) :
    ∃ shift : Pos (width d i), ∀ x, (factorPerm R g keeps spans nonempty i x).1 = x.1 + shift := by
  have spanning : Submodule.span Bit (directions R i) = ⊤ := by
    rcases i with ⟨j,copy⟩ | extra
    · exact spans j
    · exact binary_span
  have used : (directions R i).Nonempty := by
    rcases i with ⟨j,copy⟩ | extra
    · exact nonempty j
    · exact ⟨1,Set.mem_singleton 1⟩
  exact ⟨_,QuarticGeometry.position_translation (factorPerm R g keeps spans nonempty i)
    (directions R i) spanning used (named_direction R g keeps spans nonempty i)⟩

end RSGPaper.QuarticPositionAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticLabelAction

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open QuarticPositionAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem map_member {A B : Type} {f g : A → B} {rows : List A}
    (equal : rows.map f = rows.map g) (a : A) (member : a ∈ rows) : f a = g a := by
  induction rows with
  | nil => simp at member
  | cons b rest ih =>
    have read := List.cons.inj equal
    rcases List.mem_cons.mp member with rfl | tail
    · exact read.1
    · exact ih read.2 tail

private theorem comparison_at (j : Channel) (copy : Bool) (a : Pos (d j)) :
    comparison j a (primary j copy) = a := by
  cases copy <;> simp [comparison,Pi.add_apply,primary_away]

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

theorem vertex_read (x : Vertex d r) (i : Factor) :
    ((g x).1 i,(g x).2 i) = factorPerm R g keeps spans nonempty i (x.1 i,x.2 i) := by
  have h := factor_read R g keeps spans nonempty (assemble.symm x) i
  change assemble.symm (g x) i = factorPerm R g keeps spans nonempty i (assemble.symm x i)
  simpa only [coordinateAction,Equiv.trans_apply,Equiv.apply_symm_apply] using h

theorem comparison_projects (j : Channel) (copy : Bool) (a : Pos (d j)) (nonzero : a ≠ 0)
    (ℓ : Lab (r j) →ₗ[Bit] Bit) (selected : ℓ ∈ R.comparisonRows j a) (p : Pos (d j))
    (u : Lab (r j)) :
    ℓ (factorPerm R g keeps spans nonempty (primary j copy) (p,u)).2 =
      ℓ u + ℓ (factorPerm R g keeps spans nonempty (primary j copy) (p,0)).2 := by
  let i := primary j copy
  let s : Step d := .comparison j a
  let x (v : Lab (r j)) : Vertex d r := (Pi.single i p,Pi.single i v)
  let y : Vertex d r := (Pi.single i p + comparison j a,0)
  have fits (v : Lab (r j)) : Matches R (x v+y) s := by
    refine ⟨nonzero,?_ ,?_⟩
    · change comparison j a = (Pi.single i p : Positions d)+(Pi.single i p+comparison j a)
      rw [QuarticCayley.cancel_twice]
    · intro k zero
      have in_other : k ≠ i := by
        intro eq
        subst k
        change comparison j a (primary j copy) = 0 at zero
        rw [comparison_at] at zero
        exact nonzero zero
      change (Pi.single i v : Labels r) k + 0 = 0
      rw [add_zero, Pi.single_eq_of_ne in_other]
  have input_label (v : Lab (r j)) :
      (x v+y).2 (primary j false) + (x v+y).2 (primary j true) = v := by
    cases copy <;> simp [x,y,i,Pi.single_eq_of_ne]
  have preserves_rows (v : Lab (r j)) :
      ℓ ((g (x v)).2 (primary j false) + (g y).2 (primary j false) +
        ((g (x v)).2 (primary j true) + (g y).2 (primary j true))) = ℓ v := by
    have raw_equal := ((classify_color R _ _).mp (by
      show classify R (g (x v)+g y) = classify R (x v+y)
      exact keeps (x v) y)).symm
    have same := same_rows R (x v+y) (g (x v)+g y) s (fits v) raw_equal
    change (R.comparisonRows j a).map (fun row => row ((x v+y).2 (primary j false) +
      (x v+y).2 (primary j true))) = (R.comparisonRows j a).map (fun row =>
        row ((g (x v)).2 (primary j false) + (g y).2 (primary j false) +
        ((g (x v)).2 (primary j true) + (g y).2 (primary j true)))) at same
    rw [input_label v] at same
    exact (map_member same ℓ selected).symm
  have chosen (v : Lab (r j)) : (g (x v)).2 i = (factorPerm R g keeps spans nonempty i (p,v)).2 := by
    have h := congrArg Prod.snd (vertex_read R g keeps spans nonempty (x v) i)
    simpa [x,i] using h
  have other (v : Lab (r j)) : (g (x v)).2 (primary j (!copy)) = (g (x 0)).2 (primary j (!copy)) := by
    have ne : primary j (!copy) ≠ i := by cases copy <;> simp [i]
    have h (w : Lab (r j)) := congrArg Prod.snd (vertex_read R g keeps spans nonempty (x w) (primary j (!copy)))
    have at_zero (w : Lab (r j)) := h w
    simp [x,Pi.single_eq_of_ne ne] at at_zero
    exact (at_zero v).trans (at_zero 0).symm
  let rest : Bit := ℓ ((g y).2 (primary j false)) + ℓ ((g y).2 (primary j true)) +
    ℓ ((g (x 0)).2 (primary j (!copy)))
  have equation (v : Lab (r j)) :
      ℓ (factorPerm R g keeps spans nonempty i (p,v)).2 + rest = ℓ v := by
    have rearranged := preserves_rows v
    simp only [map_add] at rearranged
    rw [← rearranged]
    dsimp only [rest]
    rw [← chosen v,← other v]
    cases copy <;> dsimp [i] <;> abel
  have at_origin := equation 0
  rw [map_zero] at at_origin
  have same_rest : rest = ℓ (factorPerm R g keeps spans nonempty i (p,0)).2 :=
    add_left_cancel (at_origin.trans (QuarticCayley.double _).symm)
  rw [← same_rest,← equation u,add_assoc,QuarticCayley.double,add_zero]

theorem primary_labels (j : Channel) (copy : Bool) (p : Pos (d j))
    (rows_span : Submodule.span Bit (comparisonForms R j) = ⊤) :
    let f := fun u : Lab (r j) => (factorPerm R g keeps spans nonempty (primary j copy) (p,u)).2
    ∀ u, f u = u + f 0 := by
  apply QuarticGeometry.label_translation _ (comparisonForms R j) rows_span
  rintro ℓ ⟨a,nz,member⟩ u
  exact comparison_projects R g keeps spans nonempty j copy a nz ℓ member p u

end RSGPaper.QuarticLabelAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section

namespace RSGPaper.QuarticColoredChart

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open QuarticPositionAction
open QuarticLabelAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

private theorem bit_translation (f : Bit → Bit) (inj : Function.Injective f) (b : Bit) :
    f b = b + f 0 := by
  have binary : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases binary b with rfl | rfl
  · simp
  · have different : f 1 ≠ f 0 := fun eq => one_ne_zero (inj eq)
    rcases binary (f 0) with at_zero | at_zero <;> rcases binary (f 1) with at_one | at_one
    · exact (different (at_one.trans at_zero.symm)).elim
    · simp [at_zero,at_one]
    · rw [at_zero,at_one]
      decide
    · exact (different (at_one.trans at_zero.symm)).elim

private theorem binary_labels (f : Lab 1 → Lab 1) (inj : Function.Injective f) (u : Lab 1) :
    f u = u + f 0 := by
  let observe (b : Bit) := f (fun _ => b) 0
  have eval_injective : Function.Injective (fun x : Lab 1 => x 0) := by
    intro x y eq
    funext i
    have same : i = 0 := Subsingleton.elim _ _
    simpa only [same] using eq
  have obs_injective : Function.Injective observe := by
    intro x y eq
    have functions := inj (eval_injective eq)
    exact congrFun functions 0
  apply eval_injective
  have constant : (fun _ => u 0) = u := eval_injective rfl
  have zero : (fun _ : Fin 1 => (0 : Bit)) = (0 : Lab 1) := rfl
  have offset := bit_translation observe obs_injective (u 0)
  change f (fun _ => u 0) 0 = u 0 + f (fun _ => 0) 0 at offset
  rwa [constant,zero] at offset

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

theorem extra_label_translation (extra : Bool) (p : Pos 1) :
    let label := fun u : Lab 1 => (factorPerm R g keeps spans nonempty (.inr extra) (p,u)).2
    ∀ u, label u = u + label 0 := by
  let i : Factor := .inr extra
  let component := factorPerm R g keeps spans nonempty i
  obtain ⟨shift,translated⟩ := factor_positions R g keeps spans nonempty i
  apply binary_labels
  intro u v same
  have equal : component (p,u) = component (p,v) := by
    apply Prod.ext
    · exact (translated (p,u)).trans (translated (p,v)).symm
    · exact same
  exact congrArg Prod.snd (component.injective equal)

include keeps spans nonempty in
theorem action_shape (rows_span : ∀ j, Submodule.span Bit (comparisonForms R j) = ⊤) :
    ∃ (shift : Positions d) (profile : (i : Factor) → Pos (width d i) → Lab (width r i)),
      ∀ x i, coordinateAction g x i = ((x i).1 + shift i, (x i).2 + profile i (x i).1) := by
  let profile (i : Factor) (p : Pos (width d i)) := (factorPerm R g keeps spans nonempty i (p,0)).2
  choose shift positions using fun i => factor_positions R g keeps spans nonempty i
  refine ⟨shift,profile,fun x i => ?_⟩
  rw [factor_read R g keeps spans nonempty x i]
  apply Prod.ext
  · exact positions i (x i)
  · rcases i with ⟨j,copy⟩ | extra
    · exact primary_labels R g keeps spans nonempty j copy (x (primary j copy)).1 (rows_span j) _
    · exact extra_label_translation R g keeps spans nonempty extra (x (.inr extra)).1 _

end RSGPaper.QuarticColoredChart

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticPrimaryLayout

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticLabelAction
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection
open QuarticFirstGuardRows

variable {d r data m : ℕ}

theorem geometry_spans (L : Layout d r data m) (enough : 2 ≤ m) :
    Submodule.span Bit (geometrySteps L) = ⊤ := by
  let S := Submodule.span Bit (geometrySteps L)
  have span_image : S.map L.position.toLinearMap = ⊤ := by
    rw [Submodule.map_span]
    change Submodule.span Bit (L.position '' (L.position ⁻¹' geometry)) = ⊤
    rw [Set.image_preimage_eq _ L.position.surjective]
    exact geometry_span enough
  apply top_unique
  intro p _
  have h : L.position p ∈ S.map L.position.toLinearMap := span_image.symm ▸ Submodule.mem_top
  obtain ⟨q,belongs,equal⟩ := h
  exact L.position.injective equal ▸ belongs

theorem geometry_nonempty (L : Layout d r data m) (enough : 2 ≤ m) : (geometrySteps L).Nonempty := by
  let i : Fin m := ⟨0,by omega⟩
  refine ⟨L.position.symm (e i,e i,1),?_⟩
  change L.position (L.position.symm (e i,e i,1)) ∈ geometry
  rw [LinearEquiv.apply_symm_apply]
  change (1 : Bit) = 1 ∧ dot (e i) (e i) = 1
  rw [dot_single]
  simp [BooleanMonomials.indicator]

private abbrev PosIndex (m : ℕ) := Fin m ⊕ Fin m ⊕ Unit

private def axis : PosIndex m → Position m
  | .inl i => uAxis i
  | .inr (.inl i) => vAxis i
  | .inr (.inr _) => wAxis m

private def posBasis (m : ℕ) : Module.Basis (PosIndex m) Bit (Position m) :=
  (Pi.basisFun Bit (Fin m)).prod ((Pi.basisFun Bit (Fin m)).prod (Module.Basis.singleton Unit Bit))

private theorem axis_nonzero (i : PosIndex m) : axis i ≠ 0 := by
  intro zero
  rcases i with i | (i | i)
  · have h := congrArg (fun x : Position m => x.1 i) zero
    simpa [axis,uAxis,BooleanMonomials.indicator] using h
  · have h := congrArg (fun x : Position m => x.2.1 i) zero
    simpa [axis,vAxis,BooleanMonomials.indicator] using h
  · have h := congrArg (fun x : Position m => x.2.2) zero
    simpa [axis,wAxis] using h

private theorem posBasis_apply (i : PosIndex m) (x : Position m) :
    (posBasis m).repr x i = pairing (axis i) x := by
  rcases i with i | (i | i) <;> simp [posBasis,axis,Module.Basis.singleton_repr]

private def labelBasis (L : Layout d r data m) :
    Module.Basis (Fin data ⊕ PosIndex m ⊕ PosIndex m) Bit (Lab r) :=
  ((Pi.basisFun Bit (Fin data)).prod ((posBasis m).prod (posBasis m))).map L.label.symm

private theorem basis_data (L : Layout d r data m) (i : Fin data) :
    (labelBasis L).dualBasis (.inl i) = dataRow L i := by
  apply DFunLike.ext
  intro x
  rw [Module.Basis.dualBasis_apply]
  simp [labelBasis,dataRow]

private theorem basis_quad (L : Layout d r data m) (i : PosIndex m) (which : Bool) :
    (labelBasis L).dualBasis (.inr (if which then .inr i else .inl i)) = quadraticRow L (axis i) which := by
  apply DFunLike.ext
  intro x
  rw [Module.Basis.dualBasis_apply]
  cases which <;> simp [labelBasis,quadraticRow,q₁,q₂,posBasis_apply,pairingRow]

theorem rows_span (L : Layout d r data m) :
    Submodule.span Bit {ℓ | ∃ a : Pos d, a ≠ 0 ∧ ℓ ∈ comparisonRows L a} = ⊤ := by
  let rows : Set (Lab r →ₗ[Bit] Bit) := {ℓ | ∃ a : Pos d, a ≠ 0 ∧ ℓ ∈ comparisonRows L a}
  have preimage_ne (a : Position m) (nz : a ≠ 0) : L.position.symm a ≠ 0 := by
    intro zero
    exact nz (L.position.symm.injective (zero.trans (map_zero L.position.symm).symm))
  have data_mem (i : Fin data) : dataRow L i ∈ rows := by
    have nz : uAxis (L.dataInput i) ≠ 0 := axis_nonzero (.inl (L.dataInput i))
    refine ⟨L.position.symm (uAxis (L.dataInput i)),preimage_ne _ nz,?_⟩
    apply List.mem_append.mpr
    right
    apply List.mem_filterMap.mpr
    exact ⟨i, List.mem_finRange _, by simp⟩
  have quadr_mem (i : PosIndex m) (which : Bool) : quadraticRow L (axis i) which ∈ rows := by
    refine ⟨L.position.symm (axis i),preimage_ne _ (axis_nonzero i),?_⟩
    cases which <;> simp [comparisonRows]
  have basis_mem : Set.range (labelBasis L).dualBasis ⊆ rows := by
    rintro _ ⟨i,rfl⟩
    rcases i with i | (i | i)
    · simpa only [basis_data] using data_mem i
    · have eq : (labelBasis L).dualBasis (.inr (.inl i)) = quadraticRow L (axis i) false := basis_quad L i false
      exact eq.symm ▸ quadr_mem i false
    · have eq : (labelBasis L).dualBasis (.inr (.inr i)) = quadraticRow L (axis i) true := basis_quad L i true
      exact eq.symm ▸ quadr_mem i true
  exact top_unique ((labelBasis L).dualBasis.span_eq ▸ Submodule.span_mono basis_mem)

section Channels

variable {D R T M : Channel → ℕ}

end Channels

end RSGPaper.QuarticPrimaryLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticChannelLayout

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticPrimaryLayout

theorem real_group {side : ℕ} (group : Group) (coord : Fin side) : dataGroup (realCoord group coord) = group := rfl

theorem real_support {side : ℕ} (slot : Slot side) (negative : Bool) (g : Group) :
    realCoord g (slot g) ∈ literalSupport slot negative :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))

theorem geometric_width (side : ℕ) : 2 ≤ firstWidth side := by
  unfold firstWidth nativeWidth fieldWidth
  omega

end RSGPaper.QuarticChannelLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticPotential

open BooleanMonomials
open CubicGauge

variable {k : ℕ}

def Integrable (f : Cube k → Cube k) : Prop :=
  (∀ i, partialDirection i (coordinate f i) = 0) ∧
    ∀ i j, i ≠ j → partialDirection j (coordinate f i) = partialDirection i (coordinate f j)

theorem coeff_zero_function (A : Finset (Fin k)) : coefficients (0 : Cube k → Bit) A = 0 := by
  have zero : eval (0 : Coefficients k) = (0 : Cube k → Bit) := by
    funext x
    simp [eval]
  rw [← zero,coefficients_eval]
  rfl

theorem independent_coeff (f : Cube k → Bit) (j : Fin k) (no : partialDirection j f = 0)
    (T : Finset (Fin k)) (has : j ∈ T) : coefficients f T = 0 := by
  have bit := coeff_partial j f (T.erase j)
  rw [no,coeff_zero_function,if_neg (Finset.notMem_erase j T),Finset.insert_erase has] at bit
  exact bit.symm

theorem potential_common (f : Cube k → Cube k) (integrable : Integrable f)
    (T : Finset (Fin k)) {i j : Fin k} (iT : i ∈ T) (jT : j ∈ T) :
    C f i (T.erase i) = C f j (T.erase j) := by
  by_cases eq : i = j
  · subst j
    rfl
  · let A := (T.erase i).erase j
    have jT' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm eq,jT⟩
    have iA : i ∉ A := fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
    have jA : j ∉ A := Finset.notMem_erase _ _
    have first : insert j A = T.erase i := Finset.insert_erase jT'
    have second : insert i A = T.erase j := by
      change insert i ((T.erase i).erase j) = _
      rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨eq,iT⟩)]
    have partialEq := congrArg (fun g => coefficients g A) (integrable.2 i j eq)
    rw [coeff_partial, coeff_partial, if_neg jA, if_neg iA, first,second] at partialEq
    exact partialEq

def potential (f : Cube k → Cube k) (T : Finset (Fin k)) : Bit :=
  if h : T.Nonempty then
    let i := T.min' h
    C f i (T.erase i)
  else 0

theorem potential_read (f : Cube k → Cube k) (integrable : Integrable f)
    (T : Finset (Fin k)) (i : Fin k) (iT : i ∈ T) :
    potential f T = C f i (T.erase i) := by
  have h : T.Nonempty := ⟨i,iT⟩
  rw [potential,dif_pos h]
  exact potential_common f integrable T (Finset.min'_mem _ _) iT

theorem integrate (f : Cube k → Cube k) (integrable : Integrable f) : gradient (potential f) = f := by
  funext x i
  have deriv : derivative i (potential f) = C f i := by
    funext T
    by_cases iT : i ∈ T
    · rw [derivative,if_pos iT]
      exact (independent_coeff (coordinate f i) i (integrable.1 i) T iT).symm
    · rw [derivative,if_neg iT,potential_read f integrable _ i (Finset.mem_insert_self _ _),Finset.erase_insert iT]
  change eval (derivative i (potential f)) x = coordinate f i x
  rw [deriv]
  exact congrFun (eval_coefficients (coordinate f i)) x

theorem no_repeated_group {g : ℕ} (grp : Fin k → Fin g) (f : Cube k → Cube k)
    (integrable : Integrable f)
    (sparse : ∀ i j, grp i = grp j → partialDirection j (coordinate f i) = 0)
    (T : Finset (Fin k)) {i j : Fin k} (iT : i ∈ T) (jT : j ∈ T)
    (ne : i ≠ j) (same : grp i = grp j) : potential f T = 0 := by
  rw [potential_read f integrable T i iT]
  exact independent_coeff (coordinate f i) j (sparse i j same) (T.erase i)
    (Finset.mem_erase.mpr ⟨Ne.symm ne,jT⟩)

theorem degree_bound {g : ℕ} (grp : Fin k → Fin g) (f : Cube k → Cube k)
    (integrable : Integrable f)
    (sparse : ∀ i j, grp i = grp j → partialDirection j (coordinate f i) = 0)
    (T : Finset (Fin k)) (large : g < T.card) : potential f T = 0 := by
  classical
  by_contra nonzero
  have inj : Set.InjOn grp (T : Set (Fin k)) := by
    intro i iT j jT same
    by_contra ne
    exact nonzero (no_repeated_group grp f integrable sparse T iT jT ne same)
  have sizes := Finset.card_image_of_injOn inj
  have cap : (T.image grp).card ≤ g := (Finset.card_le_univ _).trans_eq (Fintype.card_fin g)
  omega

end RSGPaper.QuarticPotential

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticGaugeCoordinates

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar

abbrev Index (m : ℕ) := Fin m ⊕ Fin m ⊕ Unit
abbrev dimension (m : ℕ) := Fintype.card (Index m)

variable {m : ℕ}

def read (x : Position m) : Index m → Bit
  | .inl i => x.1 i
  | .inr (.inl i) => x.2.1 i
  | .inr (.inr _) => x.2.2

def address (m : ℕ) : Index m ≃ Fin (dimension m) := Fintype.equivFin _

def coordinates (m : ℕ) : Position m ≃ₗ[Bit] Cube (dimension m) where
  toFun x i := read x ((address m).symm i)
  invFun y :=
    (fun i => y (address m (.inl i)),fun i => y (address m (.inr (.inl i))),y (address m (.inr (.inr ()))))
  left_inv x := by
    apply Prod.ext
    · funext i
      change read x ((address m).symm (address m (.inl i))) = x.1 i
      rw [Equiv.symm_apply_apply]
      rfl
    · apply Prod.ext
      · funext i
        change read x ((address m).symm (address m (.inr (.inl i)))) = x.2.1 i
        rw [Equiv.symm_apply_apply]
        rfl
      · change read x ((address m).symm (address m (.inr (.inr ())))) = x.2.2
        rw [Equiv.symm_apply_apply]
        rfl
  right_inv y := by
    funext j
    let i := (address m).symm j
    rw [← (address m).apply_symm_apply j]
    change read (_,_,_) ((address m).symm (address m i)) = y (address m i)
    rw [Equiv.symm_apply_apply]
    rcases i with i | (i | i)
    · rfl
    · rfl
    · cases i
      rfl
  map_add' x y := by
    funext j
    change read (x+y) ((address m).symm j) = read x ((address m).symm j) + read y ((address m).symm j)
    rcases (address m).symm j with i | (i | i) <;> rfl
  map_smul' c x := by
    funext j
    change read (c•x) ((address m).symm j) = c * read x ((address m).symm j)
    rcases (address m).symm j with i | (i | i) <;> rfl

theorem dot_coordinates (x y : Position m) :
    dot (coordinates m x) (coordinates m y) = pairing x y := by
  change (∑ j, read x ((address m).symm j) * read y ((address m).symm j)) = pairing x y
  rw [Fintype.sum_equiv (address m).symm _ (fun i => read x i * read y i) (fun _ => rfl)]
  simp [Fintype.sum_sum_type,read,pairing,dot,add_assoc]

def scalarNative (a : Position m) (f : Position m → Position m) (x : Position m) : Bit :=
  pairing a (f (x+a)+f x)

def inCoordinates (f : Position m → Position m) (y : Cube (dimension m)) : Cube (dimension m) :=
  coordinates m (f ((coordinates m).symm y))

theorem scalar_coordinates (f : Position m → Position m) (a x : Position m) :
    scalar (coordinates m a) (inCoordinates f) (coordinates m x) = scalarNative a f x := by
  unfold scalar scalarNative inCoordinates
  rw [← (coordinates m).map_add x a,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
    ← map_add (coordinates m),dot_coordinates]

theorem stable_coordinates (f : Position m → Position m)
    (regular : ∀ a x, scalarNative a f x = scalarNative a f 0) : Stable (inCoordinates f) := by
  intro a x
  obtain ⟨a,rfl⟩ := (coordinates m).surjective a
  obtain ⟨x,rfl⟩ := (coordinates m).surjective x
  rw [← map_zero (coordinates m),scalar_coordinates,scalar_coordinates]
  exact regular a x

theorem cubic_of_constant_comparisons (f : Position m → Position m)
    (regular : ∀ a x, scalarNative a f x = scalarNative a f 0) :
    ∃ (c : Coefficients (dimension m)) (A : Cube (dimension m) →ₗ[Bit] Cube (dimension m))
      (b : Cube (dimension m)), Cubic c ∧ ∀ x, coordinates m (f x) = gradient c (coordinates m x) + A (coordinates m x) + b := by
  obtain ⟨c,A,b,cubic,profile⟩ := exists_cubic_affine (inCoordinates f) (stable_coordinates f regular)
  refine ⟨c,A,b,cubic,fun x => ?_⟩
  simpa only [inCoordinates,LinearEquiv.symm_apply_apply] using profile (coordinates m x)

end RSGPaper.QuarticGaugeCoordinates

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

noncomputable section

namespace RSGPaper.QuarticNativeCorrection

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection
open QuarticGaugeCoordinates

variable {m : ℕ}

theorem polar_annihilates (a b : Position m) : pairing a (polar a b) = 0 := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change dot u (s•y+t•v)+dot v (s•x+t•u)+s*(dot u y+dot x v)=0
  simp only [dot_right_add,dot_right_smul,mul_add,dot_swap v x,dot_swap v u]
  calc
    _ = (s*dot u y+s*dot u y)+(s*dot x v+s*dot x v)+(t*dot u v+t*dot u v) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

theorem profile_origin (M : Cube m →ₗ[Bit] Cube m) : profile M 0 = 0 := by
  simp [profile,quadratic,dot]

theorem canonical_stable (M : Cube m →ₗ[Bit] Cube m) (a x : Position m) :
    scalarNative a (profile M) x = scalarNative a (profile M) 0 := by
  simp only [scalarNative,canonical_difference,pairing_add_right,polar_annihilates,add_zero]

end RSGPaper.QuarticNativeCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticSecondProfile

open QuarticField
open QuarticSecondPolar
open QuarticGaugeCoordinates
open QuarticNativeCorrection
open QuarticFirstPolar

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

private theorem fieldPolar_symm (a b : F) : fieldPolar a b = fieldPolar b a := by
  change cubicPolar a b = cubicPolar b a
  unfold cubicPolar
  ring

private theorem fieldPolar_self (a : F) : fieldPolar a a = 0 := by
  change cubicPolar a a = 0
  simp [cubicPolar,CharTwo.add_self_eq_zero]

/-- The coordinate evaluation of a gradient supported in the first two blocks. -/
def evaluatePair (x : Position F) (y : Gradient F) : K := y.1 x.1 + x.2.1 y.2.1

theorem polar_alternating (a b : Position F) : evaluatePair a (secondPolar a b) = 0 := by
  change (a.2.1.comp (fieldPolar b.1) + b.2.1.comp (fieldPolar a.1)) a.1 +
    a.2.1 (fieldPolar a.1 b.1) = 0
  simp only [LinearMap.add_apply,LinearMap.comp_apply,fieldPolar_self,map_zero,add_zero]
  rw [fieldPolar_symm b.1 a.1,QuarticCayley.double]

theorem origin (linear : F →ₗ[K] F) : secondProfile linear 0 = 0 := by
  apply Prod.ext
  · apply DFunLike.ext
    intro x
    change (0 : Dual F) (fieldPolar 0 x) = 0
    rfl
  · apply Prod.ext
    · change squarefreePart linear 0 + 0 = 0
      simp [squarefreePart]
    · rfl

variable {m : ℕ}

theorem stable (P : QuarticDirectionSpan.Position m →ₗ[K] Position F)
    (embed : Gradient F →ₗ[K] QuarticDirectionSpan.Position m) (linear : F →ₗ[K] F)
    (compatible : ∀ x y, y.2.2 = 0 → pairing x (embed y) = evaluatePair (P x) y)
    (a x : QuarticDirectionSpan.Position m) :
    scalarNative a (native P embed linear) x = scalarNative a (native P embed linear) 0 := by
  have vanish (z : QuarticDirectionSpan.Position m) : pairing a (embed (secondPolar (P a) (P z))) = 0 :=
    (compatible a _ rfl).trans (polar_alternating (P a) (P z))
  unfold scalarNative
  simp only [native_difference,QuarticFirstCorrection.pairing_add_right,vanish,add_zero]

end RSGPaper.QuarticSecondProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticNativeSecond

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates

theorem dot_split (n m : ℕ) (x y : Cube (n+m)) :
    CubicGauge.dot x y = CubicGauge.dot ((splitCube n m) x).1 ((splitCube n m) y).1 +
      CubicGauge.dot ((splitCube n m) x).2 ((splitCube n m) y).2 := by
  unfold CubicGauge.dot
  exact Fin.sum_univ_add (fun j => x j*y j)

theorem dot_blocks (data : ℕ) (x y : Cube (nativeWidth data)) :
    CubicGauge.dot x y = CubicGauge.dot (blocks data x).1 (blocks data y).1 +
      (CubicGauge.dot (blocks data x).2.1 (blocks data y).2.1 +
        CubicGauge.dot (blocks data x).2.2 (blocks data y).2.2) := by
  rw [dot_split (width data) (width data+width data),dot_split (width data) (width data)]
  rfl

theorem compatible (data : ℕ) (x : QuarticDirectionSpan.Position (nativeWidth data))
    (y : QuarticSecondPolar.Gradient (E data)) (zero : y.2.2 = 0) :
    QuarticFirstPolar.pairing x (embedding data y) = QuarticSecondProfile.evaluatePair (projection data x) y := by
  let v := (outputFields data).symm y
  have represented : outputFields data v = y := (outputFields data).apply_symm_apply y
  rw [← represented] at zero ⊢
  have last : (blocks data v).2.2 = 0 := by
    apply (coordinates (width data) (width_pos data)).injective
    change coordinates _ (width_pos data) (blocks data v).2.2 = 0 at zero
    simpa only [map_zero] using zero
  unfold QuarticFirstPolar.pairing
  change CubicGauge.dot x.1 ((outputFields data).symm (outputFields data v)) +
      CubicGauge.dot x.2.1 0 + x.2.2*0 = _
  rw [(outputFields data).symm_apply_apply]
  have rightZero : CubicGauge.dot x.2.1 0 = 0 := by simp [CubicGauge.dot]
  rw [rightZero,mul_zero,add_zero,add_zero,dot_blocks,last]
  change _ = dualCoordinates _ (width_pos data) (blocks data v).1
      (coordinates _ (width_pos data) (blocks data x.1).1) +
    dualCoordinates _ (width_pos data) (blocks data x.1).2.1
      (coordinates _ (width_pos data) (blocks data v).2.1)
  rw [dual_evaluate,dual_evaluate,QuarticFirstPolar.dot_swap (blocks data v).2.1]
  simp [CubicGauge.dot]

theorem stable (data : ℕ) (a x : QuarticDirectionSpan.Position (nativeWidth data)) :
    QuarticGaugeCoordinates.scalarNative a (profile data) x =
      QuarticGaugeCoordinates.scalarNative a (profile data) 0 :=
  QuarticSecondProfile.stable _ _ _ (compatible data) a x

end RSGPaper.QuarticNativeSecond

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.QuarticMask

open BooleanMonomials
open CubicGauge
open QuarticFirstPolar

variable {k : ℕ}

theorem project_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    project keep x i = if keep i then x i else 0 := by
  cases h : keep i <;> simp [project,h]

theorem symmetric (keep : Fin k → Bool) (u v : Cube k) :
    dot u (project keep v) = dot v (project keep u) := by
  simp only [dot]
  apply Finset.sum_congr rfl
  intro i _
  rw [project_read,project_read]
  cases h : keep i <;> simp [h,mul_comm]

theorem complement_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    (x + project keep x) i = if keep i then 0 else x i := by
  have twice : ∀ b : Bit, b+b=0 := by decide
  cases h : keep i <;> simp [project_read,h,twice]

theorem complement_moves (keep : Fin k → Bool) (x : Cube k) (i : Fin k)
    (outside : keep i = false) (nonzero : x i ≠ 0) : x+project keep x ≠ 0 := by
  intro eq
  have atI := congrFun eq i
  rw [complement_read,outside] at atI
  exact nonzero atI

theorem geometry_with_mask (keep : Fin k → Bool) (a : QuarticDirectionSpan.Position k)
    (geom : a ∈ QuarticDirectionSpan.geometry) : pairing a (profile (project keep) a) = 1 :=
  geometry_offset (project keep) (symmetric keep) a geom

theorem active_clause_moves (keep : Fin k → Bool) (u : Cube k) (i : Fin k)
    (outside : keep i = false) (nonzero : u i ≠ 0) : profile (project keep) (u,0,1) ≠ 0 := by
  intro eq
  have v := congrArg (fun a : QuarticDirectionSpan.Position k => a.2.1) eq
  change (1 : Bit) • u + project keep u = 0 at v
  rw [one_smul] at v
  exact complement_moves keep u i outside nonzero v

end RSGPaper.QuarticMask

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticLiteralDirection

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticSliceCoefficients

theorem firstBlock {side : ℕ} (x : Data side) :
    (blocks (dataWidth side) (firstInput x)).1 = (splitCube (dataWidth side) (dataWidth side+3)).symm (x,0) := by
  apply (coordinates (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)).injective
  exact congrArg Prod.fst (firstFields x)

theorem blocks_first_read (data : ℕ) (u : Cube (nativeWidth data)) (i : Fin (fieldWidth data)) :
    (blocks data u).1 i = u (i.castAdd (fieldWidth data+fieldWidth data)) := rfl

theorem data_read {side : ℕ} (x : Data side) (i : Fin (dataWidth side)) :
    firstInput x ((layout side).dataInput i) = x i := by
  have same : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [same]
  calc
    _ = (blocks (dataWidth side) (firstInput x)).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read (dataWidth side) (firstInput x) (i.castAdd (dataWidth side+3))).symm
    _ = _ := by rw [firstBlock]; simp [splitCube]

theorem active_moves {side : ℕ} (slot : Slot side) (negative : Bool) :
    firstProfile side (a (literal slot negative)) ≠ 0 := by
  let i := index side (realCoord 1 (slot 1))
  have outside : keepFirst side ((layout side).dataInput i) = false := by
    have inside : ((layout side).dataInput i).val < dataWidth side := i.isLt
    rw [keepFirst,dif_pos inside]
    have eq : (⟨((layout side).dataInput i).val,inside⟩ : Fin (dataWidth side)) = i := Fin.ext rfl
    rw [eq]
    simp [i,group,real_group]
  have active : firstInput (literal slot negative) ((layout side).dataInput i) ≠ 0 := by
    rw [data_read]
    have incl : i ∈ (literalSupport slot negative).map (index side).toEmbedding :=
      Finset.mem_map.mpr ⟨_,real_support slot negative 1,rfl⟩
    simp only [literal,indicator,if_pos incl]
    decide
  exact QuarticMask.active_clause_moves _ _ _ outside active

end RSGPaper.QuarticLiteralDirection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticDataGuards

open BooleanMonomials
open CubicGauge
open QuarticPotential

variable {k : ℕ}

theorem ignores_axis (D : Cube k → Cube k) (i : Fin k)
    (zero : partialDirection i (coordinate D i) = 0) (x : Cube k) : D (x+e i) i = D x i := by
  have displacement := congrFun zero x
  change D (x+e i) i+D x i = 0 at displacement
  exact add_right_cancel (displacement.trans (QuarticCayley.double (D x i)).symm)

/-- Once both outputs ignore their own input, their two-coordinate scalar row records the mixed derivatives. -/
theorem mixed_row (D : Cube k → Cube k) (i j : Fin k)
    (own_i : partialDirection i (coordinate D i) = 0)
    (own_j : partialDirection j (coordinate D j) = 0) (x : Cube k) :
    scalar (e i+e j) D x = partialDirection j (coordinate D i) x + partialDirection i (coordinate D j) x := by
  unfold scalar
  rw [QuarticFirstPolar.dot_left_add,dot_single,dot_single]
  change D (x+(e i+e j)) i + D x i + (D (x+(e i+e j)) j + D x j) = _
  have swap : x+(e i+e j) = (x+e j)+e i := by abel
  have left : D (x+(e i+e j)) i = D (x+e j) i := by
    rw [swap,ignores_axis D i own_i]
  have right : D (x+(e i+e j)) j = D (x+e i) j := by
    rw [← add_assoc,ignores_axis D j own_j]
  rw [left,right] <;> rfl

theorem integrable_of_rows (D : Cube k → Cube k) (grp : Fin k → Fin 4)
    (within_group : ∀ i j, grp i = grp j → partialDirection j (coordinate D i) = 0)
    (mixed : ∀ i j, i ≠ j → ∀ x, scalar (e i+e j) D x = 0) : Integrable D := by
  have own (i : Fin k) := within_group i i rfl
  refine ⟨own,?_⟩
  intro i j distinct
  funext x
  have value := mixed i j distinct x
  rw [mixed_row D i j (own i) (own j) x] at value
  exact add_right_cancel (value.trans (QuarticCayley.double _).symm)

end RSGPaper.QuarticDataGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticProjectedData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticNativeSecond

theorem read_at (side : ℕ) (x : Position side) (i : Fin (dataWidth side)) :
    read side x i = x.1 ((layout side).dataInput i) := rfl

theorem lift_at (side : ℕ) (x : Data side) : read side (lift side x) = x := by
  funext i
  rw [read_at]
  let u := (blocks (dataWidth side)).symm ((splitCube (dataWidth side) (dataWidth side+3)).symm (x,0),0,0)
  change u ((layout side).dataInput i) = x i
  have address : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [address]
  calc
    _ = (blocks (dataWidth side) u).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read _ _ _).symm
    _ = _ := by
      simp [u,splitCube]

structure Rules (side : ℕ) (D : Position side → Data side) : Prop where
  ignores : ∀ t, read side t = 0 → ∀ x, QuarticJointGuards.delta t D x = 0
  sameGroup : ∀ i j, group side i = group side j → ∀ x, QuarticJointGuards.delta (lift side (e j)) D x i = 0
  mixed : ∀ i j, i ≠ j → ∀ x, dot (e i+e j) (QuarticJointGuards.delta (lift side (e i+e j)) D x) = 0

theorem factor (side : ℕ) (D : Position side → Data side)
    (ignores : ∀ t, read side t = 0 → ∀ x, QuarticJointGuards.delta t D x = 0) (x : Position side) :
    D x = D (lift side (read side x)) := by
  have inKernel : read side (x + lift side (read side x)) = 0 := by
    rw [map_add,lift_at,QuarticCayley.double]
  have no_change := ignores _ inKernel (lift side (read side x))
  unfold QuarticJointGuards.delta at no_change
  rw [add_comm x (lift side (read side x)),QuarticCayley.cancel_twice] at no_change
  exact add_right_cancel (no_change.trans (QuarticCayley.double _).symm)

theorem lift_direction (side : ℕ) (D : Position side → Data side) (t x : Data side) :
    QuarticJointGuards.delta (lift side t) D (lift side x) = QuarticJointGuards.delta t (D ∘ lift side) x := by
  exact congrArg (fun z => D z + D (lift side x)) ((lift side).map_add x t).symm

theorem potential (side : ℕ) (D : Position side → Data side) (guards : Rules side D) :
    ∃ p : Coefficients (dataWidth side), (∀ x, D x = gradient p (read side x)) ∧
      (∀ S, p S ≠ 0 → Set.InjOn (group side) (S : Set (Fin (dataWidth side)))) ∧
      (∀ S, 4 < S.card → p S = 0) := by
  let D₀ := D ∘ lift side
  have sparse : ∀ i j, group side i = group side j → partialDirection j (coordinate D₀ i) = 0 := by
    intro i j same
    funext x
    have h := guards.sameGroup i j same (lift side x)
    rw [lift_direction] at h
    exact h
  have mixed : ∀ i j, i ≠ j → ∀ x, scalar (e i+e j) D₀ x = 0 := by
    intro i j distinct x
    have h := guards.mixed i j distinct (lift side x)
    rw [lift_direction] at h
    exact h
  have integrable := QuarticDataGuards.integrable_of_rows D₀ (group side) sparse mixed
  let p := QuarticPotential.potential D₀
  have representation : gradient p = D₀ := QuarticPotential.integrate D₀ integrable
  refine ⟨p,fun x => ?_,?_,QuarticPotential.degree_bound (group side) D₀ integrable sparse⟩
  · rw [representation]
    exact factor side D guards.ignores x
  · intro S nonzero i hi j hj equal
    by_contra distinct
    exact nonzero (QuarticPotential.no_repeated_group (group side) D₀ integrable sparse S hi hj distinct equal)

end RSGPaper.QuarticProjectedData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticCanonicalData

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData

variable {side : ℕ}

theorem coord_partial (p : Coefficients (dataWidth side)) (i j : Fin (dataWidth side)) :
    partialDirection j (coordinate (gradient p) i) = eval (derivative j (derivative i p)) := by
  funext x
  exact (derivative_eval j (derivative i p) x).symm

theorem partial_same_group (p : Coefficients (dataWidth side))
    (supported : ∀ S, p S ≠ 0 → Set.InjOn (group side) (S : Set (Fin (dataWidth side))))
    (i j : Fin (dataWidth side)) (same : group side i = group side j) :
    partialDirection j (coordinate (gradient p) i) = 0 := by
  have vanishes : derivative j (derivative i p) = 0 := by
    funext S
    by_cases h : j ∈ S
    · simp [derivative,h]
    · rw [derivative,if_neg h]
      by_cases inside : i ∈ insert j S
      · simp [derivative,inside]
      · rw [derivative,if_neg inside]
        change p (insert i (insert j S)) = 0
        by_contra nonzero
        have forced := supported _ nonzero (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self j S)) same
        exact inside (forced.symm ▸ Finset.mem_insert_self j S)
  rw [coord_partial,vanishes]
  funext x
  simp [eval]

theorem channel_group_support (weight : Slot side → Bit) (S : Finset (Fin (dataWidth side)))
    (nonzero : QuarticSliceCoefficients.potential weight S ≠ 0) :
    Set.InjOn (group side) (S : Set (Fin (dataWidth side))) := by
  let T := S.map (QuarticSliceCoefficients.index side).symm.toEmbedding
  have h := (QuarticSliceCoefficients.allowed_support weight T nonzero).2
  intro i hi j hj same
  apply (QuarticSliceCoefficients.index side).symm.injective
  exact h (Finset.mem_map.mpr ⟨i,hi,rfl⟩) (Finset.mem_map.mpr ⟨j,hj,rfl⟩) same

end RSGPaper.QuarticCanonicalData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticSecondCorrection

open BooleanMonomials
open QuarticChannelLayout
open QuarticNativeSecond
open QuarticSecondPolar
open QuarticNativeCorrection
open QuarticGaugeCoordinates

variable {F : Type} [Field F] [CharP F 2] [Algebra Bit F]

theorem native_origin (data : ℕ) : QuarticNativeSecond.profile data 0 = 0 := by
  unfold QuarticNativeSecond.profile QuarticSecondProfile.native
  rw [map_zero,QuarticSecondProfile.origin,map_zero]

end RSGPaper.QuarticSecondCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticGradedScore

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree

variable {k : ℕ}

theorem eval_origin (p : Coefficients k) : eval p 0 = p ∅ := by
  have e : indicator (∅ : Finset (Fin k)) = 0 := by funext i; simp [indicator]
  simpa only [e,Finset.powerset_empty,Finset.sum_singleton] using eval_indicator p ∅

end RSGPaper.QuarticGradedScore

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticRootAction

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
open QuarticColoredChart
open QuarticLabelAction
open ColorRemovalAction
open ColorRemovalAutomorphisms
open QuarticStepUniqueness

variable {d r : Channel → ℕ}

structure Pure (g : Equiv.Perm (Vertex d r)) (f : Profiles d r) : Prop where
  fixes_positions : ∀ x, (g x).1 = x.1
  label : ∀ x i, (g x).2 i = x.2 i + f i (x.1 i)

end RSGPaper.QuarticRootAction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section

namespace RSGPaper.QuarticComparisonConstraints

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticLabelAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

def difference (f : Profiles d r) (j : Channel) (copy : Bool) (a p : Pos (d j)) : Lab (r j) :=
  f (primary j copy) (p+a) + f (primary j copy) p

theorem comparison_equation (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (f : Profiles d r) (pure : Pure g f) (j : Channel) (a : Pos (d j)) (used : a ≠ 0)
    (ℓ : Lab (r j) →ₗ[Bit] Bit) (listed : ℓ ∈ R.comparisonRows j a) (p q : Pos (d j)) :
    ℓ (difference f j false a p) + ℓ (difference f j true a q) = 0 := by
  let s : Step d := .comparison j a
  let x : Vertex d r := (primaryGeometry j false p + primaryGeometry j true q,0)
  let y : Vertex d r := (x.1+position R s,0)
  have fits : Matches R (x+y) s := by
    refine ⟨used,(QuarticCayley.cancel_twice x.1 (position R s)).symm,?_⟩
    intro i _
    change (0 : Lab (width r i)) + 0 = 0
    exact add_zero _
  have raw := ((classify_color R _ _).mp (by
    show classify R (g x+g y) = classify R (x+y)
    exact keeps x y)).symm
  have equal := same_rows R (x+y) (g x+g y) s fits raw
  change (R.comparisonRows j a).map (fun row => row ((x+y).2 (primary j false) + (x+y).2 (primary j true))) =
    (R.comparisonRows j a).map (fun row => row ((g x+g y).2 (primary j false) + (g x+g y).2 (primary j true))) at equal
  have reads := map_member equal ℓ listed
  have labels (copy : Bool) (u : Pos (d j)) (at_x : x.1 (primary j copy) = u) :
      (g x+g y).2 (primary j copy) = difference f j copy a u := by
    have at_shift : position R s (primary j copy) = a := by
      change comparison j a (primary j copy) = a
      cases copy <;> simp [comparison,Pi.add_apply,primary_away]
    change (g x).2 (primary j copy) + (g y).2 (primary j copy) = _
    rw [pure.label,pure.label]
    change (0+f (primary j copy) (x.1 (primary j copy))) +
      (0+f (primary j copy) (x.1 (primary j copy)+position R s (primary j copy))) = _
    rw [at_x,at_shift]
    simp [difference,add_comm]
  have x_first : x.1 (primary j false) = p := by simp [x,Pi.add_apply,primary_away]
  have x_second : x.1 (primary j true) = q := by simp [x,Pi.add_apply,primary_away]
  rw [labels false p x_first,labels true q x_second,map_add] at reads
  have zero : ℓ ((x+y).2 (primary j false)) + ℓ ((x+y).2 (primary j true)) = 0 := by
    change ℓ (0+0) + ℓ (0+0) = 0
    simp
  simpa only [map_add] using reads.symm.trans zero

theorem constant_comparison (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (f : Profiles d r) (pure : Pure g f) (j : Channel) (a : Pos (d j)) (used : a ≠ 0)
    (ℓ : Lab (r j) →ₗ[Bit] Bit) (listed : ℓ ∈ R.comparisonRows j a) (copy : Bool) (p : Pos (d j)) :
    ℓ (difference f j copy a p) = ℓ (difference f j copy a 0) := by
  have equations := QuarticGeometry.independently_constant (fun x => ℓ (difference f j false a x))
    (fun y => ℓ (difference f j true a y)) (comparison_equation R g keeps f pure j a used ℓ listed) 0 0
  cases copy
  · exact equations.1 p
  · exact equations.2 p

end RSGPaper.QuarticComparisonConstraints

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticProfileKernel

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticLabelAction
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem rows_read (R : Rules d r) (s : Step d) (z : Labels r) :
    rows R s z = (rowMaps R s).map (fun ℓ => ℓ z) := by
  cases s <;> simp [rows,rowMaps,readLabel,markerLabel,List.map_map,Function.comp_def,smul_eq_mul]

theorem pure_labelDifference (f : Profiles d r) (x y : Vertex d r) :
    (pureAut f x + pureAut f y).2 = (x+y).2 + labelDifference x.1 y.1 f := by
  funext i
  change x.2 i+f i (x.1 i)+(y.2 i+f i (y.1 i)) = x.2 i+y.2 i+(f i (x.1 i)+f i (y.1 i))
  abel

theorem pure_matches (R : Rules d r) (f : Profiles d r) (x y : Vertex d r) (s : Step d) :
    Matches R (pureAut f x + pureAut f y) s ↔ Matches R (x+y) s := by
  have same (step : position R s = x.1+y.1) :
      Supported R s (pureAut f x+pureAut f y).2 ↔ Supported R s (x+y).2 := by
    have equal (i : Factor) (zero : position R s i = 0) :
        (pureAut f x+pureAut f y).2 i = (x+y).2 i := by
      rw [pure_labelDifference]
      have at_zero : x.1 i + y.1 i = 0 := (congrFun step i).symm.trans zero
      have same_pos : x.1 i = y.1 i := add_right_cancel (at_zero.trans (QuarticCayley.double (y.1 i)).symm)
      change (x+y).2 i + (f i (x.1 i)+f i (y.1 i)) = _
      rw [same_pos,QuarticCayley.double,add_zero]
    constructor <;> intro every i zero
    · exact (equal i zero).symm.trans (every i zero)
    · exact (equal i zero).trans (every i zero)
  constructor <;> rintro ⟨good,step,supported⟩
  · exact ⟨good,step,(same step).mp supported⟩
  · exact ⟨good,step,(same step).mpr supported⟩

theorem mem_kernel_iff (R : Rules d r) (f : Profiles d r) :
    f ∈ kernel R ↔ pureAut f ∈ colored (palette R) := by
  constructor
  · intro f_mem x y
    change classify R (pureAut f x+pureAut f y) = classify R (x+y)
    apply (classify_color R _ _).mpr
    by_cases edge : ∃ s, Matches R (x+y) s
    · obtain ⟨s,fits⟩ := edge
      have image := (pure_matches R f x y s).mpr fits
      rw [raw_at _ _ _ image,raw_at _ _ _ fits]
      have shifted : y.1 = x.1+position R s := by
        rw [fits.2.1]
        change y.1 = x.1+(x.1+y.1)
        rw [QuarticCayley.cancel_twice]
      have rows_equal : rows R s (pureAut f x+pureAut f y).2 = rows R s (x+y).2 := by
        rw [rows_read,rows_read,pure_labelDifference]
        apply List.map_congr_left
        intro ℓ listed
        rw [map_add,show labelDifference x.1 y.1 f = labelDifference x.1 (x.1+position R s) f from
          congrArg (fun q => labelDifference x.1 q f) shifted]
        have vanishes := f_mem s fits.1 x.1 ℓ listed
        rw [vanishes,add_zero]
      exact congrArg Option.some (Prod.ext rfl rows_equal)
    · have edge_image : ¬ ∃ s, Matches R (pureAut f x+pureAut f y) s := by
        rintro ⟨s,fits⟩
        exact edge ⟨s,(pure_matches R f x y s).mp fits⟩
      rw [rawColor,dif_neg edge_image,rawColor,dif_neg edge]
  · intro preserves s good p ℓ listed
    let x : Vertex d r := (p,0)
    let y : Vertex d r := (p+position R s,0)
    have fits : Matches R (x+y) s := by
      refine ⟨good,(QuarticCayley.cancel_twice p (position R s)).symm,?_⟩
      intro i _
      change (0 : Lab (width r i)) + 0 = 0
      exact add_zero _
    have same := ((classify_color R _ _).mp (by
      show classify R (pureAut f x+pureAut f y) = classify R (x+y)
      exact preserves x y)).symm
    have observed := same_rows R (x+y) (pureAut f x+pureAut f y) s fits same
    rw [rows_read,rows_read,pure_labelDifference] at observed
    have output := map_member observed ℓ listed
    change ℓ (0+0) = ℓ ((0+0)+labelDifference p (p+position R s) f) at output
    simp only [zero_add,map_zero] at output
    exact output.symm

end RSGPaper.QuarticProfileKernel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticGenerators

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticRootAction
open QuarticProfileKernel
open QuarticLabelAction
open QuarticPaletteGeometry
open ColorRemovalAction

variable {d r : Channel → ℕ}

theorem pure_zero : pureAut (0 : Profiles d r) = 1 := by
  apply Equiv.ext
  intro x
  exact Prod.ext rfl (add_zero x.2)

theorem pure_add (f g : Profiles d r) : pureAut (f+g) = pureAut f * pureAut g := by
  apply Equiv.ext
  intro x
  apply Prod.ext
  · rfl
  · funext i
    change x.2 i+(f i (x.1 i)+g i (x.1 i)) = (x.2 i+g i (x.1 i))+f i (x.1 i)
    abel

end RSGPaper.QuarticGenerators

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticWitnessKernel

open QuarticGraphSteps
open QuarticRootAction
open QuarticProfileKernel
open QuarticGenerators
open QuarticDerivatives

variable {d r : Channel → ℕ}

variable {s : Profiles d r}

def act (a : Positions d) (f : Profiles d r) : Equiv.Perm (Vertex d r) :=
  positionTranslation a * pureAut f

theorem act_apply (a : Positions d) (f : Profiles d r) (x : Vertex d r) :
    act a f x = (x.1+a,x.2+evaluate f x.1) := by
  change (a+x.1,0+(x.2+evaluate f x.1)) = _
  rw [add_comm a,zero_add]

end RSGPaper.QuarticWitnessKernel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticCanonicalProfiles

open BooleanMonomials
open CubicGauge
open QuarticRootAction
open QuarticPrimaryLayout
open QuarticGraphSteps (Channel Factor)
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticSliceCoefficients

variable {side : ℕ}

theorem origin_data (w : Slot side → Bit) :
    gradient (QuarticSliceCoefficients.potential w) 0 = 0 := by
  funext i
  change eval (derivative i (QuarticSliceCoefficients.potential w)) 0 = 0
  rw [QuarticGradedScore.eval_origin]
  change QuarticSliceCoefficients.potential w {i} = 0
  by_contra h
  let T := ({i} : Finset (Fin (dataWidth side))).map (index side).symm.toEmbedding
  have sizes := (allowed_support w T h).1
  rw [show T.card = 1 by simp [T]] at sizes
  omega

theorem primary_origin (w : Slot side → Bit) : primaryProfile w 0 = 0 := by
  have h : native w (0 : Position side) = 0 := by
    unfold native QuarticCanonicalData.profile firstProfile
    rw [map_zero,origin_data,QuarticNativeCorrection.profile_origin,QuarticSecondCorrection.native_origin]
    rfl
  rw [primaryProfile,encode,map_zero,h,map_zero]

theorem system_origin (w : Channel → Slot side → Bit) (i : Factor) :
    systemProfile w i 0 = 0 := by
  rcases i with ⟨j,b⟩ | e
  · exact primary_origin (w j)
  · rfl

end RSGPaper.QuarticCanonicalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticCanonicalComparison

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticPrimaryLayout
open QuarticProjectedData
open QuarticFirstPolar
open QuarticFirstCorrection (uAxis)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem read_axis (i : Fin (dataWidth side)) :
    read side (uAxis ((layout side).dataInput i)) = e i := by
  funext j
  rw [read_at]
  change indicator {((layout side).dataInput i)} ((layout side).dataInput j) = indicator {i} j
  by_cases h : i = j
  · subst j
    simp [indicator]
  · have diff : (layout side).dataInput j ≠ (layout side).dataInput i :=
      fun eq => h ((layout side).dataInput.injective eq).symm
    simp [indicator,Ne.symm h,diff]

theorem raw_delta (w : Slot side → Bit) (a x : Pos (posWidth side)) :
    (layout side).label (delta a (primaryProfile w) x) =
      Δ ((layout side).position a) (native w) ((layout side).position x) := by
  have h := congrFun (decode_delta a (primaryProfile w)) ((layout side).position x)
  rw [read_decode] at h
  have same : decode (primaryProfile w) = native w := decode_encode _
  rw [same] at h
  exact h

theorem quad_scalar (w : Slot side → Bit) (a x : Pos (posWidth side)) (which : Bool) :
    quadraticRow (layout side) ((layout side).position a) which (delta a (primaryProfile w) x) =
      quadraticRow (layout side) ((layout side).position a) which (delta a (primaryProfile w) 0) := by
  let A := (layout side).position
  let Q := pairingRow (A a)
  have lhs := raw_delta w a x
  have rhs := raw_delta w a 0
  rw [map_zero] at rhs
  cases which
  · change Q ((layout side).label (delta a (primaryProfile w) x)).2.1 =
      Q ((layout side).label (delta a (primaryProfile w) 0)).2.1
    rw [lhs,rhs]
    exact QuarticNativeCorrection.canonical_stable (mask side) (A a) (A x)
  · change Q ((layout side).label (delta a (primaryProfile w) x)).2.2 =
      Q ((layout side).label (delta a (primaryProfile w) 0)).2.2
    rw [lhs,rhs]
    exact QuarticNativeSecond.stable (dataWidth side) (A a) (A x)

theorem data_scalar (w : Slot side → Bit) (a x : Pos (posWidth side)) (i : Fin (dataWidth side))
    (axis : (layout side).position a = uAxis ((layout side).dataInput i)) :
    QuarticPrimaryLayout.dataRow (layout side) i (delta a (primaryProfile w) x) = 0 := by
  change ((layout side).label (delta a (primaryProfile w) x)).1 i = 0
  rw [raw_delta]
  change Δ ((layout side).position a)
    (QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w)) ((layout side).position x) i = 0
  rw [QuarticCanonicalData.profile_delta,axis,read_axis]
  exact congrFun (QuarticCanonicalData.partial_same_group _ (QuarticCanonicalData.channel_group_support w) i i rfl)
    (read side ((layout side).position x))

theorem same_row (w : Slot side → Bit) (a x y : Pos (posWidth side))
    (ℓ : Lab (labWidth side) →ₗ[Bit] Bit) (listed : ℓ ∈ comparisonRows (layout side) a) :
    ℓ (delta a (primaryProfile w) x) = ℓ (delta a (primaryProfile w) y) := by
  classical
  unfold comparisonRows at listed
  rcases List.mem_append.mp listed with q | d
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl
    · exact (quad_scalar w a x false).trans (quad_scalar w a y false).symm
    · exact (quad_scalar w a x true).trans (quad_scalar w a y true).symm
  · obtain ⟨i,_,equal⟩ := List.mem_filterMap.mp d
    split at equal
    · rename_i axis
      obtain rfl := Option.some.inj equal
      exact (data_scalar w a x i axis).trans (data_scalar w a y i axis).symm
    · simp at equal

end RSGPaper.QuarticCanonicalComparison

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticGuardTable

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticCanonicalProfiles
open QuarticFirstPolar
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis)
open QuarticProjectedData
open QuarticGraphSteps (Channel)

variable {side : ℕ}

theorem listed (clauses : List (Clause side)) (channel : Channel) (copy : Bool)
    (dir : Pos (posWidth side)) (r : (Lab (labWidth side) →ₗ[Bit] Bit) × Bit) :
    r ∈ guardRows clauses channel copy dir ↔
      ∃ n : NativeRow side, Request clauses channel copy ((layout side).position dir) n ∧ package n = r := by
  classical
  simp [guardRows]

end RSGPaper.QuarticGuardTable

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticCayleySupport

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalWitnesses
open QuarticCayley

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {c : ℕ}
variable (classify : V → Option (Fin c)) (simple : classify 0 = none)

local notation "G" => baseGraph (palette classify simple)

def translationAut (a : V) : GraphAut G :=
  ⟨translation a, colored_base (palette classify simple) (translation_preserves classify simple a)⟩

theorem square (a : V) : translationAut classify simple a * translationAut classify simple a = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact QuarticCayley.cancel_twice a x

theorem edge_from_zero {u v : V} (edge : SimpleGraph.Adj G u v) : SimpleGraph.Adj G 0 (u+v) := by
  obtain ⟨i,h⟩ := edge
  refine ⟨i,?_⟩
  change classify (0+(u+v)) = some i
  rwa [zero_add]

theorem root_edge_valid {a : V} (edge : SimpleGraph.Adj G 0 a) :
    ValidAt G (.inr ⟨s(0,a),edge⟩) (translationAut classify simple a) := by
  apply valid_swap G edge _ (square classify simple a)
  · exact add_zero a
  · exact double a

variable (H : Subgroup (Equiv.Perm V)) (translated : ∀ a : V, translation a ∈ H)

end RSGPaper.QuarticCayleySupport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticSeparateSystems

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAutomorphisms
open ColorRemovalAction
open ColorRemovalWitnesses
open QuarticCayley
open QuarticCayleySupport
open ChartTransporters

theorem charted_stabilizer_commutes {V : Type} (ch : BinaryChart V) (x : V) (f g : Equiv.Perm V)
    (charted_f : InChart ch f) (charted_g : InChart ch g) (fix_f : f x = x) (fix_g : g x = x) :
    f*g = g*f := by
  obtain ⟨a,p,fp⟩ := (ChartActions.allowed_iff ch f).mpr charted_f
  obtain ⟨b,q,gq⟩ := (ChartActions.allowed_iff ch g).mpr charted_g
  have fa := ((ChartActions.moves_iff ch a p x x).mp (fp ▸ fix_f)).1
  have gb := ((ChartActions.moves_iff ch b q x x).mp (gq ▸ fix_g)).1
  have zeroA : a = 0 := add_left_cancel (fa.symm.trans (add_zero (ch.coord x).1).symm)
  have zeroB : b = 0 := add_left_cancel (gb.symm.trans (add_zero (ch.coord x).1).symm)
  rw [fp,gq,zeroA,zeroB]
  exact (ChartActions.centralizes_iff ch 0 p q).mpr (QuarticDerivatives.delta_zero_direction q)

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {c : ℕ}

theorem translation_add (a b : V) : translation (a+b) = translation a * translation b := by
  apply Equiv.ext
  intro x
  exact add_assoc a b x

def translations : Subgroup (Equiv.Perm V) where
  carrier := Set.range translation
  one_mem' := ⟨0,Equiv.ext zero_add⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,translation_add a b⟩
  inv_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨a,rfl⟩

variable (classify : V → Option (Fin c)) (simple : classify 0 = none)

local notation "B" => palette classify simple
local notation "G" => baseGraph B

theorem edge_system [Finite V] :
    ∃ σ : IdxType G .edge → GraphAut G, IsSystem G .edge σ ∧ ∀ e, (σ e).val ∈ colored B := by
  let H : Subgroup (Equiv.Perm V) := translations
  have color_ok : H ≤ colored B := by
    rintro _ ⟨a,rfl⟩
    exact translation_preserves classify simple a
  have aut_ok : H ≤ GraphAut G := fun g member => colored_base B (color_ok member)
  have witness : CentralWitnessCriterion G .edge H := by
    rintro ⟨⟨u,v⟩,edge⟩
    let forward := translationAut classify simple u
    let a := u+v
    have rootEdge := edge_from_zero classify simple edge
    let rootPair : SimpleGraph.edgeSet G := ⟨s(0,a),rootEdge⟩
    have root : actK G .edge forward ⟨s(u,v),edge⟩ = rootPair := by
      apply Subtype.ext
      change s(u+u,u+v) = s(0,a)
      rw [double]
    refine ⟨forward,⟨u,rfl⟩,?_⟩
    rw [root]
    refine ⟨translationAut classify simple a,⟨a,rfl⟩,root_edge_valid classify simple rootEdge,?_⟩
    intro h member _
    obtain ⟨b,repr⟩ := (show ∃ b, translation b = h.val from member)
    apply Subtype.ext
    change translation a * h.val = h.val * translation a
    rw [← repr,← translation_add,← translation_add,add_comm]
  obtain ⟨σ,system,support⟩ := ((thm_3_2_supporting_subgroup_criterion G .edge).1 H aut_ok).mpr witness
  exact ⟨σ,system,fun e => color_ok (support.1 e)⟩

theorem vertex_system [Finite V] (ch : BinaryChart V)
    (charted : ∀ g ∈ colored B, InChart ch g) (s : GraphAut G)
    (root_color : s.val ∈ colored B) (root_valid : ValidAt G (.inl 0) s) :
    ∃ σ : IdxType G .vertex → GraphAut G, IsSystem G .vertex σ ∧ ∀ u, (σ u).val ∈ colored B := by
  let H := colored B
  have aut_ok : H ≤ GraphAut G := fun g member => colored_base B member
  have witness : CentralWitnessCriterion G .vertex H := by
    intro u
    let before := translationAut classify simple u
    have image : actK G .vertex before u = 0 := double u
    refine ⟨before,translation_preserves classify simple u,?_⟩
    rw [image]
    refine ⟨s,root_color,root_valid,?_⟩
    intro g member fixes
    apply Subtype.ext
    exact charted_stabilizer_commutes ch 0 s.val g.val (charted s.val root_color)
      (charted g.val member) root_valid.2.2.1 fixes
  obtain ⟨σ,system,support⟩ := ((thm_3_2_supporting_subgroup_criterion G .vertex).1 H aut_ok).mpr witness
  exact ⟨σ,system,support.1⟩

end RSGPaper.QuarticSeparateSystems

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticRootWitness

open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticProfileKernel
open QuarticGenerators
open QuarticStepUniqueness
open ColorRemovalAction
open ColorRemovalAutomorphisms
open ColorRemovalWitnesses

variable {d r : Channel → ℕ}

theorem step_moves (R : Rules d r) (f : Profiles d r) (s : Step d) (x : Vertex d r)
    (fits : Matches R x s) (moves : ∃ i, f i (position R s i) ≠ 0) : pureAut f x ≠ x := by
  obtain ⟨i,changed⟩ := moves
  intro fixed
  have same := congrArg (fun y : Vertex d r => y.2 i) fixed
  change x.2 i + f i (x.1 i) = x.2 i at same
  have zero : f i (x.1 i) = 0 := add_left_cancel (same.trans (add_zero _).symm)
  exact changed ((congrFun fits.2.1 i).symm ▸ zero)

/-- A color-preserving pure profile fixing zero is a vertex witness if it moves every allowed step. -/
theorem root_valid (R : Rules d r) (f : Profiles d r) (member : f ∈ kernel R)
    (origin : ∀ i, f i 0 = 0) (moves : ∀ s, Valid R s → ∃ i, f i (position R s i) ≠ 0) :
    ∃ h : GraphAut (baseGraph (palette R)), h.val = pureAut f ∧ h.val ∈ colored (palette R) ∧
      ValidAt (baseGraph (palette R)) (.inl 0) h := by
  let G := baseGraph (palette R)
  have preserves := (mem_kernel_iff R f).mp member
  let h : GraphAut G := ⟨pureAut f,colored_base (palette R) preserves⟩
  have square : h*h = 1 := by
    apply Subtype.ext
    change pureAut f * pureAut f = 1
    rw [← pure_add,QuarticCayley.double,pure_zero]
  have fixed : h.val 0 = 0 := by
    apply Prod.ext
    · rfl
    · funext i
      change 0+f i 0 = 0
      rw [origin,add_zero]
  have active (x : Vertex d r) (adjacent : G.Adj 0 x) : h.val x ≠ x := by
    obtain ⟨i,interpreted⟩ := adjacent
    change classify R (0+x) = some i at interpreted
    rw [zero_add] at interpreted
    have present : rawColor R x ≠ none := by
      intro missing
      simp [classify,missing] at interpreted
    obtain ⟨s,fits⟩ := (raw_exists R x).mp present
    exact step_moves R f s x fits (moves s fits.1)
  have differs : h ≠ 1 := by
    let x : Vertex d r := (binaryGeometry false,0)
    have fit : Matches R x (.binary false) := ⟨trivial,rfl,fun _ _ => rfl⟩
    intro identical
    have equal := congrArg (fun e : GraphAut G => e.val x) identical
    exact step_moves R f (.binary false) x fit (moves _ trivial) equal
  exact ⟨h,rfl,preserves,square,differs,fixed,active⟩

open QuarticPrimaryLayout
open QuarticFirstPolar
open QuarticMask

variable {D R T M : Channel → ℕ}

theorem first_and_extra_move
    (layout : (j : Channel) → Layout (D j) (R j) (T j) (M j))
    (clauses : Set ((j : Channel) → Pos (D j)))
    (clauseHigh : ∀ a ∈ clauses, ∀ j, high (layout j) (a j) = 1)
    (guards : (j : Channel) → Bool → Pos (D j) → List ((Lab (R j) →ₗ[Bit] Bit) × Bit))
    (mask : (j : Channel) → Fin (M j) → Bool) (f : Profiles D R)
    (first : ∀ j copy p, q₁ (T j) (M j) ((layout j).label (f (primary j copy) p)) =
      profile (project (mask j)) ((layout j).position p))
    (extra : ∀ b : Bool, f (.inr b) 1 ≠ 0)
    (clauses_active : ∀ a ∈ clauses, ∃ j, profile (project (mask j)) ((layout j).position (a j)) ≠ 0) :
    let C := rules layout clauses clauseHigh guards
    ∀ s, Valid C s → ∃ i, f i (position C s i) ≠ 0 := by
  let C := rules layout clauses clauseHigh guards
  have lifts (j : Channel) (copy : Bool) (p : Pos (D j))
      (moves : profile (project (mask j)) ((layout j).position p) ≠ 0) : f (primary j copy) p ≠ 0 := by
    intro fixed
    have eq := first j copy p
    rw [fixed,map_zero,map_zero] at eq
    exact moves eq.symm
  change ∀ s : Step D, Valid C s → ∃ i, f i (position C s i) ≠ 0
  intro s valid
  cases s with
  | primary j copy a =>
      have here : (layout j).position a ∈ QuarticDirectionSpan.geometry := valid
      have nonzero : profile (project (mask j)) ((layout j).position a) ≠ 0 := by
        intro zero
        have h := geometry_with_mask (mask j) ((layout j).position a) here
        rw [zero] at h
        simp [pairing,CubicGauge.dot] at h
      exact ⟨primary j copy,by
        change f (primary j copy) (primaryGeometry j copy a (primary j copy)) ≠ 0
        rw [primary_at]
        exact lifts j copy a nonzero⟩
  | binary b => exact ⟨.inr b,by
      change f (.inr b) (binaryGeometry (d := D) b (.inr b)) ≠ 0
      rw [binary_at]
      exact extra b⟩
  | clause a =>
      obtain ⟨j,active⟩ := clauses_active a valid
      exact ⟨primary j false,lifts j false (a j) active⟩
  | comparison j a => exact ⟨marker,by
      change f marker (comparison j a marker) ≠ 0
      rw [compares_marker]
      exact extra false⟩
  | guard j copy a => exact ⟨marker,by
      change f marker (QuarticGraphSteps.guard C.high j copy a marker) ≠ 0
      rw [guards_marker]
      exact extra false⟩

end RSGPaper.QuarticRootWitness

end

section

set_option autoImplicit false
set_option maxHeartbeats 1920000

noncomputable section

namespace RSGPaper.QuarticCanonicalWitness

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticStepUniqueness (guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem canonical_kernel (clauses : List (Clause side)) (w : Channel → Slot side → Bit) :
    systemProfile w ∈ kernel (QuarticGuardTable.rules clauses) := by
  let R := QuarticGuardTable.rules clauses
  intro s ok p ℓ listed
  cases s with
  | primary j copy a => exact False.elim (List.not_mem_nil listed)
  | binary b => exact False.elim (List.not_mem_nil listed)
  | clause c => exact False.elim (List.not_mem_nil listed)
  | comparison j a =>
    obtain ⟨L,L_rows,rfl⟩ := List.mem_map.mp listed
    have first : position R (.comparison j a) (primary j false) = a := by
      simp [position,comparison,Pi.add_apply,primary_away]
    have second : position R (.comparison j a) (primary j true) = a := by
      simp [position,comparison,Pi.add_apply,primary_away]
    have read (copy : Bool) (step : position R (.comparison j a) (primary j copy) = a) :
        labelDifference p (p+position R (.comparison j a)) (systemProfile w) (primary j copy) =
          delta a (primaryProfile (w j)) (p (primary j copy)) := by
      change primaryProfile (w j) (p (primary j copy))+
        primaryProfile (w j) (p (primary j copy)+position R (.comparison j a) (primary j copy)) = _
      rw [step]
      rfl
    change L (labelDifference p (p+position R (.comparison j a)) (systemProfile w) (primary j false)+
      labelDifference p (p+position R (.comparison j a)) (systemProfile w) (primary j true)) = 0
    rw [read false first,read true second,map_add,
      QuarticCanonicalComparison.same_row (w j) a _ _ L L_rows,QuarticCayley.double]
  | guard j copy a =>
    obtain ⟨L,L_rows,rfl⟩ := List.mem_map.mp listed
    have step : position R (.guard j copy a) (primary j copy) = a := by
      simp [R,position,QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply]
    have read : labelDifference p (p+position R (.guard j copy a)) (systemProfile w) (primary j copy) =
        delta a (primaryProfile (w j)) (p (primary j copy)) := by
      change primaryProfile (w j) (p (primary j copy))+
        primaryProfile (w j) (p (primary j copy)+position R (.guard j copy a) (primary j copy)) = _
      rw [step]
      rfl
    have mark : labelDifference p (p+position R (.guard j copy a)) (systemProfile w) marker = 1 := by
      change p marker+(p marker+QuarticGraphSteps.guard R.high j copy a marker) = 1
      rw [guards_marker,QuarticCayley.cancel_twice]
    change L.1 (labelDifference p (p+position R (.guard j copy a)) (systemProfile w) (primary j copy)) +
      L.2 * labelDifference p (p+position R (.guard j copy a)) (systemProfile w) marker (0 : Fin 1) = 0
    rw [read,mark]
    have correct := QuarticCanonicalGuards.raw_equation clauses j copy (w j) a (p (primary j copy)) L L_rows
    rw [correct]
    simp only [Pi.one_apply,mul_one,QuarticCayley.double]

theorem moves (clauses : List (Clause side)) (active : NonemptyClauses clauses) (w : Channel → Slot side → Bit) :
    ∀ s, Valid (QuarticGuardTable.rules clauses) s →
      ∃ i, systemProfile w i (position (QuarticGuardTable.rules clauses) s i) ≠ 0 := by
  apply QuarticRootWitness.first_and_extra_move (fun _ => layout side) (clauseSet clauses) (clause_high clauses)
    (guardRows clauses) (fun _ => keepFirst side)
  · intro j copy p
    change QuarticPrimaryLayout.q₁ (dataWidth side) (firstWidth side)
      ((layout side).label ((layout side).label.symm (native (w j) ((layout side).position p)))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  · intro b
    change (1 : Pos 1) ≠ 0
    decide
  · rintro _ ⟨c,present,rfl⟩
    obtain ⟨j,slot,sign,at_j⟩ := active c present
    refine ⟨j,?_⟩
    unfold clauseDirections
    rw [LinearEquiv.apply_symm_apply,at_j]
    exact active_moves slot sign

theorem vertex_witness (clauses : List (Clause side)) (active : NonemptyClauses clauses)
    (w : Channel → Slot side → Bit) :
    let R := QuarticGuardTable.rules clauses
    ∃ g : GraphAut (baseGraph (palette R)), g.val = pureAut (systemProfile w) ∧ g.val ∈ colored (palette R) ∧
      ValidAt (baseGraph (palette R)) (.inl 0) g :=
  QuarticRootWitness.root_valid _ (systemProfile w) (canonical_kernel clauses w) (system_origin w)
    (moves clauses active w)

end RSGPaper.QuarticCanonicalWitness

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticChartCentral

open ChartTransporters
open ChartActions
open scoped commutatorElement

variable {V : Type} (ch : BinaryChart V)

/-- The profile is annihilated by every iterated difference of the indicated length. -/
def Vanishes : ℕ → Profile ch.d ch.r → Prop
  | 0,f => f = 0
  | n+1,f => ∀ a, Vanishes n (delta a f)

theorem vanish_add (n : ℕ) (f g : Profile ch.d ch.r)
    (hf : Vanishes ch n f) (hg : Vanishes ch n g) : Vanishes ch n (f+g) := by
  induction n generalizing f g with
  | zero =>
    change f = 0 at hf
    change g = 0 at hg
    change f+g=0
    simp [hf,hg]
  | succ n ih =>
    intro a
    rw [map_add]
    exact ih _ _ (hf a) (hg a)

theorem shift_zero (f : Profile ch.d ch.r) : shiftProfile ch 0 f = f := by
  funext p
  simp [shiftProfile]

theorem shift_add (a : Pos ch.d) (f g : Profile ch.d ch.r) :
    shiftProfile ch a (f+g) = shiftProfile ch a f + shiftProfile ch a g := rfl

theorem commute_delta (a b : Pos ch.d) (f : Profile ch.d ch.r) :
    delta b (shiftProfile ch a f) = shiftProfile ch a (delta b f) := by
  funext p i
  simp only [QuarticDerivatives.read_delta,shiftProfile,add_assoc,add_comm a b]

theorem vanish_shift (n : ℕ) (a : Pos ch.d) (f : Profile ch.d ch.r)
    (hf : Vanishes ch n f) : Vanishes ch n (shiftProfile ch a f) := by
  induction n generalizing f with
  | zero =>
    change f = 0 at hf
    subst f
    rfl
  | succ n ih =>
    intro b
    rw [commute_delta]
    exact ih _ (hf b)

theorem pure_commutator (f g : Profile ch.d ch.r) (a : Pos ch.d) :
    ⁅perm ch 0 f, perm ch a g⁆ = perm ch 0 (delta a f) := by
  have inverse_pure : (perm ch 0 f)⁻¹ = perm ch 0 f := by rw [ChartActions.inverse,shift_zero]
  calc
    _ = perm ch 0 f * (perm ch a g * (perm ch 0 f)⁻¹ * (perm ch a g)⁻¹) := by
      simp only [commutatorElement_def,mul_assoc]
    _ = _ := by
      rw [inverse_pure,ChartActions.conjugation,ChartActions.comp,add_zero,shift_zero,add_comm]
      rfl

theorem full_commutator (f g : Profile ch.d ch.r) (a b : Pos ch.d) :
    ⁅perm ch a f, perm ch b g⁆ = perm ch 0 (shiftProfile ch (a+b) (delta b f + delta a g)) := by
  let fw := g + shiftProfile ch b f
  let bw := f + shiftProfile ch a g
  have forward : perm ch a f * perm ch b g = perm ch (a+b) fw := ChartActions.comp ch a b f g
  have backward : perm ch b g * perm ch a f = perm ch (a+b) bw := by
    rw [ChartActions.comp,add_comm b a]
  have remainder : bw+fw = delta b f + delta a g := by
    change (f+shiftProfile ch a g)+(g+shiftProfile ch b f) =
      (f+shiftProfile ch b f)+(g+shiftProfile ch a g)
    abel
  calc
    _ = (perm ch a f * perm ch b g) * (perm ch b g * perm ch a f)⁻¹ := by
      rw [commutatorElement_def,mul_inv_rev,mul_assoc]
    _ = _ := by
      rw [forward,backward,ChartActions.inverse,ChartActions.comp,QuarticCayley.double,← shift_add,remainder]

theorem pure_in_series (H : Subgroup (Equiv.Perm V)) (allowed : H ≤ ChartActions.allowed ch)
    (n : ℕ) (f : Profile ch.d ch.r) (member : perm ch 0 f ∈ H) (bounded : Vanishes ch n f) :
    (⟨perm ch 0 f,member⟩ : H) ∈ Subgroup.upperCentralSeries H n := by
  induction n generalizing f with
  | zero =>
    change f = 0 at bounded
    rw [Subgroup.upperCentralSeries_zero,Subgroup.mem_bot]
    apply Subtype.ext
    change perm ch 0 f = 1
    rw [bounded,ChartActions.identity]
  | succ n ih =>
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro y
    obtain ⟨a,g,shape⟩ := allowed y.property
    have value : (⁅(⟨perm ch 0 f,member⟩ : H),y⁆ : H).val = perm ch 0 (delta a f) := by
      change ⁅perm ch 0 f,y.val⁆ = _
      rw [shape,pure_commutator]
    have inside : perm ch 0 (delta a f) ∈ H := value ▸ (⁅(⟨perm ch 0 f,member⟩ : H),y⁆ : H).property
    have exact_value : ⁅(⟨perm ch 0 f,member⟩ : H),y⁆ = (⟨perm ch 0 (delta a f),inside⟩ : H) := Subtype.ext value
    rw [exact_value]
    exact ih _ inside (bounded a)

/-- If all chart profiles have degree at most `n`, the upper central series reaches the group by `n+1`. -/
theorem upper_from_profiles (H : Subgroup (Equiv.Perm V)) (n : ℕ)
    (bounded : ∀ g : H, ∃ a f, g.val = perm ch a f ∧ Vanishes ch (n+1) f) :
    Subgroup.upperCentralSeries H (n+1) = ⊤ := by
  have allowed : H ≤ ChartActions.allowed ch := by
    intro g inside
    obtain ⟨a,f,eq,_⟩ := bounded ⟨g,inside⟩
    exact ⟨a,f,eq⟩
  apply top_unique
  intro x _
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro y
  obtain ⟨a,f,hx,fx⟩ := bounded x
  obtain ⟨b,g,hy,gy⟩ := bounded y
  let h := shiftProfile ch (a+b) (delta b f+delta a g)
  have value : (⁅x,y⁆ : H).val = perm ch 0 h := by
    change ⁅x.val,y.val⁆ = _
    rw [hx,hy,full_commutator]
  have pure : perm ch 0 h ∈ H := value ▸ (⁅x,y⁆ : H).property
  have exact_value : ⁅x,y⁆ = (⟨perm ch 0 h,pure⟩ : H) := Subtype.ext value
  rw [exact_value]
  exact pure_in_series ch H allowed n h pure (vanish_shift ch n _ _ (vanish_add ch n _ _ (fx b) (gy a)))

end RSGPaper.QuarticChartCentral

end

section

set_option autoImplicit false
set_option maxHeartbeats 1760000

noncomputable section

namespace RSGPaper.QuarticGuardLaws

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps (Channel Vertex primary marker width primaryGeometry)
open QuarticRootAction (Profiles Pure)
open QuarticProfileKernel

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def HoldsZero (clauses : List (Clause side)) (j : Channel) (copy : Bool) (f : Position side → Label side) : Prop :=
  ∀ a ≠ 0, ∀ r : NativeRow side, Request clauses j copy a r → r.2 = 0 → ∀ x, r.1 (Δ a f x) = 0

theorem homogeneous_guards (clauses : List (Clause side))
    (f : Profiles (fun _ => posWidth side) (fun _ => labWidth side))
    (keeps : pureAut f ∈ ColorRemovalAction.colored (QuarticPalette.palette (rules clauses)))
    (j : Channel) (copy : Bool) :
    HoldsZero clauses j copy (decode (f (primary j copy))) := by
  let R := rules clauses
  have profile_mem := (mem_kernel_iff R f).mpr keeps
  intro dir nonzero n requested target x
  let A := (layout side).position
  let rawDir := A.symm dir
  let rawX := A.symm x
  have raw_nonzero : rawDir ≠ 0 := by
    intro eq
    exact nonzero (A.symm.injective (eq.trans (map_zero A.symm).symm))
  let s : QuarticGraphColors.Step (fun _ => posWidth side) := .guard j copy rawDir
  let p := primaryGeometry (d := fun _ => posWidth side) j copy rawX
  have raw_row : package n ∈ R.guardRows j copy rawDir := by
    apply (listed clauses j copy rawDir (package n)).mpr
    refine ⟨n,?_,rfl⟩
    change Request clauses j copy (A (A.symm dir)) n
    rw [LinearEquiv.apply_symm_apply]
    exact requested
  have seen := profile_mem s raw_nonzero p
    ((package n).1.comp (readLabel (primary j copy))+(package n).2 • markerLabel (fun _ => labWidth side))
    (List.mem_map.mpr ⟨package n,raw_row,rfl⟩)
  change (package n).1 (labelDifference p (p+QuarticGraphColors.position R s) f (primary j copy))+
    n.2 * labelDifference p (p+QuarticGraphColors.position R s) f marker (0 : Fin 1) = 0 at seen
  rw [target,zero_mul,add_zero] at seen
  have shift : QuarticGraphColors.position R s (primary j copy) = rawDir := by
    simp [s,R,QuarticGraphColors.position,QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply]
  change (package n).1
    (f (primary j copy) (p (primary j copy))+
      f (primary j copy) (p (primary j copy)+QuarticGraphColors.position R s (primary j copy))) = 0 at seen
  rw [shift,show p (primary j copy) = rawX from QuarticGraphSteps.primary_at _ _ _] at seen
  have decoded := congrFun (decode_delta rawDir (f (primary j copy))) (A rawX)
  change decode (delta rawDir (f (primary j copy))) (A rawX) =
    Δ (A rawDir) (decode (f (primary j copy))) (A rawX) at decoded
  rw [read_decode,show A rawDir = dir from A.apply_symm_apply dir,
    show A rawX = x from A.apply_symm_apply x] at decoded
  rw [← decoded]
  exact seen

end RSGPaper.QuarticGuardLaws

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticLocalProfiles

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticLiteralDirection
open QuarticProjectedData
open QuarticGuardRows
open QuarticSecondCorrection

variable {side : ℕ}

theorem delta_zero_dir {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B] (f : A → B) (x : A) :
    QuarticJointGuards.delta 0 f x = 0 := by
  simp [QuarticJointGuards.delta,QuarticCayley.double]

theorem project_delta {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module Bit B] [Module Bit C]
    (L : B →ₗ[Bit] C) (f : A → B) (a x : A) :
    QuarticJointGuards.delta a (L ∘ f) x = L (QuarticJointGuards.delta a f x) :=
  (L.map_add (f (x+a)) (f x)).symm

end RSGPaper.QuarticLocalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1820000

noncomputable section

namespace RSGPaper.QuarticNormalizeGuards

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGuardLaws
open QuarticProjectedData
open QuarticFirstPolar
open QuarticFirstGuardRows
open QuarticFirstCorrection (uAxis vAxis wAxis)
open QuarticGraphSteps (Channel)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def second (f : Position side → Label side) : Position side → Position side := fun x => (f x).2.2

private theorem e_nonzero {n : ℕ} (i : Fin n) : e i ≠ 0 := by
  intro h
  have same := congrFun h i
  simp [indicator] at same

private theorem pair_nonzero {n : ℕ} (i j : Fin n) (distinct : i ≠ j) : e i+e j ≠ 0 := by
  intro h
  have same := congrFun h i
  simp [indicator,distinct] at same

theorem data_constraints_zero (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (f : Position side → Label side) (holds : HoldsZero clauses j copy f) :
    QuarticProjectedData.Rules side (dataProfile f) := by
  constructor
  · intro t zero x
    by_cases no : t = 0
    · subst t
      exact QuarticLocalProfiles.delta_zero_dir _ _
    · funext i
      exact holds t no _ (.outsideData t zero i) rfl x
  · intro i j same x
    have nonzero : lift side (e j) ≠ 0 := by
      intro eq
      have lifted := congrArg (read side) eq
      rw [lift_at,map_zero] at lifted
      exact e_nonzero j lifted
    exact holds _ nonzero _ (.withinGroup i j same) rfl x
  · intro i j different x
    have nonzero : lift side (e i+e j) ≠ 0 := by
      intro eq
      have lifted := congrArg (read side) eq
      rw [lift_at,map_zero] at lifted
      exact pair_nonzero i j different lifted
    have equation := holds _ nonzero _ (.mixedData i j different) rfl x
    change dotLinear (e i+e j) (Δ (lift side (e i+e j)) (dataProfile f) x) = 0 at equation
    rwa [dotLinear_read] at equation

end RSGPaper.QuarticNormalizeGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticQuadraticProfiles

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open ColorRemovalAction
open QuarticRootAction
open QuarticComparisonConstraints
open QuarticPrimaryLayout
open QuarticGaugeCoordinates
open QuarticDirectionSpan
open QuarticFirstPolar

variable {d r : Channel → ℕ} {data m : ℕ}

def quadraticProjection {ld lr : ℕ} (L : Layout ld lr data m) (which : Bool) : Lab lr →ₗ[Bit] Position m :=
  (if which then q₂ data m else q₁ data m).comp L.label.toLinearMap

def native {j : Channel} (L : Layout (d j) (r j) data m) (f : Profiles d r)
    (copy which : Bool) (p : Position m) : Position m :=
  quadraticProjection L which (f (primary j copy) (L.position.symm p))

theorem constant_scalar (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (f : Profiles d r) (pure : Pure g f) (j : Channel) (L : Layout (d j) (r j) data m)
    (usesRows : ∀ a, R.comparisonRows j a = comparisonRows L a) (copy which : Bool) (a p : Position m) :
    scalarNative a (native L f copy which) p = scalarNative a (native L f copy which) 0 := by
  by_cases zero : a = 0
  · subst a
    simp [scalarNative,pairing,CubicGauge.dot]
  · let raw := L.position.symm a
    have used : raw ≠ 0 := by
      intro h
      exact zero (L.position.symm.injective (h.trans (map_zero L.position.symm).symm))
    have listed : quadraticRow L a which ∈ R.comparisonRows j raw := by
      rw [usesRows]
      have position : L.position raw = a := L.position.apply_symm_apply a
      cases which <;> simp [comparisonRows, position]
    have equations := constant_comparison R g keeps f pure j raw used (quadraticRow L a which) listed
      copy (L.position.symm p)
    change pairing a (quadraticProjection L which (difference f j copy raw (L.position.symm p))) =
      pairing a (quadraticProjection L which (difference f j copy raw 0)) at equations
    unfold scalarNative native
    rw [map_add L.position.symm, map_add L.position.symm, map_zero L.position.symm]
    simpa only [difference,map_add,raw] using equations

theorem cubic_affine_profile (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
    (f : Profiles d r) (pure : Pure g f) (j : Channel) (L : Layout (d j) (r j) data m)
    (usesRows : ∀ a, R.comparisonRows j a = comparisonRows L a) (copy which : Bool) :
    ∃ (c : BooleanMonomials.Coefficients (dimension m))
      (A : BooleanMonomials.Cube (dimension m) →ₗ[Bit] BooleanMonomials.Cube (dimension m))
      (b : BooleanMonomials.Cube (dimension m)),
      CubicGauge.Cubic c ∧ ∀ x, coordinates m (native L f copy which x) =
        CubicGauge.gradient c (coordinates m x) + A (coordinates m x) + b :=
  cubic_of_constant_comparisons (native L f copy which) (constant_scalar R g keeps f pure j L usesRows copy which)

end RSGPaper.QuarticQuadraticProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1790000

noncomputable section

namespace RSGPaper.QuarticGroupLifts

open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticProfileKernel
open QuarticColoredChart
open QuarticProductChart
open QuarticLabelAction
open QuarticPaletteGeometry
open QuarticWitnessKernel
open QuarticDerivatives
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

local notation "actF" => QuarticWitnessKernel.act

theorem action_in_factors (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (inside : g ∈ colored (palette R))
    (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤) (nonempty : ∀ j, (R.geometry j).Nonempty)
    (rows_span : ∀ j, Submodule.span Bit (comparisonForms R j) = ⊤) :
    ∃ a f, g = actF a f := by
  obtain ⟨a,f,native⟩ := action_shape R g inside spans nonempty rows_span
  refine ⟨a,f,?_⟩
  apply Equiv.ext
  intro x
  rw [act_apply a f x]
  have reads (i : Factor) : ((g x).1 i,(g x).2 i) = (x.1 i+a i,x.2 i+f i (x.1 i)) := by
    have seen := native (assemble.symm x) i
    rw [coordinateAction,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply] at seen
    exact seen
  exact Prod.ext (funext fun i => congrArg Prod.fst (reads i)) (funext fun i => congrArg Prod.snd (reads i))

def differentiate (a : Positions d) (f : Profiles d r) : Profiles d r := fun i => delta (a i) (f i)

end RSGPaper.QuarticGroupLifts

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticProfileDegree

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticDifferenceDegree
open QuarticGuardTable
open QuarticNormalizeGuards
open QuarticProjectedData
open QuarticGraphSteps (Channel primary Factor)
open QuarticRootAction
open QuarticProfileKernel

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem quadratic_fourth (f : Position side → Position side)
    (c : Coefficients (QuarticGaugeCoordinates.dimension (firstWidth side)))
    (A : Cube (QuarticGaugeCoordinates.dimension (firstWidth side)) →ₗ[Bit]
      Cube (QuarticGaugeCoordinates.dimension (firstWidth side)))
    (origin : Cube (QuarticGaugeCoordinates.dimension (firstWidth side))) (hom : Cubic c)
    (shape : ∀ x, QuarticGaugeCoordinates.coordinates (firstWidth side) (f x) =
      gradient c (QuarticGaugeCoordinates.coordinates (firstWidth side) x) +
        A (QuarticGaugeCoordinates.coordinates (firstWidth side) x) + origin)
    (a b d e x : Position side) : Δ a (Δ b (Δ d (Δ e f))) x = 0 := by
  let C := QuarticGaugeCoordinates.coordinates (firstWidth side)
  apply C.injective
  rw [map_zero]
  funext i
  let ℓ := (LinearMap.proj i).comp C.toLinearMap
  let h := fun y => gradient c y i + A y i + origin i
  have degree : Kills 4 h := by
    have first : Kills 3 (fun y => gradient c y i) :=
      kills_gradient c 2 (fun S great => hom S (ne_of_gt great)) i
    have linear : Kills 2 (fun y => A y i) := kills_linear ((LinearMap.proj i).comp A)
    have constant : Kills 1 (fun _ : Cube (QuarticGaugeCoordinates.dimension (firstWidth side)) => origin i) :=
      kills_constant (origin i)
    exact kills_add _ _ _ (kills_add _ _ _ (kills_mono 3 4 (by decide) _ first)
      (kills_mono 2 4 (by decide) _ linear)) (kills_mono 1 4 (by decide) _ constant)
  have representation : ℓ ∘ f = h ∘ C := by
    funext y
    exact congrFun (shape y) i
  have native : Kills 4 (ℓ ∘ f) := by
    rw [representation]
    exact kills_precompose 4 h C.toLinearMap degree
  have at_x := congrFun (native e d b a) x
  have pass (q : Position side → Position side) (t : Position side) :
      Δ t (ℓ ∘ q) = ℓ ∘ Δ t q := funext (QuarticLocalProfiles.project_delta ℓ q t)
  change Δ a (Δ b (Δ d (Δ e (ℓ ∘ f)))) x = 0 at at_x
  simp only [pass] at at_x
  exact at_x

theorem primary_fourth (clauses : List (Clause side))
    (f : Profiles (fun _ => posWidth side) (fun _ => labWidth side))
    (keeps : pureAut f ∈ ColorRemovalAction.colored (QuarticPalette.palette (rules clauses)))
    (j : Channel) (copy : Bool) (a b c d : Pos (posWidth side)) :
    delta a (delta b (delta c (delta d (f (primary j copy))))) = 0 := by
  let R := rules clauses
  let A := (layout side).position
  let h := f (primary j copy)
  let g := decode h
  have base : QuarticProjectedData.Rules side (dataProfile g) :=
    data_constraints_zero clauses j copy g (QuarticGuardLaws.homogeneous_guards clauses f keeps j copy)
  obtain ⟨p,as_data,_,degree⟩ := QuarticProjectedData.potential side (dataProfile g) base
  have is_pure : Pure (pureAut f) f := ⟨fun _ => rfl,fun _ _ => rfl⟩
  have quads (which : Bool) := QuarticQuadraticProfiles.cubic_affine_profile R (pureAut f) keeps f is_pure j
    (layout side) (fun _ => rfl) copy which
  obtain ⟨c₁,L₁,o₁,term₁,shape₁⟩ := quads false
  obtain ⟨c₂,L₂,o₂,term₂,shape₂⟩ := quads true
  funext x
  apply (layout side).label.injective
  rw [Pi.zero_apply,map_zero]
  have result := congrFun (decode_delta a (delta b (delta c (delta d h)))) (A x)
  rw [read_decode] at result
  simp only [decode_delta] at result
  rw [result]
  apply Prod.ext
  · change Δ (A a) (Δ (A b) (Δ (A c) (Δ (A d) (dataProfile g)))) (A x) = 0
    have eq : dataProfile g = QuarticCanonicalData.profile p := funext as_data
    rw [eq]
    exact QuarticCanonicalResidual.data_fourth p degree _ _ _ _ _
  · apply Prod.ext
    · change Δ (A a) (Δ (A b) (Δ (A c) (Δ (A d) (first g)))) (A x) = 0
      exact quadratic_fourth (first g) c₁ L₁ o₁ term₁ shape₁ _ _ _ _ _
    · change Δ (A a) (Δ (A b) (Δ (A c) (Δ (A d) (second g)))) (A x) = 0
      exact quadratic_fourth (second g) c₂ L₂ o₂ term₂ shape₂ _ _ _ _ _

theorem extra_fourth {r : ℕ} (f : Profile 1 r) (a b c d : Pos 1) :
    delta a (delta b (delta c (delta d f))) = 0 := by
  have bit : ∀ x : Pos 1, x = 0 ∨ x = 1 := by decide
  have inner : delta c (delta d f) = 0 := by
    rcases bit c with rfl|rfl <;> rcases bit d with rfl|rfl
    · exact QuarticDerivatives.delta_zero_direction _
    · exact QuarticDerivatives.delta_zero_direction _
    · rw [QuarticDerivatives.delta_zero_direction,map_zero]
    · exact QuarticDerivatives.delta_square _ _
  rw [inner,map_zero,map_zero]

end RSGPaper.QuarticProfileDegree

end

section

set_option autoImplicit false

noncomputable section

namespace RSGPaper.QuarticChartGroup

open ChartTransporters

variable {V : Type} (ch : BinaryChart V)

def allowedEquiv : (Pos ch.d × Profile ch.d ch.r) ≃ ChartActions.allowed ch :=
  Equiv.ofBijective (fun af => ⟨perm ch af.1 af.2, ⟨af.1,af.2,rfl⟩⟩) (by
    constructor
    · intro x y equal
      have both := ChartActions.perm_inj ch (congrArg Subtype.val equal)
      exact Prod.ext both.1 both.2
    · rintro ⟨g,a,f,rfl⟩
      exact ⟨(a,f),rfl⟩)

theorem allowed_card : Nat.card (ChartActions.allowed ch) = 2 ^ (ch.d + ch.r * 2 ^ ch.d) := by
  rw [← Nat.card_congr (allowedEquiv ch), Nat.card_eq_fintype_card, Fintype.card_prod]
  have pos (d : ℕ) : Fintype.card (Pos d) = 2 ^ d := by
    simp only [Pos,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  have lab : Fintype.card (Lab ch.r) = 2 ^ ch.r := pos ch.r
  have profiles : Fintype.card (Profile ch.d ch.r) = (2 ^ ch.r) ^ (2 ^ ch.d) := by
    change Fintype.card (Pos ch.d → Lab ch.r) = _
    rw [Fintype.card_fun,lab,pos]
  rw [pos,profiles,pow_add,pow_mul]

/-- Every subgroup whose elements lie in a binary chart is a 2-group. -/
theorem charted_two_group (H : Subgroup (Equiv.Perm V)) (charted : ∀ g ∈ H, InChart ch g) : IsPGroup 2 H := by
  have pgroup : IsPGroup 2 (ChartActions.allowed ch) := IsPGroup.of_card (allowed_card ch)
  have inclusion : H ≤ ChartActions.allowed ch := fun g member => (ChartActions.allowed_iff ch g).mpr (charted g member)
  exact pgroup.of_injective (Subgroup.inclusion inclusion) (Subgroup.inclusion_injective inclusion)

end RSGPaper.QuarticChartGroup

end

section

set_option autoImplicit false
set_option maxHeartbeats 1820000

noncomputable section

namespace RSGPaper.QuarticChartDegree

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticRootAction
open QuarticProfileKernel
open QuarticProductChart
open QuarticGroupLifts
open QuarticWitnessKernel
open QuarticPaletteGeometry
open QuarticCanonicalProfiles
open QuarticPalette
open QuarticChannelLayout
open QuarticProfileDegree
open ColorRemovalAction
open ChartTransporters

variable {d r : Channel → ℕ}

def packed (f : Profiles d r) : Profile (∑ i : Factor, width d i) (∑ i : Factor, width r i) :=
  fun p => flatten (width r) (evaluate f ((flatten (width d)).symm p))

theorem unflatten_add (a b : Pos (∑ i : Factor, width d i)) :
    (flatten (width d)).symm (a+b) = (flatten (width d)).symm a+(flatten (width d)).symm b := by
  apply (flatten (width d)).injective
  rw [Equiv.apply_symm_apply,flatten_add,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem packed_delta (a : Pos (∑ i : Factor, width d i)) (f : Profiles d r) :
    delta a (packed f) = packed (differentiate ((flatten (width d)).symm a) f) := by
  funext p
  change flatten (width r) (evaluate f ((flatten (width d)).symm p)) +
    flatten (width r) (evaluate f ((flatten (width d)).symm (p+a))) = _
  rw [unflatten_add,← flatten_add]
  rfl

theorem packed_zero : packed (0 : Profiles d r) = 0 := rfl

theorem action_is_packed (a : Positions d) (f : Profiles d r) :
    act a f = perm (QuarticColoredChart.chart d r) (flatten (width d) a) (packed f) := by
  apply Equiv.ext
  intro v
  let C := QuarticColoredChart.chart d r
  apply C.coord.injective
  rw [act_apply]
  change (flatten (width d) (v.1+a), flatten (width r) (v.2+evaluate f v.1)) =
    C.coord (C.coord.symm
      (flatten (width d) v.1+flatten (width d) a,
        flatten (width r) v.2+packed f (flatten (width d) v.1)))
  rw [Equiv.apply_symm_apply,flatten_add,flatten_add]
  have h : packed f (flatten (width d) v.1) = flatten (width r) (evaluate f v.1) := by
    unfold packed
    rw [Equiv.symm_apply_apply]
  rw [h]
  rfl

theorem degree_from_factors (f : Profiles d r)
    (local_bound : ∀ i a b c d, delta a (delta b (delta c (delta d (f i)))) = 0) :
    QuarticChartCentral.Vanishes (QuarticColoredChart.chart d r) 4 (packed f) := by
  intro a b c e
  change Pos (∑ i : Factor, width d i) at a b c e
  change delta e (delta c (delta b (delta a (packed f)))) = 0
  rw [packed_delta,packed_delta,packed_delta,packed_delta]
  have zero : differentiate ((flatten (width d)).symm e)
    (differentiate ((flatten (width d)).symm c)
      (differentiate ((flatten (width d)).symm b) (differentiate ((flatten (width d)).symm a) f))) = 0 := by
    funext i
    exact local_bound i _ _ _ _
  rw [zero,packed_zero]

variable {side : ℕ}

theorem colored_bounds (clauses : List (QuarticGuardTable.Clause side)) :
    let R := QuarticGuardTable.rules clauses
    let C := QuarticColoredChart.chart (fun _ => posWidth side) (fun _ => labWidth side)
    ∀ g : colored (palette R), ∃ a f, g.val = perm C a f ∧ QuarticChartCentral.Vanishes C 4 f := by
  let R := QuarticGuardTable.rules clauses
  let C := QuarticColoredChart.chart (fun _ => posWidth side) (fun _ => labWidth side)
  change ∀ g : colored (palette R), ∃ a f, g.val = perm C a f ∧ QuarticChartCentral.Vanishes C 4 f
  intro g
  have spans (j : Channel) : Submodule.span Bit (R.geometry j) = ⊤ :=
    QuarticPrimaryLayout.geometry_spans (layout side) (geometric_width side)
  have dirs (j : Channel) : (R.geometry j).Nonempty :=
    QuarticPrimaryLayout.geometry_nonempty (layout side) (geometric_width side)
  have rows_span (j : Channel) : Submodule.span Bit (QuarticLabelAction.comparisonForms R j) = ⊤ :=
    QuarticPrimaryLayout.rows_span (layout side)
  obtain ⟨a,f,eq⟩ := action_in_factors R g.val g.property spans dirs rows_span
  have translate_ok : QuarticGenerators.positionTranslation a ∈ colored (palette R) :=
    QuarticCayley.translation_preserves (classify R) (classify_zero R) (a,0)
  have pure : pureAut f ∈ colored (palette R) := by
    have h := (colored (palette R)).mul_mem ((colored (palette R)).inv_mem translate_ok) g.property
    rw [eq,act,← mul_assoc,inv_mul_cancel,one_mul] at h
    exact h
  refine ⟨flatten _ a,packed f,eq.trans (action_is_packed a f),degree_from_factors f ?_⟩
  rintro (⟨j,copy⟩|extra) a b c e
  · exact primary_fourth clauses f pure j copy a b c e
  · exact extra_fourth (f (.inr extra)) a b c e

end RSGPaper.QuarticChartDegree

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.QuarticUncoloredChart

open BooleanMonomials
open QuarticChannelLayout
open ChartTransporters
open ColorRemovalGraph
open ColorRemovalGroup

variable {U : Type} {t : ℕ}

theorem side_xor (s b : Bool) : sideWord (s ^^ b) = sideWord s+sideWord b := by
  revert s b
  decide

def join (C : BinaryChart U) (f : Profile C.d C.r) (g : Profile 1 t) : Profile (C.d+1) (C.r+t) :=
  fun p =>
    let split := splitCube C.d 1 p
    (splitCube C.r t).symm (f split.1,g split.2)

theorem join_delta (C : BinaryChart U) (f : Profile C.d C.r) (g : Profile 1 t) (a : Pos (C.d+1)) :
    delta a (join C f g) =
      join C (delta (splitCube C.d 1 a).1 f) (delta (splitCube C.d 1 a).2 g) := by
  funext p
  let P := splitCube C.d 1
  let L := (splitCube C.r t).symm
  change L (f (P p).1,g (P p).2)+L (f (P (p+a)).1,g (P (p+a)).2) = _
  rw [map_add,← map_add]
  rfl

theorem join_vanishes (C : BinaryChart U) (f : Profile C.d C.r) (g : Profile 1 t)
    (base : QuarticChartCentral.Vanishes C 4 f) :
    QuarticChartCentral.Vanishes (extended C t) 4 (join C f g) := by
  intro a b c d
  change Pos (C.d+1) at a b c d
  change delta d (delta c (delta b (delta a (join C f g)))) = 0
  rw [join_delta,join_delta,join_delta,join_delta]
  rw [base (splitCube C.d 1 a).1 (splitCube C.d 1 b).1 (splitCube C.d 1 c).1 (splitCube C.d 1 d).1]
  rw [QuarticProfileDegree.extra_fourth]
  funext x
  exact map_zero (splitCube C.r t).symm

def sideProfile (a : SideAction t) : Profile 1 t := a.offset ∘ sideWord.symm

theorem extended_action (C : BinaryChart U) (p : Pos C.d) (f : Profile C.d C.r) (a : SideAction t) :
    a.on (perm C p f) =
      perm (extended C t) ((splitCube C.d 1).symm (p,sideWord a.swap)) (join C f (sideProfile a)) := by
  apply Equiv.ext
  rintro ⟨u,s,z⟩
  let D := extended C t
  let P := (splitCube C.d 1).symm
  let L := (splitCube C.r t).symm
  let x := (C.coord u).1
  let y := (C.coord u).2
  apply D.coord.injective
  change (P ((C.coord ((perm C p f) u)).1,sideWord (s ^^ a.swap)),
      L ((C.coord ((perm C p f) u)).2,z+a.offset s)) =
    D.coord (D.coord.symm (P (x,sideWord s)+P (p,sideWord a.swap),
      L (y,z)+join C f (sideProfile a) (P (x,sideWord s))))
  rw [Equiv.apply_symm_apply,side_xor]
  have base : C.coord ((perm C p f) u) = (x+p,y+f x) := C.coord.apply_symm_apply _
  rw [base]
  have label : join C f (sideProfile a) (P (x,sideWord s)) = L (f x,a.offset s) := by
    unfold join
    rw [show splitCube C.d 1 (P (x,sideWord s)) = (x,sideWord s) from LinearEquiv.apply_symm_apply _ _]
    change L (f x,a.offset (sideWord.symm (sideWord s))) = _
    rw [Equiv.symm_apply_apply]
  rw [label,← P.map_add,← L.map_add]
  rfl

theorem product_bounds (C : BinaryChart U) (A : Subgroup (Equiv.Perm U))
    (G : Subgroup (Equiv.Perm (Vertex U t)))
    (base : ∀ f : A, ∃ p h, f.val = perm C p h ∧ QuarticChartCentral.Vanishes C 4 h)
    (actions : ∀ g : G, ∃ f : A, ∃ a : SideAction t, g.val = a.on f.val) :
    ∀ g : G, ∃ p h, g.val = perm (extended C t) p h ∧ QuarticChartCentral.Vanishes (extended C t) 4 h := by
  intro g
  obtain ⟨f,a,shape⟩ := actions g
  obtain ⟨p,h,representation,bound⟩ := base f
  refine ⟨(splitCube C.d 1).symm (p,sideWord a.swap),join C h (sideProfile a),?_,join_vanishes C h _ bound⟩
  rw [shape,representation,extended_action]

theorem extended_properties (C : BinaryChart U) (G : Subgroup (Equiv.Perm (Vertex U t)))
    (bounds : ∀ g : G, ∃ p h, g.val = perm (extended C t) p h ∧ QuarticChartCentral.Vanishes (extended C t) 4 h) :
    (∀ g ∈ G, InChart (extended C t) g) ∧ IsPGroup 2 G ∧ Subgroup.upperCentralSeries G 4 = ⊤ := by
  have charted (g : Equiv.Perm (Vertex U t)) (inside : g ∈ G) : InChart (extended C t) g := by
    obtain ⟨p,h,eq,_⟩ := bounds ⟨g,inside⟩
    apply (ChartActions.allowed_iff _ _).mp
    exact ⟨p,h,eq⟩
  exact ⟨charted,QuarticChartGroup.charted_two_group _ G charted,
    QuarticChartCentral.upper_from_profiles _ G 3 bounds⟩

end RSGPaper.QuarticUncoloredChart

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticEffectiveChart

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticColoredChart
open QuarticFiniteIndex
open QuarticPaletteGeometry
open ColorRemovalAction

theorem flatten_add (w : ℕ) (x y : (i : Factor) → Pos (width (fun _ => w) i)) :
    flatten w (x+y) = flatten w x+flatten w y := rfl

theorem chart_contains {d r : ℕ} (R : Rules (fun _ => d) (fun _ => r))
    (g : Equiv.Perm (Vertex (fun _ => d) (fun _ => r))) (keeps : g ∈ colored (palette R))
    (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤) (nonempty : ∀ j, (R.geometry j).Nonempty)
    (rows_span : ∀ j, Submodule.span Bit (QuarticLabelAction.comparisonForms R j) = ⊤) :
    InChart (chart d r) g := by
  obtain ⟨a,f,acts⟩ := action_shape R g keeps spans nonempty rows_span
  let profile : Pos (14*d+2) → Lab (14*r+2) :=
    fun p => flatten r (fun i => f i ((flatten d).symm p i))
  refine ⟨flatten d a,profile,?_⟩
  rintro ⟨x,y⟩
  change Pos (14*d+2) at x
  change Lab (14*r+2) at y
  have observations (i : Factor) :
      ((g ((flatten d).symm x,(flatten r).symm y)).1 i,
        (g ((flatten d).symm x,(flatten r).symm y)).2 i) =
      ((flatten d).symm x i+a i,(flatten r).symm y i+f i ((flatten d).symm x i)) := by
    have read := acts (assemble.symm ((flatten d).symm x,(flatten r).symm y)) i
    rw [coordinateAction,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply] at read
    exact read
  have first : (g ((flatten d).symm x,(flatten r).symm y)).1 = (flatten d).symm x+a :=
    funext fun i => congrArg Prod.fst (observations i)
  have second : (g ((flatten d).symm x,(flatten r).symm y)).2 =
      (flatten r).symm y+(fun i => f i ((flatten d).symm x i)) :=
    funext fun i => congrArg Prod.snd (observations i)
  change (flatten d (g ((flatten d).symm x,(flatten r).symm y)).1,
    flatten r (g ((flatten d).symm x,(flatten r).symm y)).2) = (x+flatten d a,y+profile x)
  rw [first,second,flatten_add,flatten_add,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end RSGPaper.QuarticEffectiveChart

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticVertexNumbers

open ChartNumericInput

variable {U : Type}

theorem mem_vertices (ch : BinaryChart U) (v : U) : v ∈ vertices ch :=
  List.mem_ofFn.mpr ⟨vertexIndex ch v,(vertexIndex ch).symm_apply_apply v⟩

end RSGPaper.QuarticVertexNumbers

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticEffectivePalette

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

section Index

variable {A : Type} [BEq A] [LawfulBEq A]

theorem locate_get (keys : List A) {x : A} (present : x ∈ keys) :
    (locate keys x).map keys.get = some x := by
  have small := List.idxOf_lt_length_of_mem present
  simp only [locate,dif_pos small,Option.map_some,List.get_eq_getElem,List.getElem_idxOf]

end Index

section Palette

variable [BEq (Key d)] [LawfulBEq (Key d)]

theorem index_recovers (verts : List (Vertex d r)) (raw : Vertex d r → Option (Key d))
    (w : Vertex d r) (present : w ∈ verts) : (index verts raw w).map (keys verts raw).get = raw w := by
  cases h : raw w with
  | none => simp [index,h]
  | some k =>
    have inside : k ∈ keys verts raw := List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨w,present,h⟩)
    simpa [index,h] using locate_get _ inside

theorem index_same (verts : List (Vertex d r)) (raw : Vertex d r → Option (Key d))
    (covers : ∀ w, w ∈ verts) (u v : Vertex d r) :
    index verts raw u = index verts raw v ↔ raw u = raw v := by
  constructor
  · intro eq
    have see := congrArg (Option.map (keys verts raw).get) eq
    rwa [index_recovers verts raw u (covers u),index_recovers verts raw v (covers v)] at see
  · intro eq
    simp only [index,eq]

theorem palette_same_colors (R : Rules d r) (verts : List (Vertex d r)) (covers : ∀ w, w ∈ verts)
    (raw : Vertex d r → Option (Key d)) (computed : raw = rawColor R) (loopless : raw 0 = none) :
    colored (paletteFrom verts raw loopless) = colored (palette R) := by
  ext g
  constructor <;> intro kept u v
  · apply (classify_color R _ _).mpr
    rw [← computed,← index_same verts raw covers]
    exact kept u v
  · apply (index_same verts raw covers _ _).mpr
    rw [computed,← classify_color R]
    exact kept u v

end Palette

end RSGPaper.QuarticEffectivePalette

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticEffectiveLinearForms

open QuarticGraphSteps
open QuarticEffectiveSteps
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles

variable {A : Type} [AddCommGroup A] [Module Bit A] {n : ℕ}

theorem fromCoefficients_all (coord : A ≃ₗ[Bit] Pos n) (f : A →ₗ[Bit] Bit) :
    ∃ coeff, fromCoefficients coord coeff = f := by
  let function := f.comp coord.symm.toLinearMap
  let coeff : Pos n := fun j => function (EIGLinearSystem.basis j)
  refine ⟨coeff,?_⟩
  ext x
  change CubicGauge.dotLinear coeff (coord x) = f x
  rw [CubicGauge.dotLinear_read,CubicGauge.dot]
  have expands := (EIGLinearSystem.apply_basis function (coord x)).symm
  rw [show function (coord x) = f x by
    change f (coord.symm (coord x)) = _
    rw [LinearEquiv.symm_apply_apply]] at expands
  exact expands

theorem mem_enumerate (coord : A ≃ₗ[Bit] Pos n) (f : A →ₗ[Bit] Bit) : f ∈ enumerate coord := by
  obtain ⟨coeff,read⟩ := fromCoefficients_all coord f
  exact List.mem_map.mpr ⟨coeff,mem_cubes _ _,read⟩

theorem mem_positionForms (side : ℕ) (f : Position side →ₗ[Bit] Bit) : f ∈ positionForms side :=
  mem_enumerate (layout side).position.symm f

theorem mem_dataForms (side : ℕ) (f : Data side →ₗ[Bit] Bit) : f ∈ dataForms side :=
  mem_enumerate (LinearEquiv.refl Bit (Data side)) f

end RSGPaper.QuarticEffectiveLinearForms

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticGuardEntries

open QuarticGraphSteps
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticEffectiveSteps
open QuarticEffectiveLinearForms
open ChartNumericInput

variable {side : ℕ}

theorem mem_selected {X Y : Type} {P : X → Prop} (items : List X) (test : X → Bool)
    (correct : ∀ x, test x = true ↔ P x) (emit : (x : X) → P x → Y)
    {x : X} (listed : x ∈ items) (holds : P x) : emit x holds ∈ selected items test correct emit := by
  apply List.mem_filterMap.mpr
  refine ⟨x,listed,?_⟩
  rw [dif_pos ((correct x).mpr holds)]

theorem equalNative_correct (x y : Position side) : equalNative x y = true ↔ x = y := by
  unfold equalNative
  rw [decide_eq_true_eq]
  exact ((vectorCode_injective _).comp (layout side).position.symm.injective).eq_iff

theorem rowsAt_exact {clauses : List (Clause side)} {channel : Channel} {copy : Bool}
    (source : List (Entry clauses channel copy))
    (complete : ∀ x r (req : Request clauses channel copy x r), entry req ∈ source)
    (x : Position side) (row : (Lab (labWidth side) →ₗ[Bit] Bit) × Bit) :
    row ∈ rowsAt source x ↔ ∃ native, Request clauses channel copy x native ∧ package native = row := by
  constructor
  · intro found
    obtain ⟨⟨p,⟨r,valid⟩⟩,present,equal⟩ := List.mem_map.mp found
    have location : x = p := (equalNative_correct _ _).mp (List.mem_filter.mp present).2
    subst p
    exact ⟨r,valid,equal⟩
  · rintro ⟨r,valid,equal⟩
    exact List.mem_map.mpr ⟨entry valid,List.mem_filter.mpr ⟨complete x r valid,
      (equalNative_correct _ _).mpr rfl⟩,equal⟩

theorem mem_dataIndices (side : ℕ) (x : DataIndex side) : x ∈ dataIndices side :=
  List.mem_map.mpr ⟨QuarticSliceCoefficients.index side x,List.mem_finRange _,Equiv.symm_apply_apply _ _⟩

theorem mem_pairs {X Y : Type} {as : List X} {bs : List Y} {a : X} {b : Y}
    (ha : a ∈ as) (hb : b ∈ bs) : (a,b) ∈ pairs as bs :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem hb⟩

end RSGPaper.QuarticGuardEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticGuardDataEntries

open QuarticGraphSteps
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticProjectedData
open QuarticGuardTable
open QuarticChannelLayout
open QuarticGuardEntries
open QuarticEffectiveSteps
open QuarticEffectiveLinearForms
open ChartNumericInput
open BooleanMonomials
open CubicGauge

variable {side : ℕ}
variable (clauses : List (Clause side)) (j : Channel) (copy : Bool)

theorem outside_complete (x : Position side) (zero : read side x = 0) (i : Fin (dataWidth side)) :
    entry (Request.outsideData (clauses := clauses) (channel := j) (copy := copy) x zero i) ∈ outside clauses j copy := by
  apply List.mem_flatMap.mpr
  refine ⟨⟨x,zero⟩,?_,List.mem_map_of_mem (List.mem_finRange i)⟩
  exact mem_selected _ _ _ _ (mem_nativePositions side x) zero

theorem within_complete (a b : Fin (dataWidth side)) (same : group side a = group side b) :
    entry (Request.withinGroup (clauses := clauses) (channel := j) (copy := copy) a b same) ∈ within clauses j copy :=
  mem_selected _ _ _ _ (mem_pairs (List.mem_finRange a) (List.mem_finRange b)) same

theorem mixed_complete (a b : Fin (dataWidth side)) (different : a ≠ b) :
    entry (Request.mixedData (clauses := clauses) (channel := j) (copy := copy) a b different) ∈ mixed clauses j copy :=
  mem_selected _ _ _ _ (mem_pairs (List.mem_finRange a) (List.mem_finRange b)) different

theorem fixed_complete (trace : TraceRecords side) (agrees : trace = tripleRecord)
    (a b c : DataIndex side) (special : ¬QuarticFreeEntries.IsReal a)
    (ab : dataGroup a ≠ dataGroup b) (ac : dataGroup a ≠ dataGroup c) (bc : dataGroup b ≠ dataGroup c) :
    entry (Request.fixedTriple (clauses := clauses) (channel := j) (copy := copy) a b c special ab ac bc) ∈
      fixed clauses j copy trace agrees := by
  subst trace
  exact mem_selected _ _ _ _ (mem_pairs (mem_dataIndices side a)
    (mem_pairs (mem_dataIndices side b) (mem_dataIndices side c))) (show acceptable (a,b,c) from ⟨special,ab,ac,bc⟩)

end RSGPaper.QuarticGuardDataEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticGuardQuadraticEntries

open QuarticGuardEntries
open QuarticGuardTable
open QuarticGraphSteps
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticEffectiveSteps
open QuarticEffectiveLinearForms
open QuarticEffectiveGuardTests
open QuarticFirstCorrection (uAxis vAxis wAxis)
open QuarticFirstGuardRows (Output unitDirections)

variable {side : ℕ}
variable (clauses : List (Clause side)) (j : Channel) (copy : Bool)

theorem mem_unitEntries (x : Axis side) : x ∈ unitEntries side := by
  obtain ⟨pos,ok⟩ := x
  rcases ok with (⟨i,rfl⟩ | ⟨i,rfl⟩) | w
  · apply List.mem_append_left; apply List.mem_append_left
    exact List.mem_map_of_mem (List.mem_finRange i)
  · apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_finRange i)
  · obtain rfl : pos = wAxis (firstWidth side) := w
    apply List.mem_append_right
    exact List.mem_cons_self

theorem mem_outputs {m : ℕ} (i : Output m) : i ∈ outputs m := by
  cases i with
  | u i => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)))
  | v i => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))
  | w => exact List.mem_append_right _ List.mem_cons_self

theorem firstScalar_complete (x : Position side) :
    entry (Request.firstScalar (clauses := clauses) (channel := j) (copy := copy) x) ∈ firstScalar clauses j copy :=
  List.mem_map_of_mem (mem_nativePositions side x)

theorem secondScalar_complete (second : Position side → Position side)
    (agrees : second = QuarticNativeSecond.profile (dataWidth side)) (x : Position side) :
    entry (Request.secondScalar (clauses := clauses) (channel := j) (copy := copy) x) ∈ secondScalar clauses j copy second agrees := by
  subst second
  exact List.mem_map_of_mem (mem_nativePositions side x)

theorem firstUnit_complete (x : Position side) (unit : x ∈ unitDirections (firstWidth side))
    (i : Output (firstWidth side)) (ann : ∀ y, QuarticFirstGuardRows.row (firstWidth side) i (QuarticFirstPolar.polar x y) = 0) :
    entry (Request.firstUnit (clauses := clauses) (channel := j) (copy := copy) x unit i ann) ∈ firstUnit clauses j copy :=
  mem_selected _ _ _ _ (mem_pairs (mem_unitEntries ⟨x,unit⟩) (mem_outputs i)) ann

theorem firstPair_complete (a b : Fin (firstWidth side)) (apart : a ≠ b) :
    entry (Request.firstPair (clauses := clauses) (channel := j) (copy := copy) a b apart) ∈ firstPair clauses j copy :=
  mem_selected _ _ _ _ (mem_pairs (List.mem_finRange a) (List.mem_finRange b)) apart

theorem secondUnit_complete (x : Position side) (unit : x ∈ unitDirections (firstWidth side))
    (ℓ : Position side →ₗ[Bit] Bit) (ann : secondSupport ℓ) :
    entry (Request.secondUnit (clauses := clauses) (channel := j) (copy := copy) x unit ℓ ann) ∈ secondUnit clauses j copy :=
  mem_selected _ _ _ _ (mem_pairs (mem_unitEntries ⟨x,unit⟩) (mem_positionForms side ℓ)) ann

end RSGPaper.QuarticGuardQuadraticEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticGuardClauseEntries

open QuarticGuardEntries
open QuarticGuardTable
open QuarticGraphSteps
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticEffectiveLinearForms
open QuarticEffectiveGuardTests
open QuarticCanonicalProfiles

variable {side : ℕ}
variable (clauses : List (Clause side)) (j : Channel) (copy : Bool)

attribute [local irreducible] QuarticAuxJoint.model QuarticAuxJoint.row

theorem quadratic_complete (direction : Direction side) (dir_agrees : direction = a)
    (couple : SecondCoupler side) (row_agrees : couple = QuarticSecondJoint.row)
    (c : Clause side) (present : c ∈ clauses) (first : copy = false) (ℓ : Position side →ₗ[Bit] Bit) :
    entry (Request.secondClause (clauses := clauses) (channel := j) (copy := copy) c present first ℓ) ∈
      quadratic clauses j copy direction dir_agrees couple row_agrees := by
  subst direction
  subst couple
  unfold quadratic
  rw [dif_pos first]
  exact List.mem_flatMap.mpr ⟨⟨c,present⟩,List.mem_attach _ _,List.mem_map_of_mem (mem_positionForms side ℓ)⟩

set_option maxHeartbeats 6500000 in
theorem auxiliary_complete (direction : Direction side) (dir_agrees : direction = a)
    (tensor : Tensor side) (tensor_agrees : tensor = QuarticDataTensor.tensor (QuarticAuxJoint.model side))
    (couple : AuxiliaryCoupler side) (row_agrees : couple = QuarticAuxJoint.row)
    (c : Clause side) (present : c ∈ clauses) (first : copy = false)
    (slot : Slot side) (sign : Bool) (active : c j = some (slot,sign))
    (ℓ : Data side →ₗ[Bit] Bit) (ann : QuarticAuxJoint.Ann (literal slot sign) ℓ) :
    entry (Request.auxiliaryClause (clauses := clauses) (channel := j) (copy := copy)
        c present first slot sign active ℓ ann) ∈ auxiliary clauses j copy direction dir_agrees tensor tensor_agrees couple row_agrees := by
  subst direction
  subst couple
  unfold auxiliary
  rw [dif_pos first]
  refine List.mem_flatMap.mpr ⟨⟨c,present⟩,List.mem_attach _ _,?_⟩
  simp only [auxiliaryAt]
  split
  · rename_i absent
    rw [active] at absent
    contradiction
  · rename_i s b eq
    have same : (s,b) = (slot,sign) := Option.some.inj (eq.symm.trans active)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact mem_selected _ _ _ _ (mem_dataForms side ℓ) ann

end RSGPaper.QuarticGuardClauseEntries

end

section

set_option autoImplicit false

noncomputable section

namespace RSGPaper.QuarticGuardReindex

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {d r : Channel → ℕ}

theorem rows_agree (R : Rules d r) (guard : GuardRows d r)
    (same : ∀ j copy a row, row ∈ guard j copy a ↔ row ∈ R.guardRows j copy a)
    (s : Step d) (x y : Labels r) :
    rows (replaceGuards R guard) s x = rows (replaceGuards R guard) s y ↔ rows R s x = rows R s y := by
  cases s with
  | primary | binary | clause | comparison => rfl
  | guard j copy a =>
    unfold rows replaceGuards
    rw [List.map_inj_left,List.map_inj_left]
    exact forall_congr' fun x => imp_congr (same j copy a x) Iff.rfl

private theorem preserve_raw_equality (A B : Rules d r)
    (fits : ∀ w s, Matches A w s ↔ Matches B w s)
    (equal_rows : ∀ s x y, rows A s x = rows A s y → rows B s x = rows B s y)
    (u v : Vertex d r) (eq : rawColor A u = rawColor A v) : rawColor B u = rawColor B v := by
  classical
  by_cases exists_step : ∃ s, Matches A u s
  · obtain ⟨s,holds⟩ := exists_step
    have other := same_step A u v s holds eq
    have positionEqual : u.1 = v.1 := holds.2.1.symm.trans other.2.1
    have rowEqual := equal_rows s u.2 v.2 (same_rows A u v s holds eq)
    rw [raw_at B u s ((fits u s).mp holds),raw_at B v s ((fits v s).mp other),positionEqual,rowEqual]
  · have noneA : rawColor A u = none := Classical.not_not.mp (fun h => exists_step ((raw_exists A u).mp h))
    have none_at (w : Vertex d r) (empty : rawColor A w = none) : rawColor B w = none := by
      apply Classical.not_not.mp
      intro someB
      obtain ⟨s,step⟩ := (raw_exists B w).mp someB
      exact ((raw_exists A w).mpr ⟨s,(fits w s).mpr step⟩) empty
    rw [none_at u noneA,none_at v (eq.symm.trans noneA)]

theorem same_raw_classes (R : Rules d r) (guard : GuardRows d r)
    (same : ∀ j copy a row, row ∈ guard j copy a ↔ row ∈ R.guardRows j copy a)
    (u v : Vertex d r) :
    rawColor (replaceGuards R guard) u = rawColor (replaceGuards R guard) v ↔ rawColor R u = rawColor R v :=
  ⟨preserve_raw_equality (replaceGuards R guard) R (fun _ _ => Iff.rfl)
      (fun s x y => (rows_agree R guard same s x y).mp) u v,
    preserve_raw_equality R (replaceGuards R guard) (fun _ _ => Iff.rfl)
      (fun s x y => (rows_agree R guard same s x y).mpr) u v⟩

theorem same_colored (R : Rules d r) (guard : GuardRows d r)
    (same : ∀ j copy a row, row ∈ guard j copy a ↔ row ∈ R.guardRows j copy a) :
    colored (palette (replaceGuards R guard)) = colored (palette R) := by
  ext g
  constructor <;> intro h u v
  · exact (classify_color R _ _).mpr ((same_raw_classes R guard same _ _).mp
      ((classify_color (replaceGuards R guard) _ _).mp (h u v)))
  · exact (classify_color (replaceGuards R guard) _ _).mpr ((same_raw_classes R guard same _ _).mpr
      ((classify_color R _ _).mp (h u v)))

end RSGPaper.QuarticGuardReindex

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.QuarticEffectiveGuards

open QuarticGuardEntries
open QuarticGuardTable
open QuarticGraphSteps
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticEffectiveSteps
open QuarticGuardClauseEntries
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem complete (ops : Operations side) (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (x : Position side) (r : NativeRow side) (req : Request clauses j copy x r) :
    entry req ∈ entries ops clauses j copy := by
  cases req with
  | firstScalar x =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardQuadraticEntries.firstScalar_complete _ _ _ x⟩
  | secondScalar x =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardQuadraticEntries.secondScalar_complete _ _ _
      ops.second ops.second_correct x⟩
  | firstUnit x unit i ann =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardQuadraticEntries.firstUnit_complete _ _ _ x unit i ann⟩
  | firstPair i k apart =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardQuadraticEntries.firstPair_complete _ _ _ i k apart⟩
  | secondUnit x unit ℓ ann =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardQuadraticEntries.secondUnit_complete _ _ _ x unit ℓ ann⟩
  | outsideData x zero i =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardDataEntries.outside_complete _ _ _ x zero i⟩
  | withinGroup i k eq =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardDataEntries.within_complete _ _ _ i k eq⟩
  | mixedData i k apart =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardDataEntries.mixed_complete _ _ _ i k apart⟩
  | fixedTriple i k l special ik il kl =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],QuarticGuardDataEntries.fixed_complete _ _ _ _
      ops.traces_correct i k l special ik il kl⟩
  | secondClause c has first ℓ =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],quadratic_complete _ _ _ _
      ops.direction_correct _ ops.secondCouple_correct c has first ℓ⟩
  | auxiliaryClause c has first slot sign active ℓ ann =>
    exact List.mem_flatten.mpr ⟨_,by simp [sections],auxiliary_complete _ _ _ _
      ops.direction_correct _ ops.tensor_correct _ ops.auxiliaryCouple_correct c has first slot sign active ℓ ann⟩

theorem same_rows (ops : Operations side) (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (p : Pos (posWidth side)) (row : (Lab (labWidth side) →ₗ[Bit] Bit) × Bit) :
    row ∈ guardRows ops clauses j copy p ↔ row ∈ QuarticGuardTable.guardRows clauses j copy p :=
  (rowsAt_exact _ (complete ops clauses j copy) _ row).trans (listed clauses j copy p row).symm

end RSGPaper.QuarticEffectiveGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticCompiledPalette

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticEffectiveGuards
open QuarticEffectiveSteps
open QuarticGuardTable
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticVertexNumbers
open QuarticEffectivePalette
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

theorem vertexList_all (side : ℕ) (w : VertexAt side) : w ∈ vertexList side := mem_vertices _ w

theorem group_correct (ops : Operations side) (clauses : List (Clause side)) :
    colored (palette ops clauses) = colored (QuarticPalette.palette (QuarticGuardTable.rules clauses)) := by
  calc
    _ = colored (QuarticPalette.palette (rules ops clauses)) :=
      palette_same_colors _ _ (vertexList_all side) _ (raw_correct ops clauses) _
    _ = _ := by rw [rules_correct,QuarticGuardReindex.same_colored _ _ (same_rows ops clauses)]

end RSGPaper.QuarticCompiledPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticSufficiency

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticCanonicalWitness
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticRootAction
open QuarticCanonicalResidual
open QuarticStepUniqueness (compares_marker guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms
open ColorRemovalWitnesses

variable {side : ℕ}

abbrev VertexAt (side : ℕ) := Vertex (fun _ => posWidth side) (fun _ => labWidth side)

end RSGPaper.QuarticSufficiency

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticGraphReduction

open RSGRecognition
open QuarticGuardTable
open QuarticSufficiency
open QuarticCanonicalWitness
open QuarticGraphSize
open QuarticCanonicalProfiles
open QuarticGraphColors
open QuarticGraphSteps (binaryGeometry)
open QuarticUncoloredChart
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

def baseChart (side : ℕ) : BinaryChart (VertexAt side) :=
  QuarticColoredChart.chart (fun _ => posWidth side) (fun _ => labWidth side)

end RSGPaper.QuarticGraphReduction

end

section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

namespace RSGPaper.QuarticEffectiveGraph

open RSGRecognition
open QuarticGuardTable
open QuarticGraphReduction
open QuarticGraphSize
open QuarticCanonicalProfiles
open QuarticGraphSteps
open QuarticChannelLayout
open QuarticUncoloredChart
open QuarticCompiledPalette (VertexAt)
open ColorRemovalAction
open ColorRemovalAutomorphisms
open ColorRemovalGraph

variable {side : ℕ}

attribute [local irreducible] operations QuarticCompiledPalette.raw

theorem group_correct (clauses : List (Clause side)) : colored (palette clauses) = colored (basePalette clauses) :=
  QuarticCompiledPalette.group_correct _ _

theorem structure_of_graph_proved (fuel : Word) (clauses : List (Clause side))
    (width : fuel.length = 2^labelDimension side) (positive : 0 < side)
    (active : QuarticCanonicalWitness.NonemptyClauses clauses) :
    let G := graph fuel clauses
    G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
      IsPGroup 2 (GraphAut G) ∧ Subgroup.upperCentralSeries (GraphAut G) 4 = ⊤ ∧
      HasSystem G .vertex ∧ HasSystem G .edge ∧ (∀ g ∈ GraphAut G, InChart (chart side) g) ∧
      (IsRSG G ↔ ∃ w, QuarticSufficiency.Satisfies clauses w) := by
  let G := graph fuel clauses
  let R := QuarticGuardTable.rules clauses
  obtain ⟨connected,bip,prime,⟨action,reads⟩,trans,systems⟩ := shape fuel clauses width
  have actions (g : GraphAut G) :
      ∃ p : colored (basePalette clauses), ∃ a : ColorRemovalGroup.SideAction (labelDimension side), g.val = a.on p.val := by
    let pre := action.symm g
    have member : pre.1.val ∈ colored (basePalette clauses) := by rw [← group_correct]; exact pre.1.property
    refine ⟨⟨pre.1.val,member⟩,pre.2,?_⟩
    exact (congrArg Subtype.val (action.apply_symm_apply g)).symm.trans (reads pre)
  have bounds := product_bounds (baseChart side) (colored (basePalette clauses)) (GraphAut G)
    (QuarticChartDegree.colored_bounds clauses) actions
  obtain ⟨_,two,nil⟩ := extended_properties (baseChart side) (GraphAut G) bounds
  have edges := (systems .edge).mpr
    (QuarticSeparateSystems.edge_system (QuarticPalette.classify R) (QuarticPalette.classify_zero R))
  have vertices : HasSystem G .vertex := by
    obtain ⟨_,_,chartBase⟩ := QuarticPrimaryLayout.graph_properties (fun _ => layout side)
      (fun _ => geometric_width side) (clauseSet clauses) (clause_high clauses) (guardRows clauses)
    obtain ⟨s,_,keeps,valid⟩ := QuarticCanonicalWitness.vertex_witness clauses active (fun _ _ => 0)
    exact (systems .vertex).mpr
      (QuarticSeparateSystems.vertex_system (QuarticPalette.classify R) (QuarticPalette.classify_zero R)
        (baseChart side) chartBase s keeps valid)
  refine ⟨connected,trans,bip,prime,two,nil,vertices,edges,?_,(systems .full).trans (full_iff clauses positive)⟩
  intro g inside
  obtain ⟨p,a,eq⟩ := actions ⟨g,inside⟩
  have charted := QuarticEffectiveChart.chart_contains R p.val p.property
    (fun _ => QuarticPrimaryLayout.geometry_spans (layout side) (geometric_width side))
    (fun _ => QuarticPrimaryLayout.geometry_nonempty (layout side) (geometric_width side))
    (fun _ => QuarticPrimaryLayout.rows_span (layout side))
  obtain ⟨shift,profile,observed⟩ := charted
  let C := QuarticEffectiveChart.chart (posWidth side) (labWidth side)
  have represented : p.val = ChartTransporters.perm C shift profile := by
    apply Equiv.ext
    intro u
    apply C.coord.injective
    have read := observed (C.coord u)
    rw [Equiv.symm_apply_apply] at read
    exact read.trans (C.coord.apply_symm_apply _).symm
  change g = a.on p.val at eq
  rw [eq,represented,extended_action C]
  apply (ChartTransporters.inChart_iff (chart side) _).mpr
  exact ⟨_,_,rfl⟩

end RSGPaper.QuarticEffectiveGraph

end

theorem solution :
∀ {side : ℕ} (fuel : RSGRecognition.Word) (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  List.length fuel = 2 ^ RSGPaper.QuarticGraphReduction.labelDimension side →
    0 < side →
      RSGPaper.QuarticCanonicalWitness.NonemptyClauses clauses →
        have G := RSGPaper.QuarticEffectiveGraph.graph fuel clauses;
        G.Connected ∧
          RSGPaper.IsVertexTransitive G ∧
            G.IsBipartite ∧
              RSGPaper.NoNontrivialModule G ∧
                IsPGroup 2 ↥(RSGRecognition.GraphAut G) ∧
                  Subgroup.upperCentralSeries (↥(RSGRecognition.GraphAut G)) 4 = ⊤ ∧
                    RSGPaper.HasSystem G RSGPaper.IndexKind.vertex ∧
                      RSGPaper.HasSystem G RSGPaper.IndexKind.edge ∧
                        (∀ g ∈ RSGRecognition.GraphAut G,
                            RSGPaper.InChart (RSGPaper.QuarticEffectiveGraph.chart side) g) ∧
                          (RSGRecognition.IsRSG G ↔
                            ∃ (w :
                              RSGPaper.QuarticGraphSteps.Channel →
                                RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
                              RSGPaper.QuarticSufficiency.Satisfies clauses w) := by
  exact RSGPaper.QuarticEffectiveGraph.structure_of_graph_proved
#print axioms solution
