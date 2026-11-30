-- Prove2me | solution 1 for RSGPaper.QuarticGeneratorEmit.colored_generate
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:19:10.356561+00:00
-- url     : https://prove2.me/submissions/25094cba-29ef-4c02-b930-156069657ceb

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_6a.hex_1a.Thm_RSGPaper_QuarticGenerators_generates_colored
import Mathlib
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSolve

def dot : Word → Word → Bool
  | b :: more, a :: rest => (b && a) ^^ dot more rest
  | _, _ => false

theorem dot_cons (row : Word) (a : Bool) (rest : Word) :
    dot row (a :: rest) = ((row.head?.getD false && a) ^^ dot row.tail rest) := by
  cases row <;> rfl

theorem dot_empty (row : Word) : dot row [] = false := by cases row <;> rfl

theorem dot_addRows (row pivot values : Word) :
    dot (addRows row pivot) values = (dot row values ^^ dot pivot values) := by
  induction values generalizing row pivot with
  | nil => simp [dot_empty]
  | cons v values ih =>
    cases row with
    | nil => simp [addRows, dot]
    | cons a row =>
      cases pivot with
      | nil => simp [addRows, dot]
      | cons b pivot =>
        simp only [dot, addRows, ih]
        have law : ∀ a b v d e : Bool,
            (((a ^^ b) && v) ^^ (d ^^ e)) = (((a && v) ^^ d) ^^ ((b && v) ^^ e)) := by decide
        exact law a b v _ _

def Holds (rows : List Row) (values : Word) : Prop := ∀ r ∈ rows, dot r.1 values = r.2

theorem eliminate_drop (r : Row) (a : Bool) (rest : Word) (no : first r = false) :
    dot r.1 (a :: rest) = r.2 ↔ dot (dropFirst r).1 rest = (dropFirst r).2 := by
  rw [dot_cons]
  change ((first r && a) ^^ dot r.1.tail rest) = r.2 ↔ dot r.1.tail rest = r.2
  simp [no]

theorem pivot_test (pivot : Row) (rest : Word) (yes : first pivot = true) :
    dot pivot.1 ((pivot.2 ^^ dot pivot.1.tail rest) :: rest) = pivot.2 := by
  rw [dot_cons]
  change ((first pivot && (pivot.2 ^^ dot pivot.1.tail rest)) ^^ dot pivot.1.tail rest) = pivot.2
  simp [yes]

theorem eliminateWith_correct (pivot r : Row) (a : Bool) (rest : Word)
    (yes : first pivot = true) (ok : dot pivot.1 (a :: rest) = pivot.2) :
    dot r.1 (a :: rest) = r.2 ↔ dot (eliminateWith pivot r).1 rest = (eliminateWith pivot r).2 := by
  rw [dot_cons] at ok
  change ((first pivot && a) ^^ dot pivot.1.tail rest) = pivot.2 at ok
  rw [yes, Bool.true_and] at ok
  by_cases rFirst : first r = true
  · rw [eliminateWith, if_pos rFirst, dot_addRows, dot_cons]
    change ((first r && a) ^^ dot r.1.tail rest) = r.2 ↔
      (dot r.1.tail rest ^^ dot pivot.1.tail rest) = (r.2 ^^ pivot.2)
    rw [rFirst, Bool.true_and, ← ok]
    have law : ∀ a b c d : Bool, (a ^^ b) = c ↔ (b ^^ d) = (c ^^ (a ^^ d)) := by decide
    exact law _ _ _ _
  · have off : first r = false := Bool.eq_false_iff.mpr rFirst
    rw [eliminateWith, if_neg rFirst, eliminate_drop r a rest off]

theorem can_eliminate (rows : List Row) (values : Word) :
    Holds (eliminate rows) values ↔ ∃ a : Bool, Holds rows (a :: values) := by
  unfold eliminate
  cases h : rows.find? first with
  | none =>
    have noHit (r : Row) (mem : r ∈ rows) : first r = false := Bool.eq_false_iff.mpr ((List.find?_eq_none.mp h) r mem)
    constructor
    · intro kept
      refine ⟨false, ?_⟩
      intro r mem
      exact (eliminate_drop r false values (noHit r mem)).mpr (kept _ (List.mem_map_of_mem mem))
    · rintro ⟨a, all⟩ r mem
      obtain ⟨s, inside, rfl⟩ := List.mem_map.mp mem
      exact (eliminate_drop s a values (noHit s inside)).mp (all s inside)
  | some pivot =>
    have yes : first pivot = true := List.find?_some h
    have inside : pivot ∈ rows := List.mem_of_find?_eq_some h
    constructor
    · intro kept
      let a := pivot.2 ^^ dot pivot.1.tail values
      refine ⟨a, ?_⟩
      intro r mem
      exact (eliminateWith_correct pivot r a values yes (pivot_test pivot values yes)).mpr
        (kept _ (List.mem_map_of_mem mem))
    · rintro ⟨a, all⟩ r mem
      obtain ⟨s, member, rfl⟩ := List.mem_map.mp mem
      exact (eliminateWith_correct pivot s a values yes (all pivot inside)).mp (all s member)

/-- Column elimination preserves satisfiability and needs only one pass per variable. -/
theorem run_correct (n : ℕ) (rows : List Row) :
    run n rows = true ↔ ∃ values : Word, values.length = n ∧ Holds rows values := by
  induction n generalizing rows with
  | zero =>
    rw [run, List.all_eq_true]
    have law : ∀ b : Bool, (!b) = true ↔ false = b := by decide
    constructor
    · intro all
      refine ⟨[], rfl, ?_⟩
      intro r mem
      rw [dot_empty]
      exact (law r.2).mp (all r mem)
    · rintro ⟨values, count, all⟩ r mem
      have empty : values = [] := List.length_eq_zero_iff.mp count
      have here := all r mem
      rw [empty, dot_empty] at here
      exact (law r.2).mpr here
  | succ n ih =>
    rw [run, ih]
    constructor
    · rintro ⟨values, count, kept⟩
      obtain ⟨a, all⟩ := (can_eliminate rows values).mp kept
      exact ⟨a :: values, by simp [count], all⟩
    · rintro ⟨values, count, kept⟩
      cases values with
      | nil => simp at count
      | cons a values =>
        exact ⟨values, Nat.succ.inj count, (can_eliminate rows values).mpr ⟨a, kept⟩⟩

end RSGPaper.EIGLinearSolve

end

section

set_option autoImplicit false

namespace RSGPaper.EIGSiteChecks

open EIGAmbientLabel

@[simp] theorem toBool_fromBool (b : Bool) : toBool (fromBool b) = b := by revert b; decide
@[simp] theorem fromBool_toBool (b : Bit) : fromBool (toBool b) = b := by revert b; decide
@[simp] theorem toBool_zero : toBool 0 = false := rfl
@[simp] theorem toBool_one : toBool 1 = true := rfl

theorem toBool_injective : Function.Injective toBool :=
  fun _ _ eq => (fromBool_toBool _).symm.trans ((congrArg fromBool eq).trans (fromBool_toBool _))

theorem toBool_and (a b : Bit) : toBool (a * b) = (toBool a && toBool b) := by revert a b; decide

end RSGPaper.EIGSiteChecks

end

section

set_option autoImplicit false

namespace RSGPaper.EIGLinearSystem

open EIGAmbientLabel
open EIGLinearSolve
open EIGSiteChecks
open scoped BigOperators

theorem toBool_add (a b : Bit) : toBool (a + b) = (toBool a ^^ toBool b) := by revert a b; decide

theorem dot_ofFn {n : ℕ} (a b : Bits n) :
    dot (List.ofFn (fun i => toBool (a i))) (List.ofFn (fun i => toBool (b i))) =
      toBool (∑ i : Fin n, a i * b i) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dot, Fin.sum_univ_succ, toBool_add, toBool_and]
    rw [ih (fun i => a i.succ) (fun i => b i.succ)]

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

def pack {n : ℕ} (a : Bits n) : Word := List.ofFn fun i => toBool (a i)

theorem eval_row {n : ℕ} (e : Equation n) (a : Bits n) :
    dot (row e).1 (pack a) = (row e).2 ↔ e.1 a = e.2 := by
  change dot (List.ofFn _) (List.ofFn _) = toBool e.2 ↔ _
  rw [dot_ofFn, ← apply_basis]
  exact toBool_injective.eq_iff

theorem pack_exists {n : ℕ} (a : Word) (length : a.length = n) : ∃ x : Bits n, pack x = a := by
  subst n
  refine ⟨fun i => fromBool (a.get i), ?_⟩
  simp [pack]

def solve {n : ℕ} (es : List (Equation n)) : Bool := run n (es.map row)

theorem solve_correct {n : ℕ} (es : List (Equation n)) :
    solve es = true ↔ ∃ x : Bits n, ∀ e ∈ es, e.1 x = e.2 := by
  rw [solve, run_correct]
  constructor
  · rintro ⟨a, length, accepts⟩
    obtain ⟨x, rfl⟩ := pack_exists a length
    exact ⟨x, fun e mem => (eval_row e x).mp (accepts _ (List.mem_map_of_mem mem))⟩
  · rintro ⟨x, accepts⟩
    refine ⟨pack x, List.length_ofFn, ?_⟩
    intro r mem
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
    exact (eval_row e x).mpr (accepts e inside)

end RSGPaper.EIGLinearSystem

end

section

set_option autoImplicit false

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime
open RSGPaper.VIGSATParser (bits_poly)

theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp

end RSGPaper.EIGNumericRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.AffineSolver

open EIGAmbientLabel
open EIGLinearSystem
open EIGSiteChecks (toBool)
open OAI.MetricKMedian.Binary.Automatic

theorem unit_correct (fuel : Word) (i : Fin fuel.length) : unit fuel i.val = pack (basis i) := by
  apply List.ext_getElem
  · simp [unit, pack]
  · intro j left right
    have inside : j < fuel.length := by simpa [unit] using left
    let k : Fin fuel.length := ⟨j, inside⟩
    have yes : k = i ↔ j = i.val := Fin.ext_iff
    simp only [unit, List.getElem_map, List.getElem_range, pack, List.getElem_ofFn]
    change decide (j = i.val) = toBool (basis i k)
    by_cases eq : k = i
    · simp [basis, eq, yes.mp eq]
    · have different : j ≠ i.val := fun h => eq (yes.mpr h)
      simp [basis, Pi.single_eq_of_ne eq, different]

end RSGPaper.AffineSolver

end

section

set_option autoImplicit false

namespace RSGPaper.MatrixBits

open EIGAmbientLabel
open EIGSiteChecks
open EIGLinearSystem
open EIGRawCoefficients (xorSum)
open OAI.MetricKMedian.Binary.Automatic

theorem ofFn_map_range {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  rw [← EIGNumericRuntime.finRange_vals, List.map_map, List.finRange, List.map_ofFn]
  rfl

end RSGPaper.MatrixBits

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticEffectiveSteps

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticGuardTable
open QuarticCanonicalProfiles
open QuarticVertexNumbers
open ChartNumericInput
open QuarticEffectiveChart

theorem mem_positions (d : ℕ) (p : Positions (fun _ => d)) : p ∈ positions d :=
  List.mem_map.mpr ⟨flatten d p,mem_cubes _ _,(flatten d).symm_apply_apply p⟩

variable {side : ℕ}

variable {d r : ℕ}

end RSGPaper.QuarticEffectiveSteps

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticProfileMatrix

open QuarticGraphSteps
open QuarticGraphColors
open QuarticProfileKernel
open QuarticRootAction
open EIGLinearSystem
open QuarticFiniteIndex
open QuarticVertexNumbers

variable {d r : Channel → ℕ} {n : ℕ}

theorem equations_correct (E : Address d r ≃ Fin n) (R : Rules d r) (steps : List (Step d))
    (points : List (Positions d)) (step_complete : ∀ s, s ∈ steps ↔ Valid R s)
    (point_complete : ∀ p, p ∈ points) (x : Fin n → Bit) :
    x ∈ (kernel R).map (table E).toLinearMap ↔ ∀ e ∈ equations E R steps points, e.1 x = e.2 := by
  have transports : x ∈ (kernel R).map (table E).toLinearMap ↔ (table E).symm x ∈ kernel R := by
    constructor
    · rintro ⟨w,inside,hw⟩
      have same : (table E).symm x = w := by rw [← hw]; exact LinearEquiv.symm_apply_apply _ _
      rwa [same]
    · intro inside
      exact ⟨_,inside,LinearEquiv.apply_symm_apply _ _⟩
  rw [transports]
  constructor
  · intro member e appears
    obtain ⟨s,found,tail⟩ := List.mem_flatMap.mp appears
    obtain ⟨p,_,row_mem⟩ := List.mem_flatMap.mp tail
    obtain ⟨row,good,rfl⟩ := List.mem_map.mp row_mem
    exact member s ((step_complete s).mp found) p row good
  · intro all s valid p ℓ listed
    have present : equation E R s p ℓ ∈ equations E R steps points :=
      List.mem_flatMap.mpr ⟨s,(step_complete s).mpr valid,List.mem_flatMap.mpr
        ⟨p,point_complete p,List.mem_map_of_mem listed⟩⟩
    exact all _ present

end RSGPaper.QuarticProfileMatrix

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticKernelSearch

open EIGAmbientLabel

variable {n : ℕ}

abbrev Restriction (n : ℕ) := List (Fin n × Bit)

def fits (x : Bits n) (fixed : Restriction n) : Prop := ∀ p ∈ fixed, x p.1 = p.2

def feasible (K : Submodule Bit (Bits n)) (fixed : Restriction n) : Prop :=
  ∃ x ∈ K, fits x fixed

def complete (query : Restriction n → Bool) : List (Fin n) → Restriction n → Restriction n
  | [], fixed => fixed
  | i::tail, fixed =>
    let value : Bit := if query ((i,0)::fixed) then 0 else 1
    complete query tail ((i,value)::fixed)

theorem complete_extends (query : Restriction n → Bool) (pending : List (Fin n)) (fixed : Restriction n) :
    ∀ p ∈ fixed, p ∈ complete query pending fixed := by
  induction pending generalizing fixed with
  | nil => exact fun _ mem => mem
  | cons i tail ih =>
    intro p mem
    exact ih _ p (List.mem_cons_of_mem _ mem)

theorem complete_total (query : Restriction n → Bool) (pending : List (Fin n)) (fixed : Restriction n)
    (i : Fin n) (inside : i ∈ pending) : ∃ b, (i,b) ∈ complete query pending fixed := by
  induction pending generalizing fixed with
  | nil => simp at inside
  | cons j tail ih =>
    let b : Bit := if query ((j,0)::fixed) then 0 else 1
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨b,complete_extends query tail _ _ List.mem_cons_self⟩
    · exact ih ((j,b)::fixed) later

theorem complete_feasible (K : Submodule Bit (Bits n)) (query : Restriction n → Bool)
    (correct : ∀ fixed, query fixed = true ↔ feasible K fixed)
    (pending : List (Fin n)) (fixed : Restriction n) (starts : feasible K fixed) :
    feasible K (complete query pending fixed) := by
  induction pending generalizing fixed with
  | nil => exact starts
  | cons i tail ih =>
    cases yes : query ((i,0)::fixed) with
    | true => simpa only [complete,yes,if_true] using ih _ ((correct _).mp yes)
    | false =>
      obtain ⟨x,inK,sat⟩ := starts
      have xi : x i ≠ 0 := by
        intro eq
        have would : feasible K ((i,0)::fixed) := by
          refine ⟨x,inK,fun p mem => ?_⟩
          rcases List.mem_cons.mp mem with rfl | old
          · exact eq
          · exact sat p old
        have bad := (correct _).mpr would
        rw [yes] at bad
        contradiction
      have binary : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
      have valid : feasible K ((i,1)::fixed) := by
        refine ⟨x,inK,fun p mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | old
        · exact (binary _).resolve_left xi
        · exact sat p old
      simpa only [complete,yes,Bool.false_eq_true,if_false] using ih _ valid

def read (fixed : Restriction n) (i : Fin n) : Bit :=
  ((fixed.find? fun p => decide (p.1 = i)).map Prod.snd).getD 0

theorem read_eq (fixed : Restriction n) (x : Bits n) (valid : fits x fixed) (i : Fin n)
    (listed : ∃ b, (i,b) ∈ fixed) : read fixed i = x i := by
  unfold read
  cases seen : fixed.find? (fun p => decide (p.1 = i)) with
  | none =>
    obtain ⟨b,mem⟩ := listed
    exact ((List.find?_eq_none.mp seen (i,b) mem) (decide_eq_true rfl)).elim
  | some p =>
    have tested := List.find?_some (p := fun q : Fin n × Bit => decide (q.1 = i)) seen
    have equal : p.1 = i := of_decide_eq_true tested
    have ok := valid p (List.mem_of_find?_eq_some seen)
    simpa [equal] using ok.symm

def pivotRestrictions (i : Fin n) : Restriction n :=
  (i,1)::(((List.finRange n).filter fun j => decide (j < i)).map fun j => (j,0))

theorem fits_prefix (x : Bits n) (i : Fin n) :
    fits x (pivotRestrictions i) ↔ x i = 1 ∧ ∀ j : Fin n, j < i → x j = 0 := by
  constructor
  · intro h
    refine ⟨h _ List.mem_cons_self,fun j small => ?_⟩
    exact h (j,0) (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨List.mem_finRange _,decide_eq_true small⟩)))
  · rintro ⟨one,zeros⟩ p mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact one
    · obtain ⟨j,h,rfl⟩ := List.mem_map.mp tail
      exact zeros j (of_decide_eq_true (List.mem_filter.mp h).2)

def candidate (query : Restriction n → Bool) (i : Fin n) : Bits n :=
  read (complete query (List.finRange n) (pivotRestrictions i))

theorem candidate_correct (K : Submodule Bit (Bits n)) (query : Restriction n → Bool)
    (correct : ∀ fixed, query fixed = true ↔ feasible K fixed) (i : Fin n)
    (yes : query (pivotRestrictions i) = true) : candidate query i ∈ K ∧ fits (candidate query i) (pivotRestrictions i) := by
  let r := complete query (List.finRange n) (pivotRestrictions i)
  obtain ⟨x,inK,valid⟩ := complete_feasible K query correct _ _ ((correct _).mp yes)
  have equals : candidate query i = x := by
    funext j
    exact read_eq r x valid j (complete_total query _ _ j (List.mem_finRange j))
  rw [equals]
  exact ⟨inK,fun p mem => valid p (complete_extends query _ _ p mem)⟩

def generators (query : Restriction n → Bool) : List (Bits n) :=
  ((List.finRange n).filter fun i => query (pivotRestrictions i)).map (candidate query)

theorem generate (K : Submodule Bit (Bits n)) (query : Restriction n → Bool)
    (correct : ∀ fixed, query fixed = true ↔ feasible K fixed) :
    Submodule.span Bit {x | x ∈ generators query} = K := by
  let H := Submodule.span Bit {x | x ∈ generators query}
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x present
    obtain ⟨i,found,rfl⟩ := List.mem_map.mp present
    exact (candidate_correct K query correct i (List.mem_filter.mp found).2).1
  · have reduce (k : ℕ) : k ≤ n → ∀ x ∈ K, (∀ i : Fin n, i.val < n-k → x i = 0) → x ∈ H := by
      induction k with
      | zero =>
        intro _ x _ h
        have eq : x = 0 := funext fun i => h i (by simpa using i.isLt)
        rw [eq]
        exact H.zero_mem
      | succ k ih =>
        intro size x inK lower
        let i : Fin n := ⟨n-(k+1),by omega⟩
        have next : ∀ j : Fin n, j.val < n-k → j.val < n-(k+1) ∨ j = i := by
          intro j jlt
          by_cases earlier : j.val < n-(k+1)
          · exact Or.inl earlier
          · right
            apply Fin.ext
            change j.val = n-(k+1)
            omega
        have binary : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
        rcases binary (x i) with zero | one
        · exact ih (by omega) x inK (fun j lt => (next j lt).elim (lower j) (fun eq => eq ▸ zero))
        · have restricted : fits x (pivotRestrictions i) := (fits_prefix x i).mpr ⟨one,lower⟩
          have yes := (correct (pivotRestrictions i)).mpr ⟨x,inK,restricted⟩
          let y := candidate query i
          obtain ⟨ky,right⟩ := candidate_correct K query correct i yes
          have yH : y ∈ H := by
            apply Submodule.subset_span
            change y ∈ generators query
            exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,yes⟩,rfl⟩
          obtain ⟨yi,old⟩ := (fits_prefix y i).mp right
          have total : x+y ∈ H := by
            apply ih (by omega) (x+y) (K.add_mem inK ky)
            intro j small
            change x j+y j = 0
            rcases next j small with early | rfl
            · rw [lower j early,old j early,add_zero]
            · rw [one,yi]
              decide
          have out := H.add_mem total yH
          have zz : y+y = 0 := funext fun j => CharTwo.add_self_eq_zero (y j)
          rwa [add_assoc,zz,add_zero] at out
    intro x inK
    exact reduce n le_rfl x inK (fun i small => by omega)

end RSGPaper.QuarticKernelSearch

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticKernelCode

open EIGAmbientLabel
open EIGSiteChecks
open EIGLinearSystem
open QuarticKernelSearch

variable {n : ℕ}

def pinCode (p : Fin n × Bit) : ℕ × Bool := (p.1.val,toBool p.2)

def code (fixed : Restriction n) : QuarticKernelRuntime.Fixed := fixed.map pinCode

def pinEquation (p : Fin n × Bit) : Equation n := (LinearMap.proj p.1,p.2)

theorem pinned_row (fuel : EIGLinearSolve.Word) (p : Fin fuel.length × Bit) :
    QuarticKernelRuntime.pinnedRow fuel (pinCode p) = row (pinEquation p) := by
  unfold QuarticKernelRuntime.pinnedRow pinCode
  rw [AffineSolver.unit_correct]
  apply Prod.ext
  · change pack (basis p.1) = List.ofFn (fun j => toBool (basis j p.1))
    unfold pack
    congr 1
    funext j
    by_cases same : j = p.1
    · subst j
      rfl
    · simp [basis,Pi.single_eq_of_ne same,Pi.single_eq_of_ne (Ne.symm same)]
  · rfl

def restrictedQuery (fuel : EIGLinearSolve.Word) (rows : List EIGLinearSolve.Row)
    (fixed : Restriction fuel.length) : Bool := QuarticKernelRuntime.query ((fuel,rows),code fixed)

theorem query_correct (fuel : EIGLinearSolve.Word) (eqs : List (Equation fuel.length))
    (K : Submodule Bit (Bits fuel.length))
    (known : ∀ x, x ∈ K ↔ ∀ e ∈ eqs, e.1 x = e.2) (fixed : Restriction fuel.length) :
    restrictedQuery fuel (eqs.map row) fixed = true ↔ feasible K fixed := by
  have pins : (code fixed).map (QuarticKernelRuntime.pinnedRow fuel) = (fixed.map pinEquation).map row := by
    unfold code
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    exact fun p _ => pinned_row fuel p
  unfold restrictedQuery QuarticKernelRuntime.query
  change EIGLinearSolve.run fuel.length (eqs.map row++(code fixed).map (QuarticKernelRuntime.pinnedRow fuel)) = true ↔ _
  rw [pins,← List.map_append,← solve,solve_correct]
  constructor
  · rintro ⟨x,satisfies⟩
    refine ⟨x,(known x).mpr (fun e mem => satisfies e (List.mem_append_left _ mem)),fun p hp => ?_⟩
    exact satisfies (pinEquation p) (List.mem_append_right _ (List.mem_map_of_mem hp))
  · rintro ⟨x,mem,abides⟩
    refine ⟨x,fun e he => ?_⟩
    rcases List.mem_append.mp he with primary | added
    · exact (known x).mp mem e primary
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp added
      exact abides p hp

theorem step_correct (fuel : EIGLinearSolve.Word) (rows : List EIGLinearSolve.Row)
    (fixed : Restriction fuel.length) (i : Fin fuel.length) :
    let b : Bit := if restrictedQuery fuel rows ((i,0)::fixed) then 0 else 1
    QuarticKernelRuntime.step (((fuel,rows),code fixed),i.val) = ((fuel,rows),code ((i,b)::fixed)) := by
  change ((fuel,rows),(i.val,!restrictedQuery fuel rows ((i,0)::fixed))::code fixed) =
    ((fuel,rows),code ((i,if restrictedQuery fuel rows ((i,0)::fixed) then 0 else 1)::fixed))
  cases h : restrictedQuery fuel rows ((i,0)::fixed) <;> rfl

theorem fold_correct (fuel : EIGLinearSolve.Word) (rows : List EIGLinearSolve.Row)
    (pending : List (Fin fuel.length)) (fixed : Restriction fuel.length) :
    ((pending.map Fin.val).foldl (fun s i => QuarticKernelRuntime.step (s,i)) ((fuel,rows),code fixed)) =
      ((fuel,rows),code (complete (restrictedQuery fuel rows) pending fixed)) := by
  induction pending generalizing fixed with
  | nil => rfl
  | cons i pending ih =>
    rw [List.map_cons,List.foldl_cons,step_correct]
    exact ih _

theorem finish_correct (fuel : EIGLinearSolve.Word) (rows : List EIGLinearSolve.Row)
    (fixed : Restriction fuel.length) :
    QuarticKernelRuntime.finish ((fuel,rows),code fixed) =
      code (complete (restrictedQuery fuel rows) (List.finRange fuel.length) fixed) := by
  unfold QuarticKernelRuntime.finish
  rw [← EIGNumericRuntime.finRange_vals,fold_correct]

theorem read_correct (fixed : Restriction n) (i : Fin n) :
    QuarticKernelRuntime.read (code fixed) i.val = toBool (read fixed i) := by
  have accepts : (fun p : ℕ × Bool => decide (p.1 = i.val)) ∘ (pinCode : Fin n × Bit → ℕ × Bool) =
      (fun p => decide (p.1 = i)) := by
    funext p
    change decide (p.1.val = i.val) = decide (p.1 = i)
    by_cases same : p.1 = i
    · simp [same]
    · have apart : p.1.val ≠ i.val := fun eq => same (Fin.ext eq)
      simp [same,apart]
  unfold QuarticKernelRuntime.read
  dsimp only
  rw [← List.find?_eq_getElem?_findIdx,code,List.find?_map,accepts]
  unfold QuarticKernelSearch.read
  cases fixed.find? (fun p => decide (p.1 = i)) <;> rfl

theorem pivot_code (fuel : EIGLinearSolve.Word) (i : Fin fuel.length) :
    QuarticKernelRuntime.pivotPins fuel i.val = code (pivotRestrictions i) := by
  unfold QuarticKernelRuntime.pivotPins pivotRestrictions code
  rw [List.map_cons,← EIGNumericRuntime.finRange_vals,List.filter_map,List.map_map,List.map_map]
  rfl

theorem candidate_correct (fuel : EIGLinearSolve.Word) (rows : List EIGLinearSolve.Row) (i : Fin fuel.length) :
    QuarticKernelRuntime.candidate (fuel,rows) i.val = pack (candidate (restrictedQuery fuel rows) i) := by
  unfold QuarticKernelRuntime.candidate QuarticKernelRuntime.start
  change (List.range fuel.length).map (QuarticKernelRuntime.read
    (QuarticKernelRuntime.finish ((fuel,rows),QuarticKernelRuntime.pivotPins fuel i.val))) = _
  rw [pivot_code,finish_correct,MatrixBits.ofFn_map_range]
  unfold pack candidate
  congr 1
  funext j
  exact read_correct _ j

theorem generators_correct (fuel : EIGLinearSolve.Word) (rows : List EIGLinearSolve.Row) :
    QuarticKernelRuntime.generators (fuel,rows) = (generators (restrictedQuery fuel rows)).map pack := by
  unfold QuarticKernelRuntime.generators generators
  rw [← EIGNumericRuntime.finRange_vals,List.filter_map,List.map_map,List.map_map]
  have predicates : (fun i => QuarticKernelRuntime.query (QuarticKernelRuntime.start (fuel,rows) i)) ∘
      (Fin.val : Fin fuel.length → ℕ) = (fun i => restrictedQuery fuel rows (pivotRestrictions i)) := by
    funext i
    change QuarticKernelRuntime.query ((fuel,rows),QuarticKernelRuntime.pivotPins fuel i.val) =
      QuarticKernelRuntime.query ((fuel,rows),code (pivotRestrictions i))
    rw [pivot_code]
  rw [predicates]
  exact List.map_congr_left fun i _ => candidate_correct fuel rows i

theorem output_spans (fuel : EIGLinearSolve.Word) (eqs : List (Equation fuel.length))
    (K : Submodule Bit (Bits fuel.length))
    (known : ∀ x, x ∈ K ↔ ∀ e ∈ eqs, e.1 x = e.2) :
    ∃ profiles : List (Bits fuel.length),
      QuarticKernelRuntime.generators (fuel,eqs.map row) = profiles.map pack ∧
      Submodule.span Bit {x | x ∈ profiles} = K :=
  ⟨generators (restrictedQuery fuel (eqs.map row)),generators_correct _ _,
    generate K _ (query_correct fuel eqs K known)⟩

end RSGPaper.QuarticKernelCode

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticGeneratorEmit

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticProfileKernel
open QuarticRootAction
open QuarticProfileMatrix
open QuarticEffectiveSteps
open QuarticLabelAction
open ColorRemovalAction
open RSGRecognition
open EIGLinearSystem
open EIGSiteChecks

theorem unpack_pack {n : ℕ} (x : Fin n → Bit) : unpack (pack x) = x := by
  funext i
  simp [unpack,pack,i.isLt]

variable {d r : ℕ}

theorem profiles_span (fuel : Word) (E : Address (fun _ => d) (fun _ => r) ≃ Fin fuel.length)
    (R : Rules (fun _ => d) (fun _ => r)) (steps : List (Step (fun _ => d)))
    (step_spec : ∀ s, s ∈ steps ↔ Valid R s) :
    Submodule.span Bit {f | f ∈ kernelProfiles fuel E R steps} = kernel R := by
  let forms := equations E R steps (positions d)
  let K := (kernel R).map (table E).toLinearMap
  have exactRows := equations_correct E R steps (positions d) step_spec (mem_positions d)
  obtain ⟨packed,words,span⟩ := QuarticKernelCode.output_spans fuel forms K exactRows
  have profileList : kernelProfiles fuel E R steps = packed.map (table E).symm := by
    unfold kernelProfiles
    change (QuarticKernelRuntime.generators (fuel,forms.map row)).map _ = _
    rw [words,List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_def,unpack_pack]
  have image : {f | f ∈ kernelProfiles fuel E R steps} = (table E).symm '' {x | x ∈ packed} := by
    rw [profileList]
    ext x
    exact List.mem_map
  rw [image]
  change Submodule.span Bit ((table E).symm.toLinearMap '' {x | x ∈ packed}) = kernel R
  rw [← Submodule.map_span,span]
  change ((kernel R).map (table E).toLinearMap).map (table E).symm.toLinearMap = kernel R
  rw [← Submodule.map_comp]
  have identity : (table E).symm.toLinearMap.comp (table E).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro f
    exact (table E).symm_apply_apply f
  rw [identity,Submodule.map_id]

theorem colored_generate_proved (fuel : Word) (E : Address (fun _ => d) (fun _ => r) ≃ Fin fuel.length)
    (R : Rules (fun _ => d) (fun _ => r)) (steps : List (Step (fun _ => d)))
    (step_spec : ∀ s, s ∈ steps ↔ Valid R s)
    (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤) (geometry : ∀ j, (R.geometry j).Nonempty)
    (rows_span : ∀ j, Submodule.span Bit (comparisonForms R j) = ⊤) :
    Subgroup.closure {g | g ∈ coloredGenerators fuel E R steps} = colored (palette R) := by
  have exhaustive : {p | p ∈ positions d} = Set.univ := by
    ext p
    exact ⟨fun _ => Set.mem_univ _,fun _ => mem_positions d p⟩
  apply QuarticGenerators.generates_colored R spans geometry rows_span
  · rw [exhaustive,Submodule.span_univ]
  · exact profiles_span fuel E R steps step_spec

end RSGPaper.QuarticGeneratorEmit

end

theorem solution :
∀ {d r : ℕ} (fuel : RSGRecognition.Word)
  (E :
    (RSGPaper.QuarticProfileMatrix.Address (fun (x : RSGPaper.QuarticGraphSteps.Channel) => d)
        fun (x : RSGPaper.QuarticGraphSteps.Channel) => r) ≃
      Fin (List.length fuel))
  (R :
    RSGPaper.QuarticGraphColors.Rules (fun (x : RSGPaper.QuarticGraphSteps.Channel) => d)
      fun (x : RSGPaper.QuarticGraphSteps.Channel) => r)
  (steps : List (RSGPaper.QuarticGraphColors.Step fun (x : RSGPaper.QuarticGraphSteps.Channel) => d)),
  (∀ (s : RSGPaper.QuarticGraphColors.Step fun (x : RSGPaper.QuarticGraphSteps.Channel) => d),
      s ∈ steps ↔ RSGPaper.QuarticGraphColors.Valid R s) →
    (∀ (j : RSGPaper.QuarticGraphSteps.Channel), Submodule.span RSGPaper.QuarticGraphSteps.Bit (R.geometry j) = ⊤) →
      (∀ (j : RSGPaper.QuarticGraphSteps.Channel), (R.geometry j).Nonempty) →
        (∀ (j : RSGPaper.QuarticGraphSteps.Channel),
            Submodule.span RSGPaper.QuarticGraphSteps.Bit (RSGPaper.QuarticLabelAction.comparisonForms R j) = ⊤) →
          Subgroup.closure
              {g :
                Equiv.Perm
                  (RSGPaper.QuarticGraphSteps.Vertex (fun (x : RSGPaper.QuarticGraphSteps.Channel) => d)
                    fun (x : RSGPaper.QuarticGraphSteps.Channel) => r) |
                g ∈ RSGPaper.QuarticGeneratorEmit.coloredGenerators fuel E R steps} =
            RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticPalette.palette R) := by
  exact RSGPaper.QuarticGeneratorEmit.colored_generate_proved
#print axioms solution
