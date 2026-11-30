-- Prove2me | solution 1 for RSGPaper.QuarticNormalizeGuards.normalizes
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T17:53:06.123617+00:00
-- url     : https://prove2.me/submissions/ab0a2cb8-5eb4-46e7-92a0-de239bd2872f

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_f8.hex_0b.Thm_RSGPaper_QuarticFirstNormalization_normalizes
import Mathlib
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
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

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

theorem dot_single (j : Fin k) (v : Cube k) : dot (indicator {j}) v = v j := by
  rw [dot, Finset.sum_eq_single j]
  · simp [indicator]
  · intro i _ other
    simp [indicator, other]
  · simp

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

theorem coeff_partial (i : Fin k) (g : Cube k → Bit) (A : Finset (Fin k)) :
    coefficients (partialDirection i g) A = if i ∈ A then 0 else coefficients g (insert i A) := by
  exact congrFun (coefficient_flip g i) A

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticChannelLayout

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticPrimaryLayout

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
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticLiteralDirection

open BooleanMonomials
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticNativeSecond
open QuarticSliceCoefficients

theorem blocks_first_read (data : ℕ) (u : Cube (nativeWidth data)) (i : Fin (fieldWidth data)) :
    (blocks data u).1 i = u (i.castAdd (fieldWidth data+fieldWidth data)) := rfl

end RSGPaper.QuarticLiteralDirection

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
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticFixedRows

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticProjectedData
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticFreeEntries
open QuarticTripleRows

variable {side : ℕ}

theorem triple_high (i j l : Fin (dataWidth side)) : (triple side i j l).2.2 = 1 := by
  change (0 : Bit)+1 = 1
  exact zero_add 1

end RSGPaper.QuarticFixedRows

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
open QuarticRootAction (Profiles)
open QuarticProfileKernel

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

def HoldsZero (clauses : List (Clause side)) (j : Channel) (copy : Bool) (f : Position side → Label side) : Prop :=
  ∀ a ≠ 0, ∀ r : NativeRow side, Request clauses j copy a r → r.2 = 0 → ∀ x, r.1 (Δ a f x) = 0

theorem centered_preserves (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (f : Position side → Label side) (holds : Holds clauses j copy f) (c : Position side) :
    Holds clauses j copy (QuarticNormalizeProfile.centered f c) := by
  intro a nonzero r listed x
  have h : Δ a (QuarticNormalizeProfile.centered f c) x = Δ a f (x+c) := by
    unfold QuarticJointGuards.delta QuarticNormalizeProfile.centered
    rw [add_assoc x a c,add_assoc x c a,add_comm a c]
    calc
      _ = f (x+(c+a))+f (x+c)+(f c+f c) := by abel
      _ = _ := by rw [QuarticCayley.double,add_zero]
  rw [h]
  exact holds a nonzero r listed (x+c)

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

private theorem e_nonzero {n : ℕ} (i : Fin n) : e i ≠ 0 := by
  intro h
  have same := congrFun h i
  simp [indicator] at same

private theorem pair_nonzero {n : ℕ} (i j : Fin n) (distinct : i ≠ j) : e i+e j ≠ 0 := by
  intro h
  have same := congrFun h i
  simp [indicator,distinct] at same

theorem unit_nonzero (x : Position side) (unit : x ∈ unitDirections (firstWidth side)) : x ≠ 0 := by
  rcases unit with (⟨i,rfl⟩ | ⟨i,rfl⟩) | other
  · intro eq
    exact e_nonzero i (congrArg Prod.fst eq)
  · intro eq
    exact e_nonzero i (congrArg (fun a : Position side => a.2.1) eq)
  · have eq : x = wAxis (firstWidth side) := Set.mem_singleton_iff.mp other
    rw [eq]
    intro zero
    exact (by decide : (1 : Bit) ≠ 0) (congrArg (fun a : Position side => a.2.2) zero)

theorem first_constraints (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (f : Position side → Label side) (holds : Holds clauses j copy f) :
    QuarticFirstNormalization.Constraints (mask side) (first f) := by
  constructor
  · intro x p
    by_cases zero : x = 0
    · subst x
      simp [pairing,CubicGauge.dot]
    · exact holds x zero _ (.firstScalar x) p
  · intro x unit i annihilates p
    exact holds x (unit_nonzero x unit) _ (.firstUnit x unit i annihilates) p
  · intro i j different x
    have nonzero : (uAxis i+uAxis j : Position side) ≠ 0 := by
      intro eq
      exact pair_nonzero i j different (congrArg Prod.fst eq)
    exact holds _ nonzero _ (.firstPair i j different) x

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

theorem data_constraints (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (f : Position side → Label side) (holds : Holds clauses j copy f) :
    QuarticProjectedData.Rules side (dataProfile f) := by
  apply data_constraints_zero clauses j copy f
  intro a nonzero r request zero x
  exact (holds a nonzero r request x).trans zero

theorem fixed_entries (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (f : Position side → Label side) (holds : Holds clauses j copy f)
    (p : Coefficients (dataWidth side)) (data : dataProfile f = QuarticCanonicalData.profile p)
    (quadratic : first f = firstProfile side) : QuarticFixedRows.Constrained p := by
  intro i k l special ik il kl
  let dir := tripleDirection i k l
  have high : dir.2.2 = 1 := QuarticFixedRows.triple_high _ _ _
  have nonzero : dir ≠ 0 := by
    intro eq
    exact (by decide : (0 : Bit) ≠ 1) ((congrArg (fun x : Position side => x.2.2) eq).symm.trans high)
  change QuarticTripleRows.Constraint (mask side) (read side) dir _ _ p
  intro x
  have equation := holds dir nonzero (tripleRecord i k l) (.fixedTriple i k l special ik il kl) x
  let ρ := QuarticFixedRows.row (QuarticSliceCoefficients.index side i)
    (QuarticSliceCoefficients.index side k) (QuarticSliceCoefficients.index side l)
  change dotLinear (read side dir) (Δ dir (dataProfile f) x) + ρ (Δ dir (first f) x) = _ at equation
  rw [data,quadratic] at equation
  exact equation

theorem normalizes_proved (clauses : List (Clause side)) (j : Channel) (copy : Bool)
    (f : Position side → Label side) (holds : Holds clauses j copy f) (origin : f 0 = 0) :
    ∃ c : Position side, ∃ p : Coefficients (dataWidth side),
      let g := QuarticNormalizeProfile.centered f c
      first g = firstProfile side ∧ dataProfile g = QuarticCanonicalData.profile p ∧
      QuarticFixedRows.Constrained p ∧
      (∀ S, p S ≠ 0 → Set.InjOn (group side) (S : Set (Fin (dataWidth side)))) ∧
      (∀ S, 4 < S.card → p S = 0) := by
  have maybePositive := geometric_width side
  obtain ⟨c,first_at⟩ := QuarticFirstNormalization.normalizes (mask side) (first f)
    (congrArg (fun y : Label side => y.2.1) origin) (first_constraints clauses j copy f holds) (by omega)
  let g := QuarticNormalizeProfile.centered f c
  have kept : Holds clauses j copy g := centered_preserves clauses j copy f holds c
  obtain ⟨p,repr,supported,degree⟩ := QuarticProjectedData.potential side (dataProfile g)
    (data_constraints clauses j copy g kept)
  have correct : first g = firstProfile side := funext first_at
  have data : dataProfile g = QuarticCanonicalData.profile p := funext repr
  exact ⟨c,p,correct,data,fixed_entries clauses j copy g kept p data correct,supported,degree⟩

end RSGPaper.QuarticNormalizeGuards

end

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (j : RSGPaper.QuarticGraphSteps.Channel)
  (copy : Bool) (f : RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side),
  RSGPaper.QuarticGuardLaws.Holds clauses j copy f →
    f 0 = 0 →
      ∃ (c : RSGPaper.QuarticLiteralDirection.Position side) (p :
        RSGPaper.BooleanMonomials.Coefficients (RSGPaper.QuarticChannelLayout.dataWidth side)),
        have g := RSGPaper.QuarticNormalizeProfile.centered f c;
        RSGPaper.QuarticNormalizeGuards.first g = RSGPaper.QuarticLiteralDirection.firstProfile side ∧
          RSGPaper.QuarticNormalizeGuards.dataProfile g = RSGPaper.QuarticCanonicalData.profile p ∧
            RSGPaper.QuarticFixedRows.Constrained p ∧
              (∀ (S : Finset (Fin (RSGPaper.QuarticChannelLayout.dataWidth side))),
                  p S ≠ 0 → Set.InjOn (RSGPaper.QuarticLiteralDirection.group side) ↑S) ∧
                ∀ (S : Finset (Fin (RSGPaper.QuarticChannelLayout.dataWidth side))), 4 < S.card → p S = 0 := by
  exact RSGPaper.QuarticNormalizeGuards.normalizes_proved
#print axioms solution
