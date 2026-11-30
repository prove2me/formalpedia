-- Prove2me | solution 1 for RSGPaper.QuarticCanonicalGuards.requested
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T17:43:18.553506+00:00
-- url     : https://prove2.me/submissions/97e50c20-996f-4410-924d-0ece8baf289e

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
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

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def monomialGradient (T : Finset (Fin k)) (x : Cube k) : Cube k :=
  fun i => if i ∈ T then monomial (T.erase i) x else 0

theorem gradient_sum (c : Coefficients k) :
    gradient c = ∑ T : Finset (Fin k), c T • monomialGradient T := by
  classical
  funext x i
  rw [gradient, derivative_eval, eval_flip_formula]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomialGradient, mul_ite, mul_zero]

end RSGPaper.CubicGauge

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticFirstPolar

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan

variable {m : ℕ}

theorem clause_offset (M : Cube m →ₗ[Bit] Cube m) (u : Cube m) :
    profile M (u,0,1) = polar (u,0,1) (u+M u,0,0) := by
  change (1•(0 : Cube m)+M 0,1•u+M u,dot u 0+0) =
    (1•(0 : Cube m)+0•0,1•(u+M u)+0•u,dot u 0+dot (u+M u) 0)
  simp [dot]

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticGuardRows

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

variable {m : ℕ}

theorem explicit_row_read (a : Position m) (high : a.2.2 = 1)
    (θ : Position m →ₗ[Bit] Bit) (alternating : θ a = 0) (x : Position m) :
    explicitRow θ (polar a x) = θ x := by
  have swap : swapClear (polar a x) = x+x.2.2 • a := by
    change (a.2.2•x.1+x.2.2•a.1,a.2.2•x.2.1+x.2.2•a.2.1,(0 : Bit)) =
      (x.1+x.2.2•a.1,x.2.1+x.2.2•a.2.1,x.2.2+x.2.2*a.2.2)
    rw [high,one_smul,one_smul,mul_one,QuarticCayley.double]
  change θ (swapClear (polar a x)) = θ x
  rw [swap,map_add,map_smul,alternating,smul_zero,add_zero]

end RSGPaper.QuarticGuardRows

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticJointGuards

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem delta_zero (a : A) (f : A → B) (origin : f 0 = 0) : delta a f 0 = f a := by
  simp [delta,origin]

theorem delta_period (a : A) (f : A → B) (x : A) : delta a f (x+a) = delta a f x := by
  rw [delta,delta,add_assoc,QuarticCayley.double,add_zero,add_comm]

theorem linear_part_alternating (a : A) (f : A → B) (ℓ : B →ₗ[Bit] Bit)
    (c : Bit) (θ : A →ₗ[Bit] Bit) (affine : ∀ x, ℓ (delta a f x) = c + θ x) : θ a = 0 := by
  have same := congrArg ℓ (delta_period a f 0)
  rw [zero_add,affine a,affine 0,map_zero] at same
  exact add_left_cancel same

variable {m : ℕ}

end RSGPaper.QuarticJointGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace RSGPaper.QuarticAffineDifference

open BooleanMonomials
open QuarticJointGuards

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

theorem affine (f : A → Bit)
    (vanishes : ∀ x y, QuarticJointGuards.delta x (QuarticJointGuards.delta y f) 0 = 0) (x : A) :
    f x = f 0+linearPart f vanishes x := by
  change f x = f 0+(f x+f 0)
  rw [add_comm (f x) (f 0),QuarticCayley.cancel_twice]

end RSGPaper.QuarticAffineDifference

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

@[simp] theorem pairing_v (i : Fin m) (x : Position m) : pairing (vAxis i) x = x.2.1 i := by
  change dot 0 x.1 + dot (e i) x.2.1 + 0 * x.2.2 = x.2.1 i
  rw [dot_single]
  simp [dot]

theorem pairing_symmetric (x y : Position m) : pairing x y = pairing y x := by
  unfold pairing
  rw [dot_swap x.1 y.1,dot_swap x.2.1 y.2.1,mul_comm x.2.2 y.2.2]

theorem pairing_add_left (x y z : Position m) : pairing (x+y) z = pairing x z+pairing y z := by
  rw [pairing_symmetric (x+y),pairing_add_right,pairing_symmetric z x,pairing_symmetric z y]

end RSGPaper.QuarticFirstCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticSecondPolar

open QuarticField

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

theorem clause_offset (linear : F →ₗ[K] F) (j b : F) :
    secondProfile linear (j,0,squarefreePart linear j+fieldPolar j b) =
      secondPolar (j,0,squarefreePart linear j+fieldPolar j b) (b,0,0) := by
  apply Prod.ext
  · apply DFunLike.ext
    intro z
    change (0 : K) = 0+0
    simp
  · apply Prod.ext
    · change squarefreePart linear j + (squarefreePart linear j+fieldPolar j b) = fieldPolar j b
      rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
    · rfl

end RSGPaper.QuarticSecondPolar

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace RSGPaper.QuarticSliceCoefficients

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticFieldCoordinates

variable {side : ℕ}

theorem cubic_read (weight : Slot side → Bit) (support : Finset (DataIndex side))
    (three : support.card = 3) : channelCoefficients weight support = fixedCubic side support := by
  have fixed : ∀ term : SliceTerm side, sliceSupport term ≠ support := by
    intro term equal
    rw [← equal,slice_card] at three
    omega
  have real : ∀ slot : Slot side, realSupport slot ≠ support := by
    intro slot equal
    rw [← equal,realSupport_card] at three
    omega
  rw [channelCoefficients,fixed_vanishes fixed,real_vanishes weight real,add_zero,add_zero]



end RSGPaper.QuarticSliceCoefficients

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticDataGuards

open BooleanMonomials
open CubicGauge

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

end RSGPaper.QuarticDataGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticTripleGuard

open BooleanMonomials
open CubicGauge

variable {k : ℕ}

theorem direction_square (a : Cube k) (f : Cube k → Bit) : direction a (direction a f) = 0 := by
  funext x
  simp only [direction,add_assoc,QuarticCayley.double,add_zero]
  calc
    _ = (f x+f x)+(f (x+a)+f (x+a)) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero,Pi.zero_apply]

theorem direction_ignore (a b : Cube k) (f : Cube k → Bit) (ignores : direction a f = 0) :
    direction (b+a) f = direction b f := by
  funext x
  have vanish := congrFun ignores (x+b)
  change f ((x+b)+a)+f (x+b) = 0 at vanish
  have eq : f ((x+b)+a) = f (x+b) :=
    add_right_cancel (vanish.trans (QuarticCayley.double (f (x+b))).symm)
  simp only [direction,← add_assoc,eq]

theorem gradient_axis (c : Coefficients k) (i : Fin k) :
    coordinate (gradient c) i = direction (e i) (eval c) := by
  funext x
  exact derivative_eval i c x

/-- The triple scalar guard reads the mixed third squarefree derivative of the potential. -/
theorem triple_row (c : Coefficients k) (i j l : Fin k) (x : Cube k) :
    scalar (e i+e j+e l) (gradient c) x =
      direction (e i) (direction (e j) (direction (e l) (eval c))) x := by
  let f := eval c
  let a := e i+e j+e l
  have i_read : direction a (direction (e i) f) = direction (e j+e l) (direction (e i) f) := by
    have reorder : a = (e j+e l)+e i := by dsimp [a]; abel
    rw [reorder,direction_ignore (e i) _ _ (direction_square (e i) f)]
  have j_read : direction a (direction (e j) f) = direction (e i+e l) (direction (e j) f) := by
    have reorder : a = (e i+e l)+e j := by dsimp [a]; abel
    rw [reorder,direction_ignore (e j) _ _ (direction_square (e j) f)]
  have l_read : direction a (direction (e l) f) = direction (e i+e j) (direction (e l) f) :=
    direction_ignore _ _ _ (direction_square (e l) f)
  unfold scalar
  rw [QuarticFirstPolar.dot_left_add,QuarticFirstPolar.dot_left_add,dot_single i,dot_single j,dot_single l]
  change direction a (coordinate (gradient c) i) x + direction a (coordinate (gradient c) j) x +
    direction a (coordinate (gradient c) l) x = direction (e i) (direction (e j) (direction (e l) f)) x
  rw [gradient_axis c i,gradient_axis c j,gradient_axis c l]
  change direction a (direction (e i) f) x + direction a (direction (e j) f) x +
    direction a (direction (e l) f) x = _
  rw [i_read,j_read,l_read,direction_join,direction_join,direction_join]
  simp only [direction_commute (e j) (e i),direction_commute (e l) (e i),direction_commute (e l) (e j)]
  let ij := direction (e i) (direction (e j) f) x
  let il := direction (e i) (direction (e l) f) x
  let jl := direction (e j) (direction (e l) f) x
  let triple := direction (e i) (direction (e j) (direction (e l) f)) x
  change (ij+il+triple)+(ij+jl+triple)+(il+jl+triple)=triple
  calc
    _ = triple+(ij+ij)+(il+il)+(jl+jl)+(triple+triple) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero]

theorem triple_row_eval (c : Coefficients k) (i j l : Fin k) (x : Cube k) :
    scalar (e i+e j+e l) (gradient c) x = eval (tripleCoefficients c i j l) x := by
  have read (coord : Fin k) (coeff : Coefficients k) :
      eval (derivative coord coeff) = direction (e coord) (eval coeff) :=
    funext (derivative_eval coord coeff)
  rw [triple_row,tripleCoefficients,read i,read j,read l]

theorem triple_coeff_read (c : Coefficients k) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (S : Finset (Fin k)) :
    tripleCoefficients c i j l S =
      if i ∉ S ∧ j ∉ S ∧ l ∉ S then c (insert l (insert j (insert i S))) else 0 := by
  classical
  by_cases im : i ∈ S
  · simp [tripleCoefficients,derivative,im]
  · by_cases jm : j ∈ S
    · simp [tripleCoefficients,derivative,im,jm]
    · by_cases lm : l ∈ S
      · simp [tripleCoefficients,derivative,im,jm,lm,Ne.symm ij]
      · simp [tripleCoefficients,derivative,im,jm,lm,Ne.symm ij,Ne.symm il,Ne.symm jl]

theorem triple_coeff_affine (c : Coefficients k) (bound : ∀ S, 4 < S.card → c S = 0)
    {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (S : Finset (Fin k)) (large : 1 < S.card) :
    tripleCoefficients c i j l S = 0 := by
  rw [triple_coeff_read c ij il jl]
  split
  · rename_i missing
    have j_new : j ∉ insert i S := by simp [Ne.symm ij,missing.2.1]
    have l_new : l ∉ insert j (insert i S) := by simp [Ne.symm il,Ne.symm jl,missing.2.2]
    apply bound
    rw [Finset.card_insert_of_notMem l_new,Finset.card_insert_of_notMem j_new,
      Finset.card_insert_of_notMem missing.1]
    omega
  · rfl

theorem eval_affine_coeffs (c : Coefficients k) (degree : ∀ S, 1 < S.card → c S = 0) (x : Cube k) :
    eval c x = c ∅ + ∑ j : Fin k, c {j} * x j := by
  classical
  let singletons := (Finset.univ : Finset (Fin k)).image (fun j => ({j} : Finset (Fin k)))
  let affine := insert (∅ : Finset (Fin k)) singletons
  have excludes : (∅ : Finset (Fin k)) ∉ singletons := by
    intro member
    obtain ⟨j,_,equal⟩ := Finset.mem_image.mp member
    exact Finset.singleton_ne_empty _ equal
  have ignore (S : Finset (Fin k)) (_ : S ∈ Finset.univ) (outside : S ∉ affine) : c S * monomial S x = 0 := by
    have big : 1 < S.card := by
      by_contra h
      have shapes : S.card = 0 ∨ S.card = 1 := by omega
      rcases shapes with none | one
      · exact outside (Finset.mem_insert.mpr (Or.inl (Finset.card_eq_zero.mp none)))
      · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp one
        exact outside (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [degree S big,zero_mul]
  unfold eval
  rw [← Finset.sum_subset (Finset.subset_univ affine) ignore]
  change (∑ S ∈ insert (∅ : Finset (Fin k)) singletons, c S * monomial S x) = _
  rw [Finset.sum_insert excludes]
  change c ∅ * monomial ∅ x +
    (∑ S ∈ (Finset.univ : Finset (Fin k)).image (fun j => ({j} : Finset (Fin k))), c S * monomial S x) = _
  rw [Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
  simp [monomial]

/-- A triple guard has an explicit affine offset and one linear coefficient per complementary axis. -/
theorem triple_affine_row (c : Coefficients k) (bound : ∀ S, 4 < S.card → c S = 0)
    {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (x : Cube k) :
    scalar (e i+e j+e l) (gradient c) x = c {l,j,i} +
      ∑ q : Fin k, tripleCoefficients c i j l {q} * x q := by
  rw [triple_row_eval,eval_affine_coeffs (tripleCoefficients c i j l) (triple_coeff_affine c bound ij il jl)]
  rw [triple_coeff_read c ij il jl]
  simp

end RSGPaper.QuarticTripleGuard

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticSliceRead

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticFieldCoordinates
open QuarticSliceCoefficients
open QuarticDataTensor

variable {side : ℕ}

theorem core_basis (g : Group) (i : Fin (side+1)) :
    core g (coreBasis side i) = named (.inl (g,i)) := by
  simp [core]

end RSGPaper.QuarticSliceRead

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticCoreCoordinates

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticSliceCoefficients
open QuarticDataTensor
open QuarticSliceRead

variable {side : ℕ}

def coreRead (g : Group) (i : DataIndex side) : FieldAt side →ₗ[Bit] Bit :=
  match i with
  | .inl (h,j) => if h = g then (coreBasis side).dualBasis j else 0
  | .inr _ => 0

theorem read_named (i j : DataIndex side) : named i (index side j) = if i = j then 1 else 0 := by
  unfold named
  simp [indicator,eq_comm]

theorem read_core (g : Group) (i : DataIndex side) (x : FieldAt side) :
    core g x (index side i) = coreRead g i x := by
  let B := coreBasis side
  have same : (LinearMap.proj (index side i)).comp (core g) = coreRead g i := by
    apply B.ext
    intro q
    change core g (B q) (index side i) = coreRead g i (B q)
    rw [core_basis,read_named]
    rcases i with ⟨h,j⟩ | aux
    · by_cases same : h = g
      · subst h
        simp [coreRead,B,Finsupp.single_apply]
      · simp [coreRead,Ne.symm same,same]
    · simp [coreRead]
  exact DFunLike.congr_fun same x

theorem core_vectors_read (v : Group → FieldAt side) (h : Group) (i : Fin (side+1)) :
    coreVectors v (index side (.inl (h,i))) = (coreBasis side).dualBasis i (v h) := by
  rw [coreVectors,Finset.sum_apply,Finset.sum_eq_single h]
  · simp [read_core,coreRead]
  · intro j _ distinct
    simp [read_core,coreRead,Ne.symm distinct]
  · simp

end RSGPaper.QuarticCoreCoordinates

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

variable {m : ℕ}

def scalarNative (a : Position m) (f : Position m → Position m) (x : Position m) : Bit :=
  pairing a (f (x+a)+f x)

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

theorem complement_read (keep : Fin k → Bool) (x : Cube k) (i : Fin k) :
    (x + project keep x) i = if keep i then 0 else x i := by
  have twice : ∀ b : Bit, b+b=0 := by decide
  cases h : keep i <;> simp [project_read,h,twice]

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

def b {side : ℕ} (x : Data side) : Position side := (firstInput x + mask side (firstInput x),0,0)

theorem first_offset {side : ℕ} (x : Data side) : firstProfile side (a x) = QuarticFirstPolar.polar (a x) (b x) :=
  QuarticFirstPolar.clause_offset (mask side) (firstInput x)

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

theorem complement_firstBlock {side : ℕ} (x : Data side) :
    (blocks (dataWidth side) (b x).1).1 =
      (splitCube (dataWidth side) (dataWidth side+3)).symm (QuarticClauseBit.excludeGroup (group side) 0 x,0) := by
  funext i
  rw [blocks_first_read]
  change (firstInput x + QuarticMask.project (keepFirst side) (firstInput x))
    (i.castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side))) = _
  rw [QuarticMask.complement_read,← blocks_first_read _ (firstInput x),firstBlock]
  refine Fin.addCases ?_ ?_ i
  · intro j
    have inside : ((j.castAdd (dataWidth side+3)).castAdd
      (fieldWidth (dataWidth side)+fieldWidth (dataWidth side))).val < dataWidth side := j.isLt
    by_cases selected : group side j = 0
    · simp [keepFirst,inside,selected,QuarticClauseBit.excludeGroup,splitCube]
    · simp [keepFirst,inside,selected,QuarticClauseBit.excludeGroup,splitCube]
  · intro j
    have outside : ¬ ((j.natAdd (dataWidth side)).castAdd
      (fieldWidth (dataWidth side)+fieldWidth (dataWidth side))).val < dataWidth side := by
      change ¬ dataWidth side + j.val < dataWidth side
      omega
    rw [keepFirst,dif_neg outside]
    simp [splitCube]

theorem complement_field {side : ℕ} (x : Data side) :
    (projection (dataWidth side) (b x)).1 =
      dataField (QuarticClauseBit.excludeGroup (group side) 0 x) := by
  change coordinates _ _ (blocks (dataWidth side) (b x).1).1 = _
  rw [complement_firstBlock]
  rfl

theorem complement_dual {side : ℕ} (x : Data side) :
    (projection (dataWidth side) (b x)).2.1 = 0 := by
  have z : (blocks (dataWidth side) (firstInput x)).2.1 = 0 := by
    apply (dualCoordinates (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)).injective
    rw [map_zero]
    exact congrArg (fun p : QuarticSecondPolar.Position (E (dataWidth side)) => p.2.1) (firstFields x)
  change dualCoordinates _ _ (blocks (dataWidth side) (b x).1).2.1 = 0
  suffices (blocks (dataWidth side) (b x).1).2.1 = 0 by rw [this,map_zero]
  funext i
  let j := (i.castAdd (fieldWidth (dataWidth side))).natAdd (fieldWidth (dataWidth side))
  have outside : ¬ j.val < dataWidth side := by
    change ¬ fieldWidth (dataWidth side) + i.val < dataWidth side
    unfold fieldWidth
    omega
  change (firstInput x + QuarticMask.project (keepFirst side) (firstInput x)) j = 0
  rw [QuarticMask.complement_read,keepFirst,dif_neg outside,if_neg (by decide : false ≠ true)]
  exact congrFun z i

theorem second_offset {side : ℕ} (x : Data side) :
    QuarticNativeSecond.profile (dataWidth side) (a x) =
      embedding (dataWidth side)
        (QuarticSecondPolar.secondPolar (projection (dataWidth side) (a x)) (projection (dataWidth side) (b x))) := by
  let φ := removeLinearCube (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)
  have eq : projection (dataWidth side) (a x) =
      (dataField x,0,QuarticSecondPolar.squarefreePart φ (dataField x) +
        QuarticSecondPolar.fieldPolar (dataField x) (dataField (QuarticClauseBit.excludeGroup (group side) 0 x))) :=
    firstFields x
  unfold QuarticNativeSecond.profile QuarticSecondProfile.native
  congr 1
  rw [eq]
  have evaluated := QuarticSecondPolar.clause_offset φ (dataField x)
    (dataField (QuarticClauseBit.excludeGroup (group side) 0 x))
  rw [evaluated]
  unfold QuarticSecondPolar.secondPolar
  rw [complement_field,complement_dual]

end RSGPaper.QuarticLiteralDirection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticCoreProjection

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticFieldCoordinates
open QuarticSliceRead
open QuarticCoreCoordinates
open QuarticSliceCoefficients

variable {side : ℕ}

theorem corePart_read (x : Data side) (i : DataIndex side) :
    corePart side x (index side i) = if hasCore i then x (index side i) else 0 := by
  rw [corePart,QuarticMask.project_read,(index side).symm_apply_apply]

theorem auxPart_read (x : Data side) (i : DataIndex side) :
    auxPart side x (index side i) = if hasCore i then 0 else x (index side i) := by
  change (x + (QuarticMask.project (fun j => hasCore ((index side).symm j))) x) (index side i) = _
  rw [QuarticMask.complement_read,(index side).symm_apply_apply]

theorem core_vectors_off (v : Group → FieldAt side)
    (i : Pair ⊕ (Pair × Bool × Fin (side+1))) : coreVectors v (index side (.inr i)) = 0 := by
  rw [coreVectors,Finset.sum_apply]
  exact Finset.sum_eq_zero fun g _ => (read_core g (.inr i) (v g)).trans rfl

def values (x : Data side) (g : Group) : FieldAt side :=
  coordinates (side+1) (Nat.succ_ne_zero side) (fun i => x (index side (.inl (g,i))))

theorem values_read (x : Data side) (g : Group) (i : Fin (side+1)) :
    (coreBasis side).dualBasis i (values x g) = x (index side (.inl (g,i))) := by
  rw [Module.Basis.dualBasis_apply]
  exact congrFun ((coreBasis side).equivFun.apply_symm_apply _) i

theorem corePart_values (x : Data side) : corePart side x = coreVectors (values x) := by
  funext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  cases i with
  | inl i =>
    obtain ⟨g,q⟩ := i
    rw [core_vectors_read,values_read,corePart_read]
    rfl
  | inr i =>
    rw [core_vectors_off,corePart_read]
    rfl

theorem literal_core {side : ℕ} (slot : Slot side) (negative : Bool) :
    coreVectors (values (QuarticLiteralDirection.literal slot negative)) = QuarticLiteralDirection.literal slot negative := by
  rw [← corePart_values]
  funext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  rw [corePart_read]
  cases i with
  | inl i => rfl
  | inr i =>
    have absent : (.inr i : DataIndex side) ∉ literalSupport slot negative := by
      intro has
      rcases Finset.mem_union.mp has with real | tag
      · obtain ⟨g,_,equal⟩ := Finset.mem_image.mp real
        cases equal
      · have inside : (.inr i : DataIndex side) ∈ polarityTags side := by
          cases negative <;> simp at tag
          exact tag
        obtain ⟨g,_,equal⟩ := Finset.mem_image.mp inside
        cases equal
    change 0 = indicator ((literalSupport slot negative).map (index side).toEmbedding) (index side (.inr i))
    have not_mapped : index side (.inr i) ∉ (literalSupport slot negative).map (index side).toEmbedding := by
      intro seen
      obtain ⟨h,member,equal⟩ := Finset.mem_map.mp seen
      exact absent ((index side).injective equal ▸ member)
    simp only [indicator,if_neg not_mapped]

end RSGPaper.QuarticCoreProjection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticTensorSupport

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticDataTensor
open QuarticCoreProjection
open QuarticCoreCoordinates

variable {side : ℕ}

def auxCount (T : Finset (DataIndex side)) : ℕ := (T.filter fun i => hasCore i = false).card

theorem aux_count_slice (t : SliceTerm side) : auxCount (sliceSupport t) = 2 := by
  have distinct : selector (side := side) t.allocation ≠ auxiliary t.allocation t.squared t.aux := by
    intro h
    cases h
  have eq : (sliceSupport t).filter (fun i => hasCore i = false) =
      {selector t.allocation,auxiliary t.allocation t.squared t.aux} := by
    ext i
    rw [Finset.mem_filter]
    cases i <;> simp [sliceSupport,hasCore,selector,auxiliary,leftCore,rightCore]
  rw [auxCount,eq,Finset.card_insert_of_notMem (by simpa using distinct),Finset.card_singleton]

theorem aux_count_real (s : Slot side) : auxCount (realSupport s) = 0 := by
  have empty : (realSupport s).filter (fun i => hasCore i = false) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i present
    obtain ⟨inside,aux⟩ := Finset.mem_filter.mp present
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp inside
    cases aux
  rw [auxCount,empty,Finset.card_empty]

theorem even_support (weight : Slot side → Bit) (T : Finset (DataIndex side))
    (four : T.card = 4) (present : channelCoefficients weight T ≠ 0) :
    auxCount T = 0 ∨ auxCount T = 2 := by
  classical
  have not_cubic : T ≠ polarityTags side := by
    intro eq
    rw [eq,polarity_card] at four
    omega
  by_cases fixed : ∃ t : SliceTerm side, sliceSupport t = T
  · obtain ⟨t,rfl⟩ := fixed
    exact Or.inr (aux_count_slice t)
  by_cases real : ∃ s : Slot side, realSupport s = T
  · obtain ⟨s,rfl⟩ := real
    exact Or.inl (aux_count_real s)
  have zero : channelCoefficients weight T = 0 := by
    rw [channelCoefficients,fixedCubic,if_neg not_cubic,
      fixed_vanishes (fun t h => fixed ⟨t,h⟩),real_vanishes weight (fun s h => real ⟨s,h⟩)]
    simp
  exact (present zero).elim

end RSGPaper.QuarticTensorSupport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticTripleRows

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticTripleGuard
open QuarticNativeCorrection

variable {m k : ℕ}

theorem dataSlope_read (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k) (a x : Position m) :
    dataSlope P c a x = scalar (P a) (gradient c) (P x) := by
  simp only [dataSlope,dotLinear_read,QuarticJointGuards.delta,map_add,scalar,dot_right_add]

theorem dataSlope_affine (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k)
    (degree : ∀ S, 4 < S.card → c S = 0) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (a : Position m) (projection : P a = e i+e j+e l) (x : Position m) :
    dataSlope P c a x = c {l,j,i} + (linearRow c i j l).comp P x := by
  rw [dataSlope_read,projection,triple_affine_row c degree ij il jl]
  simp [linearRow,smul_eq_mul]

/-- The fixed affine part of a triple derivative can be imposed by an explicit joint row. -/
theorem explicit_constraint (M : Cube m →ₗ[Bit] Cube m) (P : Position m →ₗ[Bit] Cube k) (c : Coefficients k)
    (degree : ∀ S, 4 < S.card → c S = 0) {i j l : Fin k} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (a : Position m) (high : a.2.2 = 1) (projection : P a = e i+e j+e l) :
    Constraint M P a (QuarticGuardRows.explicitRow ((linearRow c i j l).comp P)) (c {l,j,i}) c := by
  let θ := (linearRow c i j l).comp P
  have affine (x : Position m) : dataSlope P c a x = c {l,j,i} + θ x :=
    dataSlope_affine P c degree ij il jl a projection x
  have alternating := QuarticJointGuards.linear_part_alternating a (fun p => gradient c (P p))
    (dotLinear (P a)) (c {l,j,i}) θ affine
  let ρ := QuarticGuardRows.explicitRow θ
  have read := QuarticGuardRows.explicit_row_read a high θ alternating
  intro x
  change dataSlope P c a x + ρ (QuarticJointGuards.delta a (profile M) x) = _
  rw [affine]
  change c {l,j,i} + θ x + ρ (profile M (x+a)+profile M x) = _
  rw [canonical_difference,map_add,read]
  calc
    _ = c {l,j,i}+ρ (profile M a)+(θ x+θ x) := by abel
    _ = _ := by simp only [QuarticCayley.double,add_zero,ρ,θ]

end RSGPaper.QuarticTripleRows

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

theorem reads_a {side : ℕ} (x : Data side) : read side (a x) = x := by
  funext i
  exact data_read x i

theorem reads_b {side : ℕ} (x : Data side) :
    read side (b x) = QuarticClauseBit.excludeGroup (group side) 0 x := by
  funext i
  rw [read_at]
  have address : (layout side).dataInput i =
      (i.castAdd (dataWidth side+3)).castAdd (fieldWidth (dataWidth side)+fieldWidth (dataWidth side)) :=
    Fin.ext rfl
  rw [address]
  calc
    _ = (blocks (dataWidth side) (b x).1).1 (i.castAdd (dataWidth side+3)) :=
      (blocks_first_read _ _ _).symm
    _ = _ := by rw [complement_firstBlock]; simp [splitCube]

structure Rules (side : ℕ) (D : Position side → Data side) : Prop where
  ignores : ∀ t, read side t = 0 → ∀ x, QuarticJointGuards.delta t D x = 0
  sameGroup : ∀ i j, group side i = group side j → ∀ x, QuarticJointGuards.delta (lift side (e j)) D x i = 0
  mixed : ∀ i j, i ≠ j → ∀ x, dot (e i+e j) (QuarticJointGuards.delta (lift side (e i+e j)) D x) = 0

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

theorem partial_symm (p : Coefficients (dataWidth side)) (i j : Fin (dataWidth side)) :
    partialDirection j (coordinate (gradient p) i) = partialDirection i (coordinate (gradient p) j) := by
  have identity (i : Fin (dataWidth side)) : coordinate (gradient p) i = direction (e i) (eval p) :=
    funext (derivative_eval i p)
  rw [identity i,identity j]
  exact QuarticTripleGuard.direction_commute (e j) (e i) (eval p)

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

theorem canonical_rules (p : Coefficients (dataWidth side))
    (supported : ∀ S, p S ≠ 0 → Set.InjOn (group side) (S : Set (Fin (dataWidth side)))) :
    QuarticProjectedData.Rules side (profile p) := by
  refine ⟨?_,?_,?_⟩
  · intro a zero x
    rw [profile_delta,zero]
    simp [QuarticJointGuards.delta,QuarticCayley.double]
  · intro i j same x
    rw [profile_delta,lift_at]
    exact congrFun (partial_same_group p supported i j same) (read side x)
  · intro i j _ x
    rw [profile_delta,lift_at]
    have own (i : Fin (dataWidth side)) := partial_same_group p supported i i rfl
    change scalar (e i+e j) (gradient p) (read side x) = 0
    rw [QuarticDataGuards.mixed_row _ i j (own i) (own j),partial_symm p i j,QuarticCayley.double]

theorem channel_group_support (weight : Slot side → Bit) (S : Finset (Fin (dataWidth side)))
    (nonzero : QuarticSliceCoefficients.potential weight S ≠ 0) :
    Set.InjOn (group side) (S : Set (Fin (dataWidth side))) := by
  let T := S.map (QuarticSliceCoefficients.index side).symm.toEmbedding
  have h := (QuarticSliceCoefficients.allowed_support weight T nonzero).2
  intro i hi j hj same
  apply (QuarticSliceCoefficients.index side).symm.injective
  exact h (Finset.mem_map.mpr ⟨i,hi,rfl⟩) (Finset.mem_map.mpr ⟨j,hj,rfl⟩) same

theorem channel_rules (weight : Slot side → Bit) :
    QuarticProjectedData.Rules side (profile (QuarticSliceCoefficients.potential weight)) :=
  canonical_rules _ (channel_group_support weight)

end RSGPaper.QuarticCanonicalData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticFreeEntries

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead

variable {side : ℕ}

theorem real_index (g : Group) (i : Fin side) : IsReal (realCoord g i) := i.isLt

theorem real_support_all (slot : Slot side) (i : DataIndex side) (inside : i ∈ realSupport slot) : IsReal i := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp inside
  exact real_index g (slot g)

theorem nonreal_independent (T : Finset (DataIndex side)) (not_all : ¬ ∀ i ∈ T, IsReal i)
    (w w' : Slot side → Bit) :
    channelCoefficients w T = channelCoefficients w' T := by
  have none : ∀ s : Slot side, realSupport s ≠ T := by
    intro s eq
    apply not_all
    intro i inside
    rw [← eq] at inside
    exact real_support_all _ i inside
  rw [channelCoefficients,channelCoefficients,real_vanishes w none,real_vanishes w' none]

theorem potential_nonreal_independent (T : Finset (Fin (dataWidth side))) (i : DataIndex side)
    (outside : ¬ IsReal i) (inside : index side i ∈ T) (w w' : Slot side → Bit) :
    potential w T = potential w' T := by
  apply nonreal_independent
  intro all
  exact outside (all i (Finset.mem_map.mpr ⟨index side i,inside,(index side).symm_apply_apply i⟩))

end RSGPaper.QuarticFreeEntries

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticAuxSlope

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticCoreProjection
open QuarticDataTensor
open QuarticCoreHyperplane

variable {side : ℕ}

theorem read_slope (p : Potential side) (u : Data side) (ℓ : Data side →ₗ[Bit] Bit)
    (annihilates : ∀ y ∈ (contracted p u).map (auxPart side), ℓ y = 0) (x : Data side) :
    measured p u ℓ x = measured p u ℓ 0+slope p u ℓ annihilates x :=
  QuarticAffineDifference.affine (measured p u ℓ) _ x

end RSGPaper.QuarticAuxSlope

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticAuxValues

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticCoreProjection
open QuarticTensorSupport

variable {side : ℕ}

theorem polarity_core (i : DataIndex side) (present : i ∈ polarityTags side) : hasCore i = true := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp present
  rfl

theorem canonical_two_aux (weight : Slot side → Bit) (T : Finset (DataIndex side))
    (nonzero : channelCoefficients weight T ≠ 0) (i : DataIndex side)
    (iT : i ∈ T) (aux : hasCore i = false) : auxCount T = 2 := by
  have sized := (allowed_support weight T nonzero).1
  rcases sized with three | four
  · rw [cubic_read _ _ three] at nonzero
    have eq : T = polarityTags side := by
      by_contra diff
      exact nonzero (if_neg diff)
    have belongs : i ∈ polarityTags side := eq ▸ iT
    exact Bool.noConfusion ((polarity_core i belongs).symm.trans aux)
  · rcases even_support weight T four nonzero with zero | two
    · have present : i ∈ T.filter (fun t => hasCore t = false) := Finset.mem_filter.mpr ⟨iT,aux⟩
      have pos := Finset.card_pos.mpr (show (T.filter (fun t => hasCore t = false)).Nonempty from ⟨i,present⟩)
      change 0 < auxCount T at pos
      omega
    · exact two

theorem canonical_no_aux_on_core (weight : Slot side → Bit) (x : Data side)
    (core : auxPart side x = 0) :
    auxPart side (gradient (QuarticSliceCoefficients.potential weight) x) = 0 := by
  classical
  funext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  rw [auxPart_read]
  cases hi : hasCore i
  · rw [if_neg (by decide : false ≠ true)]
    have is_zero (t : DataIndex side) (aux : hasCore t = false) : x (index side t) = 0 := by
      have h := congrFun core (index side t)
      rw [auxPart_read,aux,if_neg (by decide : false ≠ true)] at h
      exact h
    rw [show gradient (QuarticSliceCoefficients.potential weight) x (index side i) =
      ∑ S, QuarticSliceCoefficients.potential weight S * monomialGradient S x (index side i) from by
        rw [gradient_sum]
        simp [Finset.sum_apply,smul_eq_mul]]
    apply Finset.sum_eq_zero
    intro S _
    by_cases inside : index side i ∈ S
    · by_cases absent : QuarticSliceCoefficients.potential weight S = 0
      · rw [absent,zero_mul]
      let T := S.map (index side).symm.toEmbedding
      have there : i ∈ T := Finset.mem_map.mpr ⟨index side i,inside,(index side).symm_apply_apply i⟩
      have doubles := canonical_two_aux weight T absent i there hi
      have here : i ∈ T.filter (fun t => hasCore t = false) := Finset.mem_filter.mpr ⟨there,hi⟩
      have remained : ((T.filter (fun t => hasCore t = false)).erase i).card = 1 := by
        rw [Finset.card_erase_of_mem here]
        exact congrArg (·-1) doubles
      obtain ⟨t,rest⟩ := Finset.card_pos.mp (show 0 < ((T.filter (fun t => hasCore t = false)).erase i).card by omega)
      obtain ⟨different,member⟩ := Finset.mem_erase.mp rest
      obtain ⟨tT,t_aux⟩ := Finset.mem_filter.mp member
      obtain ⟨k,kS,k_eq⟩ := Finset.mem_map.mp tT
      have k_rel : index side t = k := by rw [← k_eq]; exact (index side).apply_symm_apply k
      have k_erase : index side t ∈ S.erase (index side i) :=
        Finset.mem_erase.mpr ⟨fun eq => different ((index side).injective eq),k_rel ▸ kS⟩
      rw [monomialGradient,if_pos inside]
      have z : monomial (S.erase (index side i)) x = 0 := Finset.prod_eq_zero k_erase (is_zero t t_aux)
      rw [z,mul_zero]
    · rw [monomialGradient,if_neg inside,mul_zero]
  · rfl

theorem aux_of_core (v : Group → FieldAt side) :
    auxPart side (QuarticCoreCoordinates.coreVectors v) = 0 := by
  funext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  rw [auxPart_read]
  cases i with
  | inl i => rfl
  | inr i =>
    exact core_vectors_off v i

theorem aux_of_literal (slot : Slot side) (negative : Bool) :
    auxPart side (QuarticLiteralDirection.literal slot negative) = 0 := by
  rw [← literal_core slot negative]
  exact aux_of_core _

theorem aux_of_complement (g : Fin (dataWidth side) → Group) (s : Group) (x : Data side)
    (core : auxPart side x = 0) :
    auxPart side (QuarticClauseBit.excludeGroup g s x) = 0 := by
  funext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  rw [auxPart_read]
  cases h : hasCore i
  · have no := congrFun core (index side i)
    rw [auxPart_read,h,if_neg (by decide : false ≠ true)] at no
    simp [QuarticClauseBit.excludeGroup,no]
  · rfl

theorem canonical_aux_agrees (v w : Slot side → Bit) (x : Data side) :
    auxPart side (gradient (QuarticSliceCoefficients.potential v) x) =
      auxPart side (gradient (QuarticSliceCoefficients.potential w) x) := by
  classical
  funext j
  obtain ⟨i,rfl⟩ := (index side).surjective j
  rw [auxPart_read,auxPart_read]
  cases hi : hasCore i
  · rw [if_neg (by decide : false ≠ true),if_neg (by decide : false ≠ true)]
    change eval (derivative (index side i) (QuarticSliceCoefficients.potential v)) x =
      eval (derivative (index side i) (QuarticSliceCoefficients.potential w)) x
    apply congrArg (fun c => eval c x)
    funext S
    unfold derivative
    split
    · rfl
    · rename_i absent
      apply QuarticFreeEntries.potential_nonreal_independent _ i _ (Finset.mem_insert_self _ _) v w
      intro real
      cases i <;> simp_all [hasCore,QuarticFreeEntries.IsReal]
  · rfl

end RSGPaper.QuarticAuxValues

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.QuarticAuxJoint

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceCoefficients
open QuarticSliceRead (Potential canonical_degree QuarticEntries)
open QuarticCoreProjection
open QuarticCoreHyperplane
open QuarticDataTensor
open QuarticAuxValues
open QuarticAuxSlope
open QuarticLiteralDirection

variable {side : ℕ}

theorem row_read (u : Data side) (ℓ : Data side →ₗ[Bit] Bit) (annihilates : Ann u ℓ)
    (x : Position side) :
    row u ℓ annihilates (QuarticFirstPolar.polar (a u) x) =
      slope (model side) u ℓ annihilates (QuarticProjectedData.read side x) := by
  let θ := (slope (model side) u ℓ annihilates).comp (QuarticProjectedData.read side)
  have alternating : θ (a u) = 0 := by
    change slope (model side) u ℓ annihilates (QuarticProjectedData.read side (a u)) = 0
    rw [QuarticProjectedData.reads_a]
    have eq : measured (model side) u ℓ u = measured (model side) u ℓ 0 := by
      have period := QuarticJointGuards.delta_period u (gradient (model side)) 0
      rw [zero_add] at period
      exact congrArg (fun y => ℓ (auxPart side y)) period
    change measured (model side) u ℓ u+measured (model side) u ℓ 0 = 0
    rw [eq,QuarticCayley.double]
  exact QuarticGuardRows.explicit_row_read (a u) rfl θ alternating x

theorem model_measure_zero (u : Data side) (ℓ : Data side →ₗ[Bit] Bit) (x : Data side)
    (core_u : auxPart side u = 0) (core_x : auxPart side x = 0) :
    measured (model side) u ℓ x = 0 := by
  have both : auxPart side (x+u) = 0 := by rw [map_add,core_u,core_x,add_zero]
  unfold measured QuarticJointGuards.delta model
  rw [map_add,canonical_no_aux_on_core 0 _ both,canonical_no_aux_on_core 0 _ core_x,add_zero,map_zero]

theorem canonical (weight : Slot side → Bit) (u : Data side) (core : auxPart side u = 0)
    (ℓ : Data side →ₗ[Bit] Bit) (annihilates : Ann u ℓ) (x : Position side) :
    measured (QuarticSliceCoefficients.potential weight) u ℓ (QuarticProjectedData.read side x) +
      row u ℓ annihilates (QuarticJointGuards.delta (a u) (firstProfile side) x) = 0 := by
  have same : measured (QuarticSliceCoefficients.potential weight) u ℓ (QuarticProjectedData.read side x) =
      measured (model side) u ℓ (QuarticProjectedData.read side x) := by
    unfold measured QuarticJointGuards.delta model
    simp only [map_add,canonical_aux_agrees weight 0]
  have at_origin := model_measure_zero u ℓ 0 core (map_zero _)
  have at_b : slope (model side) u ℓ annihilates (QuarticProjectedData.read side (b u)) = 0 := by
    rw [QuarticProjectedData.reads_b]
    let u' := QuarticClauseBit.excludeGroup (group side) 0 u
    change measured (model side) u ℓ u'+measured (model side) u ℓ 0 = 0
    rw [model_measure_zero u ℓ u' core (aux_of_complement _ _ u core),at_origin,add_zero]
  have first : QuarticJointGuards.delta (a u) (firstProfile side) x =
      firstProfile side (a u)+QuarticFirstPolar.polar (a u) x :=
    QuarticNativeCorrection.canonical_difference _ _ _
  rw [same,read_slope (model side) u ℓ annihilates,at_origin,zero_add,first,first_offset,map_add,
    row_read u ℓ annihilates (b u),at_b,zero_add,row_read,QuarticCayley.double]

end RSGPaper.QuarticAuxJoint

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

theorem polar_diag (data : ℕ) (a : Native data) : nativePolar data a a = 0 := by
  have base := canonical_difference data a a
  unfold QuarticJointGuards.delta at base
  rw [QuarticCayley.double,native_origin,zero_add] at base
  exact add_left_cancel (base.symm.trans (add_zero _).symm)

end RSGPaper.QuarticSecondCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1660000

noncomputable section

namespace RSGPaper.QuarticSecondJoint

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticSecondCorrection
open QuarticFirstPolar
open QuarticGuardRows
open QuarticJointGuards

theorem row_read {side : ℕ} (j : Data side) (ℓ : Position side →ₗ[Bit] Bit) (x : Position side) :
    row j ℓ (polar (a j) x) = ℓ (nativePolar (dataWidth side) (a j) x) := by
  let θ := ℓ.comp (nativePolar (dataWidth side) (a j))
  have alternating : θ (a j) = 0 := by
    change ℓ (nativePolar _ (a j) (a j)) = 0
    rw [polar_diag,map_zero]
  exact explicit_row_read (a j) rfl θ alternating x

theorem canonical_guard {side : ℕ} (j : Data side) (ℓ ρ : Position side →ₗ[Bit] Bit)
    (lifted : ∀ x, ρ (polar (a j) x) = ℓ (nativePolar (dataWidth side) (a j) x)) (x : Position side) :
    ℓ (QuarticJointGuards.delta (a j) (QuarticNativeSecond.profile (dataWidth side)) x) +
      ρ (QuarticJointGuards.delta (a j) (firstProfile side) x) = 0 := by
  have offset : QuarticNativeSecond.profile (dataWidth side) (a j) =
      nativePolar (dataWidth side) (a j) (b j) := second_offset j
  rw [canonical_difference,offset]
  have first : QuarticJointGuards.delta (a j) (firstProfile side) x =
      firstProfile side (a j) + polar (a j) x := QuarticNativeCorrection.canonical_difference _ _ _
  rw [first,first_offset,map_add,map_add,lifted (b j),lifted x,QuarticCayley.double]

end RSGPaper.QuarticSecondJoint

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

theorem triple_read (i j l : Fin (dataWidth side)) : read side (triple side i j l) = e i+e j+e l := by
  unfold triple
  rw [map_add,lift_at,show read side (0,0,1) = 0 from rfl,add_zero]

theorem canonical (i j l : Fin (dataWidth side)) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    Constraint (mask side) (read side) (triple side i j l) (row i j l)
      ((QuarticSliceCoefficients.potential 0) {l,j,i}) (QuarticSliceCoefficients.potential 0) :=
  explicit_constraint (mask side) (read side) (QuarticSliceCoefficients.potential 0) (canonical_degree 0)
    ij il jl (triple side i j l) (triple_high i j l) (triple_read i j l)

theorem canonical_constrained (weight : Slot side → Bit) :
    Constrained (QuarticSliceCoefficients.potential weight) := by
  intro i j l special ij il jl
  let I := index side i
  let J := index side j
  let L := index side l
  have IJ : I ≠ J := fun equal => ij (congrArg dataGroup ((index side).injective equal))
  have IL : I ≠ L := fun equal => il (congrArg dataGroup ((index side).injective equal))
  have JL : J ≠ L := fun equal => jl (congrArg dataGroup ((index side).injective equal))
  have same : QuarticTripleGuard.tripleCoefficients (QuarticSliceCoefficients.potential weight) I J L =
      QuarticTripleGuard.tripleCoefficients (QuarticSliceCoefficients.potential 0) I J L := by
    funext S
    rw [QuarticTripleGuard.triple_coeff_read _ IJ IL JL,QuarticTripleGuard.triple_coeff_read _ IJ IL JL]
    split
    · exact potential_nonreal_independent _ i special
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) _ _
    · rfl
  have row_eq (x : Position side) :
      dataSlope (read side) (QuarticSliceCoefficients.potential weight) (triple side I J L) x =
      dataSlope (read side) (QuarticSliceCoefficients.potential 0) (triple side I J L) x := by
    rw [dataSlope_read,dataSlope_read,triple_read,QuarticTripleGuard.triple_row_eval,
      QuarticTripleGuard.triple_row_eval,same]
  change Constraint (mask side) (read side) (triple side I J L) (row I J L)
    ((QuarticSliceCoefficients.potential 0) {L,J,I}) (QuarticSliceCoefficients.potential weight)
  intro x
  rw [row_eq]
  exact canonical I J L IJ IL JL x

end RSGPaper.QuarticFixedRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticFirstNormalization

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection
open QuarticFirstGuardRows
open QuarticGaugeCoordinates
open QuarticNativeCorrection

variable {m : ℕ}

theorem pair_annihilates (i j : Fin m) (distinct : i ≠ j) (x : Position m) :
    pairing (vAxis i+vAxis j) (polar (uAxis i+uAxis j) x) = 0 := by
  have output : (polar (uAxis i+uAxis j) x).2.1 = x.2.2 • (e i+e j) := by
    change ((0 : Bit)+0) • x.1 + x.2.2 • (e i+e j) = _
    simp
  rw [pairing_add_left,pairing_v,pairing_v,output]
  have at_i : (e i+e j) i = 1 := by simp [indicator,distinct]
  have at_j : (e i+e j) j = 1 := by simp [indicator,Ne.symm distinct]
  simp only [Pi.smul_apply,at_i,at_j,smul_eq_mul,mul_one,QuarticCayley.double]

theorem canonical_guards (M : Cube m →ₗ[Bit] Cube m) : Constraints M (profile M) := by
  constructor
  · intro a x
    simp only [changeAt,canonical_difference,pairing_add_right,polar_annihilates,add_zero]
  · intro a _ j annihilates x
    simp only [changeAt,canonical_difference,map_add,annihilates x,add_zero]
  · intro i j distinct x
    simp only [changeAt,canonical_difference,pairing_add_right,pair_annihilates i j distinct x,add_zero]

end RSGPaper.QuarticFirstNormalization

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticCanonicalGuards

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticPrimaryLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticFirstPolar
open QuarticProjectedData
open QuarticGraphSteps (Channel)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem second_in_support (ℓ : Position side →ₗ[Bit] Bit) (ann : secondSupport ℓ)
    (x : Position side) : ℓ (QuarticNativeSecond.profile (dataWidth side) x) = 0 := by
  exact ann _ rfl

theorem requested_proved (clauses : List (Clause side)) (channel : Channel) (copy : Bool)
    (w : Slot side → Bit) (dir x : Position side) (r : NativeRow side)
    (inside : Request clauses channel copy dir r) : r.1 (Δ dir (native w) x) = r.2 := by
  have F₁ := QuarticFirstNormalization.canonical_guards (mask side)
  have D := QuarticCanonicalData.channel_rules w
  have F₂ (a : Position side) :
      pairing a (Δ a (QuarticNativeSecond.profile (dataWidth side)) x) =
        pairing a (QuarticNativeSecond.profile (dataWidth side) a) := by
    have eq := QuarticNativeSecond.stable (dataWidth side) a x
    change pairing a (Δ a (QuarticNativeSecond.profile (dataWidth side)) x) =
      pairing a (Δ a (QuarticNativeSecond.profile (dataWidth side)) 0) at eq
    rw [QuarticJointGuards.delta_zero a _ (QuarticSecondCorrection.native_origin (dataWidth side))] at eq
    exact eq
  cases inside with
  | firstScalar =>
    exact F₁.scalar _ x
  | secondScalar =>
    exact F₂ _
  | firstUnit _ unit i annih =>
    exact F₁.unit _ unit i annih x
  | firstPair i j different =>
    exact F₁.pair i j different x
  | secondUnit _ unit ℓ ann =>
    change ℓ (Δ _ (QuarticNativeSecond.profile (dataWidth side)) x) = 0
    unfold QuarticJointGuards.delta
    rw [map_add,second_in_support ℓ ann,second_in_support ℓ ann,add_zero]
  | outsideData _ zero i =>
    exact congrFun (D.ignores _ zero x) i
  | withinGroup i j same =>
    exact D.sameGroup i j same x
  | mixedData i j different =>
    change dotLinear (e i+e j) (Δ (lift side (e i+e j))
      (QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w)) x) = 0
    rw [dotLinear_read]
    exact D.mixed i j different x
  | fixedTriple i j l special ij il jl =>
    exact QuarticFixedRows.canonical_constrained w i j l special ij il jl x
  | secondClause c inside first ℓ =>
    let u := clauseInput (c channel)
    exact QuarticSecondJoint.canonical_guard u ℓ (QuarticSecondJoint.row u ℓ) (QuarticSecondJoint.row_read u ℓ) x
  | auxiliaryClause c inside first slot sign active ℓ annih =>
    let u := literal slot sign
    have native_delta :
        Δ (a u) (QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w)) x =
          Δ u (gradient (QuarticSliceCoefficients.potential w)) (read side x) := by
      rw [QuarticCanonicalData.profile_delta,reads_a]
    change ℓ (QuarticCoreProjection.auxPart side
      (Δ (a u) (QuarticCanonicalData.profile (QuarticSliceCoefficients.potential w)) x)) +
      QuarticAuxJoint.row u ℓ annih (Δ (a u) (firstProfile side) x) = 0
    rw [native_delta]
    exact QuarticAuxJoint.canonical w u (QuarticAuxValues.aux_of_literal slot sign) ℓ annih x

end RSGPaper.QuarticCanonicalGuards

end

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (channel : RSGPaper.QuarticGraphSteps.Channel)
  (copy : Bool) (w : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit)
  (dir x : RSGPaper.QuarticLiteralDirection.Position side) (r : RSGPaper.QuarticGuardTable.NativeRow side),
  RSGPaper.QuarticGuardTable.Request clauses channel copy dir r →
    r.1 (RSGPaper.QuarticJointGuards.delta dir (RSGPaper.QuarticCanonicalProfiles.native w) x) = r.2 := by
  exact RSGPaper.QuarticCanonicalGuards.requested_proved
#print axioms solution
