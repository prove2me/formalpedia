-- Prove2me | solution 1 for RSGPaper.QuarticAssignmentRead.reads_assignment
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T17:43:17.660985+00:00
-- url     : https://prove2.me/submissions/e3e45459-ab11-439f-9b3c-6a71a8414bda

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
set_option maxHeartbeats 1400000

noncomputable section

namespace RSGPaper.CubicGauge

open BooleanMonomials

variable {k : ℕ}

def Cubic (c : Coefficients k) : Prop := ∀ T, T.card ≠ 3 → c T = 0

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

def scalarLinear (a x : Cube k) : (Cube k → Cube k) →ₗ[Bit] Bit :=
  (dotLinear a).comp ((LinearMap.proj (R := Bit) (φ := fun _ : Cube k => Cube k) (x+a)) +
    LinearMap.proj x)

theorem scalarLinear_read (a x : Cube k) (f : Cube k → Cube k) :
    scalarLinear a x f = scalar a f x := by
  simp [scalarLinear, scalar, dotLinear_read]

private theorem monomial_offset (T : Finset (Fin k)) (size : T.card = 3) (a x : Cube k) :
    scalar a (monomialGradient T) x = monomial T a := by
  obtain ⟨i,j,l,ij,il,jl,rfl⟩ := Finset.card_eq_three.mp size
  have J : j ∉ ({l} : Finset (Fin k)) := by simpa
  have I : i ∉ ({j,l} : Finset (Fin k)) := by simp [ij,il]
  have eraseI : ({i,j,l} : Finset (Fin k)).erase i = {j,l} := Finset.erase_insert I
  have eraseJ : ({i,j,l} : Finset (Fin k)).erase j = {i,l} := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨ij,Or.inl rfl⟩
      · exact ⟨Ne.symm jl,Or.inr (Or.inr rfl)⟩
  have eraseL : ({i,j,l} : Finset (Fin k)).erase l = {i,j} := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨il,Or.inl rfl⟩
      · exact ⟨jl,Or.inr (Or.inl rfl)⟩
  have mi (y : Cube k) : monomialGradient {i,j,l} y i = y j * y l := by
    simp [monomialGradient, eraseI, monomial, Finset.prod_insert J]
  have notIL : i ∉ ({l} : Finset (Fin k)) := by simpa
  have notIJ : i ∉ ({j} : Finset (Fin k)) := by simpa
  have mj (y : Cube k) : monomialGradient {i,j,l} y j = y i * y l := by
    simp [monomialGradient, eraseJ, monomial, Finset.prod_insert notIL]
  have ml (y : Cube k) : monomialGradient {i,j,l} y l = y i * y j := by
    simp [monomialGradient, eraseL, monomial, Finset.prod_insert notIJ]
  unfold scalar dot
  have outside (v : Fin k) (_ : v ∈ Finset.univ) (out : v ∉ ({i,j,l} : Finset (Fin k))) :
      a v * ((monomialGradient {i,j,l} (x+a) + monomialGradient {i,j,l} x) v) = 0 := by
    simp [monomialGradient, out]
  rw [← Finset.sum_subset (Finset.subset_univ _) outside]
  rw [Finset.sum_insert I, Finset.sum_insert J, Finset.sum_singleton]
  rw [monomial, Finset.prod_insert I, Finset.prod_insert J, Finset.prod_singleton]
  simp only [Pi.add_apply, mi, mj, ml]
  calc
    _ = a i * (a j * a l) + (a i*a j*a l + a i*a j*a l) +
        (a i*a j*x l + a i*a j*x l) + (a i*a l*x j + a i*a l*x j) +
        (a j*a l*x i + a j*a l*x i) +
        (a i*x j*x l + a i*x j*x l) + (a j*x i*x l + a j*x i*x l) +
        (a l*x i*x j + a l*x i*x j) := by ring
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

theorem gradient_offset (c : Coefficients k) (homogeneous : Cubic c) (a x : Cube k) :
    scalar a (gradient c) x = eval c a := by
  rw [← scalarLinear_read, gradient_sum, map_sum, eval]
  apply Finset.sum_congr rfl
  intro T _
  rw [map_smul, smul_eq_mul, scalarLinear_read]
  by_cases size : T.card = 3
  · rw [monomial_offset T size]
  · rw [homogeneous T size, zero_mul, zero_mul]

end RSGPaper.CubicGauge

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
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticDerivatives

open RSGRecognition
open ColorRemovalRigidity

variable {d r : ℕ}

theorem read_delta (a : Pos d) (f : Profile d r) (p : Pos d) (i : Fin r) :
    delta a f p i = f p i + f (p+a) i := rfl

end RSGPaper.QuarticDerivatives

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticChannelLayout

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticPrimaryLayout

theorem real_ne_tag {side : ℕ} (a b : Group) (i : Fin side) : realCoord a i ≠ tagCoord side b := by
  intro equal
  have depths := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj equal)).2
  change i.val = side at depths
  omega

theorem real_support {side : ℕ} (slot : Slot side) (negative : Bool) (g : Group) :
    realCoord g (slot g) ∈ literalSupport slot negative :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))

theorem tags_support {side : ℕ} (slot : Slot side) (negative : Bool) (g : Group) :
    tagCoord side g ∈ literalSupport slot negative ↔ negative = true ∧ g.val < 3 := by
  have not_real : tagCoord side g ∉ Finset.univ.image (fun j => realCoord j (slot j)) := by
    intro inside
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp inside
    exact real_ne_tag j g (slot j) eq
  have tag_read : tagCoord side g ∈ polarityTags side ↔ g.val < 3 := by
    constructor
    · intro inside
      obtain ⟨j,selected,eq⟩ := Finset.mem_image.mp inside
      have same : j = g := congrArg dataGroup eq
      exact same ▸ (Finset.mem_filter.mp selected).2
    · intro selected
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,selected⟩)
  cases negative <;> simp [literalSupport,not_real,tag_read]

end RSGPaper.QuarticChannelLayout

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticJointGuards

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticGuardRows

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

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
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticSliceLayout

open QuarticChannelLayout
open QuarticComplementPairs

variable {side : ℕ}

theorem realSupport_injective : Function.Injective (@realSupport side) := by
  intro first second same
  funext g
  have present : realCoord g (first g) ∈ realSupport second := by
    rw [← same]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ g)
  obtain ⟨h,_,eq⟩ := Finset.mem_image.mp present
  have group : h = g := congrArg dataGroup eq
  subst h
  have index := (Prod.mk.inj (Sum.inl.inj eq)).2
  apply Fin.ext
  exact (congrArg (fun i : Fin (side+1) => i.val) index).symm

theorem real_and_fixed_disjoint (slot : Slot side) (t : SliceTerm side) : realSupport slot ≠ sliceSupport t := by
  intro equal
  have present : selector (side := side) t.allocation ∈ realSupport slot := by
    rw [equal]
    simp [sliceSupport]
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp present
  cases eq

end RSGPaper.QuarticSliceLayout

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

theorem real_read (weight : Slot side → Bit) (slot : Slot side) :
    realQuartic weight (realSupport slot) = weight slot := by
  classical
  unfold realQuartic
  rw [Finset.sum_eq_single slot]
  · simp
  · intro other _ distinct
    exact if_neg fun same => distinct (realSupport_injective same)
  · simp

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

theorem slot_read (weight : Slot side → Bit) (slot : Slot side) :
    channelCoefficients weight (realSupport slot) = weight slot := by
  have diff : realSupport slot ≠ polarityTags side := by
    intro equal
    have sizes := congrArg Finset.card equal
    rw [realSupport_card,polarity_card] at sizes
    omega
  rw [channelCoefficients,fixedCubic,if_neg diff,zero_add,
    fixed_vanishes (fun term => (real_and_fixed_disjoint slot term).symm),zero_add,real_read]

theorem potential_read (weight : Slot side → Bit) (support : Finset (DataIndex side)) :
    potential weight (support.map (index side).toEmbedding) = channelCoefficients weight support := by
  rw [potential,Finset.map_map]
  congr 1
  ext i
  simp



end RSGPaper.QuarticSliceCoefficients

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticGradientPairing

open RSGRecognition
open BooleanMonomials
open CubicGauge
open QuarticDerivatives

variable {k : ℕ}

theorem monomial_pairing (T : Finset (Fin k)) (x : Cube k) :
    dot x (monomialGradient T x) = (T.card : Bit) * monomial T x := by
  unfold dot
  have outside (i : Fin k) (_ : i ∈ Finset.univ) (no : i ∉ T) :
      x i * monomialGradient T x i = 0 := by simp [monomialGradient,no]
  rw [← Finset.sum_subset (Finset.subset_univ T) outside]
  calc
    _ = ∑ _i ∈ T, monomial T x := by
      apply Finset.sum_congr rfl
      intro i member
      rw [show monomialGradient T x i = monomial (T.erase i) x by simp [monomialGradient,member]]
      exact (monomial_erase T i member x).symm
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

theorem homogeneous_pairing (c : Coefficients k) (d : ℕ)
    (homogeneous : ∀ T, T.card ≠ d → c T = 0) (x : Cube k) :
    dot x (gradient c x) = (d : Bit) * eval c x := by
  rw [← dotLinear_read, show gradient c x = (∑ T : Finset (Fin k), c T • monomialGradient T) x from
    congrFun (gradient_sum c) x]
  simp only [Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul,dotLinear_read,monomial_pairing]
  rw [eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  by_cases size : T.card = d
  · rw [size]
    ring
  · rw [homogeneous T size,zero_mul,zero_mul,mul_zero]

theorem add_value_to_double {d r : ℕ} (f : Profile d r) (a b : Pos d) (origin : f 0 = 0) :
    f a + delta a (delta b f) 0 = f b + f (a+b) := by
  funext i
  simp only [Pi.add_apply,read_delta,zero_add,origin,Pi.zero_apply,zero_add]
  have twice : ∀ b : Bit, b+b = 0 := by decide
  calc
    _ = f b i + f (a+b) i + (f a i+f a i) := by abel
    _ = _ := by rw [twice,add_zero]

end RSGPaper.QuarticGradientPairing

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticClauseBit

open RSGRecognition
open BooleanMonomials
open CubicGauge
open QuarticGradientPairing

variable {k : ℕ}

def keep (g : Fin k → Fin 4) (side : Fin 4) (x : Cube k) : Cube k :=
  fun i => if g i = side then x i else 0

theorem add_omit (g : Fin k → Fin 4) (side : Fin 4) (x : Cube k) :
    x + excludeGroup g side x = keep g side x := by
  funext i
  have twice : ∀ b : Bit, b+b=0 := by decide
  by_cases h : g i = side <;> simp [keep,excludeGroup,h,twice]

def FourGroups (g : Fin k → Fin 4) (T : Finset (Fin k)) : Prop :=
  (∀ a ∈ T, ∀ b ∈ T, g a = g b → a = b) ∧
    ∀ side : Fin 4, ∃ a ∈ T, g a = side

theorem omit_monomial (g : Fin k → Fin 4) (side : Fin 4) (T : Finset (Fin k)) (x : Cube k)
    (unique : ∀ a ∈ T, ∀ b ∈ T, g a = g b → a = b)
    (i : Fin k) (mem : i ∈ T) (inSide : g i = side) :
    monomialGradient T (excludeGroup g side x) i = monomial (T.erase i) x := by
  simp only [monomialGradient,mem,if_true,monomial]
  apply Finset.prod_congr rfl
  intro j member
  have unlike : g j ≠ side := by
    intro eq
    obtain ⟨ne,inT⟩ := Finset.mem_erase.mp member
    exact ne (unique j inT i mem (eq.trans inSide.symm))
  simp [excludeGroup,unlike]

theorem omit_other (g : Fin k → Fin 4) (side : Fin 4) (T : Finset (Fin k)) (x : Cube k)
    (wanted : Fin k) (mem : wanted ∈ T) (inSide : g wanted = side) (i : Fin k) (ne : i ≠ wanted) :
    monomialGradient T (excludeGroup g side x) i = 0 := by
  by_cases inside : i ∈ T
  · simp only [monomialGradient,inside,if_true,monomial]
    have belongs : wanted ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm ne,mem⟩
    exact Finset.prod_eq_zero belongs (by simp [excludeGroup,inSide])
  · simp [monomialGradient,inside]

theorem omit_pairing (g : Fin k → Fin 4) (side : Fin 4) (T : Finset (Fin k)) (x : Cube k)
    (groups : FourGroups g T) : dot x (monomialGradient T (excludeGroup g side x)) = monomial T x := by
  obtain ⟨i,member,inSide⟩ := groups.2 side
  unfold dot
  rw [Finset.sum_eq_single i]
  · rw [omit_monomial g side T x groups.1 i member inSide, ← monomial_erase T i member]
  · intro j _ ne
    rw [omit_other g side T x i member inSide j ne,mul_zero]
  · simp

theorem keep_pairing (g : Fin k → Fin 4) (T : Finset (Fin k)) (x : Cube k)
    (groups : FourGroups g T) : monomialGradient T (keep g 0 x) = 0 := by
  obtain ⟨a,memA,groupA⟩ := groups.2 1
  obtain ⟨b,memB,groupB⟩ := groups.2 2
  have ne : a ≠ b := by
    intro h
    have nope : (1 : Fin 4) = 2 := groupA.symm.trans ((congrArg g h).trans groupB)
    exact (by decide : (1 : Fin 4) ≠ 2) nope
  funext i
  by_cases inside : i ∈ T
  · simp only [monomialGradient,inside,if_true,monomial,Pi.zero_apply]
    by_cases same : i = a
    · have stays : b ∈ T.erase i := Finset.mem_erase.mpr ⟨same.symm ▸ Ne.symm ne,memB⟩
      exact Finset.prod_eq_zero stays (by simp [keep,groupB])
    · have stays : a ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm same,memA⟩
      exact Finset.prod_eq_zero stays (by simp [keep,groupA])
  · simp [monomialGradient,inside]

theorem quartic_clause_bit (g : Fin k → Fin 4) (c : Coefficients k) (x : Cube k)
    (groups : ∀ T, c T ≠ 0 → FourGroups g T) (origin : gradient c 0 = 0) :
    let b := excludeGroup g 0 x
    dot x (gradient c x + delta x (delta b (gradient c)) 0) = eval c x := by
  dsimp only
  rw [add_value_to_double (gradient c) x (excludeGroup g 0 x) origin,add_omit]
  have zero : gradient c (keep g 0 x) = 0 := by
    rw [gradient_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro T _
    by_cases nonzero : c T = 0
    · simp [nonzero]
    · rw [Pi.smul_apply,keep_pairing g T x (groups T nonzero),smul_zero]
  rw [zero,add_zero,← dotLinear_read,gradient_sum,Finset.sum_apply,map_sum,eval]
  apply Finset.sum_congr rfl
  intro T _
  rw [Pi.smul_apply,map_smul,smul_eq_mul,dotLinear_read]
  by_cases nonzero : c T = 0
  · simp [nonzero]
  · rw [omit_pairing g 0 T x (groups T nonzero)]

end RSGPaper.QuarticClauseBit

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

/-- Equal guarded triple slopes recover the cubic entry and all quartic entries extending it. -/
theorem forced_coefficients (M : Cube m →ₗ[Bit] Cube m) (P : Position m →ₗ[Bit] Cube k)
    (onto : Function.Surjective P) (c c₀ : Coefficients k) {i j l : Fin k}
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (a : Position m) (projection : P a = e i+e j+e l)
    (ρ : Position m →ₗ[Bit] Bit) (constant : Bit)
    (fixed : Constraint M P a ρ constant c₀) (actual : Constraint M P a ρ constant c) :
    c {l,j,i} = c₀ {l,j,i} ∧ ∀ q, q ≠ i → q ≠ j → q ≠ l → c {l,j,i,q} = c₀ {l,j,i,q} := by
  have equals (x : Position m) : dataSlope P c a x = dataSlope P c₀ a x :=
    add_right_cancel ((actual x).trans (fixed x).symm)
  have evals : eval (tripleCoefficients c i j l) = eval (tripleCoefficients c₀ i j l) := by
    funext y
    obtain ⟨x,rfl⟩ := onto y
    have same := equals x
    rw [dataSlope_read,dataSlope_read,projection,triple_row_eval,triple_row_eval] at same
    exact same
  have coeffs := eval_injective k evals
  constructor
  · have zero := congrFun coeffs ∅
    rw [triple_coeff_read c ij il jl,triple_coeff_read c₀ ij il jl] at zero
    simpa using zero
  · intro q qi qj ql
    have one := congrFun coeffs {q}
    rw [triple_coeff_read c ij il jl,triple_coeff_read c₀ ij il jl] at one
    simpa [Ne.symm qi,Ne.symm qj,Ne.symm ql] using one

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

theorem read_surjective (side : ℕ) : Function.Surjective (read side) :=
  fun x => ⟨lift side x,lift_at side x⟩

end RSGPaper.QuarticProjectedData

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

theorem real_at_group (i : DataIndex side) (h : IsReal i) :
    ∃ j : Fin side, i = realCoord (dataGroup i) j := by
  cases i with
  | inl pair =>
    obtain ⟨g,j⟩ := pair
    refine ⟨⟨j.val,h⟩,?_⟩
    congr 2
  | inr other => exact h.elim

theorem four_real_are_slot (T : Finset (DataIndex side)) (four : T.card = 4)
    (different : Set.InjOn dataGroup (T : Set (DataIndex side))) (real : ∀ i ∈ T, IsReal i) :
    ∃ slot : Slot side, T = realSupport slot := by
  classical
  have all_groups : T.image dataGroup = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn different,four]
    decide
  have has (g : Group) : ∃ j : Fin side, realCoord g j ∈ T := by
    have inside : g ∈ T.image dataGroup := all_groups.symm ▸ Finset.mem_univ _
    obtain ⟨i,member,addr⟩ := Finset.mem_image.mp inside
    obtain ⟨j,where_i⟩ := real_at_group i (real i member)
    rw [addr] at where_i
    exact ⟨j,where_i ▸ member⟩
  choose slot present using has
  refine ⟨slot,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro i inside
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp inside
    exact present g
  · rw [four,realSupport_card]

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

theorem entries (p : Potential side)
    (group_ok : ∀ T : Finset (Fin (dataWidth side)),
      p T ≠ 0 → Set.InjOn (QuarticLiteralDirection.group side) (T : Set (Fin (dataWidth side))))
    (agrees : ∀ T : Finset (DataIndex side), T.card = 4 → Set.InjOn dataGroup (T : Set (DataIndex side)) →
      (¬ ∀ i ∈ T, IsReal i) → p (T.map (index side).toEmbedding) = channelCoefficients 0 T) :
    QuarticEntries p (weightOf p) := by
  classical
  intro T four
  by_cases unique : Set.InjOn dataGroup (T : Set (DataIndex side))
  · by_cases yes : ∀ i ∈ T, IsReal i
    · obtain ⟨slot,rfl⟩ := four_real_are_slot T four unique yes
      rw [slot_read]
      rfl
    · rw [agrees T four unique yes,nonreal_independent T yes 0 (weightOf p)]
  · have lhs : p (T.map (index side).toEmbedding) = 0 := by
      by_contra nz
      apply unique
      intro i hi j hj same
      apply (index side).injective
      apply group_ok _ nz
      · exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
      · exact Finset.mem_map.mpr ⟨j,hj,rfl⟩
      · simpa [QuarticLiteralDirection.group] using same
    have rhs : channelCoefficients (weightOf p) T = 0 := by
      by_contra nz
      exact unique (allowed_support (weightOf p) T nz).2
    rw [lhs,rhs]

end RSGPaper.QuarticFreeEntries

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

theorem fixed_entries (p : Potential side) (guarded : Constrained p)
    (i j l : DataIndex side) (not_real : ¬ IsReal i) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (g_ij : dataGroup i ≠ dataGroup j) (g_il : dataGroup i ≠ dataGroup l) (g_jl : dataGroup j ≠ dataGroup l) :
    p (({l,j,i} : Finset (DataIndex side)).map (index side).toEmbedding) =
      fixedCubic side {l,j,i} ∧
    ∀ q, q ≠ i → q ≠ j → q ≠ l →
      p (({l,j,i,q} : Finset (DataIndex side)).map (index side).toEmbedding) =
        channelCoefficients 0 {l,j,i,q} := by
  let I := index side i
  let J := index side j
  let L := index side l
  let fixed := QuarticSliceCoefficients.potential (side := side) 0
  have different {x y : DataIndex side} (h : x ≠ y) : index side x ≠ index side y :=
    fun same => h ((index side).injective same)
  obtain ⟨h₃,h₄⟩ := forced_coefficients (mask side) (read side) (read_surjective side) p fixed
    (different ij) (different il) (different jl) (triple side I J L) (triple_read I J L)
    (row I J L) (fixed {L,J,I})
    (canonical I J L (different ij) (different il) (different jl)) (guarded i j l not_real g_ij g_il g_jl)
  have three : ({l,j,i} : Finset (DataIndex side)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm il,Ne.symm jl]),
      Finset.card_insert_of_notMem (by simp [Ne.symm ij]),Finset.card_singleton]
  constructor
  · rw [← cubic_read (0 : Slot side → Bit) _ three,← potential_read]
    simpa [Finset.map_insert,I,J,L,fixed] using h₃
  · intro q qi qj ql
    rw [← potential_read]
    simpa [Finset.map_insert,I,J,L,fixed] using h₄ (index side q) (different qi) (different qj) (different ql)

private theorem enumerate (T : Finset (DataIndex side)) (four : T.card = 4) (i : DataIndex side) (hi : i ∈ T) :
    ∃ l j q : DataIndex side, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ q ≠ i ∧ q ≠ j ∧ q ≠ l ∧ T = {l,j,i,q} := by
  classical
  let A := T.erase i
  have sizeA : A.card = 3 := by rw [Finset.card_erase_of_mem hi,four]
  obtain ⟨j,hj⟩ : A.Nonempty := Finset.card_pos.mp (by rw [sizeA]; decide)
  let B := A.erase j
  have sizeB : B.card = 2 := by rw [Finset.card_erase_of_mem hj,sizeA]
  obtain ⟨l,hl⟩ : B.Nonempty := Finset.card_pos.mp (by rw [sizeB]; decide)
  let C := B.erase l
  have sizeC : C.card = 1 := by rw [Finset.card_erase_of_mem hl,sizeB]
  obtain ⟨q,hq⟩ : C.Nonempty := Finset.card_pos.mp (by rw [sizeC]; decide)
  obtain ⟨ji,jT⟩ := Finset.mem_erase.mp hj
  obtain ⟨lj,lA⟩ := Finset.mem_erase.mp hl
  obtain ⟨li,lT⟩ := Finset.mem_erase.mp lA
  obtain ⟨ql,qB⟩ := Finset.mem_erase.mp hq
  obtain ⟨qj,qA⟩ := Finset.mem_erase.mp qB
  obtain ⟨qi,qT⟩ := Finset.mem_erase.mp qA
  refine ⟨l,j,q,Ne.symm ji,Ne.symm li,Ne.symm lj,qi,qj,ql,?_⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro x belong
    simp only [Finset.mem_insert,Finset.mem_singleton] at belong
    rcases belong with rfl | rfl | rfl | rfl
    exacts [lT,jT,hi,qT]
  · rw [four,Finset.card_insert_of_notMem (by simp [lj,li,Ne.symm ql]),
      Finset.card_insert_of_notMem (by simp [ji,Ne.symm qj]),
      Finset.card_insert_of_notMem (by simp [Ne.symm qi]),Finset.card_singleton]

theorem quartic_entries (p : Potential side) (guarded : Constrained p)
    (group_ok : ∀ T : Finset (Fin (dataWidth side)),
        p T ≠ 0 → Set.InjOn (group side) (T : Set (Fin (dataWidth side)))) :
    QuarticEntries p (weightOf p) := by
  apply entries p group_ok
  intro T four unique includes_nonreal
  push Not at includes_nonreal
  obtain ⟨i,inside,special⟩ := includes_nonreal
  obtain ⟨l,j,q,ij,il,jl,qi,qj,ql,rfl⟩ := enumerate T four i inside
  have min_i : i ∈ ({l,j,i,q} : Finset (DataIndex side)) := by simp
  have min_j : j ∈ ({l,j,i,q} : Finset (DataIndex side)) := by simp
  have min_l : l ∈ ({l,j,i,q} : Finset (DataIndex side)) := by simp
  exact (fixed_entries p guarded i j l special ij il jl (fun h => ij (unique min_i min_j h))
    (fun h => il (unique min_i min_l h)) (fun h => jl (unique min_j min_l h))).2 q qi qj ql

theorem cubic_entries (p : Potential side) (guarded : Constrained p)
    (group_ok : ∀ T : Finset (Fin (dataWidth side)),
        p T ≠ 0 → Set.InjOn (group side) (T : Set (Fin (dataWidth side))))
    (T : Finset (DataIndex side)) (three : T.card = 3) (special : ¬ ∀ i ∈ T, IsReal i) :
    p (T.map (index side).toEmbedding) = fixedCubic side T := by
  classical
  by_cases unique : Set.InjOn dataGroup (T : Set (DataIndex side))
  · push Not at special
    obtain ⟨i,member,not_real⟩ := special
    have A : (T.erase i).card = 2 := by rw [Finset.card_erase_of_mem member,three]
    obtain ⟨j,l,jl,remains⟩ := Finset.card_eq_two.mp A
    have j_remains : j ∈ T.erase i := by rw [remains]; simp
    have l_remains : l ∈ T.erase i := by rw [remains]; simp
    obtain ⟨ji,jT⟩ := Finset.mem_erase.mp j_remains
    obtain ⟨li,lT⟩ := Finset.mem_erase.mp l_remains
    have named_set : T = {l,j,i} := by
      rw [← Finset.insert_erase member,remains]
      ext k
      simp [or_comm,or_left_comm]
    rw [named_set]
    exact (fixed_entries p guarded i j l not_real (Ne.symm ji) (Ne.symm li) jl
      (fun h => ji (unique member jT h).symm) (fun h => li (unique member lT h).symm)
      (fun h => jl (unique jT lT h))).1
  · have left : p (T.map (index side).toEmbedding) = 0 := by
      by_contra nz
      apply unique
      intro i hi j hj same
      apply (index side).injective
      apply group_ok _ nz
      · exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
      · exact Finset.mem_map.mpr ⟨j,hj,rfl⟩
      · simpa [group] using same
    have right : fixedCubic side T = 0 := by
      apply if_neg
      intro eq
      exact unique (eq.symm ▸ polarity_injective side)
    rw [left,right]

end RSGPaper.QuarticFixedRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticLiteralEvaluation

open BooleanMonomials
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticLiteralDirection

variable {side : ℕ}

theorem real_subset (slot other : Slot side) (negative : Bool) :
    realSupport other ⊆ literalSupport slot negative ↔ other = slot := by
  constructor
  · intro subset
    funext g
    have contained : realCoord g (other g) ∈ literalSupport slot negative :=
      subset (Finset.mem_image_of_mem _ (Finset.mem_univ g))
    rcases Finset.mem_union.mp contained with real | tag
    · obtain ⟨h,_,equal⟩ := Finset.mem_image.mp real
      have same : h = g := congrArg dataGroup equal
      subst h
      apply Fin.ext
      exact (congrArg (fun i : Fin (side+1) => i.val) (Prod.mk.inj (Sum.inl.inj equal)).2).symm
    · have inside : realCoord g (other g) ∈ polarityTags side := by
        cases negative <;> simp at tag
        exact tag
      obtain ⟨h,_,equal⟩ := Finset.mem_image.mp inside
      exact (real_ne_tag g h (other g) equal.symm).elim
  · intro same i hi
    subst other
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hi
    exact real_support slot negative g

theorem fixed_not_subset (slot : Slot side) (negative : Bool) (term : SliceTerm side) :
    ¬ sliceSupport term ⊆ literalSupport slot negative := by
  intro subset
  have inside : selector (side := side) term.allocation ∈ literalSupport slot negative :=
    subset (by simp [sliceSupport])
  rcases Finset.mem_union.mp inside with real | tag
  · obtain ⟨g,_,equal⟩ := Finset.mem_image.mp real
    cases equal
  · have inside : selector (side := side) term.allocation ∈ polarityTags side := by
      cases negative <;> simp at tag
      exact tag
    obtain ⟨g,_,equal⟩ := Finset.mem_image.mp inside
    cases equal

theorem polarity_subset (slot : Slot side) (negative : Bool) :
    polarityTags side ⊆ literalSupport slot negative ↔ negative = true := by
  constructor
  · intro subset
    have at_zero : tagCoord side 0 ∈ polarityTags side :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by decide⟩)
    exact ((tags_support slot negative 0).mp (subset at_zero)).1
  · rintro rfl
    exact Finset.subset_union_right

private theorem mapped_subset (s t : Finset (DataIndex side)) :
    s.map (index side).toEmbedding ⊆ t.map (index side).toEmbedding ↔ s ⊆ t := by
  simp

theorem canonical_evaluation (weight : Slot side → Bit) (slot : Slot side) (negative : Bool) :
    eval (potential weight) (literal slot negative) = weight slot + if negative then 1 else 0 := by
  classical
  let S := (literalSupport slot negative).map (index side).toEmbedding
  let T := polarityTags side
  let C := fun A : Finset (Fin (dataWidth side)) => fixedCubic side (A.map (index side).symm.toEmbedding)
  let F := fun A : Finset (Fin (dataWidth side)) => fixedQuartic (A.map (index side).symm.toEmbedding)
  let W := fun A : Finset (Fin (dataWidth side)) => realQuartic weight (A.map (index side).symm.toEmbedding)
  have transport (A : Finset (Fin (dataWidth side))) (Q : Finset (DataIndex side)) :
      A.map (index side).symm.toEmbedding = Q ↔ A = Q.map (index side).toEmbedding := by
    constructor
    · intro h
      have eq := congrArg (Finset.map (index side).toEmbedding) h
      simpa [Finset.map_map] using eq
    · rintro rfl
      simp [Finset.map_map]
  have cs : ∑ A ∈ S.powerset, C A = if negative then 1 else 0 := by
    by_cases kept : negative = true
    · rw [if_pos kept]
      have present : T.map (index side).toEmbedding ∈ S.powerset :=
        Finset.mem_powerset.mpr ((mapped_subset _ _).mpr ((polarity_subset slot negative).mpr kept))
      rw [Finset.sum_eq_single_of_mem _ present]
      · have same := (transport (T.map (index side).toEmbedding) T).mpr rfl
        exact if_pos same
      · intro A _ distinct
        exact if_neg fun same => distinct ((transport A T).mp same)
    · rw [if_neg kept]
      apply Finset.sum_eq_zero
      intro A active
      exact if_neg fun eq => kept ((polarity_subset slot negative).mp ((mapped_subset _ _).mp
        (((transport A T).mp eq) ▸ Finset.mem_powerset.mp active)))
  have fs : ∑ A ∈ S.powerset, F A = 0 := by
    apply Finset.sum_eq_zero
    intro A active
    apply fixed_vanishes
    intro t eq
    have belongs : sliceSupport t ⊆ literalSupport slot negative := by
      apply (mapped_subset _ _).mp
      have mapped := (transport A (sliceSupport t)).mp eq.symm
      exact mapped ▸ Finset.mem_powerset.mp active
    exact fixed_not_subset slot negative t belongs
  have ws : ∑ A ∈ S.powerset, W A = weight slot := by
    let chosen := (realSupport slot).map (index side).toEmbedding
    have chosen_mem : chosen ∈ S.powerset :=
      Finset.mem_powerset.mpr ((mapped_subset _ _).mpr ((real_subset slot slot negative).mpr rfl))
    rw [Finset.sum_eq_single_of_mem chosen chosen_mem]
    · have eq := (transport chosen (realSupport slot)).mpr rfl
      change realQuartic weight (chosen.map (index side).symm.toEmbedding) = _
      rw [eq,real_read]
    · intro A active different
      apply real_vanishes
      intro other eq
      have same := (transport A (realSupport other)).mp eq.symm
      have inside := (mapped_subset (realSupport other) (literalSupport slot negative)).mp
        (same ▸ Finset.mem_powerset.mp active)
      exact different (by rw [same,(real_subset slot other negative).mp inside])
  change eval (potential weight) (indicator S) = _
  rw [eval_indicator]
  change (∑ A ∈ S.powerset, (C A + F A + W A)) = _
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,cs,fs,ws,add_zero,add_comm]

end RSGPaper.QuarticLiteralEvaluation

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticGradedScore

open BooleanMonomials
open CubicGauge
open QuarticGradientPairing
open QuarticDifferenceDegree

variable {k : ℕ}

def graded (n : ℕ) (p : Coefficients k) : Coefficients k :=
  fun S => if S.card = n then p S else 0

def lower (p : Coefficients k) : Coefficients k :=
  fun S => if S.card ≤ 1 then p S else 0

theorem homogeneous (n : ℕ) (p : Coefficients k) {S : Finset (Fin k)} (different : S.card ≠ n) :
    graded n p S = 0 := if_neg different

theorem graded_bound (n : ℕ) (p : Coefficients k) (S : Finset (Fin k)) (large : n < S.card) :
    graded n p S = 0 := homogeneous n p (ne_of_gt large)

theorem eval_origin (p : Coefficients k) : eval p 0 = p ∅ := by
  have e : indicator (∅ : Finset (Fin k)) = 0 := by funext i; simp [indicator]
  simpa only [e,Finset.powerset_empty,Finset.sum_singleton] using eval_indicator p ∅

theorem graded_origin (n : ℕ) (p : Coefficients k) (large : 1 < n) : gradient (graded n p) 0 = 0 := by
  funext i
  change eval (derivative i (graded n p)) 0 = 0
  rw [eval_origin]
  simp [derivative,graded,ne_of_lt large]

theorem gradient_add (p q : Coefficients k) : gradient (p+q) = gradient p+gradient q := by
  rw [gradient_sum,gradient_sum p,gradient_sum q,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  exact add_smul (p T) (q T) (monomialGradient T)

theorem score_add (a b : Cube k) (p q : Coefficients k) :
    scalar a (gradient (p+q)) b = scalar a (gradient p) b + scalar a (gradient q) b := by
  rw [gradient_add,← scalarLinear_read,map_add,scalarLinear_read,scalarLinear_read]

theorem lower_score (p : Coefficients k) (a b : Cube k) : scalar a (gradient (lower p)) b = 0 := by
  have zero (i : Fin k) : direction a (coordinate (gradient (lower p)) i) = 0 :=
    kills_gradient (lower p) 0 (fun S big => if_neg (by omega)) i a
  unfold scalar dot
  apply Finset.sum_eq_zero
  intro i _
  change a i * direction a (coordinate (gradient (lower p)) i) b = 0
  rw [zero,Pi.zero_apply,mul_zero]

theorem quadratic_score (p : Coefficients k) (a b : Cube k) : scalar a (gradient (graded 2 p)) b = 0 := by
  let f := gradient (graded 2 p)
  have independent (i : Fin k) : direction a (coordinate f i) b = direction a (coordinate f i) 0 := by
    have h := kills_gradient (graded 2 p) 1 (graded_bound 2 p) i a b
    have at_zero := congrFun h (0 : Cube k)
    change direction a (coordinate f i) (0+b) + direction a (coordinate f i) 0 = 0 at at_zero
    rw [zero_add] at at_zero
    exact add_right_cancel (at_zero.trans (QuarticCayley.double _).symm)
  have derivative_value : (f (b+a) + f b) = f a := by
    funext i
    have h := independent i
    change f (b+a) i+f b i = f (0+a) i+f 0 i at h
    rwa [zero_add,show f 0 = 0 from graded_origin 2 p (by omega),Pi.zero_apply,add_zero] at h
  change dot a (f (b+a)+f b) = 0
  rw [derivative_value,homogeneous_pairing (graded 2 p) 2 (fun S => homogeneous 2 p)]
  have even : (2 : Bit) = 0 := by decide
  simp only [Nat.cast_ofNat,even,zero_mul]

theorem four_groups (g : Fin k → Fin 4) (S : Finset (Fin k)) (four : S.card = 4)
    (injective : Set.InjOn g (S : Set (Fin k))) : QuarticClauseBit.FourGroups g S := by
  constructor
  · intro a ha b hb eq
    exact injective ha hb eq
  · have d : S.image g = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injOn injective,four]
      decide
    intro a
    have visible : a ∈ S.image g := d.symm ▸ Finset.mem_univ a
    exact Finset.mem_image.mp visible

theorem quartic_score (g : Fin k → Fin 4) (p : Coefficients k) (x : Cube k)
    (spec : ∀ S, p S ≠ 0 → Set.InjOn g (S : Set (Fin k))) :
    scalar x (gradient (graded 4 p)) (QuarticClauseBit.excludeGroup g 0 x) = eval (graded 4 p) x := by
  have support (S : Finset (Fin k)) (nonzero : graded 4 p S ≠ 0) : QuarticClauseBit.FourGroups g S := by
    by_cases eq : S.card = 4
    · apply four_groups g S eq
      apply spec
      simpa only [graded,if_pos eq] using nonzero
    · exact (nonzero (homogeneous 4 p eq)).elim
  let b := QuarticClauseBit.excludeGroup g 0 x
  let f := gradient (graded 4 p)
  have origin : f 0 = 0 := graded_origin 4 p (by omega)
  have h := QuarticClauseBit.quartic_clause_bit g (graded 4 p) x support origin
  change dot x (f x+RSGPaper.delta x (RSGPaper.delta b f) 0) = _ at h
  rw [add_value_to_double f x b origin] at h
  change dot x (f (b+x)+f b) = _
  rw [add_comm b x,add_comm (f (x+b)) (f b)]
  exact h

theorem score (g : Fin k → Fin 4) (p : Coefficients k) (x : Cube k)
    (degree : ∀ S, 4 < S.card → p S = 0)
    (spec : ∀ S, p S ≠ 0 → Set.InjOn g (S : Set (Fin k))) :
    scalar x (gradient p) (QuarticClauseBit.excludeGroup g 0 x) =
      eval (graded 3 p) x + eval (graded 4 p) x := by
  have decomposition : p = ((lower p+graded 2 p)+graded 3 p)+graded 4 p := by
    funext S
    have choices : S.card ≤ 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ 4 < S.card := by omega
    rcases choices with h | h | h | h | h
    · have n2 : S.card ≠ 2 := by omega
      have n3 : S.card ≠ 3 := by omega
      have n4 : S.card ≠ 4 := by omega
      simp [lower,graded,h,n2,n3,n4]
    · simp [lower,graded,h]
    · simp [lower,graded,h]
    · simp [lower,graded,h]
    · simp [lower,graded,degree S h]
  calc
    _ = scalar x (gradient (((lower p+graded 2 p)+graded 3 p)+graded 4 p))
        (QuarticClauseBit.excludeGroup g 0 x) := congrArg (fun q => scalar x (gradient q) _) decomposition
    _ = _ := by
      rw [score_add,score_add,score_add,lower_score,quadratic_score,zero_add,zero_add,
        gradient_offset (graded 3 p) (fun S => homogeneous 3 p),quartic_score g p x spec]

end RSGPaper.QuarticGradedScore

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticAssignmentRead

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticFreeEntries
open QuarticGradedScore
open QuarticDataTensor

variable {side : ℕ}

theorem tag_not_real (g : Group) : ¬ IsReal (tagCoord side g) := by
  change ¬ side < side
  exact Nat.lt_irrefl side

theorem polarity_not_all_real (side : ℕ) : ¬ ∀ i ∈ polarityTags side, IsReal i := by
  intro all
  have member : tagCoord side 0 ∈ polarityTags side :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by decide⟩)
  exact tag_not_real 0 (all _ member)

theorem positive_support (slot : Slot side) (negative : Bool) (i : DataIndex side) (isReal : IsReal i) :
    i ∈ literalSupport slot negative ↔ i ∈ literalSupport slot false := by
  have absent : i ∉ polarityTags side := by
    intro tag
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp tag
    exact tag_not_real g isReal
  cases negative <;> simp [literalSupport,absent]

theorem eval_real_cubic (p : Potential side) (slot : Slot side) (negative : Bool) :
    eval (realCubic p) (QuarticLiteralDirection.literal slot negative) =
      eval (realCubic p) (QuarticLiteralDirection.literal slot false) := by
  classical
  unfold eval QuarticLiteralDirection.literal
  apply Finset.sum_congr rfl
  intro S _
  by_cases allowed : S.card = 3 ∧ ∀ i ∈ S, IsReal ((index side).symm i)
  · unfold monomial
    congr 1
    apply Finset.prod_congr rfl
    intro i present
    have here : (index side).symm i ∈ literalSupport slot negative ↔
        (index side).symm i ∈ literalSupport slot false :=
      positive_support slot negative _ (allowed.2 i present)
    simp [indicator,here]
  · have zero : realCubic p S = 0 := if_neg allowed
    rw [zero,zero_mul,zero_mul]

theorem decomposes (p : Potential side) (guarded : QuarticFixedRows.Constrained p)
    (supported : ∀ S : Finset (Fin (dataWidth side)), p S ≠ 0 →
      Set.InjOn (QuarticLiteralDirection.group side) (S : Set (Fin (dataWidth side)))) :
    graded 3 p + graded 4 p =
      QuarticSliceCoefficients.potential (weightOf p) + realCubic p := by
  classical
  have quartic := QuarticFixedRows.quartic_entries p guarded supported
  funext S
  let T := S.map (index side).symm.toEmbedding
  have same : T.map (index side).toEmbedding = S := by simp [T,Finset.map_map]
  have card : T.card = S.card := Finset.card_map _
  have canonical : QuarticSliceCoefficients.potential (weightOf p) S = channelCoefficients (weightOf p) T := rfl
  have convert_real : (∀ i ∈ S, IsReal ((index side).symm i)) ↔ (∀ x ∈ T, IsReal x) := by
    constructor
    · intro h x member
      obtain ⟨i,inside,rfl⟩ := Finset.mem_map.mp member
      exact h i inside
    · intro h i inside
      exact h _ (Finset.mem_map.mpr ⟨i,inside,rfl⟩)
  change graded 3 p S+graded 4 p S = QuarticSliceCoefficients.potential (weightOf p) S+realCubic p S
  by_cases is3 : S.card = 3
  · have T3 := card.trans is3
    have not4 : S.card ≠ 4 := by omega
    rw [graded,if_pos is3,homogeneous 4 p not4,add_zero,canonical,cubic_read _ _ T3,realCubic]
    by_cases real : ∀ i ∈ S, IsReal ((index side).symm i)
    · rw [if_pos ⟨is3,real⟩,fixedCubic]
      have different : T ≠ polarityTags side := by
        intro eq
        have all := convert_real.mp real
        rw [eq] at all
        exact polarity_not_all_real side all
      rw [if_neg different,zero_add]
    · rw [if_neg (fun h => real h.2),add_zero]
      have eq := QuarticFixedRows.cubic_entries p guarded supported T T3 (fun h => real (convert_real.mpr h))
      rwa [same] at eq
  · rw [homogeneous 3 p is3,zero_add,canonical,realCubic,if_neg (fun h => is3 h.1),add_zero]
    by_cases is4 : S.card = 4
    · rw [graded,if_pos is4]
      have eq := quartic T (card.trans is4)
      rwa [same] at eq
    · rw [homogeneous 4 p is4]
      symm
      by_contra nonzero
      have sizes := (allowed_support _ _ nonzero).1
      rw [card] at sizes
      exact sizes.elim is3 is4

theorem eval_add (p q : Coefficients (dataWidth side)) (x : Data side) :
    eval (p+q) x = eval p x+eval q x := by
  simp [eval,add_mul,Finset.sum_add_distrib]

theorem reads_assignment_proved (p : Potential side) (degree : HomogeneousBound p)
    (guarded : QuarticFixedRows.Constrained p)
    (supported : ∀ S : Finset (Fin (dataWidth side)), p S ≠ 0 →
      Set.InjOn (QuarticLiteralDirection.group side) (S : Set (Fin (dataWidth side))))
    (slot : Slot side) (negative : Bool) :
    let x := QuarticLiteralDirection.literal slot negative
    scalar x (gradient p) (QuarticClauseBit.excludeGroup (QuarticLiteralDirection.group side) 0 x) =
      assignment p slot + if negative then 1 else 0 := by
  intro x
  rw [score _ p x degree supported,← eval_add,decomposes p guarded supported,eval_add]
  change eval (QuarticSliceCoefficients.potential (weightOf p)) (QuarticLiteralDirection.literal slot negative) +
    eval (realCubic p) (QuarticLiteralDirection.literal slot negative) = _
  rw [QuarticLiteralEvaluation.canonical_evaluation,eval_real_cubic,assignment]
  abel

end RSGPaper.QuarticAssignmentRead

end

theorem solution :
∀ {side : ℕ} (p : RSGPaper.QuarticSliceRead.Potential side),
  RSGPaper.QuarticDataTensor.HomogeneousBound p →
    RSGPaper.QuarticFixedRows.Constrained p →
      (∀ (S : Finset (Fin (RSGPaper.QuarticChannelLayout.dataWidth side))),
          p S ≠ 0 → Set.InjOn (RSGPaper.QuarticLiteralDirection.group side) ↑S) →
        ∀ (slot : RSGPaper.QuarticChannelLayout.Slot side) (negative : Bool),
          have x := RSGPaper.QuarticLiteralDirection.literal slot negative;
          RSGPaper.CubicGauge.scalar x (RSGPaper.CubicGauge.gradient p)
              (RSGPaper.QuarticClauseBit.excludeGroup (RSGPaper.QuarticLiteralDirection.group side) 0 x) =
            RSGPaper.QuarticAssignmentRead.assignment p slot + if negative = Bool.true then 1 else 0 := by
  exact RSGPaper.QuarticAssignmentRead.reads_assignment_proved
#print axioms solution
