-- Prove2me | solution 1 for RSGPaper.QuarticCancellation.can_cancel
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T17:53:05.467078+00:00
-- url     : https://prove2.me/submissions/6c3220fb-210d-4b56-a0b5-b804158487cd

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_f8.hex_fd.Thm_RSGPaper_QuarticNormalizationData_all_data_constants
import Mathlib
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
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
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticFirstGuardRows

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan
open QuarticFirstPolar
open QuarticFirstCorrection

variable {m : ℕ}

theorem polar_u (i : Fin m) (x : Position m) : polar (uAxis i) x = (0,x.2.2 • e i,x.2.1 i) := by
  change ((0 : Bit) • x.2.1 + x.2.2 • 0,(0 : Bit) • x.1 + x.2.2 • e i,
    dot (e i) x.2.1 + dot x.1 0) = _
  rw [dot_single]
  simp [dot]

theorem polar_w (x : Position m) : polar (wAxis m) x = (x.2.1,x.1,0) := by
  simp [polar,wAxis,dot]

end RSGPaper.QuarticFirstGuardRows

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

private abbrev PosIndex (m : ℕ) := Fin m ⊕ Fin m ⊕ Unit

private def axis : PosIndex m → Position m
  | .inl i => uAxis i
  | .inr (.inl i) => vAxis i
  | .inr (.inr _) => wAxis m

private def posBasis (m : ℕ) : Module.Basis (PosIndex m) Bit (Position m) :=
  (Pi.basisFun Bit (Fin m)).prod ((Pi.basisFun Bit (Fin m)).prod (Module.Basis.singleton Unit Bit))

theorem unit_span (m : ℕ) : Submodule.span Bit (unitDirections m) = ⊤ := by
  have single (i : Fin m) : (Pi.single i (1 : Bit) : BooleanMonomials.Cube m) = e i := by
    funext j
    simp [Pi.single_apply,BooleanMonomials.indicator]
  have empty : (0 : BooleanMonomials.Cube m × Bit) = (0,0) := rfl
  have all : Set.range (posBasis m) ⊆ unitDirections m := by
    rintro _ ⟨i,rfl⟩
    have reads : posBasis m i = axis i := by
      rcases i with i | (i | i)
      · simp [posBasis,axis,uAxis,Pi.basisFun_apply,single,empty]
      · simp [posBasis,axis,vAxis,Pi.basisFun_apply,single]
      · cases i
        simp [posBasis,axis,wAxis]
    rw [reads]
    rcases i with i | (i | i)
    · exact Or.inl (Or.inl ⟨i,rfl⟩)
    · exact Or.inl (Or.inr ⟨i,rfl⟩)
    · exact Or.inr (Set.mem_singleton _)
  exact top_unique ((posBasis m).span_eq ▸ Submodule.span_mono all)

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

theorem geometric_width (side : ℕ) : 2 ≤ firstWidth side := by
  unfold firstWidth nativeWidth fieldWidth
  omega

end RSGPaper.QuarticChannelLayout

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticField

variable {F : Type} [Field F]

theorem cubicPolar_kernel [CharP F 2] {a b : F} (nonzero : a ≠ 0) :
    cubicPolar a b = 0 ↔ b = 0 ∨ b = a := by
  have eq : a + b = 0 ↔ b = a := by
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq, eq_comm]
  simp [cubicPolar, mul_eq_zero, nonzero, eq]

section Trace

variable [Finite F] [Algebra (ZMod 2) F]

local notation "trace" => Algebra.trace (ZMod 2) F

lemma frobenius_square : Function.Bijective (fun a : F => a ^ 2) := by
  have identity := FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod 2) F
  rw [ZMod.card] at identity
  rw [← identity]
  exact (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F).bijective

lemma trace_square (a : F) : trace (a ^ 2) = trace a := by
  have identity := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod 2) F) a
  rw [ZMod.card] at identity
  rw [← identity, Algebra.trace_eq_of_algEquiv]

theorem trace_polar_coefficient (α a b : F) :
    trace (α * cubicPolar a b) = trace (((α * a ^ 2) ^ 2 + α * a) * b ^ 2) := by
  have left : α * cubicPolar a b = (α * a ^ 2) * b + (α * a) * b ^ 2 := by
    unfold cubicPolar
    ring
  have right : ((α * a ^ 2) ^ 2 + α * a) * b ^ 2 =
      ((α * a ^ 2) * b) ^ 2 + (α * a) * b ^ 2 := by ring
  rw [left, right, map_add, map_add, trace_square]

theorem polar_radical [CharP F 2] {α a : F} (ha : α ≠ 0) :
    (∀ b, trace (α * cubicPolar a b) = 0) ↔ a = 0 ∨ α * a ^ 3 = 1 := by
  have coeff_eq : ((α * a ^ 2) ^ 2 + α * a) = (α * a) * (α * a ^ 3 + 1) := by ring
  have one : ∀ y : F, y + 1 = 0 ↔ y = 1 := by
    intro y
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
  have vanish : (α * a ^ 2) ^ 2 + α * a = 0 ↔ a = 0 ∨ α * a ^ 3 = 1 := by
    rw [coeff_eq, mul_eq_zero, mul_eq_zero, one]
    simp [ha]
  constructor
  · intro all
    apply vanish.mp
    apply (traceForm_nondegenerate (ZMod 2) F).1
    intro b
    obtain ⟨x, rfl⟩ := (frobenius_square (F := F)).surjective b
    rw [Algebra.traceForm_apply, ← trace_polar_coefficient]
    exact all x
  · intro h b
    rw [trace_polar_coefficient, vanish.mpr h, zero_mul, map_zero]

open Polynomial in
theorem polar_radical_card [CharP F 2] {α : F} (ha : α ≠ 0) :
    ({a : F | ∀ b, trace (α * cubicPolar a b) = 0} : Set F).ncard ≤ 4 := by
  classical
  let p : F[X] := X ^ 3 - C α⁻¹
  have p_ne : p ≠ 0 := X_pow_sub_C_ne_zero (by decide) _
  have included : {a : F | ∀ b, trace (α * cubicPolar a b) = 0} ⊆
      ((insert 0 p.roots.toFinset : Finset F) : Set F) := by
    intro a mem
    rcases (polar_radical ha).mp mem with zero | nonzero
    · exact Finset.mem_insert.mpr (Or.inl zero)
    · apply Finset.mem_insert.mpr ∘ Or.inr ∘ Multiset.mem_toFinset.mpr ∘ (mem_roots p_ne).mpr
      have eq : a ^ 3 = α⁻¹ := by
        apply mul_left_cancel₀ ha
        rw [nonzero, mul_inv_cancel₀ ha]
      simp [p, IsRoot, eq]
  have bound := Set.ncard_le_ncard included
  rw [Set.ncard_coe_finset] at bound
  have inserts := Finset.card_insert_le 0 p.roots.toFinset
  have roots := (Multiset.toFinset_card_le p.roots).trans (card_roots_X_pow_sub_C (by decide : 0 < 3) α⁻¹)
  omega

end Trace

end RSGPaper.QuarticField

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticIsotropic

open QuarticField

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

private theorem square_add (a b : F) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc
    _ = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

private theorem polar_add (a b c : F) :
    cubicPolar (a + b) c = cubicPolar a c + cubicPolar b c := by
  have formula (x y : F) : cubicPolar x y = x ^ 2 * y + x * y ^ 2 := by unfold cubicPolar; ring
  rw [formula, formula a c, formula b c, square_add]
  ring

private theorem polar_swap (a b : F) : cubicPolar a b = cubicPolar b a := by unfold cubicPolar; ring

private theorem polar_zero (a : F) : cubicPolar a 0 = 0 := by simp [cubicPolar]

private theorem scalar_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

noncomputable def scalarForm (α : F) : LinearMap.BilinForm (ZMod 2) F :=
  { toFun := fun a =>
    { toFun := fun b => Algebra.trace (ZMod 2) F (α * cubicPolar a b)
      map_add' := by
        intro b c
        rw [polar_swap a (b + c), polar_add, mul_add, map_add, polar_swap b a, polar_swap c a]
      map_smul' := by
        intro c b
        rcases scalar_cases c with rfl | rfl
        · simp [polar_zero]
        · simp }
    map_add' := by
      intro a b
      apply DFunLike.ext
      intro c
      change Algebra.trace (ZMod 2) F (α * cubicPolar (a + b) c) =
        Algebra.trace (ZMod 2) F (α * cubicPolar a c) + Algebra.trace (ZMod 2) F (α * cubicPolar b c)
      rw [polar_add, mul_add, map_add]
    map_smul' := by
      intro c a
      apply DFunLike.ext
      intro b
      change Algebra.trace (ZMod 2) F (α * cubicPolar (c • a) b) = c • Algebra.trace (ZMod 2) F (α * cubicPolar a b)
      rcases scalar_cases c with rfl | rfl
      · simp [cubicPolar]
      · simp }

variable [Finite F]

theorem radical_dimension {α : F} (ha : α ≠ 0) :
    Module.finrank (ZMod 2) (scalarForm α).ker ≤ 2 := by
  classical
  let D := (scalarForm α).ker
  have equals (a : F) : a ∈ D ↔ ∀ b, Algebra.trace (ZMod 2) F (α * cubicPolar a b) = 0 := by
    change (scalarForm α) a = 0 ↔ _
    exact ⟨fun h b => DFunLike.congr_fun h b, fun h => DFunLike.ext _ _ h⟩
  have card : Nat.card D ≤ 4 := by
    change (D : Set F).ncard ≤ _
    rw [show (D : Set F) = {a | ∀ b, Algebra.trace (ZMod 2) F (α * cubicPolar a b) = 0} from Set.ext equals]
    exact polar_radical_card ha
  letI : Fintype D := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at card
  by_contra! large
  have enough : 2 ^ 3 ≤ 2 ^ Module.finrank (ZMod 2) D := Nat.pow_le_pow_right (by decide) large
  omega

theorem isotropic_bound {α : F} (ha : α ≠ 0) (R : Submodule (ZMod 2) F)
    (zero : ∀ a ∈ R, ∀ b ∈ R, Algebra.trace (ZMod 2) F (α * cubicPolar a b) = 0) :
    2 * Module.finrank (ZMod 2) R ≤ Module.finrank (ZMod 2) F + 2 := by
  let B := scalarForm α
  have within : R ≤ B.orthogonal R := by
    intro b hb a ha
    exact zero a ha b hb
  have rk := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) R
  have dim := Submodule.finrank_mono within
  have rad := radical_dimension ha
  have intersection : Module.finrank (ZMod 2) (R ⊓ B.ker : Subspace (ZMod 2) F) ≤
      Module.finrank (ZMod 2) B.ker := Submodule.finrank_mono inf_le_right
  change Module.finrank (ZMod 2) B.ker ≤ 2 at rad
  omega

theorem polar_span_eq_top (R : Submodule (ZMod 2) F)
    (dimension : Module.finrank (ZMod 2) F + 2 < 2 * Module.finrank (ZMod 2) R) :
    Submodule.span (ZMod 2) {z | ∃ a ∈ R, ∃ b ∈ R, z = cubicPolar a b} = ⊤ := by
  let S : Submodule (ZMod 2) F := Submodule.span _ {z | ∃ a ∈ R, ∃ b ∈ R, z = cubicPolar a b}
  have all (x : F) : ∀ ℓ ∈ S.dualAnnihilator, ℓ x = 0 := by
    intro ℓ hℓ
    let t := (Algebra.traceForm (ZMod 2) F).toDual (traceForm_nondegenerate (ZMod 2) F)
    obtain ⟨α, rfl⟩ := t.surjective ℓ
    have zero : ∀ a ∈ R, ∀ b ∈ R, Algebra.trace (ZMod 2) F (α * cubicPolar a b) = 0 :=
      fun a ha b hb => (Submodule.mem_dualAnnihilator (W := S) (t α)).mp hℓ (cubicPolar a b)
        (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩)
    have αzero : α = 0 := by
      by_contra ha
      exact (not_le_of_gt dimension) (isotropic_bound ha R zero)
    rw [αzero, map_zero]
    rfl
  apply top_unique
  intro x _
  exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S x).mp (all x)

end RSGPaper.QuarticIsotropic

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

noncomputable section

namespace RSGPaper.QuarticFieldCoordinates

open BooleanMonomials
open QuarticChannelLayout
open QuarticField
open QuarticIsotropic

def paddingMap (data : ℕ) : Cube (data+3) →ₗ[Bit] BinaryField (fieldWidth data) :=
  (coordinates (fieldWidth data) (by unfold fieldWidth; omega)).toLinearMap.comp
    ((splitCube data (data+3)).symm.toLinearMap.comp (LinearMap.inr _ _ _))

def padding (data : ℕ) : Submodule Bit (BinaryField (fieldWidth data)) := LinearMap.range (paddingMap data)

theorem padding_rank (data : ℕ) : Module.finrank Bit (padding data) = data+3 := by
  have injective : Function.Injective (paddingMap data) := by
    apply (coordinates (fieldWidth data) (by unfold fieldWidth; omega)).injective.comp
    exact (splitCube data (data+3)).symm.injective.comp (fun _ _ eq => congrArg Prod.snd eq)
  have rank := (LinearEquiv.ofInjective (paddingMap data) injective).finrank_eq
  have cube : Module.finrank Bit (Cube (data+3)) = data+3 := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun Bit (Fin (data+3))),Fintype.card_fin]
  rw [cube] at rank
  exact rank.symm

theorem padding_polars (data : ℕ) :
    Submodule.span Bit {z | ∃ a ∈ padding data, ∃ b ∈ padding data, z = cubicPolar a b} = ⊤ := by
  apply polar_span_eq_top
  rw [padding_rank,GaloisField.finrank 2 (show fieldWidth data ≠ 0 by unfold fieldWidth; omega)]
  unfold fieldWidth
  omega



end RSGPaper.QuarticFieldCoordinates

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

variable {m : ℕ}

end RSGPaper.QuarticJointGuards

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

end RSGPaper.QuarticProjectedData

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

variable {F : Type} [Field F] [CharP F 2] [Algebra Bit F]

theorem corrected_difference (data : ℕ) (f : Native data → Native data) (L : Native data →ₗ[Bit] Native data)
    (repr : ∀ x, f x = QuarticNativeSecond.profile data x + L x) (a x : Native data) :
    QuarticJointGuards.delta a f x = f a + nativePolar data a x := by
  unfold QuarticJointGuards.delta
  rw [repr (x+a),repr x,repr a,map_add]
  calc
    _ = (QuarticNativeSecond.profile data (x+a)+QuarticNativeSecond.profile data x)+L a + (L x+L x) := by abel
    _ = _ := by
      rw [QuarticCayley.double,add_zero]
      have base := canonical_difference data a x
      unfold QuarticJointGuards.delta at base
      rw [base]
      abel

end RSGPaper.QuarticSecondCorrection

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

def jField (x : Position side) : E (dataWidth side) := (projection (dataWidth side) x).1

def readField (y : E (dataWidth side)) : Data side :=
  fun i => (coordinates (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)).symm y (i.castAdd (dataWidth side+3))

theorem field_read (x : Position side) : readField (jField x) = read side x := by
  funext i
  change ((coordinates (fieldWidth (dataWidth side)) _).symm
    (coordinates _ _ (blocks (dataWidth side) x.1).1)) (i.castAdd (dataWidth side+3)) = _
  rw [LinearEquiv.symm_apply_apply,blocks_first_read,read_at]
  rfl

theorem field_zero : readField (0 : E (dataWidth side)) = 0 := by
  funext i
  unfold readField
  rw [map_zero]
  rfl

theorem embedding_injective (data : ℕ) : Function.Injective (embedding data) := by
  intro x y h
  apply (outputFields data).symm.injective
  exact congrArg Prod.fst h

theorem second_polar_detects {a b : Position side} (zero : nativePolar (dataWidth side) a b = 0) :
    jField a = 0 ∨ jField b = 0 ∨ jField b = jField a := by
  let P := projection (dataWidth side)
  have pure := (embedding_injective (dataWidth side))
    (zero.trans (map_zero (embedding (dataWidth side))).symm)
  change QuarticSecondPolar.secondPolar (P a) (P b) = 0 at pure
  have z := congrArg (fun p : QuarticSecondPolar.Gradient (E (dataWidth side)) => p.2.1) pure
  change QuarticField.cubicPolar (jField a) (jField b) = 0 at z
  by_cases a_zero : jField a = 0
  · exact Or.inl a_zero
  · exact Or.inr ((QuarticField.cubicPolar_kernel a_zero).mp z)

theorem delta_zero_dir {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Bit B] (f : A → B) (x : A) :
    QuarticJointGuards.delta 0 f x = 0 := by
  simp [QuarticJointGuards.delta,QuarticCayley.double]

theorem delta_square {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]
    (f : A → B) (a x : A) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta a f) x = 0 := by
  change QuarticJointGuards.delta a f (x+a) + QuarticJointGuards.delta a f x = 0
  rw [QuarticJointGuards.delta_period a f x,QuarticCayley.double]

theorem kills_data_at_second_polar (p : Coefficients (dataWidth side)) (a b x : Position side)
    (vanish : nativePolar (dataWidth side) b a = 0) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta b (QuarticCanonicalData.profile p)) x = 0 := by
  rw [data_double]
  rcases second_polar_detects vanish with bz | az | ab
  · have zero : read side b = 0 := (field_read b).symm.trans ((congrArg readField bz).trans field_zero)
    rw [zero]
    have h : QuarticJointGuards.delta 0 (gradient p) = 0 :=
      funext (delta_zero_dir (gradient p))
    rw [h]
    exact QuarticCayley.double (0 : Data side)
  · have zero : read side a = 0 := (field_read a).symm.trans ((congrArg readField az).trans field_zero)
    rw [zero,delta_zero_dir]
  · have same : read side a = read side b := (field_read a).symm.trans ((congrArg readField ab).trans (field_read b))
    rw [same,delta_square]

end RSGPaper.QuarticLocalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1880000

noncomputable section

namespace RSGPaper.QuarticCopySpan

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticComplementPairs
open QuarticSliceLayout
open QuarticSliceCoefficients
open QuarticSliceRead
open QuarticDataTensor
open QuarticCoreCoordinates

variable {side : ℕ}

theorem field_larger (side : ℕ) (positive : 0 < side) :
    ∃ x : FieldAt side, x ≠ 0 ∧ x ≠ 1 := by
  classical
  let _ := Fintype.ofFinite (FieldAt side)
  by_contra h
  push Not at h
  have contain : (Finset.univ : Finset (FieldAt side)) ⊆ {0,1} := by
    intro x _
    have sides : x = 0 ∨ x = 1 := by
      by_cases at_zero : x = 0
      · exact Or.inl at_zero
      · exact Or.inr (h x at_zero)
    simpa using sides
  have sizes := Finset.card_le_card contain
  have size : Fintype.card (FieldAt side) = 2^(side+1) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 (side+1) (Nat.succ_ne_zero side)
  rw [Finset.card_univ,size,Finset.card_insert_of_notMem (by simp),Finset.card_singleton] at sizes
  have big : 2^1 < 2^(side+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

end RSGPaper.QuarticCopySpan

end

section

set_option autoImplicit false
set_option maxHeartbeats 1880000

noncomputable section

namespace RSGPaper.QuarticNormalizationData

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticLocalProfiles
open QuarticCanonicalResidual
open QuarticNativeWitnessSpace
open QuarticProjectedData
open QuarticSecondCorrection
open QuarticDataTensor

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem double_shape (f : Position side → Label side) (p : Coefficients (dataWidth side))
    (L : Position side →ₗ[Bit] Position side) (shape : Shape f p L) (a b x : Position side) :
    Δ a (Δ b f) x =
      (Δ a (Δ b (QuarticCanonicalData.profile p)) x,QuarticFirstPolar.polar b a,nativePolar (dataWidth side) b a) := by
  have repr : f = fun x => (QuarticCanonicalData.profile p x,firstProfile side x,
      QuarticNativeSecond.profile (dataWidth side) x+L x) := funext shape
  rw [repr]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact first_double a b x
    · let g := fun x => QuarticNativeSecond.profile (dataWidth side) x+L x
      have constant := double_of_affine (Δ b g) (g b) (nativePolar (dataWidth side) b)
        (corrected_difference (dataWidth side) g L (fun _ => rfl) b) a x
      exact constant

theorem triple_shape (f : Position side → Label side) (p : Coefficients (dataWidth side))
    (L : Position side →ₗ[Bit] Position side) (shape : Shape f p L) (degree : HomogeneousBound p)
    (a b c x : Position side) :
    Δ a (Δ b (Δ c f)) x = (tensor p (read side a) (read side b) (read side c),0,0) := by
  have h := funext (double_shape f p L shape b c)
  rw [h]
  apply Prod.ext
  · exact data_third p degree a b c x
  · apply Prod.ext
    · exact QuarticCayley.double _
    · exact QuarticCayley.double _

end RSGPaper.QuarticNormalizationData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticNormalizationFirst

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizationData
open QuarticNativeWitnessSpace
open QuarticNativeSecond
open QuarticSecondCorrection
open QuarticFirstGuardRows
open QuarticFirstCorrection
open QuarticLocalProfiles

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem second_polar_right_zero (a b : Position side)
    (zero : projection (dataWidth side) a = 0) : nativePolar (dataWidth side) b a = 0 := by
  unfold nativePolar
  simp only [LinearMap.comp_apply,zero,map_zero]

theorem second_polar_left_zero (a b : Position side)
    (zero : projection (dataWidth side) b = 0) : nativePolar (dataWidth side) b a = 0 := by
  unfold nativePolar
  simp only [LinearMap.comp_apply,zero]
  have z : QuarticSecondPolar.secondPolar 0 (projection (dataWidth side) a) = 0 := by
    rcases projection (dataWidth side) a with ⟨j,u,n⟩
    simp [QuarticSecondPolar.secondPolar]
  change embedding (dataWidth side) (QuarticSecondPolar.secondPolar 0 (projection (dataWidth side) a)) = 0
  rw [z,map_zero]

theorem first_constants (S : Submodule Bit (Position side → Label side)) (closed : DifferenceClosed S)
    (f : Position side → Label side) (start : ∀ a, Δ a f ∈ S)
    (p : Coefficients (dataWidth side)) (L : Position side →ₗ[Bit] Position side)
    (shape : Shape f p L) (z : Position side) :
    ((0,z,0) : Label side) ∈ constants S := by
  have from_pair (a b z : Position side) (first : QuarticFirstPolar.polar b a = z)
      (second : nativePolar (dataWidth side) b a = 0) : ((0,z,0) : Label side) ∈ constants S := by
    change (fun _ => (0,z,0)) ∈ S
    have representation : Δ a (Δ b f) = fun _ => (0,z,0) := by
      funext x
      rw [double_shape f p L shape,kills_data_at_second_polar p a b x second,first,second]
    rw [← representation]
    exact closed _ (start b) a
  have not_w : projection (dataWidth side) (wAxis (firstWidth side)) = 0 := by
    change positionFields (dataWidth side) (0 : U side) = 0
    exact map_zero _
  have not_v (i : Fin (firstWidth side)) : projection (dataWidth side) (vAxis i) = 0 := by
    change positionFields (dataWidth side) (0 : U side) = 0
    exact map_zero _
  let insertFirst : Position side →ₗ[Bit] Label side := (LinearMap.inr Bit _ _).comp (LinearMap.inl Bit _ _)
  have units : unitDirections (firstWidth side) ⊆ (constants S).comap insertFirst := by
    intro u in_units
    rcases in_units with (⟨i,rfl⟩ | ⟨i,rfl⟩) | high
    · exact from_pair (vAxis i) (wAxis (firstWidth side)) (uAxis i) (polar_w (vAxis i))
        (second_polar_right_zero _ _ (not_v i))
    · exact from_pair (uAxis i) (wAxis (firstWidth side)) (vAxis i) (polar_w (uAxis i))
        (second_polar_left_zero _ _ not_w)
    · have equal : u = wAxis (firstWidth side) := Set.mem_singleton_iff.mp high
      subst u
      let i : Fin (firstWidth side) := ⟨0,by have positive := geometric_width side; omega⟩
      have report : QuarticFirstPolar.polar (uAxis i) (vAxis i) = wAxis (firstWidth side) := by
        rw [polar_u]
        simp [vAxis,wAxis,BooleanMonomials.indicator]
      exact from_pair (vAxis i) (uAxis i) (wAxis (firstWidth side)) report (second_polar_right_zero _ _ (not_v i))
  have top : (⊤ : Submodule Bit (Position side)) ≤ (constants S).comap insertFirst :=
    QuarticPrimaryLayout.unit_span (firstWidth side) ▸ Submodule.span_le.mpr units
  exact top Submodule.mem_top

end RSGPaper.QuarticNormalizationFirst

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

noncomputable section

namespace RSGPaper.QuarticFieldDualSpan

open QuarticSecondPolar

local notation "K" => ZMod 2

variable {F : Type} [Field F] [CharP F 2] [Algebra K F] {n : ℕ}

theorem dual_eval (basis : Module.Basis (Fin n) K F) (ℓ : Dual F →ₗ[K] K) :
    ∃ z : F, ∀ α : Dual F, ℓ α = α z := by
  let z := ∑ i, ℓ (basis.dualBasis i) • basis i
  refine ⟨z,fun α => ?_⟩
  have sum := congrArg ℓ (basis.dualBasis.sum_repr α)
  simp only [map_sum,map_smul,smul_eq_mul] at sum
  rw [← sum]
  unfold z
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.Basis.dualBasis_repr]
  exact mul_comm _ _

theorem forms_span (basis : Module.Basis (Fin n) K F) (larger : ∃ x : F, x ≠ 0 ∧ x ≠ 1) :
    Submodule.span K {s : Dual F | ∃ u : F, ∃ α : Dual F, s = α.comp (fieldPolar u)} = ⊤ := by
  let S := Submodule.span K {s : Dual F | ∃ u : F, ∃ α : Dual F, s = α.comp (fieldPolar u)}
  apply top_unique
  intro f _
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S f).mp
  intro ℓ member
  obtain ⟨z,reads⟩ := dual_eval basis ℓ
  have inKernel (x : F) : fieldPolar x z = 0 := by
    apply basis.repr.injective
    apply Finsupp.ext
    intro i
    have belong : (basis.dualBasis i).comp (fieldPolar x) ∈ S := Submodule.subset_span ⟨x,_,rfl⟩
    have zero := (Submodule.mem_dualAnnihilator (W := S) ℓ).mp member _ belong
    rw [reads] at zero
    change (basis.dualBasis i) (fieldPolar x z) = 0 at zero
    rw [Module.Basis.dualBasis_apply] at zero
    rw [map_zero,Finsupp.zero_apply]
    exact zero
  have one : z = 0 ∨ z = 1 :=
    (QuarticField.cubicPolar_kernel (one_ne_zero : (1 : F) ≠ 0)).mp (inKernel 1)
  obtain ⟨x,x_nonzero,not_one⟩ := larger
  have other : z = 0 ∨ z = x := (QuarticField.cubicPolar_kernel x_nonzero).mp (inKernel x)
  have zero : z = 0 := by
    rcases one with h|h
    · exact h
    · rcases other with h₀|hx
      · exact h₀
      · exact (not_one (hx.symm.trans h)).elim
  rw [reads,zero,map_zero]

end RSGPaper.QuarticFieldDualSpan

end

section

set_option autoImplicit false
set_option maxHeartbeats 1660000

noncomputable section

namespace RSGPaper.QuarticSecondSupport

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNativeSecond
open QuarticGuardTable
open QuarticGuardLaws
open QuarticNormalizeGuards
open QuarticGraphSteps (Channel)

variable {side : ℕ}

def finalBlock (side : ℕ) : QuarticSecondPolar.Gradient (E (dataWidth side)) →ₗ[Bit] E (dataWidth side) :=
  (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)

def allowed (side : ℕ) : Submodule Bit (Position side) :=
  (finalBlock side).ker.map (embedding (dataWidth side))

theorem member_iff (x : Position side) :
    x ∈ allowed side ↔ ∃ y : QuarticSecondPolar.Gradient (E (dataWidth side)),
      y.2.2 = 0 ∧ embedding (dataWidth side) y = x := Iff.rfl

end RSGPaper.QuarticSecondSupport

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable section

namespace RSGPaper.QuarticNormalizationSecond

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizationData
open QuarticNativeWitnessSpace
open QuarticNativeSecond
open QuarticSecondCorrection
open QuarticLocalProfiles
open QuarticProjectedData
open QuarticFieldCoordinates

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

abbrev EAt (side : ℕ) := E (dataWidth side)
abbrev Grad (side : ℕ) := QuarticSecondPolar.Gradient (EAt side)

def location (v : QuarticSecondPolar.Position (EAt side)) : Position side :=
  ((positionFields (dataWidth side)).symm v,0,0)

theorem projection_location (v : QuarticSecondPolar.Position (EAt side)) :
    projection (dataWidth side) (location v) = v := (positionFields (dataWidth side)).apply_symm_apply v

theorem first_polar_zero (v w : QuarticSecondPolar.Position (EAt side)) :
    QuarticFirstPolar.polar (location v) (location w) = 0 := by
  simp [location,QuarticFirstPolar.polar,CubicGauge.dot]

theorem padding_read (v : EAt side) (padded : v ∈ padding (dataWidth side)) :
    readField v = (0 : Data side) := by
  obtain ⟨z,rfl⟩ := padded
  funext i
  change (coordinates (fieldWidth (dataWidth side)) _).symm
    (coordinates (fieldWidth (dataWidth side)) _ ((splitCube (dataWidth side) (dataWidth side+3)).symm (0,z)))
      (i.castAdd (dataWidth side+3)) = 0
  rw [LinearEquiv.symm_apply_apply]
  simp [splitCube]

def insertSecond (side : ℕ) : Grad side →ₗ[Bit] Label side :=
  (LinearMap.inr Bit _ _).comp ((LinearMap.inr Bit _ _).comp (embedding (dataWidth side)))

def insertZ (side : ℕ) : EAt side →ₗ[Bit] Grad side :=
  (LinearMap.inr Bit _ _).comp (LinearMap.inl Bit _ _)

def insertJ (side : ℕ) : QuarticSecondPolar.Dual (EAt side) →ₗ[Bit] Grad side :=
  LinearMap.inl Bit _ _

theorem field_larger (side : ℕ) : ∃ x : EAt side, x ≠ 0 ∧ x ≠ 1 := by
  let n := 2*dataWidth side+2
  have size : fieldWidth (dataWidth side) = n+1 := by unfold n fieldWidth; omega
  change ∃ x : BinaryField (fieldWidth (dataWidth side)), x ≠ 0 ∧ x ≠ 1
  rw [size]
  exact QuarticCopySpan.field_larger n (by unfold n; omega)

theorem second_constants (S : Submodule Bit (Position side → Label side)) (closed : DifferenceClosed S)
    (f : Position side → Label side) (start : ∀ a, Δ a f ∈ S)
    (p : Coefficients (dataWidth side)) (L : Position side →ₗ[Bit] Position side)
    (shape : Shape f p L) (q : Position side) (allowed : q ∈ QuarticSecondSupport.allowed side) :
    ((0,0,q) : Label side) ∈ constants S := by
  have from_pair (a b : Position side) (no_data : read side a = 0)
      (no_first : QuarticFirstPolar.polar b a = 0) (g : Grad side)
      (value : nativePolar (dataWidth side) b a = embedding (dataWidth side) g) :
      insertSecond side g ∈ constants S := by
    change (fun _ => (0,0,embedding (dataWidth side) g)) ∈ S
    have report : Δ a (Δ b f) = fun _ => (0,0,embedding (dataWidth side) g) := by
      funext x
      rw [double_shape f p L shape,data_double,no_data,delta_zero_dir,no_first,value]
    rw [← report]
    exact closed _ (start b) a
  let out := (constants S).comap (insertSecond side)
  have fullZ : (⊤ : Submodule Bit (EAt side)) ≤ out.comap (insertZ side) := by
    rw [← padding_polars (dataWidth side)]
    apply Submodule.span_le.mpr
    rintro _ ⟨r,small_r,s,small_s,rfl⟩
    let a := location (side := side) (s,0,0)
    let b := location (side := side) (r,0,0)
    have zero : read side a = 0 := by
      rw [← field_read a,jField,projection_location]
      exact padding_read s small_s
    have final : nativePolar (dataWidth side) b a =
        embedding (dataWidth side) (insertZ side (QuarticField.cubicPolar r s)) := by
      change embedding (dataWidth side)
        (QuarticSecondPolar.secondPolar (projection (dataWidth side) b) (projection (dataWidth side) a)) = _
      rw [show projection (dataWidth side) b = (r,0,0) from projection_location _,
        show projection (dataWidth side) a = (s,0,0) from projection_location _]
      congr 1
    exact from_pair a b zero (first_polar_zero _ _) _ final
  have fullJ : (⊤ : Submodule Bit (QuarticSecondPolar.Dual (EAt side))) ≤ out.comap (insertJ side) := by
    rw [← QuarticFieldDualSpan.forms_span (basis (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)) (field_larger side)]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,α,rfl⟩
    let a := location (side := side) (0,α,0)
    let b := location (side := side) (u,0,0)
    have zero : read side a = 0 := by
      rw [← field_read a,jField,projection_location]
      exact field_zero
    have final : nativePolar (dataWidth side) b a =
        embedding (dataWidth side) (insertJ side (α.comp (QuarticSecondPolar.fieldPolar u))) := by
      change embedding (dataWidth side)
        (QuarticSecondPolar.secondPolar (projection (dataWidth side) b) (projection (dataWidth side) a)) = _
      rw [show projection (dataWidth side) b = (u,0,0) from projection_location _,
        show projection (dataWidth side) a = (0,α,0) from projection_location _]
      congr 1
      simp [QuarticSecondPolar.secondPolar,insertJ]
    exact from_pair a b zero (first_polar_zero _ _) _ final
  obtain ⟨⟨j,z,n⟩,zero,rfl⟩ := (QuarticSecondSupport.member_iff q).mp allowed
  change n = 0 at zero
  subst n
  have j_mem : insertJ side j ∈ out := fullJ Submodule.mem_top
  have z_mem : insertZ side z ∈ out := fullZ Submodule.mem_top
  have summed : insertJ side j+insertZ side z ∈ out := out.add_mem j_mem z_mem
  have equal : insertJ side j+insertZ side z = ((j,z,0) : Grad side) := by
    change (j,0,0)+(0,z,0) = _
    simp
  rwa [equal] at summed

theorem label_constants (S : Submodule Bit (Position side → Label side)) (closed : DifferenceClosed S)
    (f : Position side → Label side) (start : ∀ a, Δ a f ∈ S)
    (p : Coefficients (dataWidth side)) (L : Position side →ₗ[Bit] Position side)
    (shape : Shape f p L) (degree : QuarticDataTensor.HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticSliceRead.QuarticEntries p weight) (positive : 0 < side) (z : Label side)
    (allowed : z.2.2 ∈ QuarticSecondSupport.allowed side) : z ∈ constants S := by
  have data := all_data_constants S closed f start p L shape degree weight entries positive z.1
  have one := QuarticNormalizationFirst.first_constants S closed f start p L shape z.2.1
  have two := second_constants S closed f start p L shape z.2.2 allowed
  have sum := (constants S).add_mem ((constants S).add_mem data one) two
  have equal : ((z.1,0,0) : Label side)+(0,z.2.1,0)+(0,0,z.2.2) = z := by
    rcases z with ⟨data,F1,F2⟩
    simp
  rwa [equal] at sum

end RSGPaper.QuarticNormalizationSecond

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

noncomputable section

namespace RSGPaper.QuarticCancellation

open BooleanMonomials
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticNormalizationData
open QuarticNativeWitnessSpace
open QuarticProjectedData
open QuarticCoreHyperplane
open QuarticDataTensor
open QuarticSecondCorrection

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem polar_supported (a b : Position side) :
    nativePolar (dataWidth side) a b ∈ QuarticSecondSupport.allowed side :=
  (QuarticSecondSupport.member_iff _).mpr ⟨_,rfl,rfl⟩

theorem can_cancel_proved (S : Submodule Bit (Position side → Label side)) (closed : DifferenceClosed S)
    (f : Position side → Label side) (start : ∀ a, Δ a f ∈ S)
    (p : Coefficients (dataWidth side)) (L : Position side →ₗ[Bit] Position side)
    (shape : Shape f p L) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticSliceRead.QuarticEntries p weight) (positive : 0 < side)
    (a : Position side) : contracted p (read side a) ≤ attainable S a := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,c,rfl⟩
  let v := Δ (lift side b) (Δ (lift side c) f)
  have v_mem : v ∈ S := closed _ (start (lift side c)) (lift side b)
  have second : (v 0).2.2 ∈ QuarticSecondSupport.allowed side := by
    change (Δ (lift side b) (Δ (lift side c) f) 0).2.2 ∈ _
    rw [double_shape f p L shape]
    exact polar_supported _ _
  have c_mem : (fun _ => v 0) ∈ S :=
    QuarticNormalizationSecond.label_constants S closed f start p L shape degree weight entries positive (v 0) second
  refine ⟨v+(fun _ => v 0),S.add_mem v_mem c_mem,?_⟩
  constructor
  · exact QuarticCayley.double (v 0)
  constructor
  · intro x
    change (v x).2+(v 0).2 = 0
    have same : (v x).2 = (v 0).2 := by
      change (Δ (lift side b) (Δ (lift side c) f) x).2 =
        (Δ (lift side b) (Δ (lift side c) f) 0).2
      rw [double_shape f p L shape,double_shape f p L shape]
    rw [same,QuarticCayley.double]
  · have reads : ((v+(fun _ : Position side => v 0)) : Position side → Label side) a = Δ a v 0 := by
      change v a+v 0 = v (0+a)+v 0
      rw [zero_add]
    rw [reads]
    unfold v
    rw [triple_shape f p L shape degree,lift_at,lift_at]

end RSGPaper.QuarticCancellation

end

theorem solution :
∀ {side : ℕ}
  (S :
    Submodule RSGPaper.BooleanMonomials.Bit
      (RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side)),
  RSGPaper.QuarticNormalizationData.DifferenceClosed S →
    ∀ (f : RSGPaper.QuarticLiteralDirection.Position side → RSGPaper.QuarticCanonicalProfiles.Label side),
      (∀ (a : RSGPaper.QuarticLiteralDirection.Position side), RSGPaper.QuarticJointGuards.delta a f ∈ S) →
        ∀ (p : RSGPaper.BooleanMonomials.Coefficients (RSGPaper.QuarticChannelLayout.dataWidth side))
          (L :
            RSGPaper.QuarticLiteralDirection.Position side →ₗ[RSGPaper.BooleanMonomials.Bit]
              RSGPaper.QuarticLiteralDirection.Position side),
          RSGPaper.QuarticNormalizationData.Shape f p L →
            RSGPaper.QuarticDataTensor.HomogeneousBound p →
              ∀ (weight : RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.BooleanMonomials.Bit),
                RSGPaper.QuarticSliceRead.QuarticEntries p weight →
                  0 < side →
                    ∀ (a : RSGPaper.QuarticLiteralDirection.Position side),
                      RSGPaper.QuarticCoreHyperplane.contracted p ((RSGPaper.QuarticProjectedData.read side) a) ≤
                        RSGPaper.QuarticCancellation.attainable S a := by
  exact RSGPaper.QuarticCancellation.can_cancel_proved
#print axioms solution
