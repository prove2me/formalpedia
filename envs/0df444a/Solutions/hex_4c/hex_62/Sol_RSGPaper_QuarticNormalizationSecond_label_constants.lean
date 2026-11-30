-- Prove2me | solution 1 for RSGPaper.QuarticNormalizationSecond.label_constants
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:12:53.244144+00:00
-- url     : https://prove2.me/submissions/83264a4c-116a-455f-9a06-0e0e58a64edf

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Theorems.hex_dc.hex_a4.Thm_RSGPaper_QuarticCopySpan_data_span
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
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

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
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticFirstPolar

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan

variable {m : ℕ}

theorem dot_swap (u v : Cube m) : dot u v = dot v u := by
  simp only [dot]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dot_left_add (u v z : Cube m) : dot (u+v) z = dot u z+dot v z := by
  rw [dot_swap (u+v),dot_right_add,dot_swap z u,dot_swap z v]

private theorem distribute_quadratic {A : Type} [AddCommGroup A] [Module Bit A] (x y : A) (s t : Bit) :
    (s+t) • (x+y) + s•x + t•y = s•y + t•x := by
  rw [add_smul,smul_add,smul_add]
  calc
    _ = s•y+t•x+(s•x+s•x)+(t•y+t•y) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero]

theorem polar_eq (a b : Position m) : quadratic (a+b) + quadratic a + quadratic b = polar a b := by
  rcases a with ⟨u,v,s⟩
  rcases b with ⟨x,y,t⟩
  change ((s+t)•(v+y)+s•v+t•y, (s+t)•(u+x)+s•u+t•x,
    dot (u+x) (v+y)+dot u v+dot x y) = (s•y+t•v,s•x+t•u,dot u y+dot x v)
  rw [distribute_quadratic,distribute_quadratic,dot_left_add,dot_right_add,dot_right_add]
  have repeats : ∀ z : Bit, z+z=0 := by decide
  have last : dot u v + dot u y + (dot x v + dot x y) + dot u v + dot x y =
      dot u y + dot x v := by
    calc
      _ = dot u y+dot x v+(dot u v+dot u v)+(dot x y+dot x y) := by abel
      _ = _ := by rw [repeats,repeats,add_zero,add_zero]
  rw [last]

end RSGPaper.QuarticFirstPolar

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticGuardRows

open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

variable {m : ℕ}

def firstPolarMap (a : Position m) : Position m →ₗ[Bit] Position m where
  toFun := polar a
  map_add' b c := by
    change
      (a.2.2 • (b.2.1+c.2.1) + (b.2.2+c.2.2) • a.2.1,
        a.2.2 • (b.1+c.1) + (b.2.2+c.2.2) • a.1,
        CubicGauge.dot a.1 (b.2.1+c.2.1) + CubicGauge.dot (b.1+c.1) a.2.1) = _
    rw [dot_right_add,dot_left_add]
    simp only [smul_add,add_smul,polar,Prod.mk_add_mk,Prod.mk.injEq]
    exact ⟨by abel, by abel, by abel⟩
  map_smul' z b := by
    have cases : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
    rcases cases z with rfl | rfl <;> simp [polar,CubicGauge.dot]

end RSGPaper.QuarticGuardRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace RSGPaper.QuarticNormalizeProfile

open RSGRecognition
open BooleanMonomials
open QuarticDirectionSpan
open QuarticFirstPolar

def polarization {A B : Type} [Add A] [Add B] (f : A → B) (a b : A) : B :=
  f (a+b)+f a+f b

variable {k : ℕ}

def crossMap (M : Cube k →ₗ[Bit] Cube k) : Position k →ₗ[Bit] Position k where
  toFun p := (M p.2.1, M p.1, 0)
  map_add' p q := by
    change (M (p.2.1+q.2.1), M (p.1+q.1), (0 : Bit)) =
      (M p.2.1+M q.2.1,M p.1+M q.1,(0 : Bit)+0)
    rw [map_add,map_add,add_zero]
  map_smul' a p := by
    change (M (a•p.2.1),M (a•p.1),(0 : Bit)) = (a•M p.2.1,a•M p.1,a•(0 : Bit))
    rw [map_smul,map_smul,smul_zero]

theorem profile_polar (M : Cube k →ₗ[Bit] Cube k) (a b : Position k) :
    polarization (profile M) a b = polar a b := by
  change quadratic (a+b)+crossMap M (a+b)+(quadratic a+crossMap M a)+
    (quadratic b+crossMap M b) = _
  rw [map_add]
  calc
    _ = (quadratic (a+b)+quadratic a+quadratic b) +
        (crossMap M a+crossMap M a)+(crossMap M b+crossMap M b) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero,polar_eq]

end RSGPaper.QuarticNormalizeProfile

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

theorem cubicPolar_is_polar [CharP F 2] (a b : F) :
    (a + b) ^ 3 + a ^ 3 + b ^ 3 = cubicPolar a b := by
  unfold cubicPolar
  have sum : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    calc
      _ = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  rw [pow_succ, sum, add_mul]
  calc
    _ = a * b * (a + b) + (a ^ 3 + a ^ 3) + (b ^ 3 + b ^ 3) := by ring
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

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

namespace RSGPaper.QuarticSecondPolar

open QuarticField

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

theorem squarefree_polar (linear : F →ₗ[K] F) (a b : F) :
    squarefreePart linear (a+b) + squarefreePart linear a + squarefreePart linear b =
      fieldPolar a b := by
  change ((a+b)^3+linear (a+b)) + (a^3+linear a) + (b^3+linear b) = cubicPolar a b
  rw [map_add,← cubicPolar_is_polar]
  calc
    _ = (a+b)^3+a^3+b^3+(linear a+linear a)+(linear b+linear b) := by abel
    _ = _ := by rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero,add_zero]

theorem second_polar_correct (linear : F →ₗ[K] F) (a b : Position F) :
    secondProfile linear (a+b)+secondProfile linear a+secondProfile linear b = secondPolar a b := by
  rcases a with ⟨x,f,n⟩
  rcases b with ⟨y,g,m⟩
  apply Prod.ext
  · apply DFunLike.ext
    intro z
    change (f+g) (fieldPolar (x+y) z)+f (fieldPolar x z)+g (fieldPolar y z) =
      f (fieldPolar y z)+g (fieldPolar x z)
    simp only [map_add,LinearMap.add_apply]
    calc
      _ = f (fieldPolar y z)+g (fieldPolar x z)+
        (f (fieldPolar x z)+f (fieldPolar x z))+(g (fieldPolar y z)+g (fieldPolar y z)) := by abel
      _ = _ := by simp only [CharTwo.add_self_eq_zero,add_zero]
  · apply Prod.ext
    · change (squarefreePart linear (x+y)+(n+m))+(squarefreePart linear x+n)+
        (squarefreePart linear y+m) = fieldPolar x y
      calc
        _ = squarefreePart linear (x+y)+squarefreePart linear x+squarefreePart linear y+(n+n)+(m+m) := by abel
        _ = _ := by rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero,add_zero,squarefree_polar]
    · change (0 : F)+0+0 = 0
      simp

end RSGPaper.QuarticSecondPolar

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
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticDifferenceDegree

open BooleanMonomials

variable {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]

def Kills : ℕ → (A → Bit) → Prop
  | 0,f => f = 0
  | n+1,f => ∀ a, Kills n (QuarticJointGuards.delta a f)

def shift (a : A) (f : A → Bit) : A → Bit := fun x => f (x+a)

theorem delta_zero (a : A) : QuarticJointGuards.delta a (0 : A → Bit) = 0 := by
  funext x
  change (0 : Bit)+0=0
  simp

theorem kills_zero (n : ℕ) : Kills n (0 : A → Bit) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    intro a
    rw [delta_zero]
    exact ih

theorem kills_later (n : ℕ) (f : A → Bit) (h : Kills n f) : Kills (n+1) f := by
  induction n generalizing f with
  | zero =>
    change f = 0 at h
    rw [h]
    exact kills_zero _
  | succ n ih =>
    intro a
    exact ih _ (h a)

theorem kills_mono (n m : ℕ) (h : n ≤ m) (f : A → Bit) (hf : Kills n f) : Kills m f := by
  induction m, h using Nat.le_induction with
  | base => exact hf
  | succ m _ ih => exact kills_later m f ih

theorem delta_add (a : A) (f g : A → Bit) : QuarticJointGuards.delta a (f+g) = QuarticJointGuards.delta a f+QuarticJointGuards.delta a g := by
  funext x
  change f (x+a)+g (x+a)+(f x+g x) = f (x+a)+f x+(g (x+a)+g x)
  abel

theorem kills_add (n : ℕ) (f g : A → Bit) (hf : Kills n f) (hg : Kills n g) : Kills n (f+g) := by
  induction n generalizing f g with
  | zero =>
    change f = 0 at hf
    change g = 0 at hg
    change f+g=0
    simp [hf,hg]
  | succ n ih =>
    intro a
    rw [delta_add]
    exact ih _ _ (hf a) (hg a)

theorem delta_shift (a b : A) (f : A → Bit) : QuarticJointGuards.delta b (shift a f) = shift a (QuarticJointGuards.delta b f) := by
  funext x
  simp only [QuarticJointGuards.delta,shift,add_assoc,add_comm a b]

theorem kills_shift (n : ℕ) (a : A) (f : A → Bit) (hf : Kills n f) : Kills n (shift a f) := by
  induction n generalizing f with
  | zero =>
    change f=0 at hf
    subst f
    rfl
  | succ n ih =>
    intro b
    rw [delta_shift]
    exact ih _ (hf b)

theorem delta_product (a : A) (f g : A → Bit) :
    QuarticJointGuards.delta a (f*g) = QuarticJointGuards.delta a f * shift a g + f * QuarticJointGuards.delta a g := by
  funext x
  change f (x+a)*g (x+a)+f x*g x =
    (f (x+a)+f x)*g (x+a)+f x*(g (x+a)+g x)
  calc
    _ = f (x+a)*g (x+a)+f x*g x+(f x*g (x+a)+f x*g (x+a)) := by
      rw [QuarticCayley.double,add_zero]
    _ = _ := by ring

theorem kills_product (m n : ℕ) (f g : A → Bit) (hf : Kills (m+1) f) (hg : Kills (n+1) g) :
    Kills (m+n+1) (f*g) := by
  have bound (total : ℕ) : ∀ m n : ℕ, m+n = total → ∀ f g : A → Bit,
      Kills (m+1) f → Kills (n+1) g → Kills (m+n+1) (f*g) := by
    induction total using Nat.strong_induction_on with
    | h total smaller =>
      intro p q sum u v hu hv a
      rw [delta_product]
      apply kills_add
      · cases p with
        | zero =>
          have vanish : QuarticJointGuards.delta a u = 0 := hu a
          rw [vanish,zero_mul]
          exact kills_zero _
        | succ p =>
          have lower := smaller (p+q) (by omega) p q rfl (QuarticJointGuards.delta a u)
            (shift a v) (hu a) (kills_shift _ a v hv)
          simpa only [Nat.succ_add] using lower
      · cases q with
        | zero =>
          have vanish : QuarticJointGuards.delta a v = 0 := hv a
          rw [vanish,mul_zero]
          exact kills_zero _
        | succ q => exact smaller (p+q) (by omega) p q rfl u (QuarticJointGuards.delta a v) hu (hv a)
  exact bound (m+n) m n rfl f g hf hg

theorem kills_constant (c : Bit) : Kills 1 (fun _ : A => c) := by
  intro a
  funext x
  exact QuarticCayley.double c

theorem kills_linear (f : A →ₗ[Bit] Bit) : Kills 2 f := by
  intro a
  have constant : QuarticJointGuards.delta a f = fun _ => f a := by
    funext x
    simp only [QuarticJointGuards.delta,map_add]
    rw [add_right_comm,QuarticCayley.double,zero_add]
  rw [constant]
  exact kills_constant _

theorem kills_smul (n : ℕ) (c : Bit) (f : A → Bit) (h : Kills n f) : Kills n (c•f) := by
  have bit : ∀ b : Bit, b=0 ∨ b=1 := by decide
  rcases bit c with rfl | rfl
  · rw [zero_smul]
    exact kills_zero _
  · rwa [one_smul]

theorem kills_sum {I : Type} (n : ℕ) (s : Finset I) (f : I → A → Bit)
    (h : ∀ i ∈ s, Kills n (f i)) : Kills n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (kills_zero n : Kills n (0 : A → Bit))
  | @insert i s outside ih =>
    rw [Finset.sum_insert outside]
    exact kills_add n _ _ (h i (Finset.mem_insert_self _ _)) (ih fun j mem => h j (Finset.mem_insert_of_mem mem))

theorem kills_product_linear {I : Type} (s : Finset I) (forms : I → A →ₗ[Bit] Bit) :
    Kills (s.card+1) (∏ i ∈ s, (forms i : A → Bit)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_add,Finset.prod_empty]
    change Kills 1 (fun _ : A => (1 : Bit))
    exact kills_constant 1
  | @insert i s outside ih =>
    rw [Finset.prod_insert outside,Finset.card_insert_of_notMem outside]
    simpa only [Nat.one_add] using kills_product 1 s.card _ _ (kills_linear (forms i)) ih

variable {k : ℕ}

theorem kills_monomial (s : Finset (Fin k)) : Kills (s.card+1) (monomial s) := by
  have expand : monomial s = ∏ i ∈ s, (LinearMap.proj i : Cube k →ₗ[Bit] Bit).toFun := by
    funext x
    simp [monomial,Finset.prod_apply,LinearMap.proj_apply]
  rw [expand]
  exact kills_product_linear s (fun i => LinearMap.proj i)

theorem kills_eval (c : Coefficients k) (degree : ℕ) (bound : ∀ s, degree < s.card → c s = 0) :
    Kills (degree+1) (eval c) := by
  have expand : eval c = ∑ s : Finset (Fin k), c s • monomial s := by
    funext x
    simp [eval,Finset.sum_apply,smul_eq_mul]
  rw [expand]
  apply kills_sum
  intro s _
  by_cases good : s.card ≤ degree
  · exact kills_smul _ _ _ (kills_mono _ _ (Nat.add_le_add_right good 1) _ (kills_monomial s))
  · rw [bound s (Nat.lt_of_not_ge good),zero_smul]
    exact kills_zero _

theorem kills_gradient (c : Coefficients k) (degree : ℕ) (bound : ∀ s, degree+1 < s.card → c s = 0)
    (i : Fin k) : Kills (degree+1) (fun x => CubicGauge.gradient c x i) := by
  change Kills (degree+1) (eval (derivative i c))
  apply kills_eval
  intro s large
  unfold derivative
  split
  · rfl
  · rename_i outside
    apply bound
    rw [Finset.card_insert_of_notMem outside]
    omega

end RSGPaper.QuarticDifferenceDegree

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

variable {m : ℕ}

theorem canonical_difference (M : Cube m →ₗ[Bit] Cube m) (a x : Position m) :
    profile M (x+a)+profile M x = profile M a+polar a x := by
  have polarRead := QuarticNormalizeProfile.profile_polar M a x
  change profile M (a+x)+profile M a+profile M x = polar a x at polarRead
  calc
    _ = profile M (x+a)+profile M x+(profile M a+profile M a) := by
      rw [QuarticCayley.double,add_zero]
    _ = profile M a+(profile M (a+x)+profile M a+profile M x) := by
      rw [add_comm x a]
      abel
    _ = _ := by rw [polarRead]

end RSGPaper.QuarticNativeCorrection

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticSecondProfile

open QuarticField
open QuarticSecondPolar
open QuarticNativeCorrection
open QuarticFirstPolar

variable {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

local notation "K" => ZMod 2

theorem difference (linear : F →ₗ[K] F) (a x : Position F) :
    secondProfile linear (x+a)+secondProfile linear x = secondProfile linear a+secondPolar a x := by
  have pol := second_polar_correct linear a x
  calc
    _ = secondProfile linear (x+a)+secondProfile linear x+(secondProfile linear a+secondProfile linear a) := by
      rw [QuarticCayley.double,add_zero]
    _ = secondProfile linear a+(secondProfile linear (a+x)+secondProfile linear a+secondProfile linear x) := by
      rw [add_comm x a]
      abel
    _ = _ := by rw [pol]

variable {m : ℕ}

theorem native_difference (P : QuarticDirectionSpan.Position m →ₗ[K] Position F)
    (embed : Gradient F →ₗ[K] QuarticDirectionSpan.Position m) (linear : F →ₗ[K] F)
    (a x : QuarticDirectionSpan.Position m) :
    native P embed linear (x+a)+native P embed linear x = native P embed linear a+embed (secondPolar (P a) (P x)) := by
  unfold native
  rw [map_add P,← map_add embed,difference,map_add embed]

end RSGPaper.QuarticSecondProfile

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
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticThirdDerivatives

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree
open QuarticTripleGuard

variable {k : ℕ}

theorem constant (f : Cube k → Bit) (degree : Kills 4 f) (a b c x : Cube k) : mixed f a b c x = value f a b c := by
  have disappear : direction x (mixed f a b c) = 0 := degree c b a x
  have at_zero := congrFun disappear (0 : Cube k)
  change mixed f a b c (0+x)+mixed f a b c 0 = 0 at at_zero
  rw [zero_add] at at_zero
  exact add_right_cancel (at_zero.trans (QuarticCayley.double _).symm)

end RSGPaper.QuarticThirdDerivatives

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticDataTensor

open BooleanMonomials
open CubicGauge
open QuarticDifferenceDegree
open QuarticThirdDerivatives

variable {k : ℕ}

theorem coordinate_degree (p : Coefficients k) (bound : HomogeneousBound p) (i : Fin k) :
    Kills 4 (coordinate (gradient p) i) := kills_gradient p 3 bound i

theorem tensor_representation (p : Coefficients k) (bound : HomogeneousBound p) (a b c x : Cube k) :
    (fun i => mixed (coordinate (gradient p) i) a b c x) = tensor p a b c := by
  funext i
  exact constant _ (coordinate_degree p bound i) _ _ _ _

end RSGPaper.QuarticDataTensor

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

abbrev FieldAt (side : ℕ) := BinaryField (side+1)

end RSGPaper.QuarticSliceRead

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

theorem profile_delta (p : Coefficients (dataWidth side)) (a x : Position side) :
    QuarticJointGuards.delta a (profile p) x =
      QuarticJointGuards.delta (read side a) (gradient p) (read side x) := by
  unfold QuarticJointGuards.delta profile
  rw [map_add]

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

variable {F : Type} [Field F] [CharP F 2] [Algebra Bit F]

theorem canonical_difference (data : ℕ) (a x : Native data) :
    QuarticJointGuards.delta a (QuarticNativeSecond.profile data) x =
      QuarticNativeSecond.profile data a + nativePolar data a x :=
  QuarticSecondProfile.native_difference _ _ _ a x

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

theorem pull_delta {A B C : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B] [AddCommGroup C]
    (P : A →ₗ[Bit] B) (f : B → C) (a x : A) :
    QuarticJointGuards.delta a (f ∘ P) x = QuarticJointGuards.delta (P a) f (P x) := by
  change f (P (x+a))+f (P x) = f (P x+P a)+f (P x)
  rw [map_add]

theorem data_double (p : Coefficients (dataWidth side)) (a b x : Position side) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta b (QuarticCanonicalData.profile p)) x =
      QuarticJointGuards.delta (read side a) (QuarticJointGuards.delta (read side b) (gradient p)) (read side x) := by
  have h : QuarticJointGuards.delta b (QuarticCanonicalData.profile p) =
      QuarticJointGuards.delta (read side b) (gradient p) ∘ read side :=
    funext (QuarticCanonicalData.profile_delta p b)
  rw [h,pull_delta]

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

theorem double_of_affine {A B : Type} [AddCommGroup A] [Module Bit A] [AddCommGroup B] [Module Bit B]
    (f : A → B) (c : B) (L : A →ₗ[Bit] B) (shape : ∀ x, f x = c+L x) (a x : A) :
    QuarticJointGuards.delta a f x = L a := by
  unfold QuarticJointGuards.delta
  rw [shape (x+a),shape x,map_add]
  calc
    _ = L a+(c+c)+(L x+L x) := by abel
    _ = _ := by rw [QuarticCayley.double,QuarticCayley.double,add_zero,add_zero]

theorem first_double (a b x : Position side) :
    QuarticJointGuards.delta a (QuarticJointGuards.delta b (firstProfile side)) x = QuarticFirstPolar.polar b a :=
  double_of_affine _ _ (firstPolarMap b) (QuarticNativeCorrection.canonical_difference (mask side) b) a x

end RSGPaper.QuarticLocalProfiles

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticCanonicalResidual

open BooleanMonomials
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticLocalProfiles
open QuarticDifferenceDegree
open QuarticProjectedData
open QuarticDataTensor
open QuarticGraphSteps (Channel Factor)

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

theorem data_third (p : Coefficients (dataWidth side)) (bound : HomogeneousBound p) (a b c x : Position side) :
    Δ a (Δ b (Δ c (QuarticCanonicalData.profile p))) x = tensor p (read side a) (read side b) (read side c) := by
  have eq : Δ b (Δ c (QuarticCanonicalData.profile p)) =
      (Δ (read side b) (Δ (read side c) (gradient p))) ∘ read side :=
    funext (data_double p b c)
  rw [eq,pull_delta]
  exact tensor_representation p bound (read side a) (read side b) (read side c) (read side x)

end RSGPaper.QuarticCanonicalResidual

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

variable {side : ℕ}

theorem field_larger (side : ℕ) (positive : 0 < side) :
    ∃ x : FieldAt side, x ≠ 0 ∧ x ≠ 1 := by
  classical
  letI := Fintype.ofFinite (FieldAt side)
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

theorem all_data_constants (S : Submodule Bit (Position side → Label side)) (closed : DifferenceClosed S)
    (f : Position side → Label side) (start : ∀ a, Δ a f ∈ S)
    (p : Coefficients (dataWidth side)) (L : Position side →ₗ[Bit] Position side)
    (shape : Shape f p L) (degree : HomogeneousBound p) (weight : Slot side → Bit)
    (entries : QuarticSliceRead.QuarticEntries p weight) (positive : 0 < side) (z : Data side) :
    ((z,0,0) : Label side) ∈ constants S := by
  let insertData : Data side →ₗ[Bit] Label side := LinearMap.inl Bit _ _
  have spans : QuarticDataSpan.derivatives p ≤ (constants S).comap insertData := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,c,rfl⟩
    change (fun _ => (tensor p a b c,0,0)) ∈ S
    have h : Δ (lift side a) (Δ (lift side b) (Δ (lift side c) f)) = fun _ => (tensor p a b c,0,0) := by
      funext x
      rw [triple_shape f p L shape degree,lift_at,lift_at,lift_at]
    rw [← h]
    exact closed _ (closed _ (start (lift side c)) (lift side b)) (lift side a)
  rw [QuarticCopySpan.data_span p degree weight entries positive] at spans
  exact spans Submodule.mem_top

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
                    ∀ (z : RSGPaper.QuarticCanonicalProfiles.Label side),
                      z.2.2 ∈ RSGPaper.QuarticSecondSupport.allowed side →
                        z ∈ RSGPaper.QuarticNativeWitnessSpace.constants S := RSGPaper.QuarticNormalizationSecond.label_constants
#print axioms solution
