-- Prove2me | solution 1 for RSGPaper.QuarticEffectiveExport.base_generates
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T18:19:06.525484+00:00
-- url     : https://prove2.me/submissions/5164c1c3-94e7-4bf3-8c31-0d8e7754ab41

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Theorems.hex_95.hex_b2.Thm_RSGPaper_QuarticGeneratorEmit_colored_generate
import Mathlib
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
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
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Algebra.Group.Subgroup.Map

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

end RSGPaper.BooleanMonomials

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

theorem geometric_width (side : ℕ) : 2 ≤ firstWidth side := by
  unfold firstWidth nativeWidth fieldWidth
  omega

end RSGPaper.QuarticChannelLayout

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

end RSGPaper.QuarticEffectiveGraph

end

section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

namespace RSGPaper.QuarticEffectiveExport

open RSGRecognition
open QuarticEffectiveGraph
open QuarticGraphReduction
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps
open QuarticEffectiveSteps
open QuarticProfileMatrix
open QuarticGraphColors
open QuarticChannelLayout
open QuarticLabelAction
open ColorRemovalAction
open QuarticCompiledPalette (VertexAt)

variable {side : ℕ}

theorem base_generates_proved (clauses : List (Clause side)) (fuel : Word) (width : fuel.length = TableWidth side) :
    Subgroup.closure {g | g ∈ baseGenerators clauses fuel width} = colored (palette clauses) := by
  let R := QuarticCompiledPalette.rules (operations side) clauses
  let S := QuarticGuardTable.rules clauses
  let guard := QuarticEffectiveGuards.guardRows (operations side) clauses
  have rules := QuarticCompiledPalette.rules_correct (operations side) clauses
  have semantics (s : StepAt side) : Valid R s ↔ Valid S s := by
    change Valid (QuarticCompiledPalette.rules (operations side) clauses) s ↔ _
    rw [rules]
    exact QuarticGuardReindex.valid_replace _ _ s
  unfold baseGenerators
  rw [QuarticGeneratorEmit.colored_generate]
  · calc
      _ = colored (QuarticPalette.palette S) := by
        rw [rules,QuarticGuardReindex.same_colored _ _ (QuarticEffectiveGuards.same_rows (operations side) clauses)]
      _ = _ := (group_correct clauses).symm
  · intro s
    exact (mem_validSteps _ (QuarticCompiledPalette.directions_correct (operations side)) clauses s).trans
      (semantics s).symm
  · intro j
    rw [rules]
    exact QuarticPrimaryLayout.geometry_spans (layout side) (geometric_width side)
  · intro j
    rw [rules]
    exact QuarticPrimaryLayout.geometry_nonempty (layout side) (geometric_width side)
  · intro j
    rw [rules]
    exact QuarticPrimaryLayout.rows_span (layout side)

end RSGPaper.QuarticEffectiveExport

end

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)) (fuel : RSGRecognition.Word)
  (width : List.length fuel = RSGPaper.QuarticEffectiveExport.TableWidth side),
  Subgroup.closure
      {g : Equiv.Perm (RSGPaper.QuarticCompiledPalette.VertexAt side) |
        g ∈ RSGPaper.QuarticEffectiveExport.baseGenerators clauses fuel width} =
    RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticEffectiveGraph.palette clauses) := by
  exact RSGPaper.QuarticEffectiveExport.base_generates_proved
#print axioms solution
