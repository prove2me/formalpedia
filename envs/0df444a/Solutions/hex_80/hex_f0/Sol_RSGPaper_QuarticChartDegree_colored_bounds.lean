-- Prove2me | solution 1 for RSGPaper.QuarticChartDegree.colored_bounds
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:12:52.308874+00:00
-- url     : https://prove2.me/submissions/6df1efe5-a44c-4a1a-a186-cfeef33babc0

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Theorems.hex_b9.hex_69.Thm_RSGPaper_QuarticProfileDegree_primary_fourth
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
set_option maxHeartbeats 1100000

namespace RSGPaper.QuarticGraphSteps

open RSGPaper
open RSGRecognition

variable {d r : Channel → ℕ}

@[simp] theorem primary_at (j : Channel) (copy : Bool) (a : Pos (d j)) :
    primaryGeometry j copy a (primary j copy) = a := Pi.single_eq_same _ _

theorem primary_away (j : Channel) (copy : Bool) (a : Pos (d j)) (i : Factor)
    (ne : i ≠ primary j copy) : primaryGeometry j copy a i = 0 := Pi.single_eq_of_ne ne _

@[simp] theorem binary_at (extra : Bool) :
    binaryGeometry (d := d) extra (.inr extra) = (1 : Pos 1) := Pi.single_eq_same _ _

theorem binary_away (extra : Bool) (i : Factor) (ne : i ≠ .inr extra) :
    binaryGeometry (d := d) extra i = 0 := Pi.single_eq_of_ne ne _

@[simp] theorem binary_at_primary (extra : Bool) (j : Channel) (copy : Bool) :
    binaryGeometry (d := d) extra (primary j copy) = 0 := binary_away _ _ (by simp)

@[simp] theorem primary_at_extra (j : Channel) (copy : Bool) (a : Pos (d j)) (extra : Bool) :
    primaryGeometry j copy a (.inr extra) = 0 := primary_away _ _ _ _ (by simp)

end RSGPaper.QuarticGraphSteps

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

def activePrimaries (p : Positions d) : Finset (Channel × Bool) :=
  Finset.univ.filter fun i => p (primary i.1 i.2) ≠ 0

theorem active_primary (j : Channel) (copy : Bool) (a : Pos (d j)) (nz : a ≠ 0) :
    activePrimaries (primaryGeometry j copy a) = {(j,copy)} := by
  ext ⟨k,other⟩
  by_cases eq : (k,other) = (j,copy)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp [activePrimaries,nz]
  · have ne : primary k other ≠ primary j copy := fun h => eq (Sum.inl.inj h)
    simp [activePrimaries,primary_away j copy a _ ne,eq]

theorem active_binary (extra : Bool) : activePrimaries (binaryGeometry (d := d) extra) = ∅ := by
  ext ⟨_,_⟩
  simp [activePrimaries]

theorem active_clause (a : (j : Channel) → Pos (d j)) (nz : ∀ j, a j ≠ 0) :
    activePrimaries (clause a) = Finset.univ.image (fun j : Channel => (j,false)) := by
  ext ⟨j,copy⟩
  simp only [activePrimaries,Finset.mem_filter,Finset.mem_univ,true_and]
  cases copy
  · change a j ≠ 0 ↔ (j,false) ∈ Finset.univ.image (fun k : Channel => (k,false))
    simp [nz j]
  · change (0 : Pos (d j)) ≠ 0 ↔ (j,true) ∈ Finset.univ.image (fun k : Channel => (k,false))
    simp

theorem active_comparison (j : Channel) (a : Pos (d j)) (nz : a ≠ 0) :
    activePrimaries (comparison j a) = {(j,false),(j,true)} := by
  ext ⟨k,copy⟩
  by_cases eq : k = j
  · subst k
    cases copy <;> simp [activePrimaries,comparison,Pi.add_apply,primary_away,nz]
  · cases copy <;> simp [activePrimaries,comparison,Pi.add_apply,primary_away,eq]

theorem active_guard (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit) (j : Channel)
    (copy : Bool) (a : Pos (d j)) (nz : a ≠ 0) :
    activePrimaries (guard high j copy a) = {(j,copy)} := by
  rw [← active_primary j copy a nz]
  ext ⟨k,other⟩
  simp [activePrimaries,QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply]

theorem clause_primary_count (a : (j : Channel) → Pos (d j)) (nz : ∀ j, a j ≠ 0) :
    (activePrimaries (clause a)).card = 7 := by
  rw [active_clause a nz,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

theorem guards_marker (high : (j : Channel) → Pos (d j) →ₗ[Bit] Bit) (j : Channel)
    (copy : Bool) (a : Pos (d j)) : guard high j copy a marker = (1 : Pos 1) := by
  simp [QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply,binary_away (d := d) true marker (by decide)]

theorem high_nonzero {j : Channel} (high : Pos (d j) →ₗ[Bit] Bit) {a : Pos (d j)}
    (one : high a = 1) : a ≠ 0 := by
  intro zero
  rw [zero,map_zero] at one
  exact zero_ne_one one

def constructorOf (p : Positions d) : ℕ :=
  let n := (activePrimaries p).card
  if n = 0 then 0 else if n = 7 then 1 else if n = 2 then 2 else if p marker = 0 then 3 else 4

def Step.constructor : Step d → ℕ
  | .binary _ => 0
  | .clause _ => 1
  | .comparison _ _ => 2
  | .primary _ _ _ => 3
  | .guard _ _ _ => 4

theorem constructor_read (R : Rules d r) (s : Step d) (valid : Valid R s) :
    constructorOf (position R s) = Step.constructor s := by
  cases s with
  | primary j copy a =>
    have nz := high_nonzero (R.high j) (R.geometry_high j a valid)
    simp [constructorOf,position,Step.constructor,active_primary j copy a nz]
  | binary extra => simp [constructorOf,position,Step.constructor,active_binary]
  | clause a =>
    have nz (j : Channel) := high_nonzero (R.high j) (R.clauses_high a valid j)
    simp [constructorOf,position,Step.constructor,clause_primary_count a nz]
  | comparison j a =>
    have nz : a ≠ 0 := valid
    simp [constructorOf,position,Step.constructor,active_comparison j a nz]
  | guard j copy a =>
    have nz : a ≠ 0 := valid
    simp [constructorOf,position,Step.constructor,active_guard R.high j copy a nz,guards_marker]

theorem position_injective (R : Rules d r) (s t : Step d) (validS : Valid R s) (validT : Valid R t)
    (same : position R s = position R t) : s = t := by
  have kind := (constructor_read R s validS).symm.trans
    ((congrArg constructorOf same).trans (constructor_read R t validT))
  have active := congrArg activePrimaries same
  cases s <;> cases t <;> try { simp [Step.constructor] at kind }
  case primary.primary j copy a k other b =>
    change primaryGeometry j copy a = primaryGeometry k other b at same
    change activePrimaries (primaryGeometry j copy a) = activePrimaries (primaryGeometry k other b) at active
    rw [active_primary j copy a (high_nonzero (R.high j) (R.geometry_high j a validS)),
      active_primary k other b (high_nonzero (R.high k) (R.geometry_high k b validT))] at active
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.singleton_injective active)
    have eq := congrFun same (primary j copy)
    simp only [primary_at] at eq
    rw [eq]
  case binary.binary extra other =>
    change binaryGeometry (d := d) extra = binaryGeometry (d := d) other at same
    cases extra <;> cases other <;> try rfl
    · have read := congrFun same marker
      simp [binary_away (d := d) true marker (by decide)] at read
    · have read := congrFun same marker
      simp [binary_away (d := d) true marker (by decide)] at read
  case clause.clause a b =>
    have eq : a = b := funext fun j => congrFun same (primary j false)
    rw [eq]
  case comparison.comparison j a k b =>
    change comparison j a = comparison k b at same
    change activePrimaries (comparison j a) = activePrimaries (comparison k b) at active
    rw [active_comparison j a validS,active_comparison k b validT] at active
    have mem : (j,false) ∈ ({(k,false),(k,true)} : Finset (Channel × Bool)) := by
      rw [← active]
      simp
    have eq : j = k := by simpa using mem
    subst k
    have read := congrFun same (primary j false)
    simp [comparison,Pi.add_apply,primary_away] at read
    rw [read]
  case guard.guard j copy a k other b =>
    change guard R.high j copy a = guard R.high k other b at same
    change activePrimaries (guard R.high j copy a) = activePrimaries (guard R.high k other b) at active
    rw [active_guard R.high j copy a validS,active_guard R.high k other b validT] at active
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.singleton_injective active)
    have eq := congrFun same (primary j copy)
    simp [QuarticGraphSteps.guard,Pi.add_apply,Pi.smul_apply] at eq
    rw [eq]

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

theorem raw_at (R : Rules d r) (w : Vertex d r) (s : Step d) (fits : Matches R w s) :
    rawColor R w = some (w.1,rows R s w.2) := by
  have available : ∃ t, Matches R w t := ⟨s,fits⟩
  have equal := position_injective R available.choose s available.choose_spec.1 fits.1
    (available.choose_spec.2.1.trans fits.2.1.symm)
  rw [rawColor,dif_pos available,equal]

theorem raw_exists (R : Rules d r) (w : Vertex d r) :
    rawColor R w ≠ none ↔ ∃ s, Matches R w s := by
  constructor
  · intro h
    by_contra missing
    exact h (by rw [rawColor,dif_neg missing])
  · rintro ⟨s,fits⟩
    rw [raw_at R w s fits]
    exact Option.some_ne_none _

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

theorem geometric_width (side : ℕ) : 2 ≤ firstWidth side := by
  unfold firstWidth nativeWidth fieldWidth
  omega

end RSGPaper.QuarticChannelLayout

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

theorem act_apply (a : Positions d) (f : Profiles d r) (x : Vertex d r) :
    act a f x = (x.1+a,x.2+evaluate f x.1) := by
  change (a+x.1,0+(x.2+evaluate f x.1)) = _
  rw [add_comm a,zero_add]

end RSGPaper.QuarticWitnessKernel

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
open QuarticGuardTable
open QuarticNormalizeGuards
open QuarticProjectedData
open QuarticGraphSteps (Channel primary Factor)
open QuarticRootAction
open QuarticProfileKernel

variable {side : ℕ}

local notation "Δ" => QuarticJointGuards.delta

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

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  have R := RSGPaper.QuarticGuardTable.rules clauses;
  have C :=
    RSGPaper.QuarticColoredChart.chart (fun x => RSGPaper.QuarticCanonicalProfiles.posWidth side) fun x =>
      RSGPaper.QuarticCanonicalProfiles.labWidth side;
  ∀ (g : ↥(RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticPalette.palette R))),
    ∃ a f, ↑g = RSGPaper.ChartTransporters.perm C a f ∧ RSGPaper.QuarticChartCentral.Vanishes C 4 f := RSGPaper.QuarticChartDegree.colored_bounds
#print axioms solution
