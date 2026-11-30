-- Prove2me | solution 1 for RSGPaper.QuarticGenerators.generates_colored
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T17:35:40.88085+00:00
-- url     : https://prove2.me/submissions/41afa25b-3b58-4b63-a9a8-b39900a65a52

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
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
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs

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

theorem position_zero : positionTranslation (r := r) (0 : Positions d) = 1 := by
  apply Equiv.ext
  intro x
  exact zero_add x

theorem position_add (a b : Positions d) :
    positionTranslation (r := r) (a+b) = positionTranslation a * positionTranslation b := by
  apply Equiv.ext
  intro x
  show (a+b,0)+x=(a,(0 : Labels r))+((b,0)+x)
  rw [← add_assoc]
  rfl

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

private def supported {A V : Type} [AddCommGroup A] [Module Bit A] (H : Subgroup (Equiv.Perm V))
    (action : A → Equiv.Perm V) (zero : action 0 = 1) (add : ∀ a b, action (a+b) = action a * action b) :
    Submodule Bit A where
  carrier := {x | action x ∈ H}
  zero_mem' := by
    change action 0 ∈ H
    rw [zero]
    exact H.one_mem
  add_mem' := by
    intro a b ha hb
    change action (a+b) ∈ H
    rw [add]
    exact H.mul_mem ha hb
  smul_mem' := by
    intro c a ha
    have bit : ∀ c : Bit, c=0 ∨ c=1 := by decide
    change action (c•a) ∈ H
    rcases bit c with rfl | rfl
    · rw [zero_smul,zero]; exact H.one_mem
    · rwa [one_smul]

/-- Position translations and any spanning family of the linear profile kernel generate all colored automorphisms. -/
theorem generates_colored_proved (R : Rules d r) (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
    (nonempty : ∀ j, (R.geometry j).Nonempty) (rows_span : ∀ j, Submodule.span Bit (comparisonForms R j) = ⊤)
    (steps : List (Positions d)) (profiles : List (Profiles d r))
    (steps_span : Submodule.span Bit {a | a ∈ steps} = ⊤)
    (profiles_span : Submodule.span Bit {f | f ∈ profiles} = kernel R) :
    Subgroup.closure {g | g ∈ generators steps profiles} = colored (palette R) := by
  let H := Subgroup.closure {g | g ∈ generators steps profiles}
  let A := colored (palette R)
  have shifts_colored (a : Positions d) : positionTranslation (r := r) a ∈ A :=
    QuarticCayley.translation_preserves (classify R) (classify_zero R) (a,0)
  have lower : H ≤ A := by
    apply (Subgroup.closure_le _).mpr
    intro g member
    change g ∈ generators steps profiles at member
    rcases List.mem_append.mp member with left | right
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp left
      exact shifts_colored a
    · obtain ⟨f,present,rfl⟩ := List.mem_map.mp right
      have span : f ∈ Submodule.span Bit {f | f ∈ profiles} := Submodule.subset_span present
      rw [profiles_span] at span
      exact (mem_kernel_iff R f).mp span
  have shift_span : Submodule.span Bit {a | a ∈ steps} ≤
      supported H positionTranslation position_zero position_add := by
    apply Submodule.span_le.mpr
    intro a present
    exact Subgroup.subset_closure (List.mem_append_left _ (List.mem_map_of_mem present))
  rw [steps_span] at shift_span
  have all_shifts (a : Positions d) : positionTranslation (r := r) a ∈ H := shift_span Submodule.mem_top
  have profile_span : Submodule.span Bit {f | f ∈ profiles} ≤ supported H pureAut pure_zero pure_add := by
    apply Submodule.span_le.mpr
    intro f present
    exact Subgroup.subset_closure (List.mem_append_right _ (List.mem_map_of_mem present))
  rw [profiles_span] at profile_span
  apply le_antisymm lower
  intro g inside
  obtain ⟨a,f,shape⟩ := action_shape R g inside spans nonempty rows_span
  have representation : g = positionTranslation a * pureAut f := by
    apply Equiv.ext
    intro x
    have coords (i : Factor) : ((g x).1 i,(g x).2 i) = (x.1 i+a i,x.2 i+f i (x.1 i)) := by
      have read := shape (assemble.symm x) i
      rw [coordinateAction,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply] at read
      exact read
    apply Prod.ext
    · funext i
      change (g x).1 i = a i+x.1 i
      rw [add_comm]
      exact congrArg Prod.fst (coords i)
    · funext i
      change (g x).2 i = 0 + (x.2 i+f i (x.1 i))
      rw [zero_add]
      exact congrArg Prod.snd (coords i)
  have color_pure : pureAut f ∈ A := by
    have result := A.mul_mem (A.inv_mem (shifts_colored a)) inside
    rw [representation,← mul_assoc,inv_mul_cancel,one_mul] at result
    exact result
  rw [representation]
  exact H.mul_mem (all_shifts a) (profile_span ((mem_kernel_iff R f).mpr color_pure))

end RSGPaper.QuarticGenerators

end

theorem solution :
∀ {d r : RSGPaper.QuarticGraphSteps.Channel → ℕ} (R : RSGPaper.QuarticGraphColors.Rules d r),
  (∀ (j : RSGPaper.QuarticGraphSteps.Channel), Submodule.span RSGPaper.QuarticGraphSteps.Bit (R.geometry j) = ⊤) →
    (∀ (j : RSGPaper.QuarticGraphSteps.Channel), (R.geometry j).Nonempty) →
      (∀ (j : RSGPaper.QuarticGraphSteps.Channel),
          Submodule.span RSGPaper.QuarticGraphSteps.Bit (RSGPaper.QuarticLabelAction.comparisonForms R j) = ⊤) →
        ∀ (steps : List (RSGPaper.QuarticGraphSteps.Positions d))
          (profiles : List (RSGPaper.QuarticRootAction.Profiles d r)),
          Submodule.span RSGPaper.QuarticGraphSteps.Bit {a : RSGPaper.QuarticGraphSteps.Positions d | a ∈ steps} = ⊤ →
            Submodule.span RSGPaper.QuarticGraphSteps.Bit {f : RSGPaper.QuarticRootAction.Profiles d r | f ∈ profiles} =
                RSGPaper.QuarticProfileKernel.kernel R →
              Subgroup.closure
                  {g : Equiv.Perm (RSGPaper.QuarticGraphSteps.Vertex d r) |
                    g ∈ RSGPaper.QuarticGenerators.generators steps profiles} =
                RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticPalette.palette R) := by
  exact RSGPaper.QuarticGenerators.generates_colored_proved
#print axioms solution
