-- Prove2me | solution 1 for RSGPaper.QuarticCanonicalWitness.vertex_witness
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:22:57.274477+00:00
-- url     : https://prove2.me/submissions/6812f898-c86a-4745-997a-0407beb38d58

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Theorems.hex_40.hex_17.Thm_RSGPaper_QuarticCanonicalWitness_canonical_kernel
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

theorem monomial_indicator (A B : Finset (Fin k)) :
    monomial A (indicator B) = if A ⊆ B then 1 else 0 := by
  classical
  by_cases subset : A ⊆ B
  · rw [if_pos subset]
    apply Finset.prod_eq_one
    intro i inside
    simp [indicator,subset inside]
  · rw [if_neg subset]
    obtain ⟨i,inside,outside⟩ := Finset.not_subset.mp subset
    apply Finset.prod_eq_zero inside
    simp [indicator,outside]

theorem eval_indicator (coeff : Coefficients k) (B : Finset (Fin k)) :
    eval coeff (indicator B) = ∑ A ∈ B.powerset, coeff A := by
  classical
  have regions : (Finset.univ.filter fun A : Finset (Fin k) => A ⊆ B) = B.powerset := by
    ext A
    simp [Finset.mem_powerset]
  simp only [eval, monomial_indicator, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, regions]

end RSGPaper.BooleanMonomials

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
set_option maxHeartbeats 1700000

namespace RSGPaper.QuarticFirstPolar

open BooleanMonomials
open CubicGauge
open QuarticDirectionSpan

variable {m : ℕ}

theorem dot_swap (u v : Cube m) : dot u v = dot v u := by
  simp only [dot]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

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

theorem compares_marker (j : Channel) (a : Pos (d j)) :
    comparison j a marker = (1 : Pos 1) := by
  simp [comparison,Pi.add_apply]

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
set_option maxHeartbeats 1500000

noncomputable section

namespace RSGPaper.QuarticLabelAction

open RSGPaper
open RSGRecognition
open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticPaletteGeometry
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

variable (R : Rules d r) (g : Equiv.Perm (Vertex d r)) (keeps : g ∈ colored (palette R))
variable (spans : ∀ j, Submodule.span Bit (R.geometry j) = ⊤)
variable (nonempty : ∀ j, (R.geometry j).Nonempty)

end RSGPaper.QuarticLabelAction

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

end RSGPaper.QuarticChannelLayout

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

theorem profile_origin (M : Cube m →ₗ[Bit] Cube m) : profile M 0 = 0 := by
  simp [profile,quadratic,dot]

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

end RSGPaper.QuarticSecondProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticComplementPairs

open QuarticChannelLayout

theorem opposite_entries (p : Pair) : entries (opposite p) = remaining p := by
  have included : entries (opposite p) ⊆ remaining p := by
    intro x member
    rcases Finset.mem_insert.mp member with h | h
    · exact h ▸ Finset.min'_mem (remaining p) (remaining_nonempty p)
    · exact (Finset.mem_singleton.mp h) ▸ Finset.max'_mem (remaining p) (remaining_nonempty p)
  apply Finset.eq_of_subset_of_card_le included
  rw [remaining_card,entries_card]

end RSGPaper.QuarticComplementPairs

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticSliceLayout

open QuarticChannelLayout
open QuarticComplementPairs

variable {side : ℕ}

theorem slice_card (t : SliceTerm side) : (sliceSupport t).card = 4 := by
  have separate : (opposite t.allocation).val.1 ≠ (opposite t.allocation).val.2 := ne_of_lt (opposite t.allocation).property
  have left : leftCore t ∉ ({rightCore t} : Finset (DataIndex side)) := by
    simp [leftCore,rightCore,separate]
  have aux : auxiliary t.allocation t.squared t.aux ∉ ({leftCore t,rightCore t} : Finset (DataIndex side)) := by
    simp [auxiliary,leftCore,rightCore]
  have select : selector t.allocation ∉ ({auxiliary t.allocation t.squared t.aux,leftCore t,rightCore t} : Finset (DataIndex side)) := by
    simp [selector,auxiliary,leftCore,rightCore]
  rw [sliceSupport,Finset.card_insert_of_notMem select,Finset.card_insert_of_notMem aux,
    Finset.card_insert_of_notMem left,Finset.card_singleton]

/-- All six allocations use disjoint named auxiliary slots, with one selector and two field copies per pair. -/
theorem group_image (t : SliceTerm side) : (sliceSupport t).image dataGroup = Finset.univ := by
  have first : (sliceSupport t).image dataGroup = entries t.allocation ∪ entries (opposite t.allocation) := by
    simp [sliceSupport,Finset.image_insert,entries,dataGroup,selector,auxiliary,leftCore,rightCore]
    ext g
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [first,opposite_entries,remaining]
  ext g
  simp

theorem groups_injective (t : SliceTerm side) : Set.InjOn dataGroup (sliceSupport t : Set (DataIndex side)) := by
  apply (Finset.card_image_iff.mp ?_)
  rw [group_image,slice_card]
  decide

theorem realSupport_card (slot : Slot side) : (realSupport slot).card = 4 := by
  unfold realSupport
  have inj : Function.Injective (fun g => realCoord g (slot g)) := by
    intro g h equal
    exact congrArg dataGroup equal
  rw [Finset.card_image_of_injective _ inj]
  decide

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

theorem fixed_vanishes {support : Finset (DataIndex side)}
    (absent : ∀ term : SliceTerm side, sliceSupport term ≠ support) : fixedQuartic support = 0 := by
  simp [fixedQuartic,absent]

theorem real_vanishes (weight : Slot side → Bit) {support : Finset (DataIndex side)}
    (absent : ∀ slot : Slot side, realSupport slot ≠ support) : realQuartic weight support = 0 := by
  simp [realQuartic,absent]

theorem polarity_card (side : ℕ) : (polarityTags side).card = 3 := by
  unfold polarityTags
  have inj : Function.Injective (tagCoord side) := by
    intro i j equal
    exact congrArg dataGroup equal
  rw [Finset.card_image_of_injective _ inj]
  decide

theorem polarity_injective (side : ℕ) :
    Set.InjOn dataGroup (polarityTags side : Set (DataIndex side)) := by
  intro i hi j hj eq
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hj
  exact congrArg (tagCoord side) eq

theorem real_group_injective (slot : Slot side) :
    Set.InjOn dataGroup (realSupport slot : Set (DataIndex side)) := by
  intro i hi j hj eq
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hj
  exact congrArg (fun g => realCoord g (slot g)) eq

theorem allowed_support (weight : Slot side → Bit) (support : Finset (DataIndex side))
    (nonzero : channelCoefficients weight support ≠ 0) :
    (support.card = 3 ∨ support.card = 4) ∧ Set.InjOn dataGroup (support : Set (DataIndex side)) := by
  classical
  by_cases cubic : support = polarityTags side
  · subst support
    exact ⟨Or.inl (polarity_card side),polarity_injective side⟩
  by_cases fixed : ∃ term : SliceTerm side, sliceSupport term = support
  · obtain ⟨term,rfl⟩ := fixed
    exact ⟨Or.inr (slice_card term),groups_injective term⟩
  by_cases real : ∃ slot : Slot side, realSupport slot = support
  · obtain ⟨slot,rfl⟩ := real
    exact ⟨Or.inr (realSupport_card slot),real_group_injective slot⟩
  exact False.elim (nonzero (by
    rw [channelCoefficients,fixedCubic,if_neg cubic,
      fixed_vanishes (fun term same => fixed ⟨term,same⟩),
      real_vanishes weight (fun slot same => real ⟨slot,same⟩)]
    simp))

end RSGPaper.QuarticSliceCoefficients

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

theorem firstFields {side : ℕ} (x : Data side) :
    positionFields (dataWidth side) (firstInput x) =
      (dataField x,0,
        QuarticSecondPolar.squarefreePart
          (removeLinearCube (fieldWidth (dataWidth side)) (by unfold fieldWidth; omega)) (dataField x) +
        QuarticSecondPolar.fieldPolar (dataField x) (dataField (QuarticClauseBit.excludeGroup (group side) 0 x))) :=
  LinearEquiv.apply_symm_apply _ _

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
set_option maxHeartbeats 1650000

noncomputable section

namespace RSGPaper.QuarticSecondCorrection

open BooleanMonomials
open QuarticChannelLayout
open QuarticNativeSecond
open QuarticSecondPolar
open QuarticNativeCorrection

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

variable {k : ℕ}

theorem eval_origin (p : Coefficients k) : eval p 0 = p ∅ := by
  have e : indicator (∅ : Finset (Fin k)) = 0 := by funext i; simp [indicator]
  simpa only [e,Finset.powerset_empty,Finset.sum_singleton] using eval_indicator p ∅

end RSGPaper.QuarticGradedScore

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

theorem solution :
∀ {side : ℕ} (clauses : List (RSGPaper.QuarticGuardTable.Clause side)),
  RSGPaper.QuarticCanonicalWitness.NonemptyClauses clauses →
    ∀
      (w :
        RSGPaper.QuarticGraphSteps.Channel → RSGPaper.QuarticChannelLayout.Slot side → RSGPaper.QuarticGraphSteps.Bit),
      have R := RSGPaper.QuarticGuardTable.rules clauses;
      ∃ g : RSGRecognition.GraphAut (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette R)),
        ↑g = RSGPaper.QuarticProfileKernel.pureAut (RSGPaper.QuarticCanonicalProfiles.systemProfile w) ∧
          ↑g ∈ RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticPalette.palette R) ∧
            RSGRecognition.ValidAt (RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette R))
              (Sum.inl 0) g := RSGPaper.QuarticCanonicalWitness.vertex_witness
#print axioms solution
