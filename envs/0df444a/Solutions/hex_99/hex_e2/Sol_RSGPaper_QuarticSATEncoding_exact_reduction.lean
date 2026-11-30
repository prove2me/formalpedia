-- Prove2me | solution 1 for RSGPaper.QuarticSATEncoding.exact_reduction
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T11:09:03.36314+00:00
-- url     : https://prove2.me/submissions/55ecb5ee-4947-4e28-893a-87706458d020

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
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
set_option maxHeartbeats 1100000

namespace RSGPaper.QuarticOccurrences

open RSGRecognition

theorem agrees_on_variable {φ : Formula} (b : Occurrence φ → Bool)
    (relations : ∀ p q, Linked p q → b p = b q) :
    ∀ p q : Occurrence φ, (literal p).1 = (literal q).1 → b p = b q := by
  classical
  have ascending (n : ℕ) : ∀ p q : Occurrence φ, address p < address q →
      address q - address p = n → (literal p).1 = (literal q).1 → b p = b q := by
    induction n using Nat.strongRecOn with
    | ind n earlier =>
      intro p q order size label
      by_cases link : Linked p q
      · exact relations p q link
      · have middle : ∃ r : Occurrence φ,
            address p < address r ∧ address r < address q ∧ (literal r).1 = (literal p).1 := by
          by_contra nowhere
          apply link
          exact ⟨order,label,fun r low high eq => nowhere ⟨r,low,high,eq⟩⟩
        obtain ⟨r,low,high,eq⟩ := middle
        exact (earlier _ (by omega) p r low rfl eq.symm).trans
          (earlier _ (by omega) r q high rfl (eq.trans label))
  intro p q label
  rcases lt_trichotomy (address p) (address q) with low | equal | high
  · exact ascending _ p q low rfl label
  · rw [address_injective φ equal]
  · exact (ascending _ q p high rfl label.symm).symm

def ExpandedSatisfiable (φ : Formula) : Prop :=
  ∃ b : Occurrence φ → Bool,
    (∀ i : Fin φ.length, ∃ j : Fin 3, b (i,j) = (literal (i,j)).2) ∧
    ∀ p q, Linked p q → b p = b q

theorem expanded_iff (φ : Formula) : ExpandedSatisfiable φ ↔ Satisfiable φ := by
  classical
  constructor
  · rintro ⟨b,clauses,relations⟩
    let a (v : ℕ) := if h : ∃ p : Occurrence φ, (literal p).1 = v then b h.choose else false
    have values (p : Occurrence φ) : a (literal p).1 = b p := by
      unfold a
      split
      · rename_i choice
        exact agrees_on_variable b relations _ _ choice.choose_spec
      · rename_i none
        exact (none ⟨p,rfl⟩).elim
    refine ⟨a,?_⟩
    intro c present
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp present
    subst c
    obtain ⟨j,yes⟩ := clauses i
    exact ⟨j,(values (i,j)).trans yes⟩
  · rintro ⟨a,clauses⟩
    refine ⟨fun p => a (literal p).1, fun i => clauses (φ.get i) (List.get_mem φ i), ?_⟩
    exact fun p q edge => congrArg a edge.2.1

end RSGPaper.QuarticOccurrences

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticSATClauses

open RSGRecognition
open QuarticOccurrences
open QuarticSATWidth
open QuarticGraphSteps (Channel Bit)
open QuarticChannelLayout (Slot)

variable {φ : Formula}

theorem link_mem (p q : Occurrence φ) : (p,q) ∈ linkList φ ↔ Linked p q := by
  classical
  simp [linkList]

def good (b : Occurrence φ → Bool) (l : ExpandedClause φ) : Prop := ∃ x ∈ l, b x.1 = !x.2

theorem good_original (b : Occurrence φ → Bool) (i : Fin φ.length) :
    good b (original φ i) ↔ ∃ j : Fin 3, b (i,j) = (literal (i,j)).2 := by
  constructor
  · rintro ⟨x,h,eq⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨j,by simpa using eq⟩
  · rintro ⟨j,h⟩
    exact ⟨((i,j),!(literal (i,j)).2),List.mem_ofFn.mpr ⟨j,rfl⟩,by simpa using h⟩

theorem good_both_links (b : Occurrence φ → Bool) (p q : Occurrence φ) :
    (∀ l ∈ equalize p q, good b l) ↔ b p = b q := by
  have test : (∀ u v : Bool,
      ((u = false ∨ v = true) ∧ (u = true ∨ v = false)) ↔ u = v) := by decide
  have left : good b ([(p,true),(q,false)] : ExpandedClause φ) ↔ b p = false ∨ b q = true := by
    simp [good]
  have right : good b ([(p,false),(q,true)] : ExpandedClause φ) ↔ b p = true ∨ b q = false := by
    simp [good]
  rw [← test (b p) (b q),← left,← right]
  unfold equalize
  simp

theorem expanded_clauses (φ : Formula) : (∃ b : Occurrence φ → Bool, ∀ l ∈ allClauses φ, good b l) ↔
    ExpandedSatisfiable φ := by
  constructor
  · rintro ⟨b,good_all⟩
    refine ⟨b,fun i => (good_original b i).mp (good_all _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))),
      fun p q connected => ?_⟩
    apply (good_both_links b p q).mp
    intro l present
    apply good_all
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨(p,q),(link_mem p q).mpr connected,present⟩
  · rintro ⟨b,originals,links⟩
    refine ⟨b,fun l present => ?_⟩
    rcases List.mem_append.mp present with initial | next
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp initial
      exact (good_original b i).mpr (originals i)
    · obtain ⟨⟨p,q⟩,inside,listed⟩ := List.mem_flatMap.mp next
      exact (good_both_links b p q).mpr (links p q ((link_mem p q).mp inside)) l listed

theorem color_proper (φ : Formula) {p q : Occurrence φ} (edge : (conflict φ).Adj p q) :
    color φ p ≠ color φ q := by
  classical
  intro same
  let paint := Classical.choice (QuarticColoring.colored φ)
  have code := congrArg (fun j : Channel => j.val) same
  exact paint.valid edge (Fin.ext code)

theorem color_distinct (l : ExpandedClause φ) (belongs : l ∈ allClauses φ) :
    (l.map fun x => color φ x.1).Nodup := by
  rcases List.mem_append.mp belongs with initial | later
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp initial
    unfold original
    rw [List.map_ofFn]
    apply List.nodup_ofFn.mpr
    intro p q equal
    by_contra ne
    have distinct : ((i,p) : Occurrence φ) ≠ (i,q) := fun h => ne (congrArg Prod.snd h)
    exact color_proper φ ⟨distinct,Or.inl rfl⟩ equal
  · obtain ⟨⟨p,q⟩,inside,selected⟩ := List.mem_flatMap.mp later
    have linked := (link_mem p q).mp inside
    have distinct : p ≠ q := fun eq => (lt_irrefl _) (eq ▸ linked.1)
    have unlike := color_proper φ ⟨distinct,Or.inr (Or.inl linked)⟩
    have shape : l = [(p,true),(q,false)] ∨ l = [(p,false),(q,true)] := by
      simpa [equalize] using selected
    rcases shape with rfl|rfl <;> simp [unlike]

end RSGPaper.QuarticSATClauses

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticSATEncoding

open RSGRecognition
open QuarticOccurrences
open QuarticSATWidth
open QuarticSATClauses
open QuarticGraphSteps (Channel Bit)
open QuarticChannelLayout (Slot)
open QuarticGuardTable (Clause)
open QuarticCanonicalWitness (NonemptyClauses)
open QuarticSufficiency (Satisfies)
open QuarticUncoloredChart (boolBit)

variable {φ : Formula}

theorem lookup_sound (l : ExpandedClause φ) (j : Channel) (s : Slot (side φ)) (negative : Bool)
    (seen : lookup φ j l = some (s,negative)) :
    ∃ x ∈ l, color φ x.1 = j ∧ slots φ x.1 = s ∧ x.2 = negative := by
  induction l with
  | nil => simp [lookup] at seen
  | cons x ys ih =>
    unfold lookup at seen
    split at seen
    · rename_i eq
      have read := Prod.mk.inj (Option.some.inj seen)
      exact ⟨x,List.mem_cons_self,eq,read.1,read.2⟩
    · obtain ⟨z,mem,reads⟩ := ih seen
      exact ⟨z,List.mem_cons_of_mem _ mem,reads⟩

theorem lookup_complete (l : ExpandedClause φ) (nodup : (l.map fun x => color φ x.1).Nodup)
    (x : ExpandedLiteral φ) (mem : x ∈ l) :
    lookup φ (color φ x.1) l = some (slots φ x.1,x.2) := by
  induction l with
  | nil => simp at mem
  | cons h ys ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · simp [lookup]
    · obtain ⟨head,tail⟩ := List.nodup_cons.mp nodup
      have different : color φ h.1 ≠ color φ x.1 := by
        intro eq
        apply head
        change color φ h.1 ∈ ys.map (fun y => color φ y.1)
        rw [eq]
        exact List.mem_map_of_mem rest
      simp [lookup,different,ih tail rest]

theorem bit_literal (b : Bit) (negative : Bool) :
    b + (if negative then 1 else 0) = 1 ↔ boolBit.symm b = !negative := by
  revert b negative
  decide

def assignment (φ : Formula) (w : Channel → Slot (side φ) → Bit) (x : Occurrence φ) : Bool :=
  boolBit.symm (w (color φ x) (slots φ x))

theorem assignment_correct (φ : Formula) (w : Channel → Slot (side φ) → Bit) :
    Satisfies (clauses φ) w ↔ ∀ l ∈ allClauses φ, good (assignment φ w) l := by
  constructor
  · intro sat l inside
    obtain ⟨j,s,negative,both,one⟩ := sat _ (List.mem_map_of_mem (f := guardClause φ) inside)
    obtain ⟨x,present,j_val,s_val,neg_val⟩ := lookup_sound l j s negative both
    refine ⟨x,present,(bit_literal _ _).mp ?_⟩
    rwa [j_val,s_val,neg_val]
  · intro meets c listed
    obtain ⟨l,inside,rfl⟩ := List.mem_map.mp listed
    obtain ⟨x,present,one⟩ := meets l inside
    exact ⟨color φ x.1,slots φ x.1,x.2,lookup_complete l (color_distinct l inside) x present,
      (bit_literal _ _).mpr one⟩

def extend (φ : Formula) (b : Occurrence φ → Bool) (_ : Channel) (s : Slot (side φ)) : Bit := by
  classical
  exact if h : ∃ x : Occurrence φ, slots φ x = s then boolBit (b h.choose) else 0

theorem restrict_extend (φ : Formula) (b : Occurrence φ → Bool) :
    assignment φ (extend φ b) = b := by
  classical
  funext p
  unfold assignment extend
  have found : ∃ x, slots φ x = slots φ p := ⟨p,rfl⟩
  rw [dif_pos found,Equiv.symm_apply_apply]
  rw [(slots φ).injective found.choose_spec]

theorem exact_reduction (φ : Formula) :
    (∃ w : Channel → Slot (side φ) → Bit, Satisfies (clauses φ) w) ↔ Satisfiable φ := by
  rw [← expanded_iff φ,← expanded_clauses φ]
  constructor
  · rintro ⟨w,sat⟩
    exact ⟨assignment φ w,(assignment_correct φ w).mp sat⟩
  · rintro ⟨b,sat⟩
    refine ⟨extend φ b,(assignment_correct φ (extend φ b)).mpr ?_⟩
    rw [restrict_extend]
    exact sat

end RSGPaper.QuarticSATEncoding

end

theorem solution :
∀ (φ : RSGRecognition.Formula),
  (∃ w, RSGPaper.QuarticSufficiency.Satisfies (RSGPaper.QuarticSATEncoding.clauses φ) w) ↔ RSGRecognition.Satisfiable φ := RSGPaper.QuarticSATEncoding.exact_reduction
#print axioms solution
