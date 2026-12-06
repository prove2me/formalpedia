-- Prove2me | solution 1 for Tile.Construction.Odd.SlotReceiver.query_five
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:44:23.648039+00:00
-- url     : https://prove2.me/submissions/425aa385-f75d-4aac-9b00-c2efcd9a7a26

import Definitions.hex_36.hex_e1.Def_Tile_Construction_Odd_AlignHeaderAndEntry
import Definitions.hex_17.hex_6e.Def_Tile_Construction_Select_TakeRealized_grp
import Definitions.hex_14.hex_32.Def_Tile_Construction_Odd_SlotReceiver

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

/-- Public arrays can be defined from the same rendered tree. This equation
connects their actual Lean lookup to the structural lookup; no comparison
with a historical literal array or external regression is a premise. -/
theorem array_lookup_eq (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) (i : Nat) :
    (render f t).toList.toArray[i]? = (render f t).get? i := by
  rw [List.getElem?_toArray]
  exact ((render f t).get?_eq (render_wf f t) i).symm

end LocatedTree

end Tile.Checker



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

theorem complete_of_completeB (h : D.completeB = true) : D.Complete := by
  unfold completeB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, he⟩ := h
  constructor
  · intro b bp x hx q c hc
    have hbb : (b, bp) ∈ ([(false, false), (false, true), (true, false), (true, true)] :
        List (Bool × Bool)) := by cases b <;> cases bp <;> simp
    have := hs _ hbb x hx q (mem_directions q)
    rw [hc] at this
    simpa using this
  · intro v hv q L hL
    have := he v hv q (mem_directions q)
    rw [hL] at this
    simpa using this

end Data

namespace Data

variable (D : Data)

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The class sites of the BF0o stock are complete.** -/
theorem data_complete : data.completeB = true := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.OddElbowFaces
section

set_option autoImplicit false

namespace Tile.Construction.Select.OddElbowFaces

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Decoder Tile.Construction.Select.OddElbowSemantic

attribute [local irreducible] Data.stock Data.rows

/-- SA preserves its other directions and moves only its west label. -/
theorem sa_face_source (a : Kind) (e : Direction 3) (f : Nat × List Sel)
    (hf : (Tile.Construction.Passes.Cbp.Elbow.saKind a).face e = some f) :
    a.face e = some f ∨ a.fxm = some f := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [Tile.Construction.Passes.Cbp.Elbow.saKind, Kind.face, xm, xp, ym, yp, zm, zp]

/-- Every nonblank elbow face uses one of the two supplied store labels. -/
theorem elbow_face_source (a b : Kind) (e : Direction 3) (f : Nat × List Sel)
    (hf : (Tile.Construction.Passes.Cbp.Elbow.elbowKind a b).face e = some f) :
    a.fxm = some f ∨ b.fzp = some f := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [Tile.Construction.Passes.Cbp.Elbow.elbowKind, Kind.face, xm, xp, ym, yp, zm, zp]

/-- SB preserves its other directions and receives the second moved label. -/
theorem sb_face_source (b c : Kind) (e : Direction 3) (f : Nat × List Sel)
    (hf : (Tile.Construction.Passes.Cbp.Elbow.sbKind b c).face e = some f) :
    c.face e = some f ∨ b.fzp = some f := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [Tile.Construction.Passes.Cbp.Elbow.sbKind, Kind.face, xm, xp, ym, yp, zm, zp]

/-- An arbitrary direction of the first rewrite is old in that direction,
or is one of the two store labels of the actual matching triple. -/
theorem elbow_face_of_skips {n : Nat} {slots : List Slot}
    (hskip : SkipsStore n slots) (a b c : Slot) (rest : List Slot)
    (hmatch : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true) :
    ∀ (_ : slots.drop n = a :: b :: c :: rest)
      (x : Slot) (_ : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots slots)
      (e : Direction 3) (f : Nat × List Sel), x.2.1.face e = some f →
        (∃ y ∈ slots, y.2.1.face e = some f) ∨
          a.2.1.fxm = some f ∨ b.2.1.fzp = some f := by
  induction hskip with
  | zero slots =>
      intro hdrop x hx e f hf
      change slots = a :: b :: c :: rest at hdrop
      subst slots
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hmatch] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · rcases sa_face_source a.2.1 e f hf with hold | hnew
        · exact Or.inl ⟨a, List.mem_cons.mpr (Or.inl rfl), hold⟩
        · exact Or.inr (Or.inl hnew)
      · exact Or.inr (elbow_face_source a.2.1 b.2.1 e f hf)
      · rcases sb_face_source b.2.1 c.2.1 e f hf with hold | hnew
        · exact Or.inl ⟨c, List.mem_cons_of_mem a
            (List.mem_cons_of_mem b (List.mem_cons.mpr (Or.inl rfl))), hold⟩
        · exact Or.inr (Or.inr hnew)
      · exact Or.inl ⟨x, List.mem_cons_of_mem a
          (List.mem_cons_of_mem b (List.mem_cons_of_mem c hx)), hf⟩
  | step p q u tail n noMatch skips ih =>
      intro hdrop x hx e f hf
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, noMatch] at hx
      simp only [Bool.false_eq_true, if_false, List.mem_cons] at hx
      rcases hx with hhead | hx
      · exact Or.inl ⟨x, List.mem_cons.mpr (Or.inl hhead), hf⟩
      · have hdrop' : (q :: u :: tail).drop n = a :: b :: c :: rest := by
          simpa only [List.drop_succ_cons] using hdrop
        rcases ih hdrop' x hx e f hf with ⟨y, hy, hfy⟩ | hnew
        · exact Or.inl ⟨y, List.mem_cons_of_mem p hy, hfy⟩
        · exact Or.inr hnew

/-- Both exceptional labels belong to the very same actual first triple.
This projects precisely the accepted first-store boundary, not its tail. -/
theorem odd_first_store_sources (k : Fin 4) (read write : Bool) :
    ∃ a b c : Slot, ∃ rest : List Slot,
      ((Tile.Construction.Family.Select.oddData k).slots read write).drop 8 = a :: b :: c :: rest ∧
      Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true ∧
      a.2.1.fxm = some ((firstStoreRole read write).classIndex, [Sel.s, Sel.t]) ∧
      b.2.1.fzp = some ((secondStoreRole read write).classIndex, [Sel.s, Sel.t]) := by
  fin_cases k <;> cases read <;> cases write
  all_goals exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩

/-- Same-direction source provenance specialized to the actual odd slots. -/
theorem odd_elbow_face_source (k : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
        ((Tile.Construction.Family.Select.oddData k).slots read write))
    (e : Direction 3) (f : Nat × List Sel) (hf : x.2.1.face e = some f) :
    (∃ y ∈ (Tile.Construction.Family.Select.oddData k).slots read write, y.2.1.face e = some f) ∨
      f = ((firstStoreRole read write).classIndex, [Sel.s, Sel.t]) ∨
      f = ((secondStoreRole read write).classIndex, [Sel.s, Sel.t]) := by
  obtain ⟨a, b, c, rest, hdrop, hmatch, hfirst, hsecond⟩ :=
    odd_first_store_sources k read write
  rcases elbow_face_of_skips (odd_source_skips_first_store k read write)
      a b c rest hmatch hdrop x hx e f hf with hold | hnew | hnew
  · exact Or.inl hold
  · exact Or.inr (Or.inl (Option.some.inj (hnew.symm.trans hfirst)))
  · exact Or.inr (Or.inr (Option.some.inj (hnew.symm.trans hsecond)))

end Tile.Construction.Select.OddElbowFaces



end

-- source: Tile.Construction.Return.KeyedReturnLinks
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem template_of_list (templates : Array (Nat × Bool × String)) (i : Nat)
    (value : Nat × Bool × String) (h : templates.toList[i]? = some value) :
    templates[i]? = some value :=
  (Array.getElem?_toList (xs := templates) (i := i)).symm.trans h

end Spell

end Tile.Construction.Return.KeyedReturnLinks



end

-- source: Tile.Construction.Odd.AlignHeaderAndEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

/-- The odd leaves have the same symbolic shapes, despite having different
machine tables. This statement does not identify their machines or rows. -/
theorem odd_slots_same (side : Fin 4) (b bp : Bool) :
    (Tile.Construction.Family.Select.oddData side).elbow.slots b bp =
        BF0o.data.elbow.slots b bp := by
  fin_cases side <;> rfl

theorem odd_luKind_same (side : Fin 4) :
    (Tile.Construction.Family.Select.oddData side).luKind = BF0o.data.luKind := by
  fin_cases side <;> rfl

/-- Preserve the original descriptor and its lookup, avoiding normalization
of its full rendered list/array for every symbolic source face. -/
theorem odd_template_lookup (c : Nat) :
    oddTemplates[c]? =
      (oddTemplatesDescTree.render Tile.Checker.CBPDescriptor.Template.render).get? c := by
  exact Tile.Checker.LocatedTree.array_lookup_eq
    Tile.Checker.CBPDescriptor.Template.render oddTemplatesDescTree c

/-- An exact internal reduction equation for the unchanged public predicate. -/
theorem separatedZmB_eq_tree (κ : Kind) :
    separatedZmB κ =
      match κ.face zm with
      | none => true
      | some (c, _) =>
          match (oddTemplatesDescTree.render
              Tile.Checker.CBPDescriptor.Template.render).get? c with
          | none => false
          | some (_, _, T) => headListOK oddZmHeads T.toList := by
  unfold separatedZmB
  simp only [odd_template_lookup] <;> rfl

theorem filter_nil_of_allSeparated (xs : List Slot) (h : AllSeparated xs) :
    xs.filter (fun x => !separatedZmB x.2.1) = [] := by
  revert h
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
      intro h
      obtain ⟨hx, hxs⟩ := h
      simpa only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, if_false]
        using ih hxs

/-- Only the original symbolic shape tails are traversed. `And.intro`
exposes one source slot at a time; each remaining equality reduces one face
and one logarithmic lookup in the unchanged original descriptor tree. -/
theorem odd_tail_separated_falsefalse :
    AllSeparated (BF0o.data.elbow.slots false false).tail := by
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (rw [separatedZmB_eq_tree] <;> rfl)

theorem odd_tail_separated_falsetrue :
    AllSeparated (BF0o.data.elbow.slots false true).tail := by
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (rw [separatedZmB_eq_tree] <;> rfl)

theorem odd_tail_separated_truefalse :
    AllSeparated (BF0o.data.elbow.slots true false).tail := by
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (rw [separatedZmB_eq_tree] <;> rfl)

theorem odd_tail_separated_truetrue :
    AllSeparated (BF0o.data.elbow.slots true true).tail := by
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (rw [separatedZmB_eq_tree] <;> rfl)

theorem odd_tail_separated (b bp : Bool) :
    AllSeparated (BF0o.data.elbow.slots b bp).tail := by
  cases b <;> cases bp
  exacts [odd_tail_separated_falsefalse, odd_tail_separated_falsetrue, odd_tail_separated_truefalse, odd_tail_separated_truetrue]

/-- Source-kind inverse over the ORIGINAL four slot shapes. No rows or
states are instantiated. Exactly the original whole LU survives. -/
theorem odd_launch_source_filter (side : Fin 4) (b bp : Bool) :
    ((Tile.Construction.Family.Select.oddData side).elbow.slots b bp).filter
        (fun x => !separatedZmB x.2.1) =
      [(pos (-1) 1 1, (Tile.Construction.Family.Select.oddData side).luKind, Mode.plain)] := by
  rw [odd_slots_same, odd_luKind_same]
  have hshape : BF0o.data.elbow.slots b bp =
      (pos (-1) 1 1, BF0o.data.luKind, Mode.plain) ::
        (BF0o.data.elbow.slots b bp).tail := by
    cases b <;> cases bp <;> rfl
  have hkeep : separatedZmB BF0o.data.luKind = false := by
    rw [separatedZmB_eq_tree] <;> rfl
  rw [hshape, List.filter_cons, hkeep,
    filter_nil_of_allSeparated _ (odd_tail_separated b bp)] <;> rfl

theorem odd_template_five :
    oddTemplates[5]? = some (1, false,
      ("c43-r1-BF0" ++ oddLaunchHead) ++ ("{0}" ++ ",3]]]")) := by
  exact Tile.Construction.Return.KeyedReturnLinks.template_of_list _ _ _ rfl

end Tile.Construction.Odd.AlignSourceInverse

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

end Tile.Construction.Odd.AlignInventory

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

end Tile.Construction.Odd.AlignInventory

set_option autoImplicit false

namespace Tile.Construction.Odd.InitialDispatchReification

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Select.Select

end Tile.Construction.Odd.InitialDispatchReification

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

end Tile.Construction.Odd.AlignSourceInverse

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

end Tile.Construction.Odd.AlignInventory



end

-- source: Tile.Construction.Odd.SlotReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Odd.SlotReceiver

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

/-- Project only the six original complete site slices.  This does not
construct a new class checker or evaluate shapes/rows/stocks. -/
theorem original_alias_source (b bp : Bool) (x : Slot)
    (hx : x ∈ BF0o.data.slots b bp) (e : Direction 3) (c : Nat) (A : List Sel)
    (hf : x.2.1.face e = some (c,A)) (hc : AliasClass c) :
    b = true ∧ bp = aliasWrite c ∧ A = [Sel.s] := by
  have hclass : x.2.1.classAt e = some c := by
    simp only [Kind.classAt,hf,Option.map_some]
  have hs := ((BF0o.data.complete_of_completeB BF0o.data_complete).slots b bp x hx e c hclass).2
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals change (b,bp,e,x.2.1,x.2.2) ∈ [_,_] at hs
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  all_goals rcases hs with hs | hs
  all_goals simp only [Prod.mk.injEq] at hs
  all_goals obtain ⟨rfl,rfl,rfl,hkind,_⟩ := hs
  all_goals rw [hkind] at hf
  all_goals simp only [BF0o.k191,BF0o.k192,BF0o.k193,BF0o.k194,BF0o.k195,
    BF0o.k250,BF0o.k251,BF0o.k252,Kind.face,xm,xp,ym,yp] at hf
  all_goals exact ⟨rfl,rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩

namespace Grammar

open Tile.Checker.CBPDescriptor

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

open Tile.Construction.Select.StoreSpelling

end Grammar

section NativeForm

open Tile.Construction.Select.SpellInj Tile.Construction.Labels.StringReplaceCertificate

end NativeForm

namespace Grammar

open Tile.Checker.CBPDescriptor Tile.Construction.Select.StoreSpelling

end Grammar

/-- Project exactly the original first six complete class-site slices.
These are source statements; no source state or row is instantiated. -/
theorem original_low_source (b bp : Bool) (x : Slot)
    (hx : x ∈ BF0o.data.slots b bp) (e : Direction 3) (c : Nat) (A : List Sel)
    (hf : x.2.1.face e = some (c,A)) (hc : c ≤ 5) :
    (c = 4 ∧ (e = xp ∨ e = xm) ∧ A = [Sel.s]) ∨
      (c = 5 ∧ ((e = zm ∧ A = [Sel.s]) ∨ (e = zp ∧ A = [Sel.t]))) := by
  have hclass : x.2.1.classAt e = some c := by
    simp only [Kind.classAt,hf,Option.map_some]
  have hs := ((BF0o.data.complete_of_completeB BF0o.data_complete).slots b bp x hx e c hclass).2
  interval_cases c
  all_goals first | (change _ ∈ ([] : List Site) at hs; cases hs) | skip
  · change (b,bp,e,x.2.1,x.2.2) ∈ [_,_,_,_,_,_,_,_] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs
    all_goals simp only [Prod.mk.injEq] at hs
    all_goals obtain ⟨rfl,rfl,rfl,hkind,_⟩ := hs
    all_goals rw [hkind] at hf
    all_goals simp only [BF0o.k0,BF0o.k1,Kind.face,xm,xp,ym,yp,zm,zp] at hf
    all_goals first
      | exact Or.inl ⟨rfl,Or.inl rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩
      | exact Or.inl ⟨rfl,Or.inr rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩
  · change (b,bp,e,x.2.1,x.2.2) ∈ [_,_,_,_,_,_,_,_] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs
    all_goals simp only [Prod.mk.injEq] at hs
    all_goals obtain ⟨rfl,rfl,rfl,hkind,_⟩ := hs
    all_goals rw [hkind] at hf
    all_goals simp only [BF0o.k0,BF0o.k132,Kind.face,xm,xp,ym,yp,zm,zp] at hf
    all_goals apply Or.inr
    all_goals first
      | exact ⟨rfl,Or.inl ⟨rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩⟩
      | exact ⟨rfl,Or.inr ⟨rfl,(congrArg Prod.snd (Option.some.inj hf)).symm⟩⟩

theorem slot_low_source (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (e : Direction 3) (c : Nat) (A : List Sel)
    (hf : x.2.1.face e = some (c,A)) (hc : c ≤ 5) :
    (c = 4 ∧ (e = xp ∨ e = xm) ∧ A = [Sel.s]) ∨
      (c = 5 ∧ ((e = zm ∧ A = [Sel.s]) ∨ (e = zp ∧ A = [Sel.t]))) := by
  have slots : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp) := hx
  rcases Tile.Construction.Select.OddElbowFaces.odd_elbow_face_source side r.b r.bp x slots e (c,A)
      hf with
    ⟨y,hy,hyf⟩ | first | second
  · have same : (Tile.Construction.Family.Select.oddData side).slots r.b r.bp =
      BF0o.data.slots r.b r.bp := by
      fin_cases side <;> rfl
    rw [same] at hy
    exact original_low_source r.b r.bp y hy e c A hyf hc
  · have eq := congrArg Prod.fst first
    cases hb : r.b <;> cases hw : r.bp
    all_goals simp only [Tile.Construction.Select.OddElbowSemantic.firstStoreRole,
      Tile.Checker.CBPDescriptor.StoreRole.classIndex,hb,hw] at eq
    all_goals omega
  · have eq := congrArg Prod.fst second
    cases hb : r.b <;> cases hw : r.bp
    all_goals simp only [Tile.Construction.Select.OddElbowFaces.secondStoreRole,
      Tile.Checker.CBPDescriptor.StoreRole.classIndex,hb,hw] at eq
    all_goals omega

/-- An actual low-class query preserves its source-only selectors through
the original elbow, at the very same arbitrary machine row. -/
theorem query_low_source (side : Fin 4) (r : Row) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)
    (e : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r e = some l)
        (hc : l.1 ≤ 5) :
    (l = (4,[r.s]) ∧ (e = xp ∨ e = xm)) ∨
      (l.1 = 5 ∧ ((e = zm ∧ l.2 = [r.s]) ∨ (e = zp ∧ l.2 = [r.t]))) := by
  change (x.2.1.face e).map _ = some l at hf
  obtain ⟨⟨c,A⟩,symbolic,values⟩ := Option.map_eq_some_iff.mp hf
  have ceq : c = l.1 := congrArg Prod.fst values
  have veq : A.map (evalSel (Tile.Construction.Family.Select.oddData side).elbow.keyOf r) = l.2 :=
    congrArg Prod.snd values
  rcases slot_low_source side r x hx e c A symbolic (ceq ▸ hc) with ⟨rfl,hdir,rfl⟩ | ⟨rfl,hrole⟩
  · apply Or.inl
    refine ⟨Prod.ext ceq.symm ?_,hdir⟩
    simpa only [List.map_cons,List.map_nil,evalSel] using veq.symm
  · apply Or.inr
    refine ⟨ceq.symm,?_⟩
    rcases hrole with ⟨he,rfl⟩ | ⟨he,rfl⟩
    · exact Or.inl ⟨he,by simpa only [List.map_cons,List.map_nil,evalSel] using veq.symm⟩
    · exact Or.inr ⟨he,by simpa only [List.map_cons,List.map_nil,evalSel] using veq.symm⟩

/-- A singleton filter retains only its head occurrence, not a second
occurrence with equal value.  The actual source ordinal is preserved. -/
theorem singleton_filter_index {α : Type} (p : α → Bool) (a x : α) (rest : List α)
    (j : Nat) (ha : p a = true) (hfilter : (a :: rest).filter p = [a])
    (hx : (a :: rest)[j]? = some x) (hpx : p x = true) : j = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    have hnil : rest.filter p = [] := by
      simpa only [List.filter_cons,ha,if_true,List.cons.injEq,true_and] using hfilter
    have hm : x ∈ rest := List.mem_of_getElem? hx
    have hf := List.mem_filter.mpr ⟨hm,hpx⟩
    rw [hnil] at hf
    cases hf

/-- The excluded launch direction really has ordinal zero in the
original list; a kind equality is not substituted for an index proof. -/
theorem class_five_zm_index (side : Fin 4) (r : Row) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r zm =
        some (5,r.s :: [])) : j = 0 := by
  change (x.2.1.face zm).map _ = some (5,[r.s]) at hf
  obtain ⟨⟨c,A⟩,hs,he⟩ := Option.map_eq_some_iff.mp hf
  have hc : c = 5 := congrArg Prod.fst he
  subst c
  have hp : Tile.Construction.Odd.AlignSourceInverse.separatedZmB x.2.1 = false := by
    simp only [Tile.Construction.Odd.AlignSourceInverse.separatedZmB,hs,
        Tile.Construction.Odd.AlignSourceInverse.odd_template_five]
    rfl
  let a : Slot := (pos (-1) 1 1,(Tile.Construction.Family.Select.oddData side).luKind,Mode.plain)
  have hshape : (Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp =
      a :: ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp).tail := by
    rw [Tile.Construction.Odd.AlignSourceInverse.odd_slots_same]
    fin_cases side <;> cases r.b <;> cases r.bp <;> rfl
  have hfilter := Tile.Construction.Odd.AlignSourceInverse.odd_launch_source_filter side r.b r.bp
  rw [hshape] at hx hfilter
  have hlu : a.2.1.face zm = some (5,[Sel.s]) := by fin_cases side <;> rfl
  have hpa : Bool.not (Tile.Construction.Odd.AlignSourceInverse.separatedZmB a.2.1) = true := by
    simp only [Tile.Construction.Odd.AlignSourceInverse.separatedZmB,hlu,
        Tile.Construction.Odd.AlignSourceInverse.odd_template_five]
    rfl
  exact singleton_filter_index (fun (y : Slot) => Bool.not
      (Tile.Construction.Odd.AlignSourceInverse.separatedZmB y.2.1))
    a x _ j hpa hfilter hx (by simp only [hp,Bool.not_false])

/-- A permitted original class-five query is the fork's +z field at the
same actual target state.  The sole -z alternative is excluded internally. -/
theorem query_five_proof (side : Fin 4) (r : Row) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hc : l.1 = 5) (hnot : ¬(j = 0 ∧ d = zm)) : d = zp ∧ l = (5,[r.t]) := by
  rcases query_low_source side r x (List.mem_of_getElem? hx) d l hf (by omega) with hl | ⟨_,hrole⟩
  · have : l.1 = 4 := congrArg Prod.fst hl.1
    omega
  · rcases hrole with ⟨rfl,hvals⟩ | ⟨he,hvals⟩
    · have hl : l = (5,[r.s]) := Prod.ext hc hvals
      rw [hl] at hf
      exact (hnot ⟨class_five_zm_index side r j x hx hf,rfl⟩).elim
    · exact ⟨he,Prod.ext hc hvals⟩

namespace Grammar

open Tile.Construction.Select.SpellInj

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

end Grammar

end Tile.Construction.Odd.SlotReceiver



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Odd in
open Tile.Construction.Odd.SlotReceiver in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Select.Select in
open Tile.Checker.CBPDescriptor in
open Tile.Construction.Select.SpellInj in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Select.SpellInj in
open Tile.Checker.CBPDescriptor in
open Tile.Construction.Select.StoreSpelling in
theorem solution :
    ∀ (side : Fin 4) (r : Row) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hc : l.1 = 5) (hnot : ¬(j = 0 ∧ d = zm)),
    d = zp ∧ l = (5,[r.t]) :=
  @Tile.Construction.Odd.SlotReceiver.query_five_proof
end
