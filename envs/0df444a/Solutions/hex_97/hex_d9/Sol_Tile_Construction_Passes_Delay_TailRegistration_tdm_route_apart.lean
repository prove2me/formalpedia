-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.TailRegistration.tdm_route_apart
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:04:42.751129+00:00
-- url     : https://prove2.me/submissions/e9a4a70d-730d-4bf0-b175-f2e3ec6d0383

import Definitions.hex_a2.hex_85.Def_Tile_Construction_Passes_Delay_TailRegistration
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

@[simp] theorem toString_str (s : String) : toString s = s := rfl

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

/-- Two lists that avoid a delimiter class and are followed by delimiters split uniquely. -/
theorem split_avoid (P : Char → Prop) : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, ¬ P a) → (∀ a ∈ y, ¬ P a) → P c → P c' →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc) (hy b (by simp))
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ hc') (hx a (by simp))
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_avoid P (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Passes.Delay.FieldSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FieldGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.WestSpelling (modeSpell paritySpell bitSpell keySpell)

open Tile.Construction.Passes.Delay.FrameExclusion

theorem key_head (k : DKey) :
    ∃ tail : String, keySpell k = String.singleton 'D' ++ tail := by
  cases k with
  | idle phase =>
    refine ⟨"LYi" ++ toString phase, ?_⟩
    simpa only [keySpell, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase)
        (show "DLYi" = String.singleton 'D' ++ "LYi" from rfl)
  | deposit phase bit first final =>
    refine ⟨"LYd" ++ toString phase ++ "b" ++ bitSpell bit ++
      (if first then "F" else "") ++ (if final then "Z" else ""), ?_⟩
    simpa only [keySpell, String.append_assoc] using
      congrArg (fun x : String => x ++ toString phase ++ "b" ++ bitSpell bit ++
        (if first then "F" else "") ++ (if final then "Z" else ""))
        (show "DLYd" = String.singleton 'D' ++ "LYd" from rfl)
  | dormant => exact ⟨"LYdormant", rfl⟩

end Tile.Construction.Passes.Delay.FieldGrammar

namespace Tile.Construction.Passes.Delay.FieldGrammar

end Tile.Construction.Passes.Delay.FieldGrammar



end

-- source: Tile.Construction.Passes.Delay.TailRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TailRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem noHash_append {s t : String} (hs : NoHash s) (ht : NoHash t) : NoHash (s++t) := by
  simpa only [NoHash,String.toList_append,List.mem_append,not_or] using And.intro hs ht

theorem noHash_digits (n : Nat) : '#' ∉ Nat.toDigits 10 n := by
  intro h
  have hd:=Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n '#' h
  contradiction

theorem noHash_nat (n : Nat) : NoHash (toString n) := by
  simpa [NoHash] using noHash_digits n

/-- Both real port-prefix grammars contain only original literal chunks,
parity/first flags and decimal indices, never the key delimiter. -/
theorem noHash_parity (p : Parity) :
    NoHash (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) := by cases p <;> decide

theorem noHash_route (p : Parity) (port : RoutePort) :
    NoHash (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port) := by
  have hp:=noHash_parity p
  cases port with
  | tailEdge n | headEdge n | excursionEdge n =>
    have hn:=noHash_nat n
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | tailFork | upperStart =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | lowerStart first =>
    have hf : NoHash (if first then "first" else "middle") := by cases first <;> decide
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | lowerEdge first n =>
    have hn:=noHash_nat n
    have hf : NoHash (if first then "first" else "middle") := by cases first <;> decide
    dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide

theorem noHash_west (p : Parity) (port : Tile.Construction.Passes.Delay.West.WestPort) :
    NoHash (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port) := by
  have hp:=noHash_parity p
  cases port with
  | entrance | arrive =>
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide
  | edge n =>
    have hn:=noHash_nat n.val
    dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    repeat apply noHash_append
    all_goals first | assumption | decide

/-- Split at the first actual key delimiter. Arbitrary suffixes include
both mode and physical-frame encodings, without affecting the first key character. -/
theorem dly_key_ne_tdm (a b : String) (ha : NoHash a) (hb : NoHash b)
    (key : DKey) (u v : String) :
    a++"#"++Tile.Construction.Passes.Delay.WestSpelling.keySpell key++u ≠ b++"#T"++v := by
  intro h
  obtain ⟨tail,ht⟩:=Tile.Construction.Passes.Delay.FieldGrammar.key_head key
  rw [ht] at h
  have hh:=congrArg String.toList h
  simp only [String.toList_append,String.toList_singleton,List.append_assoc,
    List.singleton_append] at hh
  change a.toList ++ '#' :: 'D' :: (tail.toList ++ u.toList) =
    b.toList ++ '#' :: 'T' :: v.toList at hh
  have split:= (Tile.Construction.Passes.Delay.SpellFaithful2.split_avoid (fun c : Char=>c='#')
    (x:=a.toList) (y:=b.toList)
    (fun c hc he=>ha (he ▸ hc)) (fun c hc he=>hb (he ▸ hc)) rfl rfl).mp hh
  have hd:=congrArg List.head? split.2.2
  exact (by decide : ('D' : Char) ≠ 'T') (by simpa only [List.head?_cons,Option.some.injEq] using
                                              hd)

theorem query_parts (g : Label) (hg : RouteQuery g) :
    ∃ a k tail, NoHash a ∧ Tile.Construction.Passes.Delay.Spelling.spell g=
      a++"#"++Tile.Construction.Passes.Delay.WestSpelling.keySpell k++tail := by
  cases g with
  | route mu p k port =>
    exact ⟨_,k,"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu,noHash_route p port,by
      simp only [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.Spelling.routeSpell,String.append_assoc]⟩
  | west w =>
    exact ⟨_,w.key,"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell w.mode,
        noHash_west w.parity w.port,by
      simp only [Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.spell,String.append_assoc]⟩
  | _ => cases hg

theorem query_frame (g : Label) (hg : RouteQuery g) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j=
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Passes.Delay.Spelling.spell g)
          j := by
  cases g with
  | route mu p key port =>
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.F0DelayTagged.taggedSpell]
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
    rw [zero_add]
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j
  | west w =>
    simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.F0DelayTagged.taggedSpell]
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j)=_
    rw [zero_add]
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame _ j
  | _ => cases hg

theorem keyed_tdm_apart (base : String) (hbase : NoHash base)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Tile.Construction.Passes.Tdm.Core.Mode) :
    Apart (Tile.Construction.Passes.Tdm.RouteFamily.keyed j mu base) := by
  intro g hg r k eq
  obtain ⟨a,key,tail,ha,hgspell⟩:=query_parts g hg
  rw [query_frame g hg,Tile.Construction.Labels.SourceSpell.frame,
      Tile.Construction.Labels.SourceSpell.suffix,hgspell] at eq
  have he : a++"#"++Tile.Construction.Passes.Delay.WestSpelling.keySpell key++
      (tail++(if r.val=0 then "" else "@F"++toString r.val)) =
      base++"#T"++("DM"++toString (j.val+1)++(if mu then "~T" else "~D")++
        (if k.val=0 then "" else "@F"++toString k.val)) := by
    simp only [show "#T" = "#"++"T" from rfl, show "TDM" = "T"++"DM" from rfl]
    simpa only [Tile.Construction.Passes.Tdm.RouteFamily.keyed,
        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
      Tile.Construction.Passes.Tdm.Core.modeSpell,show "TDM" = "T"++"DM" from rfl,
          Tile.Construction.Labels.SourceSpell.frame,Tile.Construction.Labels.SourceSpell.suffix,
          String.append_assoc]
      using eq
  exact dly_key_ne_tdm a base ha hbase key _ _ he

theorem noHash_intercalate (xs : List String) (hx : ∀ s ∈ xs, NoHash s) :
    NoHash (String.intercalate "," xs) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    cases xs with
    | nil => simpa using hx a (by simp)
    | cons b xs =>
      rw [String.intercalate_cons_cons]
      exact noHash_append (noHash_append (hx a (by simp)) (by decide))
        (ih (fun s hs=>hx s (List.mem_cons_of_mem _ hs)))

theorem routeLabel_apart (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Tile.Construction.Passes.Tdm.Core.Mode)
    (family : String) (fields : List String) (hf : NoHash family)
    (hfields : ∀ s ∈ fields, NoHash s) :
    Apart (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j mu family fields) := by
  apply keyed_tdm_apart
  exact noHash_append (noHash_append (noHash_append
    (noHash_append (by decide) hf) (by decide))
    (noHash_intercalate fields hfields)) (by decide)

theorem tdm_parity_noHash (p : Tile.Construction.Passes.Tdm.Core.Parity) :
    NoHash (Tile.Construction.Passes.Tdm.Core.parityName p) := by cases p <;> decide

/-- All actual private TDM route labels carry their own TDM key. The
source prefixes are proved delimiter-free here, not assumed for arbitrary bases. -/
theorem tdm_private_route_labels (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) :
    (∀ n, Apart (Tile.Construction.Passes.Tdm.RouteFamily.tailEdge j mu p n)) ∧
    Apart (Tile.Construction.Passes.Tdm.RouteFamily.tailFork j mu p) ∧
    (∀ first, Apart (Tile.Construction.Passes.Tdm.RouteFamily.lowerStart j mu p first)) ∧
    (∀ first n, Apart (Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge j mu p first n)) ∧
    Apart (Tile.Construction.Passes.Tdm.RouteFamily.westIn j mu p) ∧
    (∀ n, Apart (Tile.Construction.Passes.Tdm.RouteFamily.westEdge j mu p n)) ∧
    Apart (Tile.Construction.Passes.Tdm.RouteFamily.westArrive j mu p) ∧
    Apart (Tile.Construction.Passes.Tdm.RouteFamily.upperStart j mu p) ∧
    (∀ n, Apart (Tile.Construction.Passes.Tdm.RouteFamily.headEdge j mu p n)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros
  all_goals apply routeLabel_apart
  all_goals first | decide | skip
  all_goals
    have hn : ∀ n : Nat, '#' ∉ (toString n).toList := noHash_nat
    have hp : '#' ∉ (Tile.Construction.Passes.Tdm.Core.parityName p).toList := tdm_parity_noHash p
    simp [NoHash,hp,noHash_digits]
    all_goals split_ifs <;> simp [NoHash,noHash_digits]

theorem avoid_append {s : String} (t : String) {n : Nat} {c : Char}
    (h : AvoidAt s n c) : AvoidAt (s++t) n c := by
  obtain ⟨d,hd,he⟩:=h
  exact ⟨d,hd,Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append s t n d he⟩

theorem query_avoid (g : Label) (hg : RouteQuery g) (n : Nat) (c : Char)
    (hr : ∀ p port, AvoidAt (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port) n c)
    (hw : ∀ p port, AvoidAt (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port) n c) :
    AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) n c := by
  cases g with
  | route mu p key port =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell]
    repeat apply avoid_append
    exact hr p port
  | west w =>
    dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell]
    repeat apply avoid_append
    exact hw w.parity w.port
  | _ => cases hg

theorem query_avoid7 (g : Label) (hg : RouteQuery g) (c : Char)
    (hc : c='n' ∨ c='s') : AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) 7 c := by
  apply query_avoid g hg
  · intro p port
    rcases hc with rfl | rfl
    all_goals cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip
  · intro p port
    rcases hc with rfl | rfl
    all_goals cases port <;> dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip

theorem query_avoid13 (g : Label) (hg : RouteQuery g) :
    AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) 13 's' := by
  apply query_avoid g hg
  · intro p port
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip
  · intro p port
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
    all_goals repeat apply avoid_append
    all_goals simp [AvoidAt]
    all_goals first | exact ⟨_,by decide,by decide⟩ | skip

theorem apart_of_char (s : String) (n : Nat) (c : Char)
    (hquery : ∀ g, RouteQuery g → AvoidAt (Tile.Construction.Passes.Delay.Spelling.spell g) n c)
    (hs : s.toList[n]?=some c) : Apart s := by
  intro g hg j k he
  obtain ⟨d,hd,hgchar⟩:=hquery g hg
  have h1:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ j n d hgchar
  have h2:=Tile.Construction.Passes.Delay.DepositCatalogForeign.frame_char _ k n c hs
  rw [query_frame g hg] at he
  rw [he,h2] at h1
  exact hd (Option.some.inj h1.symm)

theorem resetStart_apart (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu p : Bool) : Apart (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j mu p) := by
  apply apart_of_char _ 13 's' query_avoid13
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
      Tile.Construction.Passes.Tdm.Core.modeSpell]
  repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  decide

theorem shear_apart (crossed : String) (k : Nat) :
    Apart (Tile.Construction.Family.F0Tdm.shearSpelling crossed k) := by
  apply apart_of_char _ 7 's' (fun g hg=>query_avoid7 g hg _ (Or.inr rfl))
  dsimp only [Tile.Construction.Family.F0Tdm.shearSpelling]
  repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
  decide

theorem nextLaunch_apart (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu p : Bool) : Apart (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mu p) := by
  apply apart_of_char _ 7 'n' (fun g hg=>query_avoid7 g hg _ (Or.inl rfl))
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · dsimp only [Tile.Construction.Passes.Tdm.North.lo,Tile.Construction.Passes.Tdm.North.localLab,
      Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
          Tile.Construction.Passes.Tdm.Core.modeSpell]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide
  · dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]
    repeat apply Tile.Construction.Passes.Delay.DepositCatalogForeign.char_append
    decide

theorem serialTile_apart (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String) (edge : Nat→String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Apart incoming) (hedge : ∀ n, Apart (edge n)) (hg : Apart g) :
    TileApart (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
        (some (d,g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first | (subst h; exact hedge _) | (obtain ⟨-,rfl⟩:=h; exact hedge _)

theorem role_apart (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileApart (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j mu p r) := by
  obtain ⟨hTE,hTF,hLS,hLE,hWI,hWE,hWA,hUS,hHE⟩:=tdm_private_route_labels j mu p
  have hR:=resetStart_apart j mu p
  have hN:=nextLaunch_apart j mu p
  cases r with
  | tail i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
    apply serialTile_apart <;> assumption
  | tailFork =>
    intro e l h
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
    split_ifs at h <;> cases h <;> first | assumption | exact hLS true
  | lowerFirst i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
    apply serialTile_apart
    · exact hLS true
    · exact hLE true
    · exact hWI
  | lowerMiddle i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
    apply serialTile_apart
    · exact hLS false
    · exact hLE false
    · exact hWI
  | west i =>
    intro e l h
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
    split_ifs at h <;> cases h <;>
      first | assumption | exact hWE _
  | middleFork =>
    intro e l h
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
    split_ifs at h <;> cases h <;> first | assumption | exact hLS false
  | head i =>
    simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.headTile]
    apply serialTile_apart <;> assumption

theorem withFace_some_apart {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileApart t) (hg : Apart g) : TileApart (Tile.Construction.Family.F0Tdm.withFace t f
        (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_apart {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileApart t) : TileApart (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_apart {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileApart a) (hb : TileApart b) : TileApart (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_apart (crossed : String) (k : Nat) (i o : Direction 3) :
    TileApart (Tile.Construction.Family.F0Tdm.shearBridgeTile crossed k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shear_apart _ _

theorem routeBase_apart (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
        TileApart (Tile.Construction.Passes.Tdm.RouteShear.baseTile j mu p r) := by
  have hr:=role_apart j mu p
  have hLF : ∀ i, TileApart (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j mu p true i) :=
    fun i=>hr (.lowerFirst i)
  have hLM : ∀ i, TileApart (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j mu p false i) :=
    fun i=>hr (.lowerMiddle i)
  have hH : ∀ i, TileApart (Tile.Construction.Passes.Tdm.RouteFamily.headTile j mu p i) :=
      fun i=>hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
      Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
    Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _ | exact hLM _ | exact hH _ | exact hr _ | exact shear_apart _ _
      | apply ite_apart | apply withFace_none_apart | apply withFace_some_apart)

/-- The actual sheared TDM route generator has no retained DELAY route or
west label on any face, after independent physical rotations. This covers
its real reset and final launch overrides as well as every private shear. -/
theorem tdm_route_apart_proof (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) :
    ∀ e l, t e=some l → ∀ g, RouteQuery g → ∀ j k : Fin 4,
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
          Tile.Construction.Labels.SourceSpell.frame l k := by
  obtain ⟨i,rfl⟩:=Tile.Construction.Family.Family.mem_stock.mp ht
  change TileApart (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_apart _ _ _ r
  | bridge c k =>
    simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
    unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
    split <;> exact ite_apart (shearBridgeTile_apart _ _ _ _) (shearBridgeTile_apart _ _ _ _)

open Tile.Construction.Prefix.EvenSourceLabels

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Simulation Tile.Construction.Tower.History Tile.Construction.Prefix.Source

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

end

end Tile.Construction.Passes.Delay.TailRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.TailRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
theorem solution :
    ∀ (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock),
    ∀ e l, t e=some l → ∀ g, RouteQuery g → ∀ j k : Fin 4,
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
          Tile.Construction.Labels.SourceSpell.frame l k :=
  @Tile.Construction.Passes.Delay.TailRegistration.tdm_route_apart_proof
end
