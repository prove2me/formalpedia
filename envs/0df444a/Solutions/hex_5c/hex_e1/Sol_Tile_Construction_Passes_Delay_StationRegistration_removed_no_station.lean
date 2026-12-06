-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.StationRegistration.removed_no_station
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:24:30.664062+00:00
-- url     : https://prove2.me/submissions/9f69c018-c35f-40de-b95d-96fe4c736192

import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier
import Definitions.hex_02.hex_ee.Def_Tile_Construction_Passes_Delay_StationRegistration
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Theorems.hex_67.hex_3c.Thm_Tile_Construction_Passes_Delay_StructuralNorthSpellingInj_north_preimage
import Theorems.hex_b3.hex_bc.Thm_Tile_Construction_Passes_Delay_GuideSpelling_guide_preimage
import Theorems.hex_3a.hex_44.Thm_Tile_Construction_Passes_Delay_DepositSignature_noAt_taggedSpell

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    penult (frame a j) = some 'F' := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

/-- Exact exclusion needed for F: non-Closed AND Unframed, not non-Closed alone. -/
theorem framed_nonclosed_ne_closed {a b : String}
    (ha : Unframed a) (hna : ¬ Closed a) (hb : Closed b) (j k : Fin 4) :
    frame a j ≠ frame b k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed ha (Closed.unframed hb) h
  apply hna
  rw [hab]
  exact hb

theorem unframed_of_penult {a : String} (ha : penult a ≠ some 'F') : Unframed a := by
  intro j hj b h
  exact ha (by rw [h, penult_frame hj])

/-- Arbitrary prefixes require no @-freeness or state-name hypothesis. -/
theorem suffix_nonclosed_unframed (a : String) {z : String}
    (hz : 2 ≤ z.toList.length) (hlast : lastChar z ≠ some ']')
    (hpenult : penult z ≠ some 'F') :
    ¬ Closed (a ++ z) ∧ Unframed (a ++ z) := by
  have hne : z.toList ≠ [] := by
    intro hnil
    rw [hnil] at hz
    exact (by decide : ¬ 2 ≤ ([] : List Char).length) hz
  constructor
  · intro h
    apply hlast
    change lastChar (a ++ z) = some ']' at h
    rwa [lastChar_append a hne] at h
  · apply unframed_of_penult
    rwa [penult_append a hz]

theorem mode_nonclosed_unframed (a : String) (travel : Bool) :
    ¬ Closed (a ++ (if travel then "~T" else "~D")) ∧
      Unframed (a ++ (if travel then "~T" else "~D")) := by
  apply suffix_nonclosed_unframed
  · cases travel <;> decide
  · cases travel <;> decide
  · cases travel <;> decide

theorem framed_mode_ne_closed (a : String) (travel : Bool) {b : String}
    (hb : Closed b) (j k : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame b k := by
  obtain ⟨hn, hu⟩ := mode_nonclosed_unframed a travel
  exact framed_nonclosed_ne_closed hu hn hb j k

end Tile.Construction.Labels.SourceLabelGrammar



end

-- source: Tile.Construction.Passes.Delay.SerialClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Every present serial face is its incoming label, an indexed internal
output, or the declared final output. This holds even before proving that
input and output directions differ. -/
theorem serialTile_face_cases (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label))
    (i : Fin xs.length) (e : Direction 3) (g : Label)
    (hf : serialTile xs producer incoming edge finalPort i e = some g) :
    (e = toward (point xs i) (prior xs producer i) ∧
      (if i.val = 0 then incoming else edge (i.val-1)) = g) ∨
    (∃ h : i.val+1 < xs.length,
      e = toward (point xs i) (point xs ⟨i.val+1,h⟩) ∧ edge i.val = g) ∨
    (¬i.val+1 < xs.length ∧ finalPort = some (e,g)) := by
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · left
    refine ⟨he,?_⟩
    simpa only [serialTile,he,↓reduceIte,Option.some.injEq] using hf
  · simp only [serialTile,he,↓reduceIte] at hf
    by_cases hn : i.val+1 < xs.length
    · simp only [hn,dite_true] at hf
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val+1,hn⟩)
      · right; left
        refine ⟨hn,hd,?_⟩
        simpa only [hd,↓reduceIte,Option.some.injEq] using hf
      · simp only [hd,↓reduceIte] at hf
        contradiction
    · simp only [hn,dite_false] at hf
      cases hfinal : finalPort with
      | none => simp only [hfinal] at hf; contradiction
      | some pair =>
        obtain ⟨d,l⟩ := pair
        by_cases hd : e = d
        · right; right
          refine ⟨hn,?_⟩
          have hg : l = g := by simpa only [hfinal,hd,↓reduceIte,Option.some.injEq] using hf
          simpa only [hd,hg] using hfinal
        · simp only [hfinal,hd,↓reduceIte] at hf
          contradiction

end Tile.Construction.Passes.Delay.SerialClassifier



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

/-- The first at-sign determines the normalized outer frame before any
tuple fields are parsed. This proof permits arbitrary decimal edge indices. -/
theorem render_no_at_injective (a b : String) (j k : Fin 4)
    (ha : '@' ∉ a.toList) (hb : '@' ∉ b.toList)
    (h : Tile.Construction.Family.F0DelayTagged.render (a,j) =
        Tile.Construction.Family.F0DelayTagged.render (b,k)) :
    a = b ∧ j = k := by
  by_cases hj : j.val = 0
  · by_cases hk : k.val = 0
    · refine ⟨by simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h,
        Fin.ext (by omega)⟩
    · have he : a = b ++ "@F" ++ toString k.val := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply ha
      rw [he]
      simp [String.toList_append]
  · by_cases hk : k.val = 0
    · have he : a ++ "@F" ++ toString j.val = b := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply hb
      rw [← he]
      simp [String.toList_append]
    · have hlit : "@F" = String.singleton '@' ++ "F" := by decide
      have he0 : a ++ "@F" ++ toString j.val = b ++ "@F" ++ toString k.val := by
        simpa only [Tile.Construction.Family.F0DelayTagged.render,if_neg hj,if_neg hk] using h
      rw [hlit] at he0
      have he : a ++ String.singleton '@' ++ ("F" ++ toString j.val) =
          b ++ String.singleton '@' ++ ("F" ++ toString k.val) := by
        simpa only [String.append_assoc] using he0
      obtain ⟨hab,hjk⟩ := string_separator_inj '@' _ _ _ _ ha hb he
      refine ⟨hab,Fin.ext ?_⟩
      exact Nat.repr_injective ((String.append_right_inj "F").mp hjk)

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem mode_ne_closed (stem : String) (μ : Mode) (s : String)
    (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem false hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem true hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem close_mode (s t : String) : s++"]~"++t=(s++"]")++"~"++t :=
  congrArg (fun a=>a++t) (show s++"]"++"~"=s++("]"++"~") from String.append_assoc).symm

theorem mode_parts (g : Label) (wire : StationWire g) :
    ∃stem mu,Tile.Construction.Passes.Delay.Spelling.spell
        g=stem++"~"++Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu := by
  cases g with
  | north mu port => exact ⟨_,mu,rfl⟩
  | guide mu p state port =>
    cases port with
    | entrance => exact ⟨_,mu,close_mode
        ("c43-r1-guide-in["++Tile.Construction.Passes.Delay.WestSpelling.paritySpell
            p++","++stateName state) _⟩
    | edge i => exact ⟨_,mu,close_mode
        ("c43-r1-edge[guide,"++Tile.Construction.Passes.Delay.WestSpelling.paritySpell
            p++","++stateName state++","++toString i.val) _⟩
    | fork => exact ⟨_,mu,close_mode
        ("c43-r1-guide-fork["++Tile.Construction.Passes.Delay.WestSpelling.paritySpell
            p++","++stateName state) _⟩
  | _ => cases wire

theorem dly_preimage (a g : Label) (wire : StationWire g) (j r : Fin 4)
    (equal : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered a
        j=Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) :
    a=g ∧ j=r := by
  have rendered : Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell a).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell a).2+j)=
    Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.F0DelayTagged.taggedSpell g).1,
          (Tile.Construction.Family.F0DelayTagged.taggedSpell g).2+r) := equal
  obtain ⟨base,frame⟩:=Tile.Construction.Passes.Delay.DepositRepairLabels.render_no_at_injective _ _
      _ _
    (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell a)
        (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell g) rendered
  have right : (Tile.Construction.Family.F0DelayTagged.taggedSpell
      g).1=Tile.Construction.Passes.Delay.Spelling.spell g := by
    cases g <;> try cases wire
    all_goals rfl
  rw [right] at base
  have notGate : ∀mu p,a≠.gate mu p := by
    intro mu p eq
    subst a
    have closed : Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Family.F0DelayTagged.gateBase mu p) := by
      unfold Tile.Construction.Family.F0DelayTagged.gateBase
      rw [show (",3]]]" : String)=",3]]"++"]" from rfl,←String.append_assoc]
      exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.append_closed _
    obtain ⟨stem,nu,eq⟩:=mode_parts g wire
    simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,Prod.fst] at base
    rw [eq] at base
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.mode_ne_closed stem nu _ closed 0
        0
      (by simpa only [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame] using
        congrArg (fun s=>Tile.Construction.Labels.SourceSpell.frame s 0) base.symm)
  have left : (Tile.Construction.Family.F0DelayTagged.taggedSpell
      a).1=Tile.Construction.Passes.Delay.Spelling.spell a := by
    cases a <;> try rfl
    exact False.elim (notGate _ _ rfl)
  rw [left] at base
  have typed : a=g := by
    cases g with
    | north mu port =>
        exact Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage a mu port
            base
    | guide mu p state port => exact Tile.Construction.Passes.Delay.GuideSpelling.guide_preimage a
                                mu p state port base
    | _ => cases wire
  subst a
  refine ⟨rfl,?_⟩
  cases g <;> try cases wire
  all_goals simpa only [Tile.Construction.Family.F0DelayTagged.taggedSpell,Prod.snd,zero_add] using
              frame

attribute [local irreducible] Tile.Construction.Family.OwnedCore.HeadIn

theorem prefix_no_station (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length)
    (e : Direction 3) (g : Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
      (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e=some g) : ¬ StationWire
          g := by
  have hIn : ¬ StationWire (.resetStart a.1 a.2.1 (.live
      (Tile.Construction.Passes.Delay.DepositRepairStock.key a))) :=
    fun h=>h
  have hEdge (n : Nat) : ¬ StationWire
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) n) := by
    obtain ⟨ph,bit,first,final,hkey⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit
        a
    rw [hkey,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]
    exact fun h=>h
  have hFinal (d : Direction 3) (l : Label)
      (h : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a)=some (d,l)) : ¬ StationWire
            l := by
    obtain ⟨ph,bit,first,final,hkey⟩:=Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit
        a
    rw [hkey] at h
    cases final <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,
        Option.some.injEq,
      Prod.mk.injEq] at h
    all_goals obtain ⟨_,rfl⟩:=h
    all_goals exact fun h=>h
  obtain hi | ho | hfin:=Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
    (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
    i e g hf
  · obtain ⟨_,hg⟩:=hi
    split_ifs at hg
    · exact hg ▸ hIn
    · exact hg ▸ hEdge _
  · obtain ⟨_,_,hg⟩:=ho
    exact hg ▸ hEdge _
  · exact hFinal e g hfin.2

/-- No removed old deposit-prefix type has an occupied retained-route
query face. This uses original serial source constructors, not a test of
all removed physical tiles. -/
theorem removed_no_station_proof (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.E) (g : Label) (hg : StationWire g)
    (r : Fin 4) (e : Direction 3) :
    t e ≠ some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) := by
  intro hf
  obtain ⟨a,j,i,rfl⟩:=(Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  change Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i) e =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) at hf
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at hf
  obtain ⟨l,hl,hspell⟩:=Option.map_eq_some_iff.mp hf
  obtain ⟨rfl,_⟩:=dly_preimage l g hg j r hspell
  exact prefix_no_station a i _ _ hl hg

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.Construction.Passes.Out.OutgoingPassWriters

end

end Tile.Construction.Passes.Delay.StationRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.StationRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Out.OutgoingSource in
theorem solution :
    ∀ (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.E) (g : Label) (hg : StationWire g)
    (r : Fin 4) (e : Direction 3),
    t e ≠ some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) :=
  @Tile.Construction.Passes.Delay.StationRegistration.removed_no_station_proof
end
