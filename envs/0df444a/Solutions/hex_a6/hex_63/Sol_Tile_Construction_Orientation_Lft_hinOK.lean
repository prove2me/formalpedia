-- Prove2me | solution 1 for Tile.Construction.Orientation.Lft.hinOK
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:04:41.112115+00:00
-- url     : https://prove2.me/submissions/68232e94-6d32-498f-b379-ef8849b17471

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
import Theorems.hex_ec.hex_da.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLft_safe
import Definitions.hex_62.hex_10.Def_Tile_Construction_Prefix_ReceiverCentre_grp
import Theorems.hex_9c.hex_f1.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvCopy_unpaint
import Theorems.hex_a8.hex_54.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLift_unpaint

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Seed.ColumnsTdnGenerated
section

set_option autoImplicit false

namespace Tile.Construction.Seed.ColumnsTdn

open Tile.Construction.Seed.Columns

theorem portCode_name : labelName[portCode]? = some "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by decide

end Tile.Construction.Seed.ColumnsTdn



end

-- source: Tile.Construction.Prefix.ReaderCensus
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderCensus

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory (r5Inventory Fam)

open Tile.Construction.Family.AlphabetPresenter (NoZFace)

open Tile.Construction.Family.AlphabetPresenter.NP (Stem Sep)

section Race

open Tile.Construction.Race.Race55Source

end Race

section Ret

open Tile.Construction.Return.Source

end Ret

section Z10B

end Z10B

/-- The frame-`j` launch spelled by `Tile.Construction.Family.F0TaggedCore.render` is the target. -/
theorem render_tgt (j : Fin 4) :
    Tile.Construction.Family.F0TaggedCore.render
        ("c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]", j) = tgt j := by
  fin_cases j <;> decide

end Tile.Construction.Prefix.ReaderCensus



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

theorem name_head (x : State) : ∃ rest,
    (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName x).toList =
      'L' :: 'F' :: 'T' :: '1' :: '.' :: rest := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  rcases stateName x with i | _ | k
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩
  · exact ⟨_, by simp [renderStateName]; exact rfl⟩

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Travel.TrvComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)

open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag outRouteRL trvRoute)

open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove inLab)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece headPiece segsM sh)

open Tile.Construction.Travel.TrvStationOrient (strTile EndsBr endsBr_append rot)

open Tile.Construction.Travel.TrvLabelDir (RecvDir NotBr)

theorem suffix_facts (j : Fin 4) (hj : j.val ≠ 0) :
    (Tile.Construction.Frames.Frozen.suffix j).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) ∧
    (Tile.Construction.Frames.Frozen.suffix j).toList.reverse[1]? = some 'F' ∧
    2 ≤ (Tile.Construction.Frames.Frozen.suffix j).toList.length := by
  fin_cases j
  · exact absurd rfl hj
  all_goals exact ⟨by decide, by decide, by decide⟩

theorem lastChar_ne (j : Fin 4) (hj : j.val ≠ 0) :
    Tile.Construction.Travel.TrvStationOrient.lastChar j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem label_last_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.getLast?_append, (suffix_facts j hj).1]
  rfl

theorem label_second_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.reverse[1]? = some 'F' := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; have := (suffix_facts j hj).2.2; omega)]
  exact (suffix_facts j hj).2.1

theorem not_fs_label (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    ¬ FrameSafe (Tile.Construction.Frames.Frozen.label j a) := by
  rintro (h | h)
  · unfold EndsBr at h
    rw [label_last_ne0 j hj a] at h
    exact lastChar_ne j hj (Option.some.inj h)
  · exact h (label_second_ne0 j hj a)

theorem label_zero_eq (j : Fin 4) (hj : j.val = 0) (a : String) :
    Tile.Construction.Frames.Frozen.label j a = a := by
  have : j = 0 := Fin.ext hj
  subst this
  exact Tile.Construction.Frames.Frozen.label_zero a

/-- A framed label whose base is frame-safe determines its frame and its base. -/
theorem frame_eq {a c : String} {j j' : Fin 4} (ha : FrameSafe a) (hc : FrameSafe c)
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' c) :
        j = j' ∧ a = c := by
  have hjj : j = j' := by
    by_cases hj : j.val = 0 <;> by_cases hj' : j'.val = 0
    · exact Fin.ext (hj.trans hj'.symm)
    · rw [label_zero_eq j hj] at h
      exact absurd (h ▸ ha) (not_fs_label j' hj' c)
    · rw [label_zero_eq j' hj'] at h
      exact absurd (h ▸ hc) (not_fs_label j hj a)
    · have h1 := label_last_ne0 j hj a
      rw [h, label_last_ne0 j' hj' c] at h1
      have h2 := Option.some.inj h1
      revert h2 hj hj'
      fin_cases j <;> fin_cases j' <;> decide
  subst hjj
  exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective j h⟩

end Tile.Construction.Travel.TrvComponentOrient



end

-- source: Tile.Construction.Passes.Lift.Lft1LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW dirG LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR dirR spellR spellWR baseR)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append)

open Tile.Construction.Travel.TrvLabelDir (Char7 NotBr)

/-- The four spelling classes of a canonical LIFT_1 station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) ∨
    (∃ g k, spellG γ = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (northPortSpell g)
        k) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, g, rfl⟩)
    | reset => exact Or.inr (Or.inr (Or.inl ⟨rfl, p, x, rfl⟩))
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (transitionOf p s b) e, rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (transitionOf p s b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (transitionOf p s b) e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (transitionOf p s b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (transitionOf p s b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (transitionOf p s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (transitionOf p s b) k o, rfl⟩
    | shear l k =>
      refine Or.inr (Or.inr (Or.inr ?_))
      cases l with
      | store e => exact ⟨.store (transitionOf p s b) e, k, rfl⟩
      | northPath n => exact ⟨.northPath (transitionOf p s b) n, k, rfl⟩
      | evenJog e => exact ⟨.evenJog (transitionOf p s b) e, k, rfl⟩
      | evenDrop e => exact ⟨.evenDrop (transitionOf p s b) e, k, rfl⟩
      | oddRepair n => exact ⟨.oddRepair (transitionOf p s b) n, k, rfl⟩
      | returnPath n => exact ⟨.returnPath (transitionOf p s b) n, k, rfl⟩
      | bridge k' o => exact ⟨.bridge (transitionOf p s b) k' o, k, rfl⟩
      | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
          Tile.Construction.Passes.Delay.SpellFaithful2.privBase])
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

end Tile.Construction.Passes.Lift.Lft1LabelDir



end

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- This append law requires a clean left piece. It is not an arbitrary
append homomorphism: the whole ~D/~T tokens must stay together. -/
theorem unpaintChars_clean_append (xs tail : List Char)
    (hx : ∀ c ∈ xs, c ≠ 'L' ∧ c ≠ 'T' ∧ c ≠ '~') :
    unpaintChars (xs ++ tail) = xs ++ unpaintChars tail := by
  revert hx
  induction xs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro hx
    have hc := hx c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x ≠ 'L' ∧ x ≠ 'T' ∧ x ≠ '~' :=
      fun x h => hx x (List.mem_cons_of_mem _ h)
    simp only [List.cons_append]
    conv_lhs => unfold unpaintChars
    simp only [if_neg hc.1, if_neg hc.2.1, if_neg hc.2.2]
    rw [ih hcs]

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR)

open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp TBr LoBr)

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling

attribute [local irreducible] Old

end Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar



end

-- source: Tile.Construction.Family.FReceivingCompat
section

set_option autoImplicit false

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

theorem lft_name_hasL (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s).toList := by
  obtain ⟨rest, h⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.name_head s
  rw [h]
  simp

theorem lft_north_hasL (g : Tile.Construction.Passes.Lift.Lft1Spelling.NorthPort) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g).toList := by
  cases g <;>
    (dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple,
          Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]) <;>
    simp [String.toList_append, lft_name_hasL]

theorem lft_guide_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell p s g).toList := by
  cases g <;> (dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell]) <;>
    simp [String.toList_append, lft_name_hasL]

theorem lft_shear_hasL (x : String) (n : Nat) (hx : 'L' ∈ x.toList) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x n).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp [String.toList_append, hx]

theorem lft_station_marker (γ : Tile.Construction.Passes.Lift.Lift1J.GLab)
    (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ = true) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1J.spellG γ).toList ∨
      (Tile.Construction.Passes.Lift.Lift1J.dirG γ = ym ∧ ∃ p s,
        Tile.Construction.Passes.Lift.Lift1J.spellG γ =
            Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p s) := by
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class γ hγ with
      ⟨g, hg⟩ | ⟨p, s, g, hg⟩ | ⟨hd, p, s, hg⟩ | ⟨g, n, hg⟩
  · left; rw [hg]; exact lft_north_hasL g
  · left; rw [hg]; exact lft_guide_hasL p s g
  · exact Or.inr ⟨hd, p, s, hg⟩
  · left; rw [hg]; exact lft_shear_hasL _ n (lft_north_hasL g)

theorem lft_key_hasL (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k).toList := by
  cases k <;> decide

theorem lft_keyed_hasL (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (base : String) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.keyed k base).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Route.keyed]
  simp [String.toList_append, lft_key_hasL]

theorem lft_base_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | resetStart =>
    change 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k).toList
    dsimp only [Tile.Construction.Passes.Lift.Lft1Route.resetStart]
    simp [String.toList_append, lft_key_hasL]
  | launch =>
    change 'L' ∈ (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k).toList
    dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
    simp [String.toList_append]
  | shear l n => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | _ => exact lft_keyed_hasL k _

theorem lft_route_hasL (p : Tile.Construction.Passes.Lift.Lift1J.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l).toList := by
  cases l with
  | shear l n => exact lft_shear_hasL _ n (lft_base_hasL p k l hl)
  | missing => exact (hl : False).elim
  | _ => exact lft_base_hasL p k _ hl

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.Core (Pass)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

attribute [local irreducible] NoL

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvLabelDir (Char7)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

end Tile.Construction.Family.FReceivingCompat

namespace Tile.Construction.Family.FReceivingCompat

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

end Tile.Construction.Family.FReceivingCompat



end

-- source: Tile.Construction.Family.ProbeTailOwnForeign
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnForeign

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.FrameZero.ProbeTailOwnClass (HP5 HProbe HReset P5Cls)

open Tile.Construction.Probe.TailOwnPlatform (Absent Owner)

theorem portLabel_split : Tile.Construction.Labels.DRPString.portLabel = loQ6 ++ "HEAD,3]]]" := rfl

end Tile.Construction.Family.ProbeTailOwnForeign



end

-- source: Tile.Construction.Orientation.ResidueGate
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.ResidueGate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

open Tile.Construction.Orientation.Cone (ConeLaw ZmClosed PortFace)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The seed port label of side `k` is the framed odd Q6SER HEAD launch. -/
theorem port_eq (k : Fin 4) :
    Tile.Construction.Seed.Inventory.runtimeLabel (Tile.Construction.Seed.ColumnsTdn.portCode, k) =
      Tile.Construction.Frames.Frozen.label k Tile.Construction.Labels.DRPString.portLabel := by
  have hname : Tile.Construction.Seed.Inventory.labelName
      Tile.Construction.Seed.ColumnsTdn.portCode =
      "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" := by
    simp only [Tile.Construction.Seed.Inventory.labelName,
        Tile.Construction.Seed.ColumnsTdn.portCode_name, Option.getD_some]
  rw [Tile.Construction.Seed.Inventory.runtimeLabel, hname]
  exact Tile.Construction.Prefix.ReaderCensus.render_tgt k

theorem symm_zp (k : Fin 4) : (Tile.Construction.Family.FrameAction.dirPerm
    (Tile.Construction.Native.QT.rhoPow k.val)).symm zp = zp := by
  fin_cases k <;> rfl

end Tile.Construction.Orientation.ResidueGate



end

-- source: Tile.Construction.Orientation.Lft
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Lft

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem input_spec (s : Src) :
    OrientedBy RecvLft s.2.val (input0 s) ∧ (s.2.val (input0 s)).isSome = true :=
  Classical.choose_spec (Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented s.2.val
      s.2.property)

/-- The port label carries none of the paint triggers. -/
theorem port_clean_L : 'L' ∉ Tile.Construction.Labels.DRPString.portLabel.toList := by
  unfold Tile.Construction.Labels.DRPString.portLabel
  decide

theorem port_clean_T : 'T' ∉ Tile.Construction.Labels.DRPString.portLabel.toList := by
  unfold Tile.Construction.Labels.DRPString.portLabel
  decide

theorem port_clean_tilde : '~' ∉ Tile.Construction.Labels.DRPString.portLabel.toList := by
  unfold Tile.Construction.Labels.DRPString.portLabel
  decide

theorem clean_of {s : String} (h1 : 'L' ∉ s.toList) (h2 : 'T' ∉ s.toList)
    (h3 : '~' ∉ s.toList) : ∀ c ∈ s.toList, c ≠ 'L' ∧ c ≠ 'T' ∧ c ≠ '~' := by
  intro c hc
  exact ⟨fun h => h1 (h ▸ hc), fun h => h2 (h ▸ hc), fun h => h3 (h ▸ hc)⟩

/-- The port label is a clean literal: unpainting changes nothing. -/
theorem unpaint_portLabel :
    Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint
        Tile.Construction.Labels.DRPString.portLabel =
        Tile.Construction.Labels.DRPString.portLabel := by
  have hclean := clean_of port_clean_L port_clean_T port_clean_tilde
  change String.ofList (Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars
      Tile.Construction.Labels.DRPString.portLabel.toList) =
    Tile.Construction.Labels.DRPString.portLabel
  rw [← List.append_nil (Tile.Construction.Labels.DRPString.portLabel.toList),
    Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars_clean_append _ [] hclean]
  have hnil : Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars ([] : List Char) = [] := by
    simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars]
  rw [hnil, List.append_nil, String.ofList_toList]

theorem port_not_recvLft : ¬ RecvLft Tile.Construction.Labels.DRPString.portLabel zp := by
  intro h
  have hu : Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL
      (Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint
          Tile.Construction.Labels.DRPString.portLabel) zp :=
    h.elim Tile.Construction.Passes.Lift.LftCopyGrammar.recvLift_unpaint
        Tile.Construction.Passes.Lift.LftCopyGrammar.recvCopy_unpaint
  have fixed : Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint
      Tile.Construction.Labels.DRPString.portLabel =
      Tile.Construction.Labels.DRPString.portLabel := unpaint_portLabel
  rw [fixed] at hu
  rcases hu with ⟨g,hg,hs,hd⟩ | ⟨p,k,l,hl,hs,_⟩
  · rcases Tile.Construction.Family.FReceivingCompat.lft_station_marker g hg with hL | ⟨hm,_,_,_⟩
    · rw [hs] at hL
      exact (by decide : 'L' ∉ Tile.Construction.Labels.DRPString.portLabel.toList) hL
    · exact (by decide : (zp : Direction 3) ≠ ym) (hd.symm.trans hm)
  · have hL := Tile.Construction.Family.FReceivingCompat.lft_route_hasL p k l hl
    rw [hs] at hL
    exact (by decide : 'L' ∉ Tile.Construction.Labels.DRPString.portLabel.toList) hL

theorem framed_input_not_port {t : PhysicalTile 3 String} {i : Direction 3}
    (hT : OrientedBy RecvLft t i) (f : Fin 4) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (Tile.Construction.Frames.Frozen.tile f t)
        (rot f i) := by
  rintro ⟨hz,L,hL,⟨k,hk⟩⟩
  have hi : i = zp := by
    have h := congrArg (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow f.val)).symm hz
    simpa only [rot,Tile.Construction.Travel.TrvStationOrient.rot,Equiv.symm_apply_apply,
      Tile.Construction.Orientation.ResidueGate.symm_zp] using h
  rw [← hz,Tile.Construction.Frames.Frozen.tile_apply] at hL
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hL
  have haf : t i = some a := by
    simpa only [rot,Tile.Construction.Travel.TrvStationOrient.rot,Equiv.symm_apply_apply] using ha
  have hr := hT.1 a haf
  rw [hk,Tile.Construction.Orientation.ResidueGate.port_eq] at he
  have portSafe : Tile.Construction.Travel.TrvComponentOrient.FrameSafe
      Tile.Construction.Labels.DRPString.portLabel := by
    left
    have htail : Tile.Construction.Travel.TrvStationOrient.EndsBr "HEAD,3]]]" := by
      unfold Tile.Construction.Travel.TrvStationOrient.EndsBr
      decide
    have hbr : Tile.Construction.Travel.TrvStationOrient.EndsBr
        (Tile.Construction.Family.ProbeTailOwnForeign.loQ6 ++ "HEAD,3]]]") :=
      Tile.Construction.Travel.TrvStationOrient.endsBr_append _ _ htail
    rwa [Tile.Construction.Family.ProbeTailOwnForeign.portLabel_split]
  have same := (Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe _ _ hr) portSafe he).2
  apply port_not_recvLft
  simpa only [same,hi] using hr

theorem hinOK_proof (s : Src) : ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) :=
  framed_input_not_port (input_spec s).1 s.1

open Tile.Construction.Passes.Lift.Lift1J (Ent ents relabel inLab tag spellG spellG2)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState)

open Tile.Construction.Passes.Lift.LftCopyGrammar (copyStationTile copyRouteTile)

namespace Boundary

end Boundary

namespace Dead

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end Dead

end Tile.Construction.Orientation.Lft



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Lft in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock) in
open Tile.Construction.Family.FOrientCore (OrientedBy) in
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft) in
theorem solution :
    ∀ (s : Src),
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) :=
  @Tile.Construction.Orientation.Lft.hinOK_proof
end
