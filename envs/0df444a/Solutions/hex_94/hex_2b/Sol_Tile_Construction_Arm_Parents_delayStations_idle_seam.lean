-- Prove2me | solution 1 for Tile.Construction.Arm.Parents.delayStations_idle_seam
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:57:13.837655+00:00
-- url     : https://prove2.me/submissions/80aba913-09e2-4027-8991-f5657f70f618

import Theorems.hex_6d.hex_8b.Thm_Tile_Construction_Arm_Parents_delayStations_serial

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

theorem getElem_zero_of_head (xs : List Pt) (a : Pt)
    (h : xs.head? = some a) (hp : 0 < xs.length) :
    xs[0]'hp = a := by
  cases xs with
  | nil => simp at hp
  | cons q rest => simpa using h

theorem first_prefix_receives (μ : Mode) (p : Parity) (k : DKey)
    (hlive : k.live = true) (x y : Int) :
    prefixTile μ p k x y (firstIndex x y k hlive) ym =
      some (.resetStart μ p (.live k)) := by
  have hh := prefixPoints_head x y k hlive
  unfold prefixTile serialTile prior point firstIndex
  simp only [Fin.val_zero, Nat.zero_eq, ↓reduceIte]
  have hfirst : (prefixPoints x y k)[0]'(prefixPoints_pos x y k hlive) =
      (x,y+2,0) := by
    exact getElem_zero_of_head _ _ hh _
  have hback :
      Tile.Construction.Passes.Fan.StructuralGuide.toward
        (x,y+2,0) (x,y+1,0) = ym := by
    have hxPlus : x ≠ x + 1 := by omega
    have hxMinus : x ≠ x - 1 := by omega
    have hyPlus : y + 1 ≠ y + 2 + 1 := by omega
    have hyMinus : y + 1 = y + 2 - 1 := by omega
    have hyPlus' : y + 2 - 1 ≠ y + 2 + 1 := by omega
    simp [Tile.Construction.Passes.Fan.StructuralGuide.toward, hxPlus, hxMinus,
      hyPlus, hyMinus, hyPlus']
  rw [hfirst, hback]
  simp

theorem resetToken_live (s : DState) (hlive : (keyOf s).live = true) :
    resetToken s = .live (keyOf s) := by
  cases hk : keyOf s with
  | dormant => simp [DKey.live, hk] at hlive
  | idle phase => simp [resetToken, hk]
  | deposit phase bit first final => simp [resetToken, hk]

/-- The actual station decision fork and the first keyed route tile share
the same source reset wire.  The proof keeps the real final driver state;
it does not identify a dormant reset with a live route. -/
theorem station_fork_to_prefix (μ : Mode) (p : Parity)
    (s : DState) (b : Bool)
    (hlive : (keyOf (delta s b).2).live = true) :
    forkTile μ p s b yp =
      prefixTile μ p (keyOf (delta s b).2) 31 0
        (firstIndex 31 0 (keyOf (delta s b).2) hlive) ym := by
  rw [first_prefix_receives]
  simp [forkTile, resetToken_live _ hlive, xp, xm, yp, zp]

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.StageJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Delay

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

noncomputable section

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

variable {f U μ p0 w}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end

end Tile.Construction.Passes.Delay.Stage.J



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem sLink_of_port {a b : Move} (e : Direction 3) (hpos : Position.translate e.step b.1 = a.1)
    (l : String) (hb : b.2 e = some l) (ha : a.2 e.opposite = some l) : SLink a b := by
  refine ⟨e, hpos, ?_⟩
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  refine ⟨l, hb, ha, ?_⟩
  exact Nat.zero_lt_one

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

section Root

variable (root : Root)

theorem origin_pos {Lb : Type} [DecidableEq Lb] {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    {s : ℤ}
    (h : D.shift = pos s 0 0) (k : ℕ) : D.origin k = pos ((k : ℤ) * s) 0 0 := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply, h]
  fin_cases a <;> simp [pos]

theorem stationOrigin_pos {Lb : Type} [DecidableEq Lb]
    {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    (h : D.shift = pos (-32) 0 0) {L c : ℕ} (hc : c < L) :
    stationOrigin D L c = pos (32 * (c : ℤ)) 0 0 := by
  unfold stationOrigin
  rw [origin_pos h, origin_pos h]
  funext a
  fin_cases a <;> simp [pos, Position.translate_apply] <;> omega

theorem columnOrigin_eq {L c : ℕ} (hc : c < L) : columnOrigin L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Lift.PaintChain
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

/-- Every move after the first bonds to its predecessor: index form. -/
theorem bondChain_index : ∀ (ms : List SMove), BondChain ms →
    ∀ (k : ℕ) (hk : k + 1 < ms.length), Bonds (ms[k]'(by omega)) (ms[k + 1]'hk)
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | _ :: _ :: _, h, 0, _ => h.1
  | a :: b :: rest, h, k + 1, hk => by
      have hk' : k + 1 < (b :: rest).length := by simpa using hk
      simpa only [List.getElem_cons_succ] using bondChain_index (b :: rest) h.2 k hk'

end Tile.Construction.Passes.Lift.PaintChain

namespace Tile.Construction.Passes.Lift.PaintChain.MoveMap

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

variable {L : Type} [DecidableEq L] {G : GluePhysics L}

/-- A positive bond of the source glue between adjacent moves is carried. -/
theorem bonds (F : MoveMap G) (a b : PhysicalMove 3 L) (e : Direction 3)
    (hpos : nbr a.1 e = b.1) (hb : 0 < bondStrength G.interactionLaw a.2 b.2 e) :
    Bonds (F.apply a) (F.apply b) :=
  ⟨F.dir e, by rw [apply_fst, apply_fst, ← F.nbr_eq, hpos], F.bond_pos a.2 b.2 e hb⟩

@[simp] theorem relabel_apply (g : L → String) (m : PhysicalMove 3 L) :
    (relabel (G := G) g).apply m = (m.1, GlueLift.liftTile g m.2) := rfl

@[simp] theorem rotate_apply (q : QuarterTurn) (m : SMove) :
    (rotate q).apply m = (q.rotatePosition m.1, Tile.ATAM.rotateTile q m.2) := rfl

@[simp] theorem translate_apply (v : Position 3) (m : SMove) :
    (translate v).apply m = (Position.translate v m.1, m.2) := rfl

end Tile.Construction.Passes.Lift.PaintChain.MoveMap

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

end Good

end Tile.Construction.Passes.Lift.PaintChain



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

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

-- source: Tile.Construction.Passes.Delay.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationParents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun NativeFrame SourcePiece Engine columnOrigin delayTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-- Facewise equality with the installed DELAY renderer. The fixed source
gate's taggedSpell tag (possibly F1) is retained by boundaryRendered.
This is not plainTile, nor Tile.Construction.Frames.Frozen.tile of an untagged String tile. -/
theorem rotated_delay_tile (j : Fin 4)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow j.val)
      (GlueLift.liftTile
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) t) =
    delayTile j t := by
  funext e
  change (t ((Tile.Construction.Native.QT.rhoPow j.val).inverse.rotateDirection e)).map
    (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) =
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j t e
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  rfl

/-- Exactly the expression emitted by the real SourcePiece and placed:
the *tile* is delayTile f.turn; the *position* includes columnOrigin before
outer rotation/translation. No modification of its six-face function. -/
theorem delayFrameMap_apply
    (f : NativeFrame) (v : Position 3)
    (m : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label) :
    (delayFrameMap f v).apply m =
      (f.place (Position.translate v m.1), delayTile f.turn m.2) := by
  simp only [delayFrameMap, Tile.Construction.Passes.Lift.PaintChain.MoveMap.comp_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.rotate_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.relabel_apply]
  rw [rotated_delay_tile]
  rfl

theorem bondChain_serial (l : List Tile.Construction.Passes.Lift.PaintChain.SMove)
    (hc : Tile.Construction.Passes.Lift.PaintChain.BondChain l) :
    Serial l := by
  intro i hi
  obtain ⟨e, hp, hb⟩ :=
    Tile.Construction.Passes.Lift.PaintChain.bondChain_index l hc i hi
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond
      ((l[i]'(by omega)).2 e) ((l[i + 1]'hi).2 e.opposite) at hb
  obtain ⟨g, hleft, hright, _⟩ :=
    (GluePhysics.bond_pos_iff _ _ _).mp hb
  refine Tile.Construction.Intake.DeliveryLinks.sLink_of_port e.opposite ?_ g hright ?_
  · change nbr (l[i + 1]'hi).1 e.opposite = (l[i]'(by omega)).1
    rw [← hp]
    exact nbr_nbr_opposite _ _
  · simpa only [Direction.opposite_opposite] using hleft

/-- A source DELAY face match keeps both full rendered tiles and the
original native frame. This includes the gate's exceptional frame tag. -/
theorem delay_frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) (e : Direction 3)
    (hp : nbr pa e=pb) (l : Tile.Construction.Passes.Delay.Core.Label)
    (ha : ta e=some l) (hb : tb e.opposite=some l) :
    SLink (f.place pa,delayTile f.turn ta) (f.place pb,delayTile f.turn tb) := by
  have hbond : 0 < bondStrength refDly.glue.interactionLaw ta tb e := by
    change 0 < refDly.glue.bond (ta e) (tb e.opposite)
    rw [ha,hb,GluePhysics.bond_same]
    exact refDly_pos l
  have hm := (delayFrameMap f 0).bonds (pa,ta) (pb,tb) e hp hbond
  have hs := bondChain_serial
    [(delayFrameMap f 0).apply (pa,ta),(delayFrameMap f 0).apply (pb,tb)] ⟨hm,trivial⟩
    0 (by simp)
  change SLink ((delayFrameMap f 0).apply (pa,ta))
    ((delayFrameMap f 0).apply (pb,tb)) at hs
  simpa only [delayFrameMap_apply,Position.translate,zero_add] using hs

end

end Tile.Construction.Passes.Delay.StationParents



end

-- source: Tile.Construction.Arm.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.Tail

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

/-- The retained control after concatenation is the suffix run from the
retained prefix control, for the original bit-level source recursion. -/
theorem bitRun_state_append {State : Type} (delta : State → Bool → Bool × State)
    (s : State) (xs ys : List Bool) :
    (bitRun delta s (xs ++ ys)).2 = (bitRun delta (bitRun delta s xs).2 ys).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih => exact ih (delta s b).2

end Travel

/-- Every original engine advances its retained prefix control by its
literal next transition. -/
theorem engine_stateAt_next (m : Engine) (bits : List Bool) (c : Nat) (hc : c < bits.length) :
    Engine.stateAt m bits (c+1)=(m.delta (Engine.stateAt m bits c) (bits[c]'hc)).2 := by
  simp only [Engine.stateAt,Tile.Construction.Passes.Out.OutgoingSource.controlAt]
  rw [List.take_succ_eq_append_getElem hc,Travel.bitRun_state_append]
  rfl

/-- The exact DELAY station ends at its full fork tile. -/
theorem delay_station_last (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (s : Tile.Construction.Passes.Delay.Control.DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Station.stationPiece mode p s b).getLast?=
      some (Tile.Checker.TreeStock.pos 31 1 0,Tile.Construction.Passes.Delay.Station.forkTile mode p
          s b) := by
  simp only [Tile.Construction.Passes.Delay.Station.stationPiece,List.getLast?_append,
      List.getLast?_singleton,
    Option.some_or]

/-- The actual final full rendered tile of a placed DELAY source station. -/
theorem delayStation_last (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (c : Fin run.word.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.delayStation run c).moves f.turn)).getLast?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          run.word.bits.length c.val)
          (Tile.Checker.TreeStock.pos 31 1 0)),
        Tile.Construction.Passes.Out.OutgoingSource.delayTile f.turn
            (Tile.Construction.Passes.Delay.Station.forkTile run.mode run.parity
          (Engine.stateAt (.delay run.initial) run.word.bits c.val)
              (run.word.bits[c.val]'c.isLt))) := by
  simp only [SourcePiece.moves,placed,List.getLast?_map]
  rw [delay_station_last run.mode run.parity
    (Engine.stateAt (.delay run.initial) run.word.bits c.val) (run.word.bits[c.val]'c.isLt)]
  rfl

/-- The actual retained final state is the transition at the actual last
column, for any original engine. -/
theorem engine_finalState_last (m : Engine) (bits : List Bool) (c : Nat)
    (hc : c < bits.length) (hlast : c+1=bits.length) :
    Engine.finalState m bits=(m.delta (Engine.stateAt m bits c) (bits[c]'hc)).2 := by
  have he := congrArg (fun k => Engine.stateAt m bits k) hlast
  have hf : Engine.stateAt m bits bits.length=Engine.finalState m bits := by
    simp only [Engine.stateAt,Tile.Construction.Passes.Out.OutgoingSource.controlAt,
        List.take_length]
    rfl
  exact (he.trans hf).symm.trans (engine_stateAt_next m bits c hc)

/-- The first actual finite-range index, without unfolding its payload. -/
theorem finRange_head {n : Nat} (hn : 0 < n) :
    (List.finRange n).head?=some (⟨0,hn⟩ : Fin n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ]
    simp only [List.head?_cons,Option.some.injEq]
    exact Fin.ext (by simp)

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

/-- A live source return begins with its exact first complete prefix tile. -/
theorem delay_prefix_head (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (k : Tile.Construction.Passes.Delay.Control.DKey)
    (hlive : k.live=true) (x y : ℤ) :
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece mode p k x y).head?=
      some (Tile.Checker.TreeStock.pos x (y+2) 0,
        Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile mode p k x y
          (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)) := by
  have hp := Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_pos x y k hlive
  have hpoint : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints x y k)
      (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)=(x,y+2,0) :=
    Tile.Construction.Passes.Delay.StructuralRouteEntry.getElem_zero_of_head _ _
      (Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_head x y k hlive) hp
  simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece,List.head?_map]
  rw [finRange_head hp]
  change some (Tile.Checker.TreeStock.pos
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)).1
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)).2.1
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive)).2.2,
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile mode p k x y
      (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x y k hlive))=_
  rw [hpoint]

/-- The idle return starts at its actual complete reset-prefix tile. -/
theorem delayIdle_head (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) (phase : Nat)
    (hk : run.key=.idle phase) (f : NativeFrame) :
    let x : ℤ := -1+32*(run.word.bits.length:ℤ)
    (placed f ((SourcePiece.delayIdle run phase hk).moves f.turn)).head?=
      some
          (f.place (Tile.Checker.TreeStock.pos x 2 0),
          Tile.Construction.Passes.Out.OutgoingSource.delayTile f.turn
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile run.mode run.parity
            (.idle phase) x 0
          (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex x 0 (.idle phase)
              rfl))) := by
  dsimp only
  have hr := delay_prefix_head run.mode run.parity (.idle phase) rfl
    (-1+32*(run.word.bits.length:ℤ)) 0
  simp only [SourcePiece.moves,placed,List.head?_map,
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece,List.head?_append,
        zero_sub,zero_add,
    hr,Option.some_or,Option.map_some]

/-- The actual last station hands its own final idle key to the original
return's first tile. -/
theorem delayStations_idle_seam_proof (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (phase : Nat) (hk : run.key=.idle phase) (f : NativeFrame)
    (hL : 0 < run.word.bits.length) :
    Tile.Construction.Passes.Fup.Links.Seam ((List.finRange run.word.bits.length).flatMap fun c =>
      placed f ((SourcePiece.delayStation run c).moves f.turn))
      (placed f ((SourcePiece.delayIdle run phase hk).moves f.turn)) := by
  let c : Fin run.word.bits.length := ⟨run.word.bits.length-1,by omega⟩
  have hc : c.val+1=run.word.bits.length := by dsimp [c];omega
  let s := Engine.stateAt (.delay run.initial) run.word.bits c.val
  let b := run.word.bits[c.val]'c.isLt
  have hstate : run.finalState=(Tile.Construction.Passes.Delay.Control.delta s b).2 :=
    engine_finalState_last (.delay run.initial) run.word.bits c.val c.isLt hc
  have hkey : Tile.Construction.Passes.Delay.Control.keyOf
      (Tile.Construction.Passes.Delay.Control.delta s b).2=.idle phase := by
    rw [←hstate]
    exact hk
  have hlive : (Tile.Construction.Passes.Delay.Control.keyOf
      (Tile.Construction.Passes.Delay.Control.delta s b).2).live=true := by
    rw [hkey]
    rfl
  have hface := Tile.Construction.Passes.Delay.StructuralRouteEntry.station_fork_to_prefix run.mode
      run.parity s b hlive
  rw [Tile.Construction.Passes.Delay.StructuralRouteEntry.first_prefix_receives,hkey] at hface
  intro a d ha hd
  rw [(delayStations_serial run f hL).2 c hc,delayStation_last] at ha
  rw [delayIdle_head] at hd
  cases ha
  cases hd
  refine Tile.Construction.Passes.Delay.StationParents.delay_frame_sLink f _ _ _ _
      Tile.Checker.TreeStock.yp ?_
    (.resetStart run.mode run.parity (.live (.idle phase))) hface ?_
  · rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq c.isLt]
    funext e
    fin_cases e <;> simp [nbr,Position.translate_apply,Tile.Checker.TreeStock.pos,
      Tile.Checker.TreeStock.yp,Direction.step,AxisSign.coefficient,Pi.single_apply] <;> omega
  · have he : Tile.Checker.TreeStock.yp.opposite=Tile.Checker.TreeStock.ym := by decide
    rw [he]
    exact Tile.Construction.Passes.Delay.StructuralRouteEntry.first_prefix_receives run.mode
        run.parity (.idle phase)
      rfl (-1+32*(run.word.bits.length:ℤ)) 0

end

end Tile.Construction.Arm.Parents



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Arm in
open Tile.Construction.Arm.Parents in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile) in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile) in
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit) in
open Tile.Construction.Select.PrefixEffect (OutputPath) in
open Tile.Construction.Select.Tail in
open Tile.Construction.Intake.DeliveryMoves (placed) in
open Tile.Construction.Passes.Lift.PaintChain in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Family.SelectKeyedRoute (Port tailStep) in
open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove) in
open Tile.Checker.TreeStock (pos yp ym zp zm) in
theorem solution :
    ∀ (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (phase : Nat) (hk : run.key=.idle phase) (f : NativeFrame)
    (hL : 0 < run.word.bits.length),
    Tile.Construction.Passes.Fup.Links.Seam ((List.finRange run.word.bits.length).flatMap fun c =>
      placed f ((SourcePiece.delayStation run c).moves f.turn))
      (placed f ((SourcePiece.delayIdle run phase hk).moves f.turn)) :=
  @Tile.Construction.Arm.Parents.delayStations_idle_seam_proof
end
