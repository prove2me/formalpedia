-- Prove2me | solution 1 for Tile.Construction.Chain.ProbeRegistration.raw_chain_probe_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:45:58.910095+00:00
-- url     : https://prove2.me/submissions/d62cded3-366c-4a28-8f7f-f95fcaca6349

import Definitions.hex_20.hex_ff.Def_Tile_Construction_Chain_FactsOfEnvelope_grp
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Theorems.hex_b9.hex_7a.Thm_Tile_Construction_Prefix_EvenSourceLabels_base_closed
import Definitions.hex_ad.hex_0e.Def_Tile_Construction_Chain_ProbeTailRouteCore
import Theorems.hex_32.hex_d8.Thm_Tile_Construction_Prefix_EvenSourceLabels_probeSpell_shaped
import Theorems.hex_4e.hex_1d.Thm_Tile_Construction_Probe_TailProbeUnion_base_fibre_eq_station
import Definitions.hex_2f.hex_62.Def_Tile_Construction_Prefix_ProbeTailSpellReflect
import Theorems.hex_66.hex_36.Thm_Tile_Construction_Family_ProbeTailFCombinedTransport_probe_absent
import Theorems.hex_1d.hex_74.Thm_Tile_Construction_Family_FProbe_f_source_ok
import Theorems.hex_5b.hex_cc.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_probe_headIn
import Theorems.hex_74.hex_2e.Thm_Tile_Construction_Family_ProbeTailOwnForeign_foreign_absent
import Theorems.hex_87.hex_67.Thm_Tile_Construction_Chain_ProbeRegistration_zero_contact_last
import Definitions.hex_f2.hex_63.Def_Tile_Construction_Select_InteriorLift
import Theorems.hex_ee.hex_4d.Thm_Tile_Construction_Chain_Registration_walk_entry
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Theorems.hex_25.hex_60.Thm_Tile_Construction_FrameZero_ProbeTailOwnBase_q6e_fibre_mem
import Theorems.hex_97.hex_62.Thm_Tile_Construction_Probe_TailOwnPlatform_recv_z10b
import Theorems.hex_90.hex_2b.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_resetTerminal_headIn

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

theorem signedStep_injective (a d : Int) :
    Function.Injective
      (fun i : Nat => a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int)) := by
  intro i j h
  by_cases hd : 0 < d <;> simp [hd] at h
  all_goals omega

/-- Every half-open source segment is injective as a list of cells. This is an
affine-coordinate argument and does not enumerate either endpoints or cells. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  dsimp only [axisSegment]
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false]
    refine List.Nodup.map ?_ List.nodup_range
    intro i j h
    exact signedStep_injective a.1 (b.1 - a.1) (congrArg Prod.fst h)
  · simp only [hx, ite_false]
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.1 (b.2.1 - a.2.1)
        (congrArg (fun q : Pt => q.2.1) h)
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.2 (b.2.2 - a.2.2)
        (congrArg (fun q : Pt => q.2.2) h)

/-- A separation of segment boxes excludes every shared source cell. -/
theorem axisSegment_disjoint (ab cd : Pt × Pt) (h : SegmentApart ab cd) :
    List.Disjoint (axisSegment ab.1 ab.2) (axisSegment cd.1 cd.2) := by
  apply List.disjoint_left.mpr
  intro q hq hr
  have hq := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hr := axisSegment_inHalfBox cd.1 cd.2 q hr
  unfold InBox at hq hr
  unfold SegmentApart BoxesApart at h
  rcases h with h | h | h | h | h | h <;> omega

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun ab _ => axisSegment_nodup ab.1 ab.2,
    h.imp (fun {ab cd} hab => axisSegment_disjoint ab cd hab)⟩

end Tile.Geometry.Segments



end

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

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

/-- A lifted family's fibre at a lifted port is the lifted fibre. -/
theorem fibre_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (hι : Function.Injective ι) (F : Family Label₀) (e : Direction 3) (p : GluePort Label₀) :
    (F.lift ι).fibre e (p.map ι) = (F.fibre e p).image (GlueLift.liftTile ι) := by
  ext t
  simp only [mem_fibre, stock_lift, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, he⟩
    refine ⟨s, ⟨hs, ?_⟩, rfl⟩
    rw [GlueLift.liftTile_apply] at he
    exact Option.map_injective hι he
  · rintro ⟨s, ⟨hs, he⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, by rw [GlueLift.liftTile_apply, he]⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Passes.Lift.SpellChars
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem boolCode_eq (b : Bool) : boolCode b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

theorem toString_eq (n : Nat) : toString n = String.ofList (natChars n) := (rfl)

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | start p =>
      change "PROBE6.S.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'S', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits0 p =>
      change "PROBE6.P.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits1 borrow p =>
      change "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | ending borrow p =>
      change "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | done borrow =>
      change "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p" =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'D', 'O', 'N', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'])
      rewrite [String.ofList_append, String.ofList_append, boolCode_eq]
      rfl

theorem stateSpell_eq (p : Parity) (s : State) :
    stateSpell p s = String.ofList (stateChars p s) := by
  unfold stateSpell stateChars
  rewrite [String.ofList_append, String.ofList_append, paritySpell_eq, sourceName_eq]
  rfl

theorem transitionSpell_eq (tr : Transition) :
    transitionSpell tr = String.ofList (transitionChars tr) := by
  unfold transitionSpell transitionChars
  ((
      
          ((repeat rewrite [String.ofList_append]);
           (repeat rewrite [paritySpell_eq]);
           (repeat rewrite [bitSpell_eq]);
           (repeat rewrite [stateSpell_eq]);
           (repeat rewrite [sourceName_eq]);
           (repeat rewrite [toString_eq]);
           rfl)))

theorem northPortSpell_eq (port : NorthPort) :
    northPortSpell port = String.ofList (northPortChars port) := by
  cases port with
  | store tr edge =>
      cases edge <;>
        (dsimp only [northPortSpell, northPortChars, northBase, northBaseChars, storeEdgeChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq]
         rfl)
  | bridge tr number outgoing =>
      cases outgoing <;>
        (dsimp only [northPortSpell, northPortChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq, toString_eq]
         rfl)
  | lo p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | northPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenJog tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenDrop tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | oddRepair tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | returnPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl

theorem guidePortSpell_eq (p : Parity) (s : State) (g : GuidePort) :
    guidePortSpell p s g = String.ofList (guidePortChars p s g) := by
  cases g with
  | entrance =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | continueKey => rfl
  | terminalKey => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
label. Symbolic: no label, state or index is enumerated beyond constructor cases. -/
theorem labelSpell_eq (l : Label) : labelSpell l = String.ofList (labelChars l) := by
  cases l with
  | north port => exact northPortSpell_eq port
  | guide p s port => exact guidePortSpell_eq p s port
  | resetStart p key =>
      dsimp only [labelSpell, labelChars]
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, String.ofList_append, paritySpell_eq, resetKeySpell_eq]
      rfl

end Tile.Construction.Passes.Lift.SpellChars



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Family.DecimalNames
section

set_option autoImplicit false

namespace Tile.Construction.Family.DecimalNames

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem decodeDecimal_encode (n : Nat) :
    decodeDecimal (Nat.toDigits 10 n) = n := by
  simp only [decodeDecimal, Nat.ofDigitChars_ten_toDigits]

/-- The decimal text representation is injective at every natural number. -/
theorem decimal_repr_injective (a b : Nat)
    (h : toString a = toString b) : a = b := by
  have hd : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    simpa only [Nat.toList_repr, Nat.toString_eq_repr] using
      congrArg String.toList h
  calc
    a = decodeDecimal (Nat.toDigits 10 a) :=
      (decodeDecimal_encode a).symm
    _ = decodeDecimal (Nat.toDigits 10 b) := congrArg decodeDecimal hd
    _ = b := decodeDecimal_encode b

end Tile.Construction.Family.DecimalNames



end

-- source: Tile.Construction.Prefix.ProbeTailRoutePt
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

theorem toward_px (x y z : ℤ) : toward (x, y, z) (x + 1, y, z) = xp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_mx (x y z : ℤ) : toward (x, y, z) (x - 1, y, z) = xm := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_py (x y z : ℤ) : toward (x, y, z) (x, y + 1, z) = yp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_my (x y z : ℤ) : toward (x, y, z) (x, y - 1, z) = ym := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_pz (x y z : ℤ) : toward (x, y, z) (x, y, z + 1) = zp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem toward_mz (x y z : ℤ) : toward (x, y, z) (x, y, z - 1) = zm := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

/-- **Back along a unit step is the opposite face.** -/
theorem toward_swap (a b : Pt) (h : UnitStep a b) : toward b a = (toward a b).opposite := by
  obtain ⟨x, y, z⟩ := a
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [toward_px]
    have := toward_mx (x + 1) y z
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_mx]
    have := toward_px (x - 1) y z
    simp only [sub_add_cancel] at this
    rw [this]; rfl
  · rw [toward_py]
    have := toward_my x (y + 1) z
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_my]
    have := toward_py x (y - 1) z
    simp only [sub_add_cancel] at this
    rw [this]; rfl
  · rw [toward_pz]
    have := toward_mz x y (z + 1)
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_mz]
    have := toward_pz x y (z - 1)
    simp only [sub_add_cancel] at this
    rw [this]; rfl

end Tile.Construction.Prefix.ProbeTailRoutePt



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Prefix.ProbeFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

/-- The typed station stock is exactly the image of source station roles. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Prefix.ProbeFamily



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup :=
  Tile.Geometry.Segments.pairSegments_nodup segments h

end Tile.Construction.Prefix.PathGeometry



end

-- source: Tile.Construction.Prefix.PolylineAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PolylineAdjacency

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment)

/-- A unit grid step reverses its `toward` face at the receiver. -/
theorem toward_reverse_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward b a = e.opposite := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;>
    simp [nbr,ptPos,pos,toward,Direction.opposite,Direction.step,
      Position.translate,AxisSign.coefficient,xp,xm,yp,ym,zp,zm] at hx hy hz ⊢ <;>
    split_ifs <;> simp_all [Direction.opposite,AxisSign.opposite] <;> omega

theorem toward_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward a b = e := by
  have hrev : nbr (ptPos b) e.opposite = ptPos a := by
    rw [← h]
    exact nbr_nbr_opposite _ _
  have hr := toward_reverse_of_nbr b a e.opposite hrev
  simpa only [Direction.opposite_opposite] using hr

/-- Consecutive interpolated cells in an x-directed source segment form one
grid edge, independent of its length. -/
theorem axisSegment_x_step (a b : Pt) (hx : b.1 ≠ a.1)
    (j : Nat) (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.1 - a.1 then xp else xm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdx : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hx
  have hplus : Matrix.vecHead (Pi.single (0 : Fin 3) (1 : Int)) =
      (1 : Int) := by decide
  have hminus : Matrix.vecHead (Pi.single (0 : Fin 3) (-1 : Int)) =
      (-1 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hdx,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,xp,xm] at hj ⊢
  split_ifs <;> simp_all [hplus,hminus,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The analogous uniform step for a y-directed source segment. -/
theorem axisSegment_y_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 ≠ a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.1 - a.2.1 then yp else ym) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdy : b.2.1 - a.2.1 ≠ 0 := sub_ne_zero.mpr hy
  have hplusX : Matrix.vecHead (Pi.single (1 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (1 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int))) = (1 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int))) = (-1 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hx,hdy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,yp,ym] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The final interpolation branch moves along z, including a zero-length
segment where the successor bound makes this statement vacuous. -/
theorem axisSegment_z_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 = a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.2 - a.2.2 then zp else zm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hplusX : Matrix.vecHead (Pi.single (2 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (2 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int)))) = (1 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int)))) = (-1 : Int) := by decide
  simp [axisSegment,hx,hy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,zp,zm] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- Every consecutive pair inside a source interpolated segment is a lattice
edge, and the receiving `toward` face is its reverse. -/
theorem axisSegment_indexed_step (a b : Pt) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    let q := (axisSegment a b)[j]'(by omega)
    let r := (axisSegment a b)[j+1]'hj
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hstep : ∃ e : Direction 3,
      nbr (ptPos ((axisSegment a b)[j]'(by omega))) e =
        ptPos ((axisSegment a b)[j+1]'hj) := by
    by_cases hx : b.1 = a.1
    · by_cases hy : b.2.1 = a.2.1
      · exact ⟨if 0 < b.2.2 - a.2.2 then zp else zm,
          axisSegment_z_step a b hx hy j hj⟩
      · exact ⟨if 0 < b.2.1 - a.2.1 then yp else ym,
          axisSegment_y_step a b hx hy j hj⟩
    · exact ⟨if 0 < b.1 - a.1 then xp else xm,
        axisSegment_x_step a b hx j hj⟩
  obtain ⟨e,he⟩ := hstep
  rw [toward_of_nbr _ _ e he]
  exact ⟨he,toward_reverse_of_nbr _ _ e he⟩

theorem Link.geometry {q r : Pt} (h : Link q r) :
    nbr (ptPos q) (toward q r) = ptPos r := by
  funext k
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

/-- An indexed edge equation gives the source list's recursive chain proof. -/
theorem chain_of_indexed (xs : List Pt)
    (h : ∀ j (hj : j + 1 < xs.length),
      Link (xs[j]'(by omega)) (xs[j+1]'hj)) : Chain xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b rest =>
      constructor
      · simpa [Link] using h 0 (by simp)
      · apply ih
        intro j hj
        have hh := h (j+1) (by simp at hj ⊢; omega)
        simpa using hh

theorem chain_indexed (xs : List Pt) (h : Chain xs)
    (j : Nat) (hj : j + 1 < xs.length) :
    Link (xs[j]'(by omega)) (xs[j+1]'hj) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases xs with
    | nil => simp at hj
    | cons b rest =>
      cases j with
      | zero => simpa using h.1
      | succ k =>
        have hk : k + 1 < (b :: rest).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        simpa using ih h.2 k hk

theorem axisSegment_chain (a b : Pt) : Chain (axisSegment a b) := by
  apply chain_of_indexed
  intro j hj
  obtain ⟨hg,hf⟩ := axisSegment_indexed_step a b j hj
  exact ⟨congrFun hg 0,congrFun hg 1,congrFun hg 2,hf⟩

/-- Concatenating adjacent source chains preserves every internal edge. -/
theorem chain_append (xs ys : List Pt) (hx : Chain xs) (hy : Chain ys)
    (hb : ∀ q r, xs.getLast? = some q → ys.head? = some r → Link q r) :
    Chain (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b rest =>
        exact ⟨hb a b rfl rfl,hy⟩
    | cons b rest =>
      have hab : Link a b := hx.1
      have htail : Chain (b :: rest) := hx.2
      have hb' : ∀ q r, (b :: rest).getLast? = some q →
          ys.head? = some r → Link q r := by
        intro q r hq hr
        exact hb q r hq hr
      exact ⟨hab, ih htail hb'⟩

open Tile.Construction.Prefix.PathGeometry (firstStep)

theorem goodSegments_head {ab : Pt × Pt} {tail : List (Pt × Pt)}
    (h : GoodSegments (ab :: tail)) : GoodSegment ab := by
  cases tail with
  | nil => exact h
  | cons _ _ => exact h.1

/-- A waypoint list whose consecutive source segments meet at their corners
expands to a chain. This theorem is independent of the concrete Q6 paths. -/
theorem flatMap_axisSegment_chain (segs : List (Pt × Pt))
    (h : GoodSegments segs) :
    Chain (segs.flatMap (fun ab => axisSegment ab.1 ab.2)) := by
  induction segs with
  | nil => trivial
  | cons ab tail ih =>
    cases tail with
    | nil => simpa using axisSegment_chain ab.1 ab.2
    | cons cd rest =>
      have hab : GoodSegment ab := h.1
      have hjoin : ab.2 = cd.1 := h.2.1
      have htail : GoodSegments (cd :: rest) := h.2.2
      have hcd : GoodSegment cd := goodSegments_head htail
      change Chain (axisSegment ab.1 ab.2 ++
        (cd :: rest).flatMap (fun x => axisSegment x.1 x.2))
      apply chain_append _ _ (axisSegment_chain _ _) (ih htail)
      intro q r hq hr
      have hq' : q = ab.2 := by
        rw [hab.2.2] at hq
        cases hq
        rfl
      have hr' : r = firstStep cd.1 cd.2 := by
        simp only [List.flatMap_cons] at hr
        simp [hcd.1] at hr
        cases hr
        rfl
      subst q
      subst r
      rw [hjoin]
      exact hcd.2.1

end Tile.Construction.Prefix.PolylineAdjacency



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Family.OwnedSpellInjFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

theorem free_of_all {a : List Char} (h : a.all fldB = true) : Free a :=
  fun c hc => List.all_eq_true.mp h c hc

theorem free_append {a b : List Char} (ha : Free a) (hb : Free b) : Free (a ++ b) :=
  fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

theorem digits_isDigit (n : Nat) : ∀ c ∈ natChars n, c.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

theorem free_bool (b : Bool) : Free (boolChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_bits : ∀ w : List Bool, Free (bitsChars w)
  | [] => free_of_all (by decide)
  | false :: xs =>
      show Free (['0'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)
  | true :: xs =>
      show Free (['1'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)

end Tile.Construction.Family.OwnedSpellInjFree



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Family.OwnedSpellInjFields
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

/-- **Field separation.** Two `P`-lists, each followed by a character outside `P`, that give
the same list are equal, and so are the remainders. -/
theorem sep_gen {P : Char → Prop} {d d' : Char} {r r' : List Char}
    (hd : ¬ P d) (hd' : ¬ P d') :
    ∀ a a' : List Char, (∀ c ∈ a, P c) → (∀ c ∈ a', P c) →
      a ++ d :: r = a' ++ d' :: r' → a = a' ∧ d :: r = d' :: r' := by
  intro a
  induction a with
  | nil =>
      intro a' _ ha' h
      cases a' with
      | nil => exact ⟨rfl, h⟩
      | cons c a' =>
          have h : d :: r = c :: (a' ++ d' :: r') := h
          have h1 : d = c := (List.cons.inj h).1
          subst h1
          exact absurd (ha' _ (List.mem_cons.mpr (Or.inl rfl))) hd
  | cons c a ih =>
      intro a' ha ha' h
      cases a' with
      | nil =>
          have h : c :: (a ++ d :: r) = d' :: r' := h
          have h1 : c = d' := (List.cons.inj h).1
          subst h1
          exact absurd (ha _ (List.mem_cons.mpr (Or.inl rfl))) hd'
      | cons c' a' =>
          have h : c :: (a ++ d :: r) = c' :: (a' ++ d' :: r') := h
          obtain ⟨h1, h2⟩ := List.cons.inj h
          obtain ⟨h3, h4⟩ := ih a' (fun x hx => ha x (List.mem_cons.mpr (Or.inr hx)))
            (fun x hx => ha' x (List.mem_cons.mpr (Or.inr hx))) h2
          exact ⟨by rw [h1, h3], h4⟩

/-- Separation of a delimiter-free field from a following `,` or `]`. -/
theorem field_sep {a a' : List Char} {d : Char} {r r' : List Char}
    (ha : Free a) (ha' : Free a') (hd : fldB d = false)
    (h : a ++ d :: r = a' ++ d :: r') : a = a' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => fldB c = true) (by simp [hd]) (by simp [hd])
    a a' ha ha' h
  exact ⟨h1, (List.cons.inj h2).2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := congrArg String.ofList h
  simpa using h'

theorem nat_sep {n n' : ℕ} {d : Char} {r r' : List Char} (hd : d.isDigit = false)
    (h : natChars n ++ d :: r = natChars n' ++ d :: r') : n = n' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => c.isDigit = true) (by simp [hd]) (by simp [hd])
    _ _ (digits_isDigit n) (digits_isDigit n') h
  exact ⟨toDigits_inj h1, (List.cons.inj h2).2⟩

theorem parity_sep {p p' : Parity} {d : Char} {r r' : List Char}
    (h : parityChars p ++ d :: r = parityChars p' ++ d :: r') : p = p' ∧ r = r' := by
  cases p <;> cases p'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show 'e' :: d :: r = 'o' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show 'o' :: d :: r = 'e' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem bool_sep {b b' : Bool} {d : Char} {r r' : List Char}
    (h : boolChars b ++ d :: r = boolChars b' ++ d :: r') : b = b' ∧ r = r' := by
  cases b <;> cases b'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show '0' :: d :: r = '1' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show '1' :: d :: r = '0' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem dir_inj {b b' : Bool} {r r' : List Char}
    (h : dirChars b ++ r = dirChars b' ++ r') : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd (List.cons.inj (show 'i' :: 'n' :: r = 'o' :: 'u' :: 't' :: r' from h)).1
      (by decide)
  · exact absurd (List.cons.inj (show 'o' :: 'u' :: 't' :: r = 'i' :: 'n' :: r' from h)).1
      (by decide)
  · rfl

theorem bitsChars_inj : ∀ w w' : List Bool, bitsChars w = bitsChars w' → w = w'
  | [], [], _ => rfl
  | [], false :: ys, h => by
      have h : ([] : List Char) = '0' :: bitsChars ys := h
      cases h
  | [], true :: ys, h => by
      have h : ([] : List Char) = '1' :: bitsChars ys := h
      cases h
  | false :: xs, [], h => by
      have h : '0' :: bitsChars xs = ([] : List Char) := h
      cases h
  | true :: xs, [], h => by
      have h : '1' :: bitsChars xs = ([] : List Char) := h
      cases h
  | false :: xs, false :: ys, h => by
      have h : '0' :: bitsChars xs = '0' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | true :: xs, true :: ys, h => by
      have h : '1' :: bitsChars xs = '1' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | false :: xs, true :: ys, h =>
      absurd (List.cons.inj (show '0' :: bitsChars xs = '1' :: bitsChars ys from h)).1
        (by decide)
  | true :: xs, false :: ys, h =>
      absurd (List.cons.inj (show '1' :: bitsChars xs = '0' :: bitsChars ys from h)).1
        (by decide)

end Tile.Construction.Family.OwnedSpellInjFields



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Family.OwnedSpellInjFree (Free fldB free_append free_of_all free_bool)

open Tile.Construction.Family.OwnedSpellInjFields (nth field_sep nat_sep parity_sep bool_sep dir_inj)

/-- The two source grammars use the same recursive bit-word encoding. -/
theorem bitsChars_eq : ∀ w : List Bool,
    bitsChars w = Tile.Construction.Family.OwnedSpellInjChars.bitsChars w
  | [] => rfl
  | false :: xs => by
      change '0' :: bitsChars xs = '0' :: Tile.Construction.Family.OwnedSpellInjChars.bitsChars xs
      rw [bitsChars_eq xs]
  | true :: xs => by
      change '1' :: bitsChars xs = '1' :: Tile.Construction.Family.OwnedSpellInjChars.bitsChars xs
      rw [bitsChars_eq xs]

theorem free_probe_bits (w : List Bool) : Free (bitsChars w) := by
  rw [bitsChars_eq]
  exact Tile.Construction.Family.OwnedSpellInjFree.free_bits w

theorem bits_inj (w w' : List Bool) (h : bitsChars w = bitsChars w') : w = w' := by
  rw [bitsChars_eq, bitsChars_eq] at h
  exact Tile.Construction.Family.OwnedSpellInjFields.bitsChars_inj w w' h

/-- PROBE names consist entirely of characters outside the field delimiters. -/
theorem free_name (s : State) : Free (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;>
    repeat (first
      | exact free_probe_bits _
      | exact free_bool _
      | apply free_append
      | exact free_of_all (by decide))

theorem nameKey_eq (s : State) : nameKey (nameChars s) = nameIdx s := by
  cases s with
  | digits1 b p => cases b <;> rfl
  | ending b p => cases b <;> rfl
  | done b => cases b <;> rfl
  | _ => rfl

/-- PROBE source names determine the full semantic state, including borrow and prefix. -/
theorem name_inj {s s' : State} (h : nameChars s = nameChars s') : s = s' := by
  have hk := congrArg nameKey h
  rw [nameKey_eq, nameKey_eq] at hk
  cases s with
  | head =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | bad =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | start p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.start (Subtype.ext (bits_inj _ _ (List.append_cancel_left h)))
  | digits0 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.digits0 (Subtype.ext (bits_inj _ _ (List.append_cancel_left h)))
  | digits1 b p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i b' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := bool_sep h
      simp only [List.cons.injEq, true_and] at h
      have hp : p = p' := Subtype.ext (bits_inj _ _ h)
      subst hb hp
      rfl
  | ending b p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i b' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := bool_sep h
      simp only [List.cons.injEq, true_and] at h
      have hp : p = p' := Subtype.ext (bits_inj _ _ h)
      subst hb hp
      rfl
  | done b =>
      cases s' <;> simp [nameIdx] at hk
      rename_i b'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      exact congrArg State.done (bool_sep h).1

theorem name_sep {s s' : State} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : nameChars s ++ d :: r = nameChars s' ++ d :: r') : s = s' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := field_sep (free_name s) (free_name s') hd h
  exact ⟨name_inj h1, h2⟩

theorem state_sep {p p' : Parity} {s s' : State} {d : Char} {r r' : List Char}
    (hd : fldB d = false)
    (h : stateChars p s ++ d :: r = stateChars p' s' ++ d :: r') :
    p = p' ∧ s = s' ∧ r = r' := by
  dsimp only [stateChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨hs, h⟩ := name_sep hd (List.cons.inj h).2
  exact ⟨hp, hs, h⟩

/-- A transition key followed by `,` determines the transition. -/
theorem transition_sep {tr tr' : Transition} {r r' : List Char}
    (h : transitionChars tr ++ ',' :: r = transitionChars tr' ++ ',' :: r') :
    tr = tr' ∧ r = r' := by
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨p', c', rb', wb', n'⟩ := tr'
  dsimp only [transitionChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨-, hc, h⟩ := state_sep (by decide) h
  obtain ⟨hr, h⟩ := bool_sep h
  obtain ⟨hw, h⟩ := bool_sep h
  obtain ⟨-, hn, hfin⟩ := state_sep (by decide) h
  subst hp hc hr hw hn
  exact ⟨rfl, hfin⟩

theorem storeKey_eq (e : StoreEdge) (r : List Char) :
    storeKey (storeEdgeChars e ++ r) = storeIdx e := by
  cases e <;> rfl

theorem storeEdge_sep {e e' : StoreEdge} {r r' : List Char}
    (h : storeEdgeChars e ++ r = storeEdgeChars e' ++ r') : e = e' ∧ r = r' := by
  have hk := congrArg storeKey h
  rw [storeKey_eq, storeKey_eq] at hk
  cases e <;> cases e' <;> simp [storeIdx] at hk <;>
    exact ⟨rfl, List.append_cancel_left h⟩

theorem resetKeyKey_eq (k : ResetKey) (r : List Char) :
    resetKeyKey (resetKeyChars k ++ r) = resetKeyIdx k := by
  cases k <;> rfl

/-- Reset-start key equality separates its semantic key from the following field. -/
theorem resetKey_sep {k k' : ResetKey} {d : Char} {r r' : List Char}
    (hd : fldB d = false)
    (h : resetKeyChars k ++ d :: r = resetKeyChars k' ++ d :: r') :
    k = k' ∧ r = r' := by
  have hk := congrArg resetKeyKey h
  rw [resetKeyKey_eq, resetKeyKey_eq] at hk
  cases k with
  | continueKey =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | terminalKey =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | dormant s =>
      cases k' <;> simp [resetKeyIdx] at hk
      rename_i s'
      dsimp only [resetKeyChars] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨hs, h⟩ := name_sep hd h
      exact ⟨congrArg ResetKey.dormant hs, h⟩

end Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields



end

-- source: Tile.Construction.Prefix.ProbeTailSpellReflectNorth
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSpellReflectNorth

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields

open Tile.Construction.Family.OwnedSpellInjFields (nth nat_sep parity_sep bool_sep dir_inj)

theorem northKey_eq (g : NorthPort) : northKey (northPortChars g) = northIdx g := by
  cases g <;> rfl

/-- **The north-port spelling is injective.** -/
theorem north_inj {g g' : NorthPort} (h : northPortChars g = northPortChars g') : g = g' := by
  have hk := congrArg northKey h
  rw [northKey_eq, northKey_eq] at hk
  cases g with
  | lo p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      subst hp hs hn
      rfl
  | ln p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      obtain rfl : n = n' := Fin.ext hn
      subst hp hs
      rfl
  | bi p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | cp p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | branch p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | q p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | d p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | sa p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | store tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := storeEdge_sep h
      subst ht he
      rfl
  | northPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | evenJog tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | evenDrop tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | oddRepair tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | returnPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | bridge tr number outgoing =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' number' outgoing'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨hn, h⟩ := nat_sep (by decide) h
      have ho := dir_inj h
      obtain rfl : number = number' := Fin.ext hn
      subst ht ho
      rfl

end Tile.Construction.Prefix.ProbeTailSpellReflectNorth



end

-- source: Tile.Construction.Prefix.ProbeTailSpellReflect
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSpellReflect

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Passes.Lift.ProbeTailSpellReflectFields

open Tile.Construction.Prefix.ProbeTailSpellReflectNorth

open Tile.Construction.Family.OwnedSpellInjFields (nth nat_sep parity_sep)

theorem guideKey_eq (p : Parity) (s : State) (port : GuidePort) :
    guideKey (guidePortChars p s port) = guideIdx port := by
  cases port <;> rfl

theorem guide_inj {p p' : Parity} {s s' : State} {port port' : GuidePort}
    (h : guidePortChars p s port = guidePortChars p' s' port') :
    p = p' ∧ s = s' ∧ port = port' := by
  have hk := congrArg guideKey h
  rw [guideKey_eq, guideKey_eq] at hk
  cases port with
  | entrance =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩
  | edge i =>
      cases port' <;> simp [guideIdx] at hk
      rename_i i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact ⟨hp, hs, congrArg GuidePort.edge (Fin.ext hi)⟩
  | fork =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩

theorem labelKey_eq (l : Label) : labelKey (labelChars l) = labelIdx l := by
  cases l with
  | north g => cases g <;> rfl
  | guide p s port => cases port <;> rfl
  | resetStart p key => rfl

/-- The full PROBE character grammar is injective, without a stock-membership premise. -/
theorem labelChars_inj (l l' : Label) (h : labelChars l = labelChars l') : l = l' := by
  have hk := congrArg labelKey h
  rw [labelKey_eq, labelKey_eq] at hk
  cases l with
  | north g =>
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      exact congrArg Label.north (north_inj (show northPortChars g = northPortChars g' from h))
  | guide p s port =>
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' port'
      obtain ⟨hp, hs, hq⟩ := guide_inj
        (show guidePortChars p s port = guidePortChars p' s' port' from h)
      subst hp hs hq
      rfl
  | resetStart p key =>
      cases l' <;> simp [labelIdx] at hk
      rename_i p' key'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hq, -⟩ := resetKey_sep (by decide) h
      subst hp hq
      rfl

/-- Equal source String spellings force equal typed PROBE labels. This discharges
query-local spelling reflection for every label, including all station open faces. -/
theorem labelSpell_injective : Function.Injective labelSpell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [labelSpell_eq l, labelSpell_eq l', String.toList_ofList,
    String.toList_ofList] at h2
  exact labelChars_inj l l' h2

end Tile.Construction.Prefix.ProbeTailSpellReflect



end

-- source: Tile.Construction.Prefix.ProbeTailFrameZeroProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailFrameZeroProbe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeFamily

/-- Every queried PROBE String port has exactly the spelled typed receiver fibre. -/
theorem probe_string_fibre (e : Direction 3) (l : Label) :
    stringFamily.fibre e (some (labelSpell l)) =
      (stationFamily.fibre e (some l)).image physicalSpell := by
  change (stationFamily.lift labelSpell).fibre e ((some l).map labelSpell) =
    (stationFamily.fibre e (some l)).image (GlueLift.liftTile labelSpell)
  exact Tile.Construction.Family.Family.fibre_lift labelSpell
    Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective stationFamily e (some l)

/-- A typed singleton receiver remains the exact String singleton. -/
theorem probe_string_singleton (e : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label)
    (h : stationFamily.fibre e (some l) = {v}) :
    stringFamily.fibre e (some (labelSpell l)) = {physicalSpell v} := by
  rw [probe_string_fibre e l, h, Finset.image_singleton]

end Tile.Construction.Prefix.ProbeTailFrameZeroProbe



end

-- source: Tile.Construction.Prefix.ProbeTailSealGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSealGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline axisSegment)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.PolylineAdjacency

open Tile.Construction.Prefix.ProbeTailRoutePt (cp)

open Tile.Construction.Prefix.SealLN (Phase points producer)

/-- The coordinate embedding retains every component of the source point. -/
theorem cp_injective : Function.Injective cp := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  simp only [cp, pos] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

/-- At three consecutive distinct cells of a unit grid chain, the middle
cell's backward and forward directions differ. No finite index check is used. -/
theorem chain_no_backtrack (xs : List Pt) (hn : xs.Nodup) (hc : Chain xs)
    (j : Nat) (hj : j + 2 < xs.length) :
    toward (xs[j+1]'(by omega)) (xs[j]'(by omega)) ≠
      toward (xs[j+1]'(by omega)) (xs[j+2]'hj) := by
  intro he
  have hleft := chain_indexed xs hc j (by omega)
  have hright := chain_indexed xs hc (j+1) (by omega)
  have hforward : nbr (cp (xs[j]'(by omega)))
      (toward (xs[j]'(by omega)) (xs[j+1]'(by omega))) = cp (xs[j+1]'(by omega)) :=
    hleft.geometry
  have hback : nbr (cp (xs[j+1]'(by omega)))
      (toward (xs[j+1]'(by omega)) (xs[j]'(by omega))) = cp (xs[j]'(by omega)) := by
    rw [hleft.2.2.2, ← hforward]
    exact nbr_nbr_opposite _ _
  have hnext : nbr (cp (xs[j+1]'(by omega)))
      (toward (xs[j+1]'(by omega)) (xs[j+2]'hj)) = cp (xs[j+2]'hj) :=
    hright.geometry
  rw [he] at hback
  have hp : (xs[j]'(by omega)) = xs[j+2]'hj :=
    cp_injective (hback.symm.trans hnext)
  have hi : j = j + 2 := hn.getElem_inj_iff.mp hp
  omega

/-- The half-open expansion is exactly the original source path with its two neighbours. -/
theorem source_segments (p : Phase) :
    producer p :: (points p ++ [exitPoint p]) =
      ((corners p).zip (corners p).tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  cases p <;>
    simp only [corners, points, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc] <;> rfl

/-- Only the fourteen, eleven, or seven waypoint boxes are compared here. -/
theorem segments_apart (p : Phase) :
    ((corners p).zip (corners p).tail).Pairwise SegmentApart := by
  cases p <;> decide

/-- The existing segment endpoint API checks joins at source corners. -/
theorem segments_good (p : Phase) :
    GoodSegments ((corners p).zip (corners p).tail) := by
  cases p <;> decide

/-- The augmented source path has no repeated cell, by affine segment injectivity. -/
theorem extended_nodup (p : Phase) : (producer p :: (points p ++ [exitPoint p])).Nodup := by
  rw [source_segments]
  exact pairSegments_nodup _ (segments_apart p)

/-- The augmented source path is a unit grid chain, by symbolic segment adjacency. -/
theorem extended_chain (p : Phase) : Chain (producer p :: (points p ++ [exitPoint p])) := by
  rw [source_segments]
  exact flatMap_axisSegment_chain _ (segments_good p)

end Tile.Construction.Prefix.ProbeTailSealGeometry



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainWire
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.Stitch (ResetPhase)

/-- **Every spelling is its tag prefix followed by its rest.** -/
theorem spellW_eq (w : W) : spellW w = preT (tag w) ++ restW w := by
  cases w with
  | rEdge p k =>
      show Tile.Construction.Prefix.WorkingReset.edge p k =
          ("c43-r1-Q6SER-working-reset[" ++ "c43-r1-edge[" ++
        Tile.Construction.Prefix.WorkingReset.edgeStem p ++ ",") ++ (toString k ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.WorkingReset.edge
          Tile.Construction.Prefix.WorkingReset.namespaceReset
      simp only [String.append_assoc]
  | retE i =>
      show Tile.Construction.Prefix.Return.lab "entrance" i =
        ("c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++ (toString i ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retM i =>
      show Tile.Construction.Prefix.Return.lab "middle" i =
        ("c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++ (toString i ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retT i =>
      show Tile.Construction.Prefix.Return.lab "terminal" i =
        ("c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++ (toString i ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | sEdge p i =>
      show Tile.Construction.Prefix.SealLN.oddNamespace _ =
          ("c43-r1-Q6SEAL-odd[" ++ "c43-r1-edge[Q6SEAL," ++
        Tile.Construction.Prefix.SealLN.phaseName p ++ ",") ++ (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.SealLN.oddNamespace
      simp only [String.append_assoc]
  | rLower b => cases b <;> exact (String.append_empty).symm
  | _ => exact (String.append_empty).symm

/-- **The closed prefixes of distinct tags are incomparable** (closed check over tag pairs). -/
theorem pre_incomparable : ∀ t t' : Tag, t ≠ t' → Incomparable (preT t).toList
    (preT t').toList := by
  decide +kernel

/-- Comparable prefixes of one list. -/
theorem prefix_cases {a b : List Char} (r r' : List Char) (h : a ++ r = b ++ r') :
    a <+: b ∨ b <+: a :=
  List.prefix_or_prefix_of_prefix (List.prefix_append a r) (h ▸ List.prefix_append b r')

/-- Equal spellings have equal tags. -/
theorem tag_eq_of_spell {w w' : W} (h : spellW w = spellW w') : tag w = tag w' := by
  by_contra hne
  rw [spellW_eq, spellW_eq] at h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  obtain ⟨h1, h2⟩ := pre_incomparable _ _ hne
  rcases prefix_cases _ _ hl with h3 | h3
  · exact h1 h3
  · exact h2 h3

/-- Decimal numerals followed by one suffix. -/
theorem num_inj {k k' : ℕ} (s : String) (h : toString k ++ s = toString k' ++ s) : k = k' :=
  Tile.Construction.Family.DecimalNames.decimal_repr_injective _ _ ((String.append_left_inj s).mp h)

theorem ofTag_tag (w : W) : ofTag (tag w) (num w) = w := by
  cases w <;> rfl

theorem restW_eq (w : W) : restW w = restT (tag w) (num w) := by
  cases w <;> simp only [restW, restT, tag, num, String.append_assoc]

theorem num_eq_of_rest (t : Tag) (k k' : ℕ) (h : restT t k = restT t k') :
    num (ofTag t k) = num (ofTag t k') := by
  cases t <;> simp only [restT] at h <;> simp only [ofTag, num] <;>
    try exact num_inj _ h

theorem num_ofTag (w : W) : num (ofTag (tag w) (num w)) = num w := by
  rw [ofTag_tag]

/-- **The spelling of wires is injective.** -/
theorem spellW_injective : Function.Injective spellW := by
  intro w w' h
  have ht := tag_eq_of_spell h
  rw [spellW_eq, spellW_eq, ht, String.append_right_inj, restW_eq, restW_eq, ht] at h
  have hn := num_eq_of_rest _ _ _ h
  rw [← ht, num_ofTag] at hn
  rw [ht, num_ofTag] at hn
  rw [← ofTag_tag w, ← ofTag_tag w', ht, hn]

/-- No tag prefix is a prefix of the LN spelling (closed check over the tags). -/
theorem pre_not_ln : ∀ t : Tag, ¬ (preT t).toList <+: lnS.toList := by
  decide +kernel

/-- **The LN label of the launch LU is no wire.** -/
theorem spellW_ne_ln (w : W) : spellW w ≠ lnS := by
  intro h
  rw [spellW_eq] at h
  apply pre_not_ln (tag w)
  rw [← h, String.toList_append]
  exact List.prefix_append _ _

end Tile.Construction.Prefix.ProbeTailRouteChainWire



end

-- source: Tile.Construction.Prefix.ProbeResetLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeResetLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- Exact image of all nonstation roles added by Probe private_inventory. -/
theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ family.stock ↔ ∃ r : Role, faces r = t := by
  change t ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  rfl

end Tile.Construction.Prefix.ProbeResetLN



end

-- source: Tile.Construction.Prefix.ProbeTailWorkingResetGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailWorkingResetGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline axisSegment)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.PolylineAdjacency

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset (producer finalDirection)

theorem west_points_segment :
    points .west = axisSegment (-1,8,5) (-31,8,5) := by
  simp [points, axisSegment]
  intro k hk
  omega

/-- The augmented waypoint expansion is the actual source path. -/
theorem source_segments (p : ResetPhase) :
    producer p :: (points p ++ [exitPoint p]) =
      ((corners p).zip (corners p).tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  cases p with
  | west =>
    rw [west_points_segment]
    simp only [corners, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.cons_append,
      List.append_nil, List.append_assoc]
    rfl
  | _ =>
    simp only [corners, points, Tile.Construction.Prefix.Stitch.tailCorners,
      Tile.Construction.Prefix.Stitch.lowerFirstCorners,
          Tile.Construction.Prefix.Stitch.lowerMiddleCorners,
      Tile.Construction.Prefix.Stitch.headCorners, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc] <;> rfl

/-- Endpoint joins are checked only at the source waypoints. -/
theorem segments_good (p : ResetPhase) :
    GoodSegments ((corners p).zip (corners p).tail) := by
  cases p <;> decide

theorem extended_chain (p : ResetPhase) :
    Chain (producer p :: (points p ++ [exitPoint p])) := by
  rw [source_segments]
  exact flatMap_axisSegment_chain _ (segments_good p)

end Tile.Construction.Prefix.ProbeTailWorkingResetGeometry



end

-- source: Tile.Construction.Prefix.ProbeTailSealGeometryDirections
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSealGeometryDirections

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.SealLN (Phase points producer)

open Tile.Construction.Prefix.ProbeTailSealGeometry

theorem middle_get (xs : List Pt) (a z : Pt) (i : Fin xs.length) :
    (a :: (xs ++ [z]))[i.val+1]'(by simp <;> omega) = xs[i.val] := by
  simp only [List.getElem_cons_succ, List.getElem_append_left i.isLt]

theorem previous_get (xs : List Pt) (a z : Pt) (i : Fin xs.length) :
    (a :: (xs ++ [z]))[i.val]'(by simp <;> omega) =
      if h : i.val = 0 then a else xs[i.val-1]'(by omega) := by
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j =>
    simp only [Fin.val_mk, dif_neg (Nat.succ_ne_zero j), Nat.add_one_sub_one,
      List.getElem_cons_succ, List.getElem_append_left (show j < xs.length by omega)]

theorem next_get (xs : List Pt) (a z : Pt) (i : Fin xs.length)
    (hi : i.val+1 < xs.length) :
    (a :: (xs ++ [z]))[i.val+2]'(by simp <;> omega) = xs[i.val+1]'hi := by
  simp only [List.getElem_cons_succ, List.getElem_append_left hi]

theorem final_get (xs : List Pt) (a z : Pt) (i : Fin xs.length)
    (hi : ¬ i.val+1 < xs.length) :
    (a :: (xs ++ [z]))[i.val+2]'(by simp <;> omega) = z := by
  simp only [List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  have he : i.val + 1 - xs.length = 0 := by omega
  simp only [he, List.getElem_cons_zero]

theorem points_length_pos (p : Phase) : 0 < (points p).length := by
  cases p <;> exact Nat.succ_pos _

/-- Three final source corners each lead one step upward to the appended neighbour. -/
theorem final_toward (p : Phase) :
    toward ((points p)[(points p).length-1]'(by have := points_length_pos p; omega))
      (exitPoint p) = zp := by
  cases p <;> rfl

/-- Every original seal serial tile has distinct input and output directions.
The statement includes all cap indices, hence in particular the retained suffix;
its endpoint convention is exactly the source serialTile's final `zp` face. -/
theorem input_ne_output (p : Phase) (i : Fin (points p).length) :
    toward ((points p)[i.val])
        (if h : i.val = 0 then producer p else (points p)[i.val-1]'(by omega)) ≠
      (if h : i.val+1 < (points p).length then
        toward ((points p)[i.val]) ((points p)[i.val+1]'h) else zp) := by
  have hc := chain_no_backtrack (producer p :: (points p ++ [exitPoint p]))
    (extended_nodup p) (extended_chain p) i.val (by simp <;> omega)
  rw [middle_get, previous_get] at hc
  by_cases hi : i.val+1 < (points p).length
  · rw [dif_pos hi]
    rwa [next_get _ _ _ i hi] at hc
  · rw [dif_neg hi]
    rw [final_get _ _ _ i hi] at hc
    have hj : i.val = (points p).length-1 := by omega
    have hout : toward ((points p)[i.val]) (exitPoint p) = zp := by
      simpa only [hj] using final_toward p
    rwa [hout] at hc

end Tile.Construction.Prefix.ProbeTailSealGeometryDirections



end

-- source: Tile.Construction.FrameZero.Probe
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Probe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact retained source-role provenance for the reset component. -/
theorem mem_reset_stock (t : PhysicalTile 3 String) :
    t ∈ resetFamily.stock ↔ ∃ r : Tile.Construction.Prefix.ProbeResetLN.Role,
      keepReset r = true ∧ Tile.Construction.Prefix.ProbeResetLN.faces r = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨r, hr⟩, ht⟩
    exact ⟨r, hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ⟨⟨r, hr⟩, ht⟩

/-- Every retained reset tile comes from the existing complete reset grammar. -/
theorem reset_stock_subset : resetFamily.stock ⊆
    Tile.Construction.Prefix.ProbeResetLN.family.stock := by
  intro t ht
  obtain ⟨r, _, hr⟩ := (mem_reset_stock t).mp ht
  exact (Tile.Construction.Prefix.ProbeResetLN.mem_stock_iff t).mpr ⟨r, hr⟩

end Tile.Construction.FrameZero.Probe



end

-- source: Tile.Construction.Probe.TailRouteReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailRouteReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Chain.ProbeTailRouteCore Tile.Construction.Prefix.ProbeTailRoutePt

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.ProbeResetLN (Phase Port points producer firstPort finalPort finalDirection serialTile forkTile Role typedFaces)

/-- **Normal form of a serial tile**: output first, then input, nothing else. -/
theorem serial_eq (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    serialTile q ph i = fun e =>
      if e = outFace ph i then some (outPort q ph i)
      else if e = inFace ph i then some (inPort q ph i) else none := by
  funext e
  unfold serialTile outFace outPort inFace inPort prevPt
  by_cases h : i.val + 1 < (points ph).length <;> simp [h]

/-- A face differs from its opposite. -/
theorem ne_opposite (e : Direction 3) : e ≠ e.opposite := by
  intro h
  have := congrArg Direction.sign h
  cases hs : e.sign <;> simp [Direction.opposite, hs, AxisSign.opposite] at this

variable (S : System 3 Port) (hstock : S.tileSet = stockT) (hstr : ∀ l, 0 < S.glue.strength l)

include hstock hstr

end Tile.Construction.Probe.TailRouteReset



end

-- source: Tile.Construction.Probe.TailSpellReflectReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSpellReflectReset

open Tile.Construction.Prefix.ProbeResetLN

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Family.OwnedSpellInjFields (nth nat_sep parity_sep)

theorem phaseSpell_eq (p : Bool) (ph : Phase) :
    phaseStem p ph = String.ofList (phaseChars p ph) := by
  cases ph <;> dsimp only [phaseStem, phaseChars] <;>
    repeat rewrite [String.ofList_append]
  all_goals rewrite [paritySpell_eq]; rfl

/-- The character grammar is exactly the existing source String spelling. -/
theorem spell_eq (l : Port) : spell l = String.ofList (portChars l) := by
  cases l with
  | edge p ph i =>
      dsimp only [spell, portChars]
      repeat rewrite [String.ofList_append]
      rewrite [phaseSpell_eq, toString_eq]
      rfl
  | launch p =>
      dsimp only [spell, portChars]
      exact labelSpell_eq (.north (.lo (!p) .head 3))
  | lower p first =>
      cases first <;> dsimp only [spell, portChars] <;>
        repeat rewrite [String.ofList_append]
      all_goals
        rewrite [paritySpell_eq]
        simp only [String.append_assoc]
        rfl
  | r2 => rfl
  | _ =>
      dsimp only [spell, portChars]
      repeat rewrite [String.ofList_append]
      rewrite [paritySpell_eq]
      rfl

end Tile.Construction.Probe.TailSpellReflectReset



end

-- source: Tile.Construction.Prefix.ProbeTailRouteProbeGeom
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRoutePt Tile.Construction.Probe.TailRouteReset

open Tile.Construction.Prefix.ProbeNativeReturn (Pt toward returnPoints returnPoint predecessor successor)

open Tile.Construction.Prefix.ProbeStore (sourceStoreY)

open Tile.Construction.Prefix.ProbeStationShift (northShift crossesDown crossesIn)

open Tile.Construction.Prefix.ProbeGuide (guidePoints thisPoint prevPoint nextPoint sourcePoint)

/-- **The next return tile receives on the opposite face.** -/
theorem ret_in_succ' (p w : Bool) :
    ∀ i, i < rlen p w - 1 → rin p w (i + 1) = (rout p w i).opposite := by
  cases p <;> cases w <;> decide

theorem ret_in_succ (p w : Bool) (i : ℕ) (h : i + 1 < rlen p w) :
    rin p w (i + 1) = (rout p w i).opposite :=
  ret_in_succ' p w i (by omega)

theorem rin_zero (p w : Bool) : rin p w 0 = xm := by
  cases p <;> cases w <;> decide

theorem rout_last (p w : Bool) : rout p w (rlen p w - 1) = xp := by
  cases p <;> cases w <;> decide

theorem guide_in_ne_out : ∀ i : Fin 63, gin i ≠ gout i := by decide

theorem guide_in_succ : ∀ i : Fin 63, ∀ h : i.val + 1 < 63,
    gin ⟨i.val + 1, h⟩ = (gout i).opposite := by decide

theorem gin_zero : gin 0 = xm := by decide

theorem gout_last : gout 62 = xp := by decide

end Tile.Construction.Prefix.ProbeTailRouteProbeGeom



end

-- source: Tile.Construction.Probe.TailProbeUnionGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailProbeUnionGrammar

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeResetLN (Port)

open Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Probe.TailSpellReflectReset (portChars spell_eq)

open Tile.Construction.Family.OwnedSpellInjFields (nth)

theorem joint_probe (l : Label) : jointKey (labelChars l) = probeClass l := by
  cases l with
  | north g => cases g <;> rfl
  | guide p s g => cases g <;> rfl
  | resetStart p k => rfl

theorem joint_reset (r : Port) : jointKey (portChars r) = resetClass r := by
  cases r with
  | edge p ph i => cases ph <;> rfl
  | _ => rfl

/-- The continue input uses exactly the corresponding typed station reset-start spelling. -/
theorem continue_alias (p : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.continueIn p) =
      labelSpell (.resetStart p .continueKey) := by
  rw [spell_eq, labelSpell_eq]
  congr 1
  simp only [portChars, labelChars, resetKeyChars, List.append_assoc,
    List.cons_append, List.nil_append]

/-- The terminal input uses exactly the corresponding typed station reset-start spelling. -/
theorem terminal_alias (p : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.terminalIn p) =
      labelSpell (.resetStart p .terminalKey) := by
  rw [spell_eq, labelSpell_eq]
  congr 1
  simp only [portChars, labelChars, resetKeyChars, List.append_assoc,
    List.cons_append, List.nil_append]

/-- The head launch uses the opposite-parity station head spelling by definition. -/
theorem launch_alias (p : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell (.launch p) =
      labelSpell (.north (.lo (!p) .head 3)) := rfl

/-- Every common spelling is one of the three intended aliases, with exact parameters. -/
theorem spell_eq_probe_cases (r : Port) (l : Label)
    (h : Tile.Construction.Prefix.ProbeResetLN.spell r = labelSpell l) :
    (∃ p, r = .continueIn p ∧ l = .resetStart p .continueKey) ∨
    (∃ p, r = .terminalIn p ∧ l = .resetStart p .terminalKey) ∨
    (∃ p, r = .launch p ∧ l = .north (.lo (!p) .head 3)) := by
  have hc := congrArg String.toList h
  rw [spell_eq, labelSpell_eq, String.toList_ofList, String.toList_ofList] at hc
  have hk := congrArg jointKey hc
  rw [joint_reset, joint_probe] at hk
  cases r with
  | continueIn p =>
      exact Or.inl ⟨p, rfl,
        (Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
            ((continue_alias p).symm.trans h)).symm⟩
  | terminalIn p =>
      exact Or.inr (Or.inl ⟨p, rfl,
        (Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
            ((terminal_alias p).symm.trans h)).symm⟩)
  | launch p =>
      exact Or.inr (Or.inr ⟨p, rfl,
        (Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective
            ((launch_alias p).symm.trans h)).symm⟩)
  | _ => cases l <;> simp [resetClass, probeClass] at hk

end Tile.Construction.Probe.TailProbeUnionGrammar



end

-- source: Tile.Construction.Probe.TailRouteProbeDecoder
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Chain.ProbeTailRouteCore Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteReset (ne_opposite)

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX evenTerminal oddTerminal rawStorePiece)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints returnTile evenLoTail oddLoTail)

open Tile.Construction.Prefix.ProbeStationShift (northShift storeBridge shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile shiftedReturnPiece shiftedLoTail)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (nativeLoTile resetKey forkTile stationPiece nativePiece)

theorem spec_tile2 {d₁ d₂ : Direction 3} {g₁ g₂ : Label} (hne : d₁ ≠ d₂)
    (hin : rcv g₁ = some (tile2 d₁ g₁ d₂ g₂)) (hf : rface g₁ = d₁)
    (hout : rface g₂ ≠ d₂ ∨ rcv g₂ = none) : Spec (tile2 d₁ g₁ d₂ g₂) := by
  intro f l h
  simp only [tile2] at h
  by_cases h1 : f = d₁
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    right
    simp [D, hf, hin]
  · by_cases h2 : f = d₂
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      left
      rcases hout with h | h
      · simp [D, Ne.symm h]
      · simp [D, h]
    · simp [h1, h2] at h

theorem spec_tile3 {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : Label} (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃)
    (hin : rcv g₁ = some (tile3 d₁ g₁ d₂ g₂ d₃ g₃)) (hf : rface g₁ = d₁)
    (hout2 : rface g₂ ≠ d₂ ∨ rcv g₂ = none) (hout3 : rface g₃ ≠ d₃ ∨ rcv g₃ = none) :
    Spec (tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro f l h
  simp only [tile3] at h
  by_cases h1 : f = d₁
  · subst h1
    simp only [↓reduceIte, Option.some.injEq] at h
    subst h
    right
    simp [D, hf, hin]
  · by_cases h2 : f = d₂
    · subst h2
      simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      left
      rcases hout2 with h | h
      · simp [D, Ne.symm h]
      · simp [D, h]
    · by_cases h3 : f = d₃
      · subst h3
        simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
        subst h
        left
        rcases hout3 with h | h
        · simp [D, Ne.symm h]
        · simp [D, h]
      · simp [h1, h2, h3] at h

section Reader

variable (p : Parity) (s : State) (b : Bool)

theorem spec_lu : Spec (rawTile p s b .lu) := by
  show Spec (tile2 zm _ xp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_ln : Spec (rawTile p s b .ln) := by
  show Spec (tile2 xm _ xp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_pb : Spec (rawTile p s b .pb) := by
  show Spec (tile2 xm _ zm _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_bl : Spec (rawTile p s b .bl) := by
  show Spec (tile2 zp _ xp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_en : Spec (rawTile p s b .en) := by
  show Spec (tile3 xm _ ym _ yp _)
  exact spec_tile3 (by decide) (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    (Or.inl (by simp [rface]; decide))

theorem spec_branch : Spec (rawTile p s b .branch) := by
  show Spec (tile2 (if b then ym else yp) _ xm _)
  exact spec_tile2 (by cases b <;> decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_branchBack : Spec (rawTile p s b .branchBack) := by
  show Spec (tile2 xp _ (if b then yp else ym) _)
  exact spec_tile2 (by cases b <;> decide) rfl rfl
    (Or.inl (by cases b <;> simp [rface] <;> decide))

theorem spec_branchLow : Spec (rawTile p s b .branchLow) := by
  show Spec (tile2 (if b then ym else yp) _ xm _)
  exact spec_tile2 (by cases b <;> decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_reader (q : Position 3) (x : T3) (h : (q, x) ∈ readerPiece p s b) : Spec x := by
  simp only [readerPiece, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩
  · exact spec_lu p s b
  · exact spec_ln p s b
  · exact spec_pb p s b
  · exact spec_bl p s b
  · exact spec_en p s b
  · exact spec_branch p s b
  · exact spec_branchBack p s b
  · exact spec_branchLow p s b

end Reader

section Store

variable (p : Parity) (s : State) (b : Bool)

theorem spec_start : Spec (startTile p s b) := by
  cases p
  · show Spec (tile2 xp _ zp _)
    exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
  · show Spec (tile2 xp _ xm _)
    exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_startSecond : Spec (startSecondTile p s b) := by
  show Spec (tile2 xp _ zp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_bridgeStart : Spec (bridgeStartTile p s b) := by
  show Spec (tile2 zm _ zp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_corner : Spec (northCornerTile p s b) := by
  show Spec (tile2 zm _ yp _)
  exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_run (i : ℕ) (hi : i < kOf (transition p s b)) : Spec (runNF (transition p s b) i) := by
  unfold runNF
  refine spec_tile2 (by decide) ?_ rfl (Or.inl ?_)
  · simp only [rcv, hi, ↓reduceIte]
    rfl
  · split_ifs <;> simp [rface] <;> decide

theorem spec_bridge0 : Spec (bridge0NF (transition p s b)) :=
  spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

theorem spec_term : Spec (termNF (transition p s b)) := by
  unfold termNF
  cases p
  · exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
  · exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))

end Store

section Return

variable (p : Parity) (s : State) (b : Bool)

theorem rface_ret (tr : Transition) (j : ℕ) :
    rface (.north (.returnPath tr j)) = rin tr.parity (wOf tr) j := rfl

theorem rface_bridge1 (tr : Transition) (o : Bool) : rface (.north (.bridge tr 1 o)) = yp := rfl

theorem rface_lo0 (p : Parity) (q : State) : rface (.north (.lo p q 0)) = xm := rfl

theorem rcv_ret (tr : Transition) (j : ℕ) (h : j < rlen tr.parity (wOf tr)) :
    rcv (.north (.returnPath tr j)) = some (retNF tr j) := by
  simp [rcv, h]

theorem spec_ret (i : ℕ) (hi : i < rlen p (step s b).1)
    (hcin : i ≠ cDown p (step s b).1 + 1) : Spec (retNF (transition p s b) i) := by
  have hio := ret_in_ne_out p (step s b).1 i hi
  rw [retNF_tr]
  simp only [hcin, ↓reduceIte]
  refine spec_tile2 hio ?_ rfl (Or.inl ?_)
  · rw [rcv_ret _ _ hi, retNF_tr]
    simp only [hcin, ↓reduceIte]
  · split_ifs with h1 h2
    · rw [rface_bridge1, h1, rout_cDown]
      decide
    · rw [rface_ret]
      exact (show rin p (step s b).1 (i + 1) ≠ rout p (step s b).1 i by
        rw [ret_in_succ p _ i h2]; exact (ne_opposite _).symm)
    · rw [rface_lo0]
      have : i = rlen p (step s b).1 - 1 := by omega
      rw [this, rout_last]
      decide

theorem spec_ret_in (hcin : cDown p (step s b).1 + 1 < rlen p (step s b).1) :
    Spec (retNF (transition p s b) (cDown p (step s b).1 + 1)) := by
  have hio := ret_in_ne_out p (step s b).1 _ hcin
  have hc : ¬ (cDown p (step s b).1 + 1 = cDown p (step s b).1) := by omega
  rw [retNF_tr]
  simp only [hc, ↓reduceIte]
  refine spec_tile2 hio ?_ ?_ (Or.inl ?_)
  · show some (retNF (transition p s b) (cDown p (step s b).1 + 1)) = _
    rw [retNF_tr]
    simp only [hc, ↓reduceIte]
  · rw [rface_bridge1, rin_cIn]
  · split_ifs with h2
    · rw [rface_ret]
      exact (show rin p (step s b).1 (cDown p (step s b).1 + 1 + 1) ≠
          rout p (step s b).1 (cDown p (step s b).1 + 1) by
        rw [ret_in_succ p _ _ h2]; exact (ne_opposite _).symm)
    · exfalso
      have := cDown_lt p (step s b).1
      omega

theorem spec_bridge1 : Spec (bridge1NF (transition p s b)) := by
  refine spec_tile2 (by decide) rfl rfl (Or.inl ?_)
  rw [rface_bridge1]
  decide

end Return

theorem spec_lo (p : Parity) (q : State) (k : ℕ) (hk : k < 3) : Spec (loNF p q k) := by
  unfold loNF
  refine spec_tile2 (by decide) ?_ ?_ (Or.inl ?_)
  · simp [rcv, hk, loNF]
  · simp only [rface]
    have : k ≠ 3 := by omega
    simp [this]
  · split_ifs with h
    · simp [rface]; decide
    · simp only [rface]
      split_ifs <;> decide

theorem guide_eq (p : Parity) (n : State) (i : Fin 63) :
    guideTile p n i = tile2 (gin i) (.guide p n (incoming i)) (gout i) (.guide p n (outgoing i)) :=
  rfl

theorem spec_guide (p : Parity) (n : State) (i : Fin 63) : Spec (guideTile p n i) := by
  rw [guide_eq]
  refine spec_tile2 (guide_in_ne_out i) ?_ ?_ (Or.inl ?_)
  · by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0
      subst this
      rfl
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin 63) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      have hinc : incoming i = .edge ⟨i.val - 1, by omega⟩ := by simp [incoming, h0]
      rw [hinc]
      show some (guideTile p n ⟨i.val - 1 + 1, _⟩) = _
      rw [hi, guide_eq, hinc]
  · by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0
      subst this
      exact gin_zero.symm
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin 63) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
      simp only [incoming, h0, ↓reduceIte]
      show gin ⟨i.val - 1 + 1, _⟩ = gin i
      rw [hi]
  · by_cases hl : i.val + 1 < 63
    · simp only [outgoing, hl, ↓reduceDIte, rface]
      exact (show gin ⟨i.val + 1, hl⟩ ≠ gout i by
        rw [guide_in_succ i hl]; exact (ne_opposite _).symm)
    · have : i = 62 := Fin.ext (by have := i.isLt; omega)
      subst this
      show xm ≠ gout 62
      rw [gout_last]
      decide

theorem spec_fork (p : Parity) (n : State) : Spec (forkT p n) :=
  spec_tile3 (by decide) (by decide) rfl rfl (Or.inl (by simp [rface]; decide)) (Or.inr rfl)

section Station

variable (p : Parity) (s : State) (b : Bool)

theorem spec_raw_store (q0 : Position 3) (t : T3) (hm : (q0, t) ∈ rawStorePiece p s b) :
    Spec (shiftedStoreTile p s b q0 t) := by
  have hlt := start_lt b (step s b).1
  cases p
  · simp only [rawStorePiece, evenTerminal, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_start false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_bridgeStart false s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec_corner false s b
    · rw [run_eq]
      exact spec_run false s b i i.isLt
    · rw [term_first_eq false s b _ _ 0 rfl]
      exact spec_term false s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by rw [rface_ret, rin_zero]; decide))
  · simp only [rawStorePiece, oddTerminal, ↓reduceIte,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨i, rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_start true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_startSecond true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      exact spec_bridgeStart true s b
    · rw [shifted_eq_self _ _ _ _ _ (by rw [Ne, pos_eq_iff]; omega)
        (by rw [Ne, pos_eq_iff]; omega)]
      exact spec_corner true s b
    · rw [run_eq]
      exact spec_run true s b i i.isLt
    · rw [term_first_eq true s b _ _ (-1) rfl]
      exact spec_term true s b
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by simp [rface]; decide))
    · rw [shifted_eq_self _ _ _ _ _ (by simp [pos_eq_iff, storeX]) (by simp [pos_eq_iff, storeX])]
      exact spec_tile2 (by decide) rfl rfl (Or.inl (by rw [rface_ret, rin_zero]; decide))

theorem spec_store (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedStorePiece p s b) : Spec x := by
  simp only [shiftedStorePiece, List.mem_flatMap] at h
  obtain ⟨⟨q0, t⟩, hm, hx⟩ := h
  have hx' : x = (storeBridge p s b).2 ∨ x = shiftedStoreTile p s b q0 t := by
    split_ifs at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact Or.inl (congrArg Prod.snd hx)
      · exact Or.inr (congrArg Prod.snd hx)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact Or.inr (congrArg Prod.snd hx)
  rcases hx' with rfl | rfl
  · exact spec_bridge0 p s b
  · exact spec_raw_store p s b q0 t hm

theorem spec_return (q : Position 3) (x : T3) (h : (q, x) ∈ shiftedReturnPiece p s b) :
    Spec x := by
  simp only [shiftedReturnPiece, List.mem_flatMap, List.mem_finRange, true_and] at h
  obtain ⟨i, hx⟩ := h
  have hlt : i.val < rlen p (step s b).1 := i.isLt
  by_cases hc : crossesDown p (step s b).1 i = true
  · simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hci : i.val = cDown p (step s b).1 := by
      rw [crossesDown_iff] at hc; simpa using hc
    rcases hx with hx | hx
    · rw [Prod.mk.injEq] at hx
      rw [hx.2, ret_eq]
      exact spec_ret p s b i.val hlt (by omega)
    · rw [Prod.mk.injEq] at hx
      rw [hx.2]
      exact spec_bridge1 p s b
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rw [Prod.mk.injEq] at hx
    rw [hx.2, ret_eq]
    by_cases hci : i.val = cDown p (step s b).1 + 1
    · rw [hci]
      exact spec_ret_in p s b (by omega)
    · exact spec_ret p s b i.val hlt hci

theorem spec_lotail (q : Position 3) (x : T3)
    (h : (q, x) ∈ (shiftedLoTail p s b).map fun (q, t) => (q, nativeLoTile p s b q t)) :
    Spec x := by
  have hy := store_y_gt (step s b).1
  cases p
  · simp only [shiftedLoTail, evenLoTail, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 5 1 0)
          (tile2 xm (.north (.lo false (step s b).2 0)) xp (.north (.lo false (step s b).2 1))) =
          loNF false (step s b).2 0 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec_lo false _ 0 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 6 1 0)
          (tile2 xm (.north (.lo false (step s b).2 1)) xp (.north (.lo false (step s b).2 2))) =
          loNF false (step s b).2 1 := by
        funext e
        simp [nativeLoTile, loNF, pos_eq_iff]
      rw [this]
      exact spec_lo false _ 1 (by decide)
    · rw [northShift_low _ _ _ _ (by omega)]
      have : nativeLoTile false s b (pos 7 1 0)
          (tile2 xm (.north (.lo false (step s b).2 2)) zp (.north (.lo false (step s b).2 3))) =
          loNF false (step s b).2 2 := by
        funext e
        by_cases h1 : e = xm
        · subst h1; simp [nativeLoTile, loNF, tile2]; decide
        · by_cases h2 : e = xp
          · subst h2; simp [nativeLoTile, loNF, tile2, show (xp : Direction 3) ≠ zp by decide,
              show (xp : Direction 3) ≠ xm by decide]
          · by_cases h3 : e = zp
            · subst h3; simp [nativeLoTile, loNF, tile2, show (zp : Direction 3) ≠ xp by decide,
                show (zp : Direction 3) ≠ xm by decide]
            · simp [nativeLoTile, loNF, tile2, h1, h2, h3]
      rw [this]
      exact spec_lo false _ 2 (by decide)
  · simp only [shiftedLoTail, oddLoTail, ↓reduceIte, List.map_cons,
      List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨-, rfl⟩ := h
    rw [northShift_low _ _ _ _ (by omega)]
    have : nativeLoTile true s b (pos 7 1 0)
        (tile2 xm (.north (.lo true (step s b).2 0)) zp (.north (.lo true (step s b).2 3))) =
        loNF true (step s b).2 0 := by
      funext e
      by_cases h1 : e = xm
      · subst h1; simp [nativeLoTile, loNF, tile2]; decide
      · by_cases h2 : e = xp
        · subst h2; simp [nativeLoTile, loNF, tile2, show (xp : Direction 3) ≠ zp by decide,
            show (xp : Direction 3) ≠ xm by decide]
        · by_cases h3 : e = zp
          · subst h3; simp [nativeLoTile, loNF, tile2, show (zp : Direction 3) ≠ xp by decide,
              show (zp : Direction 3) ≠ xm by decide]
          · simp [nativeLoTile, loNF, tile2, h1, h2, h3]
    rw [this]
    exact spec_lo true _ 0 (by decide)

/-- **Every tile of a typed PROBE station is decoded consistently.** -/
theorem spec_station (q : Position 3) (x : T3) (h : (q, x) ∈ stationPiece p s b) : Spec x := by
  simp only [stationPiece, nativePiece, List.mem_append, List.mem_singleton] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact spec_reader p s b q x h
  · exact spec_store p s b q x h
  · exact spec_return p s b q x h
  · exact spec_lotail p s b q x h
  · simp only [guidePiece, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
    obtain ⟨i, -, rfl⟩ := h
    exact spec_guide p _ i
  · rw [Prod.mk.injEq] at h
    rw [h.2]
    exact spec_fork p (step s b).2

end Station

/-- **The PROBE station decoder is consistent on the typed station stock.** -/
theorem D_ok : DecoderOK Tile.Construction.Prefix.ProbeFamily.stationFamily.stock D := by
  intro x hx f l hf
  obtain ⟨p, s, b, q, hm⟩ := (Tile.Construction.Prefix.ProbeFamily.mem_stationFamily_stock_iff x).mp
      hx
  exact spec_station p s b q x hm f l hf

end Tile.Construction.Probe.TailRouteProbeDecoder



end

-- source: Tile.Construction.FrameZero.ProbeTailProbeMappedCore
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailProbeMappedCore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Probe.TailRouteProbeDecoder (D D_ok)

open Tile.Construction.FrameZero.ProbeTailRouteProbeChain (TS Recv)

/-- The original `Recv` fact retains the decoder success consumed by source-union ownership. -/
theorem decoded_of_recv (v : PhysicalTile 3 Label) (d : Direction 3) (l : Label)
    (hR : Recv v d l) : D d l = some v := by
  simp only [D, hR.1, hR.2.1, ↓reduceIte]

/-- A valid decoded receiver in the typed stock is the complete typed fibre.
Both success and stock membership are supplied by the existing segment constructors. -/
theorem typed_fibre_of_recv (d : Direction 3) (l : Label) (v : PhysicalTile 3 Label)
    (hR : Recv v d l) (hv : v ∈ TS) :
    Tile.Construction.Prefix.ProbeFamily.stationFamily.fibre d (some l) = {v} := by
  have hdec := decoded_of_recv v d l hR
  ext x
  rw [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hface⟩
    rcases D_ok x hx d l hface with hn | hx'
    · rw [hdec] at hn
      cases hn
    · rw [hdec] at hx'
      exact (Option.some.inj hx').symm
  · rintro rfl
    exact ⟨hv, hR.2.2⟩

end Tile.Construction.FrameZero.ProbeTailProbeMappedCore



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Probe.SeamRepairTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.FrameZero.ApexSeamRepair

/-- Directly unfold the three production replacement steps; no Delete6,
old-key installation, frame equality or stock hypothesis is required. -/
theorem seamRepairAll_fixed_of_ne (t : PhysicalTile 3 String)
    (hne : ∀ (j : Fin 4) (p : Bool), t ≠ oldFork j p) : seamRepairAll t = t := by
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true) (hne 3 false),
    seamRepair_of_ne 1 t (hne 1 true) (hne 1 false),
    seamRepair_of_ne 0 t (hne 0 true) (hne 0 false)]

end Tile.Construction.Probe.SeamRepairTransport



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Passes.Lift.SpellChars (nameChars sourceName_eq)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem nameChars_cons (s : State) : ∃ r : List Char, nameChars s = 'P' :: r := by
  cases s <;> exact ⟨_, rfl⟩

theorem ofList_P (r : List Char) : String.ofList ('P' :: r) = "P" ++ String.ofList r := by
  have h1 : ("P" : String) = String.ofList ['P'] := by rfl
  rewrite [h1, ← String.ofList_append]
  rfl

/-- **Every PROBE state name begins with `P`.** -/
theorem probe_name_stem (s : State) : ∃ r : String, sourceName s = "P" ++ r := by
  obtain ⟨r, hr⟩ := nameChars_cons s
  exact ⟨String.ofList r, by rw [sourceName_eq, hr, ofList_P]⟩

end Tile.Construction.Prefix.PrefixeTypedProbe



end

-- source: Tile.Construction.Prefix.PrefixeTypedFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

/-- The four typed components of the source union. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock ↔
      t ∈ Tile.Construction.Prefix.EvenStation.family.stock ∨
      t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Prefix.PrefixeTypedFamily



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem closed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : ClosedC pc) :
    Closed p := by
  subst hp
  unfold Closed
  rw [String.toList_ofList]
  exact h

/-- A closed right factor closes the concatenation. -/
theorem Closed.of_append (a : String) {b : String} (h : Closed b) : Closed (a ++ b) := by
  unfold Closed at h ⊢
  have hb : b.toList ≠ [] := by
    intro h0
    rw [h0] at h
    cases h
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]
  exact h

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem lastChar_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) :
    lastChar (label j ℓ) = some (digit j) := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem digit_ne_rbracket {j : Fin 4} (hj : j ≠ 0) : digit j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_ne_zero {j : Fin 4} (hj : j ≠ 0) : digit j ≠ '0' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_injective {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) (h : digit j = digit j') :
    j = j' := by
  fin_cases j <;> fin_cases j'
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hj' | exact absurd h (by decide)

theorem Shaped.ne_digit {ℓ : String} (h : Shaped ℓ) {j : Fin 4} (hj : j ≠ 0) :
    lastChar ℓ ≠ some (digit j) := by
  intro hd
  rcases h with hc | hc
  · exact digit_ne_rbracket hj (Option.some.inj (hd.symm.trans hc))
  · exact digit_ne_zero hj (Option.some.inj (hd.symm.trans hc))

theorem Shaped.unframed {m : String} (h : Shaped m) : Unframed m := by
  intro j hj ℓ hm
  exact h.ne_digit hj (by rw [hm, lastChar_label hj])

theorem Closed.unframed {m : String} (h : Closed m) : Unframed m :=
  Shaped.unframed (Or.inl h)

theorem unframed_of_closed_or_side {ℓ : String} (h : Closed ℓ ∨ ∃ a, ℓ = a ++ "#side0") :
    Unframed ℓ := by
  rcases h with h | ⟨a, rfl⟩
  · exact Closed.unframed h
  · refine Shaped.unframed (Or.inr ?_)
    rw [lastChar_append _ (by decide)]
    rfl

/-- **A closed source label framed in any frame never equals a non-closed source label framed
in a nonzero frame.** -/
theorem label_ne_of_closed {j j' : Fin 4} (hj' : j' ≠ 0) {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' ≠ some ']') : label j ℓ ≠ label j' ℓ' := by
  intro h
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj : j = 0
  · subst hj
    rw [Tile.Construction.Frames.Frozen.label_zero] at h
    have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
    exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
  · have h1 : some (digit j) = some (digit j') := by
      rw [← lastChar_label hj, ← lastChar_label hj', h]
    have hjj := digit_injective hj hj' (Option.some.inj h1)
    subst hjj
    have hℓℓ := Tile.Construction.Frames.Frozen.label_injective j h
    subst hℓℓ
    exact hℓ' hℓ0

/-- A closed source label framed in any frame never equals a `0`-terminated source label framed
in any frame. -/
theorem label_ne_of_closed_zero {j j' : Fin 4} {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' = some '0') : label j ℓ ≠ label j' ℓ' := by
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero]
    intro h
    by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at h
      subst h
      exact absurd (hℓ0.symm.trans hℓ') (by decide)
    · have h1 : lastChar (label j ℓ) = some '0' := by rw [h, hℓ']
      rw [lastChar_label hj] at h1
      exact digit_ne_zero hj (Option.some.inj h1)
  · exact label_ne_of_closed hj' hℓ (by rw [hℓ']; decide)

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

theorem penult_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) : penult (label j ℓ) = some 'F' := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem penult_side (a : String) (j : Fin 4) :
    penult (a ++ ("#side" ++ toString j.val)) = some 'e' := by
  rw [penult_append _ (by fin_cases j <;> decide)]
  fin_cases j <;> rfl

/-- A side-tagged label is unframed. -/
theorem unframed_side (a : String) (j : Fin 4) :
    Unframed (a ++ ("#side" ++ toString j.val)) := by
  intro j'' hj'' ℓ h
  have h1 := penult_side a j
  rw [h, penult_label hj''] at h1
  exact absurd (Option.some.inj h1) (by decide)

/-- A side-tagged label is not closed. -/
theorem side_not_closed (a : String) (j : Fin 4) :
    ¬ Closed (a ++ ("#side" ++ toString j.val)) := by
  intro h
  have h1 : lastChar (a ++ ("#side" ++ toString j.val)) = some ']' := h
  rw [lastChar_append _ (by fin_cases j <;> decide)] at h1
  revert h1
  fin_cases j <;> decide

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.FrameZero.ProbeTailRepairFibre
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailRepairFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp)

open Tile.Construction.Prefix.ProbeState (State)

open Tile.Construction.Prefix.ProbeReader

/-- The repaired tile has exactly the same face away from yp. -/
theorem repair_off_yp (t : PhysicalTile 3 String)
    (e : Direction 3) (he : e ≠ yp) :
    Tile.Construction.FrameZero.Probe.repair t e = t e := by
  unfold Tile.Construction.FrameZero.Probe.repair
  split_ifs
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork, if_neg he]
  · rfl

theorem fibre_off_yp (e : Direction 3) (s : String)
    (he : e ≠ yp) :
    repairedF.fibre e (some s) =
      (rawF.fibre e (some s)).image Tile.Construction.FrameZero.Probe.repair := by
  ext x
  constructor
  · intro hx
    obtain ⟨hstock, hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hstock
    refine Finset.mem_image.mpr ⟨rawF.gen i, ?_, rfl⟩
    apply Tile.Construction.Family.Family.mem_fibre.mpr
    constructor
    · exact Tile.Construction.Family.Family.gen_mem_stock rawF i
    · change Tile.Construction.FrameZero.Probe.repair (rawF.gen i) e = some s at hface
      rwa [repair_off_yp _ e he] at hface
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hstock, hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    apply Tile.Construction.Family.Family.mem_fibre.mpr
    constructor
    · obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hstock
      exact Tile.Construction.Family.Family.mem_stock.mpr
        ⟨i, congrArg Tile.Construction.FrameZero.Probe.repair hi⟩
    · rw [repair_off_yp _ e he]
      exact hface

theorem north_char7 (g : NorthPort) :
    (Tile.Construction.Passes.Lift.SpellChars.labelChars (.north g))[7]? = some 'n' := by
  cases g <;> rfl

theorem guide_char7 (p : Parity) (s : State) (g : GuidePort) :
    (Tile.Construction.Passes.Lift.SpellChars.labelChars (.guide p s g))[7]? = some 'g' ∨
    (Tile.Construction.Passes.Lift.SpellChars.labelChars (.guide p s g))[7]? = some 'e' := by
  cases g with
  | entrance => exact Or.inl (by rfl)
  | edge i => exact Or.inr (by rfl)
  | fork => exact Or.inl (by rfl)

/-- A string with the reset-start prefix has r at zero-based index 7. -/
theorem reset_start_char7 {s : String}
    (h : ("c43-r1-reset-start[" : String).toList <+: s.toList) :
    s.toList[7]? = some 'r' := by
  have hs : ("c43-r1-reset-start[" : String).toList =
      ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] := by
    rfl
  have hp : (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[']) <+: s.toList := by
    rewrite [hs] at h
    exact h
  have hi : 7 < (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[']).length := by decide
  have hj : 7 < s.toList.length :=
    Nat.lt_of_lt_of_le hi hp.length_le
  have hget := hp.getElem hi
  calc
    s.toList[7]? = some (s.toList[7]'hj) := List.getElem?_eq_getElem hj
    _ = some ((['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['])[7]'hi) :=
      congrArg some hget.symm
    _ = some 'r' := by rfl

/-- A north label cannot pass the terminal-reset prefix test. -/
theorem north_not_terminal_prefix (g : NorthPort) :
    (labelSpell (.north g)).startsWith "c43-r1-reset-start[" = false := by
  apply String.startsWith_string_eq_false_iff.mpr
  intro hp
  have h7 := reset_start_char7 hp
  rewrite [Tile.Construction.Passes.Lift.SpellChars.labelSpell_eq (.north g),
    String.toList_ofList] at h7
  have hn := north_char7 g
  rw [hn] at h7
  cases h7

/-- A guide label cannot pass the terminal-reset prefix test. -/
theorem guide_not_terminal_prefix (p : Parity) (s : State)
    (g : GuidePort) :
    (labelSpell (.guide p s g)).startsWith "c43-r1-reset-start[" = false := by
  apply String.startsWith_string_eq_false_iff.mpr
  intro hp
  have h7 := reset_start_char7 hp
  rewrite [Tile.Construction.Passes.Lift.SpellChars.labelSpell_eq (.guide p s g),
    String.toList_ofList] at h7
  rcases guide_char7 p s g with hg | he
  · rw [hg] at h7
    cases h7
  · rw [he] at h7
    cases h7

/-- No tile showing a non-reset-prefixed label on yp is a terminal fork. -/
theorem not_terminalFork_of_yp (t : PhysicalTile 3 String)
    (s : String) (hp : s.startsWith "c43-r1-reset-start[" = false)
    (ht : t yp = some s) :
    Tile.Construction.Prefix.InventoryRepair.terminalFork t = false := by
  -- Reduce the two private Boolean helpers *definitionally*.
  change
    ((match t Tile.Checker.TreeStock.xm with
     | none => false
     | some a => a.startsWith "c43-r1-guide-fork[") &&
    (match t yp with
     | none => false
     | some a => a.startsWith "c43-r1-reset-start[" &&
       a.endsWith ",terminal]")) = false
  simp only [ht, hp, Bool.false_and, Bool.and_false]

/-- Retagging never produces a closed typed PROBE spelling. -/
theorem sideZero_yp_ne_closed (t : PhysicalTile 3 String)
    (s : String) (hc : Tile.Construction.Prefix.EvenSourceLabels.Closed s) :
    Tile.Construction.Prefix.InventoryRepair.sideZeroFork t yp ≠ some s := by
  intro h
  change (t yp).map (· ++ "#side0") = some s at h
  cases ht : t yp with
  | none =>
    simp only [ht, Option.map_none] at h
    cases h
  | some a =>
    rw [ht] at h
    have heq : a ++ "#side0" = s :=
      Option.some.inj (by simpa only [Option.map_some] using h)
    have hzero :
        Tile.Construction.Family.ProbeTailOwnStrings.lastChar (a ++ "#side0") = some '0' := by
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]
      rfl
    have hbracket :
        Tile.Construction.Family.ProbeTailOwnStrings.lastChar (a ++ "#side0") = some ']' := by
      rw [heq]
      exact hc
    rw [hzero] at hbracket
    cases hbracket

/-- Generic yp transport for a closed *non-reset-prefixed* scalar label. -/
theorem fibre_yp_of_closed_nonreset (s : String)
    (hc : Tile.Construction.Prefix.EvenSourceLabels.Closed s)
    (hp : s.startsWith "c43-r1-reset-start[" = false) :
    repairedF.fibre yp (some s) =
      (rawF.fibre yp (some s)).image Tile.Construction.FrameZero.Probe.repair := by
  ext x
  constructor
  · intro hx
    obtain ⟨hstock, hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
    obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hstock
    refine Finset.mem_image.mpr ⟨rawF.gen i, ?_, rfl⟩
    apply Tile.Construction.Family.Family.mem_fibre.mpr
    constructor
    · exact Tile.Construction.Family.Family.gen_mem_stock rawF i
    · change Tile.Construction.FrameZero.Probe.repair (rawF.gen i) yp = some s at hface
      cases hf : Tile.Construction.Prefix.InventoryRepair.terminalFork (rawF.gen i) with
      | true =>
        have htag : Tile.Construction.Prefix.InventoryRepair.sideZeroFork (rawF.gen i) yp =
            some s := by
          simpa only [Tile.Construction.FrameZero.Probe.repair, hf, Bool.false_eq_true, ↓reduceIte]
              using hface
        exact False.elim (sideZero_yp_ne_closed _ s hc htag)
      | false =>
        simpa only [Tile.Construction.FrameZero.Probe.repair, hf, Bool.false_eq_true, ↓reduceIte]
            using hface
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hstock, hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    have hf := not_terminalFork_of_yp t s hp hface
    apply Tile.Construction.Family.Family.mem_fibre.mpr
    constructor
    · obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hstock
      exact Tile.Construction.Family.Family.mem_stock.mpr
        ⟨i, congrArg Tile.Construction.FrameZero.Probe.repair hi⟩
    · simpa only [Tile.Construction.FrameZero.Probe.repair, hf, Bool.false_eq_true, ↓reduceIte]
        using hface

/-- Unconditional exact repaired PROBE receiver fibre for every north port. -/
theorem north_fibre (e : Direction 3) (g : NorthPort) :
    Tile.Construction.FrameZero.Probe.stationFamily.fibre e (some (labelSpell (.north g))) =
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.fibre e
        (some (labelSpell (.north g)))).image Tile.Construction.FrameZero.Probe.repair := by
  by_cases he : e = yp
  · subst e
    exact fibre_yp_of_closed_nonreset _
      (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped (.north g)).2
      (north_not_terminal_prefix g)
  · exact fibre_off_yp e _ he

/-- Unconditional exact repaired PROBE receiver fibre for every guide port. -/
theorem guide_fibre (e : Direction 3) (p : Parity) (s : State)
    (g : GuidePort) :
    Tile.Construction.FrameZero.Probe.stationFamily.fibre e (some (labelSpell (.guide p s g))) =
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.fibre e
        (some (labelSpell (.guide p s g)))).image Tile.Construction.FrameZero.Probe.repair := by
  by_cases he : e = yp
  · subst e
    exact fibre_yp_of_closed_nonreset _
      (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped (.guide p s g)).2
      (guide_not_terminal_prefix p s g)
  · exact fibre_off_yp e _ he

end Tile.Construction.FrameZero.ProbeTailRepairFibre



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnFibre
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (oldFork seamLabel outputDir Delete6)

open Tile.Construction.FrameZero.ApexSeamRepair (seamFork seamRepairAll)

open Tile.Construction.Frames.Frozen (label suffix tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

theorem tile_turn (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turn j e) = (t e).map (label j) := by
  change (t ((turn j).symm (turn j e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem turn_opp (j : Fin 4) (e : Direction 3) : turn j e.opposite = (turn j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem mem_installed_iff (F : Tile.Construction.Family.Family String) (x : PhysicalTile 3 String) :
    x ∈ (installed F).stock ↔ ∃ y ∈ F.stock, seamRepairAll y = x := by
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- An installed tile is a surviving v7g tile of the family, or the seam key that replaced an
old fork of the family (as `Tile.Construction.Family.ExemptWorld.mem_installed_family_cases`). -/
theorem mem_installed_cases {F : Tile.Construction.Family.Family String} {x : PhysicalTile 3 String}
    (hx : x ∈ (installed F).stock) :
    (x ∈ F.stock ∧ ¬ Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = seamFork j p ∧ oldFork j p ∈ F.stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_iff F x).1 hx
  by_cases hd : Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

/-- The output face of an old fork carries the framed side-zero reset-terminal label. -/
theorem oldFork_output (j : Fin 4) (p : Bool) :
    oldFork j p (outputDir j) = some (label j (sideZeroLabel p)) := by
  unfold oldFork outputDir
  rw [tile_turn]
  rfl

theorem lastChar_sideZero (p : Bool) : lastChar (sideZeroLabel p) = some '0' := by
  rw [lastChar_append _ (by decide)]
  rfl

/-- The seam label is the frame-`2` image of a side-tagged (not closed) source label. -/
theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    seamLabel s p = label 2 (Tile.Construction.Race.Race55Source.spell (s, .resetTerminal p)) := rfl

theorem lastChar_seamSpell (s : Fin 4) (p : Bool) :
    lastChar (Tile.Construction.Race.Race55Source.spell (s, .resetTerminal p)) ≠ some ']' := by
  change lastChar (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
      ("#side" ++ toString s.val)) ≠ _
  rw [lastChar_append _ (by fin_cases s <;> decide)]
  fin_cases s <;> decide

/-- A seam fork's output face never carries a closed framed label. -/
theorem seamFork_output_ne (j'' : Fin 4) (p : Bool) {j : Fin 4} {ℓ : String} (hℓ : Closed ℓ) :
    seamFork j'' p (outputDir j'') ≠ some (label j ℓ) := by
  rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output, seamLabel_eq]
  intro h
  exact label_ne_of_closed (by decide) hℓ (lastChar_seamSpell _ p) (Option.some.inj h).symm

/-- **The installed tile presents the framed label on the turned face** (a closed label is never
on the replaced output face of an old fork). -/
theorem inst_face (j : Fin 4) (u : PhysicalTile 3 String) (e0 : Direction 3) (ℓ : String)
    (hℓ : Closed ℓ) (hu : u e0 = some ℓ) :
    seamRepairAll (tile j u) (turn j e0) = some (label j ℓ) := by
  by_cases hdel : Delete6 (tile j u)
  · obtain ⟨j'', p, -, hold⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdel
    rw [hold, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
    by_cases hout : turn j e0 = outputDir j''
    · exfalso
      have h1 : tile j u (turn j e0) = some (label j ℓ) := by
        rw [tile_turn, hu]
        rfl
      rw [hout, hold, oldFork_output] at h1
      exact label_ne_of_closed_zero hℓ (lastChar_sideZero p) (Option.some.inj h1).symm
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output _ _ _ hout, ← hold,
        tile_turn, hu]
      rfl
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _ hdel, tile_turn,
      hu]
    rfl

/-- **A framed source tile presents a framed class label only in its own frame.** -/
theorem framed_frame_eq {F0 : Tile.Construction.Family.Family String} {j' : Fin 4}
    {y : PhysicalTile 3 String}
    (hy : y ∈ F0.stock) {Cls : String → Prop} (hCls : ∀ a b, Cls a → Cls (a ++ b))
    (hcls : ClassShaped F0 Cls) {j : Fin 4} {ℓ : String} (hℓ : Shaped ℓ) (hℓc : Cls ℓ)
    {d : Direction 3} (h : tile j' y d = some (label j ℓ)) : j' = j := by
  by_contra hjj
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero] at hml
    have hj : j ≠ 0 := fun h0 => hjj h0.symm
    have hcm : Cls m := by
      rw [hml]
      exact hCls _ _ hℓc
    exact hcls y hy _ m hm hcm j hj ℓ hml
  · by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at hml
      have h1 : lastChar ℓ = some (digit j') := by rw [← hml, lastChar_label hj']
      exact hℓ.ne_digit hj' h1
    · have h1 : some (digit j') = some (digit j) := by
        rw [← lastChar_label hj', ← lastChar_label hj, hml]
      exact hjj (digit_injective hj' hj (Option.some.inj h1))

/-- **Receivers in a frozen-frame family at a framed closed class label come from the same frame
and the frame-zero face.** -/
theorem framed_recv {F0 : Tile.Construction.Family.Family String} {j' : Fin 4}
    {y : PhysicalTile 3 String}
    (hy : y ∈ F0.stock) {Cls : String → Prop} (hCls : ∀ a b, Cls a → Cls (a ++ b))
    (hcls : ClassShaped F0 Cls) {j : Fin 4} {ℓ : String} (hℓ : Closed ℓ) (hℓc : Cls ℓ)
    {d0 : Direction 3} (h : tile j' y (turn j d0) = some (label j ℓ)) :
    j' = j ∧ y d0 = some ℓ := by
  have hjj := framed_frame_eq hy hCls hcls (Or.inl hℓ) hℓc h
  subst hjj
  refine ⟨rfl, ?_⟩
  rw [tile_turn] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  rw [hm, Tile.Construction.Frames.Frozen.label_injective j' hml]

/-- **The installed fibre of a frozen-frame family at a framed closed class label.**  In the
frame of the label it is the installation image of the frame-zero fibre; in every other frame it
is empty.  `hk` identifies the v7g family `F` as the frame-`j'` image of the frame-zero family
`F0`; `hcls` says the class labels of `F0` are unframed; `hside` that the side-zero
reset-terminal tag of the old forks is in the class (it is read on the output face of a seam
fork of another frame). -/
theorem recv_frame (F0 F : Tile.Construction.Family.Family String) (j' : Fin 4)
    (hk : F.stock = F0.stock.image (tile j'))
    (Cls : String → Prop) (hCls : ∀ a b, Cls a → Cls (a ++ b)) (hcls : ClassShaped F0 Cls)
    (hside : ∀ p, Cls (sideZeroLabel p))
    (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hℓc : Cls ℓ) (d0 : Direction 3) :
    Recv F (turn j d0) (label j ℓ) =
      if j' = j then (F0.fibre d0 (some ℓ)).image (fun y => seamRepairAll (tile j y)) else ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxs, hxd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
    rcases mem_installed_cases hxs with ⟨hold, hnd⟩ | ⟨j'', p, -, rfl, hold⟩
    · rw [hk] at hold
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hold
      obtain ⟨rfl, hyd⟩ := framed_recv hy hCls hcls hℓ hℓc hxd
      rw [if_pos rfl]
      refine Finset.mem_image.mpr ⟨y, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy, hyd⟩, ?_⟩
      exact Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _ hnd
    · rw [hk] at hold
      obtain ⟨y0, hy0, hy0e⟩ := Finset.mem_image.mp hold
      -- the old fork of frame `j''` is the frame-`j'` image of `y0`: so `j' = j''`
      have hfr : j' = j'' := by
        have hout : tile j' y0 (turn j'' Tile.Construction.Race.Race55Source.yp) =
            some (label j'' (sideZeroLabel p)) := by
          rw [hy0e]
          exact oldFork_output j'' p
        exact framed_frame_eq hy0 hCls hcls (Or.inr (lastChar_sideZero p)) (hside p) hout
      subst hfr
      by_cases hout : turn j d0 = outputDir j'
      · rw [hout] at hxd
        exact absurd hxd (seamFork_output_ne j' p hℓ)
      · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output _ _ _ hout, ← hy0e]
          at hxd
        obtain ⟨rfl, hyd⟩ := framed_recv hy0 hCls hcls hℓ hℓc hxd
        rw [if_pos rfl]
        refine Finset.mem_image.mpr ⟨y0, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy0, hyd⟩,
            ?_⟩
        rw [hy0e, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
  · intro hx
    by_cases hjj : j' = j
    · subst hjj
      rw [if_pos rfl] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy, hyd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
      refine Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, inst_face j' y d0 ℓ hℓ hyd⟩
      refine (mem_installed_iff F _).mpr ⟨tile j' y, ?_, rfl⟩
      rw [hk]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · rw [if_neg hjj] at hx
      exact absurd hx (Finset.notMem_empty _)

/-- **Every label of the structural Q6E source is unframed** (closed or side-zero tagged,
`Tile.Construction.Prefix.EvenSourceLabels.base_closed`). -/
theorem classShaped_q6e (Cls : String → Prop) :
    ClassShaped Tile.Construction.Prefix.Lo3PrefixEven.sourceBase Cls :=
  fun y hy d m hm _ =>
      unframed_of_closed_or_side (Tile.Construction.Prefix.EvenSourceLabels.base_closed y hy d m hm)

/-- Every RACE55 source label is side-tagged. -/
theorem race55_label (y : PhysicalTile 3 String) (hy : y ∈
    Tile.Construction.Race.Race55Source.stringFamily.stock)
    (d : Direction 3) (m : String) (hm : y d = some m) :
    ∃ (a : String) (j : Fin 4), m = a ++ ("#side" ++ toString j.val) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
  change (Tile.Construction.Race.Race55Source.typedTile i d).map
      Tile.Construction.Race.Race55Source.spell = some m at hm
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact ⟨_, g.1, rfl⟩

/-- **Every label of the RACE55 source is side-tagged, hence unframed.** -/
theorem classShaped_race55 (Cls : String → Prop) :
    ClassShaped Tile.Construction.Race.Race55Source.stringFamily Cls := by
  intro y hy d m hm _
  obtain ⟨a, j, rfl⟩ := race55_label y hy d m hm
  exact unframed_side a j

/-- **The RACE55 source never carries a closed label**: its frame-zero fibre at a closed label
is empty (so is its installed fibre at a framed closed label, by `recv_frame`). -/
theorem race55_fibre_empty (d : Direction 3) (ℓ : String) (hℓ : Closed ℓ) :
    Tile.Construction.Race.Race55Source.stringFamily.fibre d (some ℓ) = ∅ := by
  ext x
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.notMem_empty, iff_false]
  rintro ⟨hx, hd⟩
  obtain ⟨a, j, rfl⟩ := race55_label x hx d ℓ hd
  exact side_not_closed a j hℓ

end Tile.Construction.FrameZero.ProbeTailOwnFibre



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnClass
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre (sideZeroLabel)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem p5Cls_append (a b : String) (h : P5Cls a) : P5Cls (a ++ b) := h.append b

/-- **The side-zero reset-terminal tag of the old forks is in the class.** -/
theorem sideZero_headIn (p : Bool) : P5Cls (sideZeroLabel p) :=
  (resetTerminal_headIn p).append _

end Tile.Construction.FrameZero.ProbeTailOwnClass



end

-- source: Tile.Construction.Probe.TailProbeUnion
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailProbeUnion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Probe.TailRouteProbeDecoder (D rface rcv)

open Tile.Construction.Probe.TailProbeUnionGrammar

/-- A reset-start handoff is outside the station receiver decoder's domain. -/
theorem decoded_resetStart_false (d : Direction 3) (p : Bool) (k : ResetKey)
    (v : PhysicalTile 3 Label) (h : D d (.resetStart p k) = some v) : False := by
  simp [D, rcv] at h

/-- The station's head-level LO receiver is below its producer, not above it. -/
theorem decoded_lo3_zp_false (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (v : PhysicalTile 3 Label) (h : D zp (.north (.lo p s 3)) = some v) : False := by
  simp [D, rface, zp, zm] at h

/-- A reset launch is exposed only on `zp`, including arbitrary serial indices. -/
theorem reset_launch_zp (r : Tile.Construction.Prefix.ProbeResetLN.Role) (e : Direction 3)
    (p : Bool)
    (h : Tile.Construction.Prefix.ProbeResetLN.typedFaces r e = some (.launch p)) : e = zp := by
  cases r with
  | serial q ph i =>
      change Tile.Construction.Prefix.ProbeResetLN.serialTile q ph i e = some (.launch p) at h
      rw [Tile.Construction.Probe.TailRouteReset.serial_eq] at h
      change (if e = Tile.Construction.Probe.TailRouteReset.outFace ph i then
        some (Tile.Construction.Probe.TailRouteReset.outPort q ph i)
        else if e = Tile.Construction.Probe.TailRouteReset.inFace ph i then
          some (Tile.Construction.Probe.TailRouteReset.inPort q ph i) else none) =
              some (.launch p) at h
      by_cases ho : e = Tile.Construction.Probe.TailRouteReset.outFace ph i
      · rw [if_pos ho] at h
        have hp := Option.some.inj h
        change (if i.val + 1 < (Tile.Construction.Prefix.ProbeResetLN.points ph).length then
          Tile.Construction.Prefix.ProbeResetLN.Port.edge q ph i.val
          else Tile.Construction.Prefix.ProbeResetLN.finalPort q ph) = .launch p at hp
        by_cases hn : i.val + 1 < (Tile.Construction.Prefix.ProbeResetLN.points ph).length
        · rw [if_pos hn] at hp
          cases hp
        · rw [if_neg hn] at hp
          have hph : ph = .head := by
            cases ph <;> simp only [Tile.Construction.Prefix.ProbeResetLN.finalPort] at hp
            all_goals first | rfl | cases hp
          subst hph
          simpa only [Tile.Construction.Probe.TailRouteReset.outFace, dif_neg hn,
            Tile.Construction.Prefix.ProbeResetLN.finalDirection] using ho
      · rw [if_neg ho] at h
        by_cases hi : e = Tile.Construction.Probe.TailRouteReset.inFace ph i
        · rw [if_pos hi] at h
          have hp := Option.some.inj h
          change (if i.val = 0 then Tile.Construction.Prefix.ProbeResetLN.firstPort q ph
            else Tile.Construction.Prefix.ProbeResetLN.Port.edge q ph (i.val - 1)) = .launch p at hp
          by_cases hz : i.val = 0
          · rw [if_pos hz] at hp
            cases ph <;> simp only [Tile.Construction.Prefix.ProbeResetLN.firstPort]
                            at hp <;> cases hp
          · rw [if_neg hz] at hp
            cases hp
        · rw [if_neg hi] at h
          cases h
  | fork q first =>
      simp only [Tile.Construction.Prefix.ProbeResetLN.typedFaces,
          Tile.Construction.Prefix.ProbeResetLN.forkTile] at h
      split_ifs at h <;> cases h
  | guard => cases h

/-- No complete reset-family tile answers a successful typed station query.
The retained physical reset is a subfamily, so this also excludes every
retained reset receiver without inspecting its keep predicate. -/
theorem reset_no_decoded_face (d : Direction 3) (l : Label) (v : PhysicalTile 3 Label)
    (hdec : D d l = some v) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Prefix.ProbeResetLN.family.stock)
    (hface : x d = some (labelSpell l)) : False := by
  obtain ⟨r, hr⟩ := (Tile.Construction.Prefix.ProbeResetLN.mem_stock_iff x).mp hx
  subst hr
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some (labelSpell l) at hface
  obtain ⟨g, hg, hspell⟩ := Option.map_eq_some_iff.mp hface
  rcases spell_eq_probe_cases g l hspell with
    ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩
  · exact decoded_resetStart_false d p .continueKey v hdec
  · exact decoded_resetStart_false d p .terminalKey v hdec
  · have hd := reset_launch_zp r d p hg
    subst hd
    exact decoded_lo3_zp_false (!p) .head v hdec

/-- The same exact receiver reduction holds in the actual structural Q6E
source, whose seal launch has odd parity. -/
theorem q6e_fibre_eq_station (d : Direction 3) (l : Label) (v : PhysicalTile 3 Label)
    (hdec : D d l = some v) :
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre d (some (labelSpell l)) =
      Tile.Construction.FrameZero.Probe.stationFamily.fibre d (some (labelSpell l)) := by
  ext x
  constructor
  · intro hx
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp hx).2
    rcases Tile.Construction.FrameZero.ProbeTailOwnBase.q6e_fibre_mem d (labelSpell l)
        (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l) x hx with
            hs | hr | ⟨_, hd, hl⟩
    · exact Tile.Construction.Family.Family.mem_fibre.mpr ⟨hs, hface⟩
    · exact False.elim (reset_no_decoded_face d l v hdec x
        (Tile.Construction.FrameZero.Probe.reset_stock_subset hr) hface)
    · have hlabel : l = .north (.lo true .head 3) :=
        Tile.Construction.Prefix.ProbeTailSpellReflect.labelSpell_injective hl
      subst hlabel
      subst hd
      exact False.elim (decoded_lo3_zp_false true .head v hdec)
  · intro hx
    obtain ⟨hs, hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
    refine Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, hface⟩
    exact (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock x).mpr
        (Or.inr (Or.inr (Or.inl hs)))

end Tile.Construction.Probe.TailProbeUnion



end

-- source: Tile.Construction.FrameZero.ProbeTailProbeMappedFibre
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailProbeMappedFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.FrameZero.ProbeTailRouteProbeChain (TS Recv)

open Tile.Construction.FrameZero.ProbeTailProbeMappedCore

/-- A decoded typed receiver becomes the complete repaired station fibre. -/
theorem station_decoded_fibre (d : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label) (hR : Recv v d l) (hv : v ∈ TS) :
    Tile.Construction.FrameZero.Probe.stationFamily.fibre d (some (labelSpell l)) =
        {mapTile v} := by
  have hraw := Tile.Construction.Prefix.ProbeTailFrameZeroProbe.probe_string_singleton d l v
    (typed_fibre_of_recv d l v hR hv)
  cases l with
  | north g =>
    rw [Tile.Construction.FrameZero.ProbeTailRepairFibre.north_fibre, hraw, Finset.image_singleton]
    rfl
  | guide p s g =>
    rw [Tile.Construction.FrameZero.ProbeTailRepairFibre.guide_fibre, hraw, Finset.image_singleton]
    rfl
  | resetStart p k =>
    exact False.elim (Tile.Construction.Probe.TailProbeUnion.decoded_resetStart_false d p k v
      (decoded_of_recv v d _ hR))

/-- The existing route receiver facts determine the exact actual Z10B source fibre. -/
theorem base_decoded_fibre (d : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label) (hR : Recv v d l) (hv : v ∈ TS) :
    Z10BStructural.base.fibre d (some (labelSpell l)) = {mapTile v} := by
  rw [Tile.Construction.Probe.TailProbeUnion.base_fibre_eq_station d l v (decoded_of_recv v d l hR)]
  exact station_decoded_fibre d l v hR hv

/-- The same receiver translation holds for the actual Q6E source stock. -/
theorem q6e_decoded_fibre (d : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label) (hR : Recv v d l) (hv : v ∈ TS) :
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre d (some (labelSpell l)) =
        {mapTile v} := by
  rw [Tile.Construction.Probe.TailProbeUnion.q6e_fibre_eq_station d l v (decoded_of_recv v d l hR)]
  exact station_decoded_fibre d l v hR hv

end Tile.Construction.FrameZero.ProbeTailProbeMappedFibre



end

-- source: Tile.Construction.Chain.Data
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline InReg region_of_covers ClipApart)

theorem headE_X : headE .X = (-1, 18, -13, pLu .even pInitial) := by decide +kernel

end Tile.Construction.Chain.Chain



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

theorem old_face_mem (t : PhysicalTile 3 String) (ht : t ∈ oldStock)
    (e : Direction 3) (g : String) (hg : t e = some g) : g ∈ oldStrings := by
  rw [oldStrings]
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
  simp [hg]

theorem old_length_le (g : String) (hg : g ∈ oldStrings) : g.length ≤ M := by
  rw [M]
  apply Finset.le_sup (f := id)
  rw [oldLengths]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

theorem freshBase_length (a : Fields) : M+1 ≤ (freshBase a).length := by
  simp only [freshBase,bangs,String.length_append,String.length_ofList,List.length_replicate]
  omega

theorem freshRendered_length (a : Fields) (j : Fin 4) :
    M+1 ≤ (freshRendered a j).length := by
  have h := freshBase_length a
  unfold freshRendered Tile.Construction.Family.F0DelayTagged.render
  split_ifs <;> simp only [String.length_append] <;> omega

/-- Freshness holds against every face label after all old renderers. -/
theorem freshRendered_ne_old (a : Fields) (j : Fin 4) (g : String)
    (hg : g ∈ oldStrings) : freshRendered a j ≠ g := by
  intro he
  have hnew := freshRendered_length a j
  have hold := old_length_le g hg
  rw [he] at hnew
  omega

theorem freshRendered_ne_old_face (a : Fields) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ oldStock) (e : Direction 3)
    (g : String) (hg : t e = some g) : freshRendered a j ≠ g :=
  freshRendered_ne_old a j g (old_face_mem t ht e g hg)

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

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

theorem not_cover_of_three {α : Type} (t : PhysicalTile 3 α)
    (h3 : ThreePorts t) : ¬ PortCover t := by
  rintro ⟨u,v,h⟩
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h3
  rcases h a ha with hau | hav <;>
    rcases h b hb with hbu | hbv <;>
    rcases h c hc with hcu | hcv <;> simp_all

theorem map_ne_none {α β : Type} (f : α → β) (o : Option α) :
    o.map f ≠ none ↔ o ≠ none := by cases o <;> simp

theorem cover_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : PortCover t) :
    PortCover (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨π a,π b,?_⟩
  intro d hd
  rcases h (π.symm d) ((map_ne_none f _).mp hd) with ha | hb
  · exact Or.inl (by simpa using congrArg π ha)
  · exact Or.inr (by simpa using congrArg π hb)

theorem three_lift {α β : Type} (f : α → β) (t : PhysicalTile 3 α)
    (h : ThreePorts t) : ThreePorts (GlueLift.liftTile f t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  exact ⟨a,b,c,hab,hac,hbc,(map_ne_none f _).mpr ha,
    (map_ne_none f _).mpr hb,(map_ne_none f _).mpr hc⟩

theorem three_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : ThreePorts t) :
    ThreePorts (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  refine ⟨π a,π b,π c,fun h => hab (π.injective h),
    fun h => hac (π.injective h),fun h => hbc (π.injective h),?_,?_,?_⟩
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using ha
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hb
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hc

/-- The three source fork ports are distinct for every symbolic parity. -/
theorem nativeFork_three (p : Bool) : ThreePorts (Tile.Construction.Race.Race55Source.nativeTile
    (.fork p)) := by
  refine ⟨Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Tile.Construction.Race.Race55Source.nativeTile,
      Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp]

theorem sideZeroFork_three (t : PhysicalTile 3 String) (h : ThreePorts t) :
    ThreePorts (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  have hs (d : Direction 3) : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d ≠ none ↔
      t d ≠ none := by
    by_cases hd : d = yp <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,hd,
        map_ne_none]
  exact ⟨a,b,c,hab,hac,hbc,(hs a).mpr ha,(hs b).mpr hb,(hs c).mpr hc⟩

/-- All actual P5-deleted fork functions retain three ports after framing. -/
theorem oldFork_three (j : Fin 4) (p : Bool) :
    ThreePorts (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) := by
  apply three_image
  apply sideZeroFork_three
  apply three_lift
  exact nativeFork_three p

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

theorem boundary_tail (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.route μ p k .tailFork) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Probe.TailOwnPlatform
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailOwnPlatform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zp)

open Tile.Construction.FrameZero.ApexSeamRepair (seamRepairAll)

open Tile.Construction.Frames.Frozen (label tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnBase

theorem mem_incoming {U : System 3 String} (hU : OnPlatform U) (x u : PhysicalTile 3 String)
    (e : Direction 3) :
    x ∈ incomingTiles U u e ↔
      x ∈ InstInv.stock ∧ x e.opposite = u e ∧ (u e).isSome := by
  rw [mem_incomingTiles, hU.bond, hU.tileSet]

theorem mem_incoming_iff {U : System 3 String} (hU : OnPlatform U) (u : PhysicalTile 3 String)
    (e : Direction 3) (m : String)
    (hu : u e = some m) (x : PhysicalTile 3 String) :
    x ∈ incomingTiles U u e ↔ ∃ k, x ∈ Recv (Inv.family k) e.opposite m := by
  rw [mem_incoming hU, hu, Tile.Construction.Family.Inventory.mem_stock]
  simp only [Tile.Construction.Family.Family.mem_fibre, Option.isSome_some, and_true]
  constructor
  · rintro ⟨⟨k, hk⟩, hx⟩
    exact ⟨k, hk, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨⟨k, hk⟩, hx⟩

theorem recv_eq_empty {k : Inv.Fam} {m : String} (h : Absent k m) (d : Direction 3) :
    Recv (Inv.family k) d m = ∅ := by
  ext x
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.notMem_empty, iff_false]
  rintro ⟨hx, hd⟩
  exact h x hx d hd

/-- **The simulator fibre is carried by the owner families** once every other family is absent
from the label. -/
theorem mem_incoming_owner {U : System 3 String} (hU : OnPlatform U) (u : PhysicalTile 3 String)
    (e : Direction 3) (m : String)
    (hu : u e = some m) (hfree : ∀ k, ¬ Owner k → Absent k m) (x : PhysicalTile 3 String) :
    x ∈ incomingTiles U u e ↔
      ∃ k, Owner k ∧ x ∈ Recv (Inv.family k) e.opposite m := by
  rw [mem_incoming_iff hU u e m hu]
  constructor
  · rintro ⟨k, hk⟩
    by_cases ho : Owner k
    · exact ⟨k, ho, hk⟩
    · have hk' := Tile.Construction.Family.Family.mem_fibre.mp hk
      exact absurd hk'.2 (hfree k ho x hk'.1 _)
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩

theorem q6e_stock (j' : Fin 4) :
    (Inv.family (.q6e j')).stock = Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock.image
        (tile j') := by
  change
      (Tile.Construction.Frames.Frozen.family j'
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase).stock = _
  exact Tile.Construction.Frames.Frozen.stock_family _ _

theorem race55_stock (j' : Fin 4) :
    (Inv.family (.race55 j')).stock = Tile.Construction.Race.Race55Source.stringFamily.stock.image
        (tile j') := by
  change (if j'.val = 0 then Tile.Construction.Race.Race55Source.stringFamily
    else Tile.Construction.Frames.Frozen.family j'
            Tile.Construction.Race.Race55Source.stringFamily).stock = _
  by_cases h : j'.val = 0
  · have h0 : j' = 0 := Fin.ext h
    subst h0
    rw [if_pos (show ((0 : Fin 4)).val = 0 from rfl)]
    ext t
    simp only [Finset.mem_image, Tile.Construction.Frames.Frozen.tile_zero]
    constructor
    · intro ht
      exact ⟨t, ht, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  · rw [if_neg h]
    exact Tile.Construction.Frames.Frozen.stock_family _ _

/-- **The installed structural Q6E fibre** at a framed closed class label. -/
theorem recv_q6e (j' j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ) (d0 : Direction 3) :
    Recv (Inv.family (.q6e j')) (turn j d0) (label j ℓ) =
      if j' = j then (Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre d0 (some ℓ)).image
                      (inst j)
      else ∅ :=
  recv_frame _ _ j' (q6e_stock j') P5Cls p5Cls_append (classShaped_q6e P5Cls) sideZero_headIn
    j ℓ hℓ hc d0

/-- **The installed RACE55 fibre** at a framed closed class label is empty. -/
theorem recv_race55 (j' j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (d0 : Direction 3) :
    Recv (Inv.family (.race55 j')) (turn j d0) (label j ℓ) = ∅ := by
  rw [recv_frame _ _ j' (race55_stock j') P5Cls p5Cls_append (classShaped_race55 P5Cls)
    sideZero_headIn j ℓ hℓ hc d0, race55_fibre_empty d0 ℓ hℓ, Finset.image_empty]
  split_ifs <;> rfl

/-- **The platform receivers of an exposed closed class label are the installation image of the
frame-zero receivers in the Z10B and structural Q6E sources.** -/
theorem platform_fibre {U : System 3 String} (hU : OnPlatform U) (j : Fin 4)
    (u : PhysicalTile 3 String) (e0 : Direction 3) (ℓ : String)
    (hu : u e0 = some ℓ) (hℓ : Closed ℓ) (hc : P5Cls ℓ)
    (hfree : ∀ k, ¬ Owner k → Absent k (label j ℓ))
    (hf : ∀ j', Absent (.f j') (label j ℓ)) :
    incomingTiles U (inst j u) (turn j e0) =
      (Tile.Construction.FrameZero.Z10BStructural.base.fibre e0.opposite (some ℓ) ∪
        Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre e0.opposite (some ℓ)).image
            (inst j) := by
  ext x
  rw [mem_incoming_owner hU _ _ _ (inst_face j u e0 ℓ hℓ hu) hfree, ← turn_opp]
  constructor
  · rintro ⟨k, hk, hx⟩
    cases k with
    | z10b j' =>
      rw [recv_z10b j' j ℓ hℓ hc] at hx
      split_ifs at hx with hjj
      · subst hjj
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨y, Finset.mem_union_left _ hy, rfl⟩
      · exact absurd hx (Finset.notMem_empty _)
    | q6e j' =>
      rw [recv_q6e j' j ℓ hℓ hc] at hx
      split_ifs at hx with hjj
      · subst hjj
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨y, Finset.mem_union_right _ hy, rfl⟩
      · exact absurd hx (Finset.notMem_empty _)
    | race55 j' =>
      rw [recv_race55 j' j ℓ hℓ hc] at hx
      exact absurd hx (Finset.notMem_empty _)
    | f j' =>
      rw [recv_eq_empty (hf j')] at hx
      exact absurd hx (Finset.notMem_empty _)
    | _ => exact (hk : False).elim
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hy with hy | hy
    · refine ⟨.z10b j, trivial, ?_⟩
      rw [recv_z10b j j ℓ hℓ hc, if_pos rfl]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · refine ⟨.q6e j, trivial, ?_⟩
      rw [recv_q6e j j ℓ hℓ hc, if_pos rfl]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩

end Tile.Construction.Probe.TailOwnPlatform



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

/-- PROBE's north LO source names begin with P, including both parities. -/
theorem probe_north_head (port : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    Head (Tile.Construction.Prefix.ProbeReader.northPortSpell port) := by
  cases port with
  | lo p s n =>
    obtain ⟨r, hr⟩ := Tile.Construction.Prefix.PrefixeTypedProbe.probe_name_stem s
    dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
      Tile.Construction.Prefix.ProbeReader.northBase,
          Tile.Construction.Prefix.ProbeReader.stateSpell,
      Tile.Construction.Prefix.ProbeReader.paritySpell]
    cases p <;> simp only [hr, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend] <;> ((
                                                          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                             ← String.append_assoc, String.reduceAppend]
                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The complete PROBE typed spelling grammar. -/
theorem probe_label_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Head (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north port => exact probe_north_head port
  | guide a b port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
      Tile.Construction.Prefix.ProbeReader.guidePortSpell] <;> ((
                                                                   (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                      ← String.append_assoc, String.reduceAppend]
                                                                                    repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart p key =>
    cases p <;> cases key <;>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
          Tile.Construction.Prefix.ProbeReader.paritySpell,
        Tile.Construction.Prefix.ProbeReader.resetKeySpell] <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend] <;> ((
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append)))))))

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- The exact physical renderer preserves the selected query prefix. -/
theorem foreign_query_rendered (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render (g,j)) := by
  have h : QueryStem g := by
    rcases hg with ⟨k,_,rfl⟩ | ⟨s,_,rfl⟩ | ⟨k,_,rfl⟩ |
      ⟨ph,bit,first,final,n,rfl⟩ | rfl
    · exact live_reset_query μ p k
    · exact dormant_reset_query μ p s
    · exact tail_query μ p k
    · exact excursion_query μ p ph bit first final n
    · exact gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Native.RotatedRef
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.RotatedRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

noncomputable section

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

/-- Positive bond under all-positive strengths: equal, non-blank faces. -/
theorem pos_bond_iff {L : Type} [DecidableEq L] (G : GluePhysics L)
    (hG : ∀ l, 0 < G.strength l) (a b : GluePort L) :
    0 < G.bond a b ↔ a = b ∧ b.isSome := by
  rw [GluePhysics.bond_pos_iff]
  constructor
  · rintro ⟨l, rfl, rfl, -⟩
    simp
  · rintro ⟨rfl, h⟩
    obtain ⟨l, rfl⟩ := Option.isSome_iff_exists.mp h
    exact ⟨l, rfl, rfl, hG l⟩

end Generic

section Native

open Tile.Construction.Native.KeyParams (frameTile)

open Tile.Construction.Native.QT (rhoPow)

end Native

end

end Tile.Construction.Native.RotatedRef



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Probe.Lu
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Lu

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

noncomputable section

/-- Exact source occurrence, uniform in all semantic countdown states. -/
theorem stationTile_luIndex (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.Prefix.ProbeFamily.stationTile (luIndex p s b) =
      Tile.Construction.Prefix.ProbeReader.rawTile p s b .lu := by
  rfl

/-- The ordinary LU cannot trigger the source terminal-fork repair:
    its xm face is blank. -/
theorem sourceLu_terminal_false (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.Prefix.InventoryRepair.terminalFork (sourceLu p s b) = false := by
  rfl

/-- The actual source repair fixes this constructor. -/
theorem sourceLu_repair (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.FrameZero.Probe.repair (sourceLu p s b) = sourceLu p s b := by
  simp only [Tile.Construction.FrameZero.Probe.repair, sourceLu_terminal_false,
    Bool.false_eq_true, ite_false]

/-- The physical lower port is retained exactly, including its source name. -/
theorem sourceLu_zm (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    sourceLu p s b zm = some
      (Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo p s 3))) := by
  rfl

/-- Vertical direction is fixed by each of the four physical frames.
    This checks frame geometry only, not states or stock. -/
theorem framed_sourceLu_zm (frame : Fin 4) (p : Bool)
    (s : Tile.Construction.Prefix.ProbeState.State) (b : Bool) :
    Tile.Construction.Frames.Frozen.tile frame (sourceLu p s b) zm = some
      (Tile.Construction.Frames.Frozen.label frame
        (Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo p s 3)))) := by
  fin_cases frame <;> rfl

end

end Tile.Construction.Probe.Lu



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem key_live (a : Params) : (key a).live = true := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  simp only [hk,DKey.live]

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainTyped
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

theorem ioT_in (a : Direction 3) (wa : W) (outs : List (Direction 3 × W)) :
    ioT a wa outs a = some wa := by simp [ioT]

theorem ioOut_mem : ∀ (outs : List (Direction 3 × W)) (e : Direction 3) (w : W),
    ioOut outs e = some w → (e, w) ∈ outs
  | [], _, _, h => by simp [ioOut] at h
  | (o, v) :: rest, e, w, h => by
      unfold ioOut at h
      split_ifs at h with he
      · cases h; subst he; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ioOut_mem rest e w h)

/-- A labelled face of a one-input tile is its input or one of its outputs. -/
theorem ioT_cases (a : Direction 3) (wa : W) (outs : List (Direction 3 × W)) (e : Direction 3)
    (w : W) (h : ioT a wa outs e = some w) : (e = a ∧ w = wa) ∨ (e, w) ∈ outs := by
  unfold ioT at h
  split_ifs at h with he
  · cases h; exact Or.inl ⟨he, rfl⟩
  · exact Or.inr (ioOut_mem outs e w h)

theorem spellW_retW (p : Tile.Construction.Prefix.Return.Port) : spellW (retW p) =
    Tile.Construction.Prefix.Return.spell p := by
  cases p <;> rfl

theorem spellW_sealW (p : Tile.Construction.Prefix.SealLN.Port) :
    spellW (sealW p) = Tile.Construction.Prefix.SealLN.spell p := by
  cases p <;> rfl

theorem spell_firstW (p : ResetPhase) :
    spellW (firstW p) = Tile.Construction.Prefix.WorkingReset.firstLabel p := by cases p <;> rfl

theorem spell_finalW (p : ResetPhase) :
    spellW (finalW p) = Tile.Construction.Prefix.WorkingReset.finalLabel p := by cases p <;> rfl

theorem spell_rEdge (p : ResetPhase) (k : ℕ) :
    spellW (.rEdge p k) = Tile.Construction.Prefix.WorkingReset.edge p k := rfl

/-- The reset serial tile. -/
theorem reset_faces_eq (p : ResetPhase) (i : Fin (points p).length) :
    Tile.Construction.Prefix.WorkingReset.resetTile p i = spellTile (TW (.inl (.inl ⟨p, i⟩))) := by
  funext d
  simp only [Tile.Construction.Prefix.WorkingReset.resetTile, spellTile, TW, inF, inW, outs, ioT,
      ioOut,
    rInF, rInW, rOutF, rOutW, rPrev]
  by_cases h : i.val + 1 < (points p).length
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spell_firstW, spell_rEdge]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spell_firstW, spell_finalW, spell_rEdge]

/-- The reset forks. -/
theorem fork_faces_eq (b : Bool) :
    Tile.Construction.Prefix.WorkingReset.resetFork b = spellTile (TW (.inl (.inr b))) := by
  funext d
  cases b <;>
    simp only [Tile.Construction.Prefix.WorkingReset.resetFork, spellTile, TW, inF, inW, outs, ioT,
        ioOut,
      Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all <;> rfl

/-- The typed return tiles agree with their symbolic input/output normal forms. -/
theorem ret_tile2_eq (a b : Direction 3) (wa wb : Tile.Construction.Prefix.Return.Port)
    (hab : a ≠ b) (e : Direction 3) :
    (Tile.Construction.Prefix.Return.tile2 a wa b wb e).map retW =
      ioT a (retW wa) [(b, retW wb)] e := by
  simp only [Tile.Construction.Prefix.Return.tile2, ioT, ioOut]
  split_ifs <;> simp_all

theorem ret_terminal_low (i : Fin 36) (e : Direction 3) (hi : i.val < 22) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ 5 ≤ i.val := by omega
  rcases hcases with h | h | h | h | h | h
  · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi1 : i = ⟨1, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi2 : i = ⟨2, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi3 : i = ⟨3, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi4 : i = ⟨4, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h35 : i.val ≠ 35 := by omega
    have h23 : ¬ 23 ≤ i.val := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : i.val ≤ 21 := by omega
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h35,
      h23, hle4, hle3, hle21, hi, h] using
      (ret_tile2_eq yp ym (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)

theorem ret_terminal_high (i : Fin 36) (e : Direction 3) (hi : 22 ≤ i.val) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 22 ∨ (23 ≤ i.val ∧ i.val < 34) ∨
      i.val = 34 ∨ i.val = 35 := by
    have := i.isLt
    omega
  rcases hcases with h | h | h | h
  · have hi22 : i = ⟨22, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h34 : i.val ≠ 34 := by omega
    have h35 : i.val ≠ 35 := by omega
    have hlt22 : ¬ i.val < 22 := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : ¬ i.val ≤ 21 := by omega
    have hle33 : i.val ≤ 33 := by omega
    have h23 : 23 ≤ i.val := h.1
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h34, h35,
      hlt22, hle4, hle3, hle21, hle33, h23] using
      (ret_tile2_eq zp zm (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)
  · have hi34 : i = ⟨34, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi35 : i = ⟨35, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel

theorem ret_typed_eq : ∀ (r : Tile.Construction.Prefix.Return.Role) (e : Direction 3),
    (Tile.Construction.Prefix.Return.typedFaces r e).map retW =
        ioT (retInF r) (retInW r) (retOuts r) e := by
  intro r e
  cases r with
  | entrance i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.entranceTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | middle i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.middleTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | terminal i =>
      by_cases hi : i.val < 22
      · exact ret_terminal_low i e hi
      · exact ret_terminal_high i e (by omega)
  | fork =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.forkTile,
        retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [retW]

theorem seal_io_swap (a b : Direction 3) (wa wb : W)
    (hab : a ≠ b) (e : Direction 3) :
    (if e = b then some wb else if e = a then some wa else none) =
      ioT a wa [(b, wb)] e := by
  by_cases ha : e = a
  · subst e
    simp [ioT, ioOut, hab]
  · by_cases hb : e = b
    · subst e
      simp [ioT, ioOut, Ne.symm hab]
    · simp [ioT, ioOut, ha, hb]

theorem seal_serial_typed_eq (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length) (e : Direction 3) :
    (Tile.Construction.Prefix.SealLN.serialTile p i e).map sealW =
      ioT (sInF p i) (sInW p i) [(sOutF p i, sOutW p i)] e := by
  have hne : sInF p i ≠ sOutF p i := by
    simpa only [sInF, sOutF, sPrev] using
      Tile.Construction.Prefix.ProbeTailSealGeometryDirections.input_ne_output p i
  have hnormal :
      (Tile.Construction.Prefix.SealLN.serialTile p i e).map sealW =
        (if e = sOutF p i then some (sOutW p i)
         else if e = sInF p i then some (sInW p i) else none) := by
    by_cases hnext : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
    · simp only [Tile.Construction.Prefix.SealLN.serialTile, hnext, dif_pos,
        sOutF, sOutW, sInF, sInW, sPrev]
      split_ifs <;> rfl
    · simp only [Tile.Construction.Prefix.SealLN.serialTile, hnext, dif_neg,
        sOutF, sOutW, sInF, sInW, sPrev]
      split_ifs <;> rfl
  rw [hnormal]
  exact seal_io_swap _ _ _ _ hne e

/-- The retained seal tiles agree with their symbolic input/output normal forms. -/
theorem seal_typed_eq : ∀ (r : Tile.Construction.Prefix.SealLN.Role) (e : Direction 3),
    (Tile.Construction.Prefix.SealLN.typedFaces r e).map sealW =
        ioT (sealInF r) (sealInW r) (sealOuts r) e := by
  intro r e
  cases r with
  | cap i =>
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
        subst i
        revert e
        decide +kernel
      · simpa only [Tile.Construction.Prefix.SealLN.typedFaces,
          Tile.Construction.Prefix.SealLN.capTile,
          sealInF, sealInW, sealOuts, hi, false_and, ↓reduceIte] using
          seal_serial_typed_eq .cap (Tile.Construction.Prefix.SealLN.capIndex i) e
  | west i =>
      exact seal_serial_typed_eq .west i e
  | head i =>
      exact seal_serial_typed_eq .head i e
  | fork =>
      revert e
      decide +kernel

/-- **Every CHAIN source tile is the spelling of its typed tile.** -/
theorem faces_eq (r : Role) : Tile.Construction.Passes.Lift.ChainStock.faces r =
    spellTile (TW r) := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · exact reset_faces_eq p i
  · exact fork_faces_eq b
  · funext e
    show (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = _
    simp only [spellTile, TW, inF, inW, outs, ← ret_typed_eq, Option.map_map]
    congr 1
    funext p
    exact (spellW_retW p).symm
  · funext e
    show (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = _
    simp only [spellTile, TW, inF, inW, outs, ← seal_typed_eq, Option.map_map]
    congr 1
    funext p
    exact (spellW_sealW p).symm

end Tile.Construction.Prefix.ProbeTailRouteChainTyped



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRoutePt (UnitStep toward_swap)

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

@[simp] theorem xm_opposite : (xm : Direction 3).opposite = xp := rfl

@[simp] theorem xp_opposite : (xp : Direction 3).opposite = xm := rfl

@[simp] theorem ym_opposite : (ym : Direction 3).opposite = yp := rfl

@[simp] theorem yp_opposite : (yp : Direction 3).opposite = ym := rfl

@[simp] theorem zm_opposite : (zm : Direction 3).opposite = zp := rfl

@[simp] theorem zp_opposite : (zp : Direction 3).opposite = zm := rfl

theorem direction_ne_opposite (d : Direction 3) : d ≠ d.opposite := by
  intro h
  have hs := congrArg Direction.sign h
  cases hd : d.sign <;> simp [Direction.opposite, hd, AxisSign.opposite] at hs

/-- A geometric neighbour equation is one of the six coordinate unit steps.
Only the six direction constructors are split, independently of any path. -/
theorem unitStep_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (Tile.Construction.Prefix.ProbeTailRoutePt.cp a) e =
        Tile.Construction.Prefix.ProbeTailRoutePt.cp b) : UnitStep a b := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byy, bz⟩
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp [Tile.Construction.Prefix.ProbeTailRoutePt.cp, Tile.Checker.TreeStock.pos, nbr,
      Position.translate, Direction.step, AxisSign.coefficient] at hx hy hz
  all_goals simp_all [UnitStep] <;> omega

/-- Internal adjacency is inherited from the symbolic chain of the source
path with its producer and final outward neighbour. -/
theorem unit_next_of_extended_chain (xs : List Pt) (a z : Pt)
    (hc : Tile.Construction.Prefix.PolylineAdjacency.Chain (a :: (xs ++ [z])))
    (i : Nat) (hi : i + 1 < xs.length) :
    UnitStep (xs[i]'(by omega)) xs[i+1] := by
  have h := Tile.Construction.Prefix.PolylineAdjacency.chain_indexed _ hc (i+1)
    (by simp only [List.length_cons, List.length_append, List.length_singleton]; omega)
  have hg : nbr (Tile.Construction.Prefix.ProbeTailRoutePt.cp
      ((a :: (xs ++ [z]))[i+1]'(by simp; omega)))
      (toward ((a :: (xs ++ [z]))[i+1]'(by simp; omega))
        ((a :: (xs ++ [z]))[i+1+1]'(by simp; omega))) =
      Tile.Construction.Prefix.ProbeTailRoutePt.cp ((a :: (xs ++ [z]))[i+1+1]'(by simp; omega)) :=
          h.geometry
  have hu := unitStep_of_nbr _ _ _ hg
  simpa only [List.getElem_cons_succ,
    List.getElem_append_left (show i < xs.length by omega),
    List.getElem_append_left hi] using hu

theorem reset_unit_next (p : ResetPhase) (i : ℕ)
    (h : i + 1 < (points p).length) :
    UnitStep ((points p)[i]'(by omega)) (points p)[i + 1] :=
  unit_next_of_extended_chain _ _ _
    (Tile.Construction.Prefix.ProbeTailWorkingResetGeometry.extended_chain p) i h

theorem seal_unit_next (p : Tile.Construction.Prefix.SealLN.Phase) (i : ℕ)
    (h : i + 1 < (Tile.Construction.Prefix.SealLN.points p).length) :
    UnitStep ((Tile.Construction.Prefix.SealLN.points p)[i]'(by omega))
      (Tile.Construction.Prefix.SealLN.points p)[i + 1] :=
  unit_next_of_extended_chain _ _ _ (Tile.Construction.Prefix.ProbeTailSealGeometry.extended_chain
      p) i h

/-- Consecutive reset roles have opposite output/input faces. -/
theorem rInF_succ (p : ResetPhase) (i : Fin (points p).length)
    (h : i.val + 1 < (points p).length) :
    rInF p ⟨i.val + 1, h⟩ = (rOutF p i).opposite := by
  have hu := reset_unit_next p i.val h
  simp only [rInF, rPrev, rOutF, h, ↓reduceDIte, ↓reduceIte,
    show i.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
  exact toward_swap _ _ hu

/-- Consecutive seal roles have opposite output/input faces. -/
theorem sInF_succ (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length)
    (h : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length) :
    sInF p ⟨i.val + 1, h⟩ = (sOutF p i).opposite := by
  have hu := seal_unit_next p i.val h
  simp only [sInF, sPrev, sOutF, h, ↓reduceDIte, ↓reduceIte,
    show i.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
  exact toward_swap _ _ hu

/-- `recv` is a left inverse of every role input. -/
theorem recv_inW (r : Role) : recv (inW r) = some (.role r) := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · by_cases h0 : i.val = 0
    · have hi : i = ⟨0, reset_length_pos p⟩ := Fin.ext h0
      subst i
      cases p <;> rfl
    · simp only [inW, rInW, h0, if_false, recv]
      rw [dif_pos (by omega)]
      congr
      omega
  · cases b <;> rfl
  · cases r with
    | entrance i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, retInW, h0, if_false, recv]
          rw [dif_pos ⟨by omega, i.isLt⟩]
          congr
    | middle i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, retInW, h0, if_false, recv]
          rw [dif_pos ⟨by omega, i.isLt⟩]
          congr
    | terminal i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, retInW, h0, if_false, recv]
          rw [dif_pos ⟨by omega, i.isLt⟩]
          congr
    | fork => rfl
  · cases r with
    | cap i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst i
          rfl
        · have h14 : 14 ≤ i.val + 13 := by omega
          have hlen : i.val + 13 + 1 <
              (Tile.Construction.Prefix.SealLN.points .cap).length := by
            have hi := i.isLt
            omega
          simp only [inW, sealInW, h0, if_false, sInW,
            Tile.Construction.Prefix.SealLN.capIndex, recv]
          simp only [show i.val + 14 ≠ 0 by omega, if_false]
          rw [dif_pos ⟨h14, hlen⟩]
          congr
    | west i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, seal_length_pos .west⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, sealInW, sInW, h0, if_false, recv]
          rw [dif_pos (by omega)]
          congr
          omega
    | head i =>
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, seal_length_pos .head⟩ := Fin.ext h0
          subst i
          rfl
        · simp only [inW, sealInW, sInW, h0, if_false, recv]
          rw [dif_pos (by omega)]
          congr
          omega
    | fork => rfl

/-- Package a role once its input wire and face have been identified. -/
theorem target_role (r : Role) {o : Direction 3} {w : W}
    (hw : inW r = w) (hf : inF r = o.opposite) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  refine ⟨.role r, ?_, ?_, ?_⟩
  · rw [← hw]
    exact recv_inW r
  · exact hw
  · exact hf

theorem target_exit {o : Direction 3} {w : W}
    (hw : w = .launch) (ho : o = zp) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  subst w
  subst o
  exact ⟨.exit, rfl, rfl, rfl⟩

/-- Output of a reset serial role. -/
theorem reset_output_target (p : ResetPhase) (i : Fin (points p).length) :
    ∃ q, recv (rOutW p i) = some q ∧
      nodeInW q = rOutW p i ∧ nodeInF q = (rOutF p i).opposite := by
  by_cases h : i.val + 1 < (points p).length
  · let j : Fin (points p).length := ⟨i.val + 1, h⟩
    apply target_role (.inl (.inl ⟨p, j⟩))
    · simp [inW, rInW, rOutW, h, j]
    · simpa [inF, j] using rInF_succ p i h
  · cases p with
    | tail =>
        exact target_role (.inl (.inr true)) (by simp [inW, rOutW, h, finalW])
          (by simp [inF, rOutF, h, Tile.Construction.Prefix.WorkingReset.finalDirection])
    | lowerFirst =>
        exact target_role
          (.inl (.inl ⟨.west, ⟨0, reset_length_pos .west⟩⟩))
          (by simp [inW, rInW, rOutW, h, finalW, firstW])
          (by change rInF .west ⟨0, reset_length_pos .west⟩ =
                (rOutF .lowerFirst i).opposite
              rw [rOutF, dif_neg h]
              decide)
    | lowerMiddle =>
        exact target_role
          (.inl (.inl ⟨.west, ⟨0, reset_length_pos .west⟩⟩))
          (by simp [inW, rInW, rOutW, h, finalW, firstW])
          (by change rInF .west ⟨0, reset_length_pos .west⟩ =
                (rOutF .lowerMiddle i).opposite
              rw [rOutF, dif_neg h]
              decide)
    | west =>
        exact target_role (.inl (.inr false)) (by simp [inW, rOutW, h, finalW])
          (by simp [inF, rOutF, h, Tile.Construction.Prefix.WorkingReset.finalDirection])
    | head =>
        exact target_role (.inr (.inl (.entrance ⟨0, by decide⟩)))
          (by simp [inW, retInW, rOutW, h, finalW])
          (by simp [inF, retInF, rOutF, h,
            Tile.Construction.Prefix.WorkingReset.finalDirection])

/-- Output of a periodic-return role. -/
theorem return_output_target (r : Tile.Construction.Prefix.Return.Role)
    {o : Direction 3} {w : W} (h : (o, w) ∈ retOuts r) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  cases r with
  | entrance i =>
      simp only [retOuts, List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      by_cases h34 : i.val = 34
      · have hi : i = ⟨34, by decide⟩ := Fin.ext h34
        subst i
        exact target_role (.inr (.inl .fork)) (by rfl) (by rfl)
      · have hn : i.val + 1 < 35 := by omega
        let j : Fin 35 := ⟨i.val + 1, hn⟩
        apply target_role (.inr (.inl (.entrance j)))
        · simp [inW, retInW, j, h34]
        · by_cases h32 : i.val = 32
          · simp [inF, retInF, j, h34, h32]
          · have hj33 : j.val ≠ 33 := by dsimp [j]; omega
            simp [inF, retInF, j, h34, h32, hj33]
  | middle i =>
      simp only [retOuts, List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      by_cases h34 : i.val = 34
      · have hi : i = ⟨34, by decide⟩ := Fin.ext h34
        subst i
        exact target_role (.inr (.inl .fork)) (by rfl) (by rfl)
      · have hn : i.val + 1 < 35 := by omega
        let j : Fin 35 := ⟨i.val + 1, hn⟩
        apply target_role (.inr (.inl (.middle j)))
        · simp [inW, retInW, j, h34]
        · by_cases h0 : i.val = 0
          · have hj1 : j.val = 1 := by dsimp [j]; omega
            simp [inF, retInF, j, h34, h0, hj1]
          · by_cases h32 : i.val = 32
            · simp [inF, retInF, j, h34, h0, h32]
            · have hj1 : j.val ≠ 1 := by dsimp [j]; omega
              have hj33 : j.val ≠ 33 := by dsimp [j]; omega
              simp [inF, retInF, j, h34, h0, h32, hj1, hj33]
  | terminal i =>
      simp only [retOuts, List.mem_singleton] at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      by_cases h35 : i.val = 35
      · have hi : i = ⟨35, by decide⟩ := Fin.ext h35
        subst i
        exact target_role (.inr (.inr (.cap ⟨0, by decide⟩))) (by rfl) (by rfl)
      · have hn : i.val + 1 < 36 := by omega
        let j : Fin 36 := ⟨i.val + 1, hn⟩
        apply target_role (.inr (.inl (.terminal j)))
        · simp [inW, retInW, j, h35]
        · by_cases h0 : i.val = 0
          · simp [inF, retInF, j, h35, h0]
          · by_cases h1 : i.val = 1
            · simp [inF, retInF, j, h35, h0, h1]
            · by_cases h3 : i.val ≤ 3
              · have hj : j.val ≤ 4 := by dsimp [j]; omega
                have hj0 : j.val ≠ 0 := by dsimp [j]; omega
                have hj1 : j.val ≠ 1 := by dsimp [j]; omega
                have hj2or : j.val = 2 ∨ 23 ≤ j.val ↔ j.val = 2 := by omega
                have hi34 : i.val ≠ 34 := by omega
                have hi22 : ¬ 22 ≤ i.val := by omega
                simp [inF, retInF, j, h35, h0, h1, h3, hj, hj0, hj1,
                  hj2or, hi34, hi22]
              · by_cases h21 : i.val ≤ 21
                · have hj5 : 5 ≤ j.val := by dsimp [j]; omega
                  have hj22 : j.val ≤ 22 := by dsimp [j]; omega
                  have hi34 : i.val ≠ 34 := by omega
                  have hi22 : ¬ 22 ≤ i.val := by omega
                  have hi4 : ¬ i.val < 4 := by omega
                  simp [inF, retInF, j, h35, h0, h1, h3, h21,
                    hj5, hj22, hi34, hi22, hi4]
                · by_cases h33 : i.val ≤ 33
                  · have hj23 : 23 ≤ j.val := by dsimp [j]; omega
                    have hi34 : i.val ≠ 34 := by omega
                    simp [inF, retInF, j, h35, h0, h1, h3, h21, h33, hj23, hi34]
                  · have hi34 : i.val = 34 := by omega
                    simp [inF, retInF, j, h35, h0, h1, h3, h21, h33, hi34]
  | fork =>
      simp only [retOuts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inl (.middle ⟨0, by decide⟩))) (by rfl) (by rfl)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inl (.terminal ⟨0, by decide⟩))) (by rfl) (by rfl)

/-- Output of one retained cap role. -/
theorem cap_output_target
    (i : Fin ((Tile.Construction.Prefix.SealLN.points .cap).length - 14)) :
    ∃ q, recv (sOutW .cap (Tile.Construction.Prefix.SealLN.capIndex i)) = some q ∧
      nodeInW q = sOutW .cap (Tile.Construction.Prefix.SealLN.capIndex i) ∧
      nodeInF q = (sOutF .cap (Tile.Construction.Prefix.SealLN.capIndex i)).opposite := by
  let ii := Tile.Construction.Prefix.SealLN.capIndex i
  by_cases h : ii.val + 1 < (Tile.Construction.Prefix.SealLN.points .cap).length
  · have hj : i.val + 1 < (Tile.Construction.Prefix.SealLN.points .cap).length - 14 := by
      dsimp [ii, Tile.Construction.Prefix.SealLN.capIndex] at h ⊢
      omega
    let j : Fin ((Tile.Construction.Prefix.SealLN.points .cap).length - 14) := ⟨i.val + 1, hj⟩
    apply target_role (.inr (.inr (.cap j)))
    · change sealInW (.cap j) = sOutW .cap ii
      simp only [sOutW, if_pos h]
      have hii : ii.val = i.val + 14 := rfl
      simp [sealInW, sInW, j, Tile.Construction.Prefix.SealLN.capIndex, hii] <;> omega
    · have hs := sInF_succ .cap ii h
      simpa [inF, sealInF, j, ii, Tile.Construction.Prefix.SealLN.capIndex] using hs
  · apply target_role (.inr (.inr .fork))
    · change sealInW .fork = sOutW .cap ii
      simp only [sOutW, if_neg h] <;> rfl
    · change sealInF .fork = (sOutF .cap ii).opposite
      rw [sOutF, dif_neg h]
      rfl

/-- Output of an unpatched seal serial role. -/
theorem seal_serial_output_target
    (p : Tile.Construction.Prefix.SealLN.Phase) (i : Fin
        (Tile.Construction.Prefix.SealLN.points p).length)
    (hp : p = .west ∨ p = .head) :
    ∃ q, recv (sOutW p i) = some q ∧ nodeInW q = sOutW p i ∧
      nodeInF q = (sOutF p i).opposite := by
  by_cases h : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
  · let j : Fin (Tile.Construction.Prefix.SealLN.points p).length := ⟨i.val + 1, h⟩
    rcases hp with rfl | rfl
    · apply target_role (.inr (.inr (.west j)))
      · simp [inW, sealInW, sInW, sOutW, h, j]
      · simpa [inF, sealInF, j] using sInF_succ .west i h
    · apply target_role (.inr (.inr (.head j)))
      · simp [inW, sealInW, sInW, sOutW, h, j]
      · simpa [inF, sealInF, j] using sInF_succ .head i h
  · rcases hp with rfl | rfl
    · apply target_role (.inr (.inr .fork))
      · change sealInW .fork = sOutW .west i
        simp only [sOutW, if_neg h] <;> rfl
      · change sealInF .fork = (sOutF .west i).opposite
        rw [sOutF, dif_neg h]
        rfl
    · exact target_exit
        (by simp only [sOutW, if_neg h] <;> rfl)
        (by rw [sOutF, dif_neg h]; rfl)

/-- Output of a retained-seal role. -/
theorem seal_output_target (r : Tile.Construction.Prefix.SealLN.Role)
    {o : Direction 3} {w : W} (h : (o, w) ∈ sealOuts r) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  cases r with
  | cap i =>
      simp only [sealOuts, List.mem_singleton] at h
      cases h
      exact cap_output_target i
  | west i =>
      simp only [sealOuts, List.mem_singleton] at h
      cases h
      exact seal_serial_output_target .west i (Or.inl rfl)
  | head i =>
      simp only [sealOuts, List.mem_singleton] at h
      cases h
      exact seal_serial_output_target .head i (Or.inr rfl)
  | fork =>
      simp only [sealOuts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inr (.west ⟨0, seal_length_pos .west⟩)))
          (by rfl) (by decide)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact target_role (.inr (.inr (.head ⟨0, seal_length_pos .head⟩)))
          (by rfl) (by decide)

/-- Every output wire names its receiver and the receiver lies across that
output face. -/
theorem output_target {r : Role} {o : Direction 3} {w : W}
    (h : (o, w) ∈ outs r) :
    ∃ q, recv w = some q ∧ nodeInW q = w ∧ nodeInF q = o.opposite := by
  rcases r with (⟨p, i⟩ | b) | r | r
  · simp only [outs, List.mem_singleton] at h
    cases h
    exact reset_output_target p i
  · simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b
      · exact target_role
          (.inl (.inl ⟨.lowerMiddle, ⟨0, reset_length_pos .lowerMiddle⟩⟩))
          (by rfl) (by decide)
      · exact target_role
          (.inl (.inl ⟨.lowerFirst, ⟨0, reset_length_pos .lowerFirst⟩⟩))
          (by rfl) (by decide)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact target_role
        (.inl (.inl ⟨.head, ⟨0, reset_length_pos .head⟩⟩))
        (by rfl) (by decide)
  · exact return_output_target r h
  · exact seal_output_target r h

/-- Every node really carries its input wire. -/
theorem node_input (q : Node) :
    nodeTile q (nodeInF q) = some (spellW (nodeInW q)) := by
  cases q with
  | role r =>
      rw [nodeTile, nodeInF, nodeInW, faces_eq]
      change (ioT (inF r) (inW r) (outs r) (inF r)).map spellW = _
      rw [ioT_in]
      rfl
  | exit => rfl

@[simp] theorem exit_xm : exitTileT xm = none := rfl

@[simp] theorem exit_xp : exitTileT xp = some lnS := rfl

@[simp] theorem exit_ym : exitTileT ym = none := rfl

@[simp] theorem exit_yp : exitTileT yp = none := rfl

@[simp] theorem exit_zm : exitTileT zm = some launchS := rfl

@[simp] theorem exit_zp : exitTileT zp = none := rfl

/-- The exit tile can carry a CHAIN-wire spelling only on its launch input. -/
theorem exit_wire_face {f : Direction 3} {w : W}
    (h : exitTileT f = some (spellW w)) : f = zm ∧ w = .launch := by
  rcases f with ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  · change exitTileT xm = _ at h
    simp at h
  · change exitTileT xp = _ at h
    have hh : lnS = spellW w := by simpa only [exit_xp, Option.some.injEq] using h
    exact False.elim (spellW_ne_ln w hh.symm)
  · change exitTileT ym = _ at h
    simp at h
  · change exitTileT yp = _ at h
    simp at h
  · change exitTileT zm = _ at h
    have hh : launchS = spellW w := by simpa only [exit_zm, Option.some.injEq] using h
    refine ⟨rfl, spellW_injective ?_⟩
    simpa only [spellW] using hh.symm
  · change exitTileT zp = _ at h
    simp at h

/-- A tile in `chainExitStock` carrying `spellW w` on the intended input face
is exactly the node selected by `recv`.  This is the substantive uniqueness
fact that the choice-decoder approach left open. -/
theorem node_eq_of_receiver_face {w : W} {q q' : Node}
    (hrecv : recv w = some q)
    (hface : nodeTile q' (nodeInF q) = some (spellW w)) : q' = q := by
  cases q' with
  | role r' =>
      rw [nodeTile, faces_eq] at hface
      change (TW r' (nodeInF q)).map spellW = some (spellW w) at hface
      obtain ⟨w', hw', hspell⟩ := Option.map_eq_some_iff.mp hface
      have hww : w' = w := spellW_injective hspell
      subst w'
      rcases ioT_cases (inF r') (inW r') (outs r') (nodeInF q) w hw' with hin | hout
      · have hr := recv_inW r'
        rw [← hin.2, hrecv] at hr
        exact (Option.some.inj hr).symm
      · obtain ⟨qr, hr, -, hdir⟩ := output_target hout
        rw [hrecv] at hr
        have heq : q = qr := Option.some.inj hr
        have hs : nodeInF q = (nodeInF q).opposite := by simpa [← heq] using hdir
        exact False.elim (direction_ne_opposite _ hs)
  | exit =>
      obtain ⟨hf, hw⟩ := exit_wire_face hface
      subst w
      have hr : recv (.launch : W) = some (.exit : Node) := rfl
      rw [hrecv] at hr
      exact (Option.some.inj hr).symm

end Tile.Construction.Prefix.ProbeTailRouteChainReceiver



end

-- source: Tile.Construction.Chain.ProbeTailProbeWorldConnector
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailProbeWorldConnector

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell)

open Tile.Construction.FrameZero.ProbeTailRouteProbeChain (Recv TS)

open Tile.Construction.FrameZero.ProbeTailProbeMappedCore (mapTile)

open Tile.Construction.FrameZero.ProbeTailProbeMappedFibre

open Tile.Construction.Probe.TailOwnPlatform (inst Absent Owner)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- Every typed PROBE spelling ends at its literal closing delimiter. This
stronger fact excludes the side-zero strings allowed by the stock grammar. -/
theorem probe_closed (l : Label) : Closed (labelSpell l) := by
  cases l with
  | north g =>
    cases g <;>
      dsimp only [labelSpell, Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase] <;>
      exact Closed.of_append _ (by (open Tile.Construction.Prefix in (
                                       exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                           (by decide +kernel))))
  | guide p s g =>
    cases g <;>
      dsimp only [labelSpell, Tile.Construction.Prefix.ProbeReader.guidePortSpell] <;>
      exact Closed.of_append _ (by (open Tile.Construction.Prefix in (
                                       exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                           (by decide +kernel))))
  | resetStart p k =>
    dsimp only [labelSpell]
    exact Closed.of_append _ (by (open Tile.Construction.Prefix in (
                                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))))

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Chain.ProbeTailProbeWorldConnector



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

variable (htemp : code.temperature = 1)

include htemp

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem lastCell_of_last {fallback : Position 3}
    {l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (i : Fin l.length) (h : i.val + 1 = l.length) : lastCell fallback l = (l.get i).1 := by
  unfold lastCell
  rw [List.getLast?_eq_getElem?]
  have hi : l.length - 1 = i.val := by omega
  rw [hi, List.getElem?_eq_getElem i.isLt]
  rfl

theorem get_val_congr {α : Type} {l : List α} {i j : Fin l.length} (h : i.val = j.val) :
    l.get i = l.get j :=
  congrArg l.get (Fin.ext h)

theorem q6_lastCell (context : ReceiverContext code) (c c' : Fin context.original.bits.length)
    (h : c'.val = c.val) (i : Fin (context.q6Moves c).length)
    (hi : i.val + 1 = (context.q6Moves c).length) (fallback : Position 3) :
    lastCell fallback (context.q6Moves c') = ((context.q6Moves c).get i).1 := by
  obtain rfl : c' = c := Fin.ext h
  exact lastCell_of_last i hi

theorem probe_lastCell (context : ReceiverContext code) (r r' : Fin (context.height + 1))
    (h : r'.val = r.val) (i : Fin (context.probeMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.probeMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.probeMoves hcode hseed r') =
      ((context.probeMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

theorem reset_lastCell (context : ReceiverContext code) (r r' : Fin context.height)
    (h : r'.val = r.val) (i : Fin (context.resetMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.resetMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.resetMoves hcode hseed r') =
      ((context.resetMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

/-- **PC along a receiver edge.** -/
theorem receiver_edge_predCell {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after) :
    before.move.1 = receiverPred context after := by
  cases h with
  | q6 c i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | q6Column c d i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | q6Chain c i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | chain i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | chainProbe i row j last zero first =>
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | probe row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | probeReset row reset i j same last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | reset row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | resetProbe reset row i j next last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (reset_lastCell context reset _ (by simp only; omega) i last _).symm
  | probeApex row i apex terminal last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | apex i j next =>
    rw [receiverPred, dif_pos (by omega)]
    have hij : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin 55) = i := Fin.ext (by simp only; omega)
    rw [hij]
    rfl
  | claim i tip =>
    rw [receiverPred]
    have hi : i = (⟨54, by omega⟩ : Fin 55) := Fin.ext tip
    rw [hi]
    rfl
  | claimRet i first =>
    rw [receiverPred, dif_neg (by omega)]
    rfl
  | ret i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | retCd i j last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | cd i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

/-- **Every installed CBP shape ends at the fork `(31,1,0)`**: the eight checked
`Data.WF.last` certificates, through the elbow rewrite for odd parity. -/
theorem cbp_last_slot (side : Fin 4) (odd b bp : Bool) :
    (((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).getLast?).map
        Prod.fst =
      some (Tile.Checker.TreeStock.pos 31 1 0) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF.data_last b bp
    · exact Tile.Construction.Select.Select.BF1e.data_last b bp
    · exact Tile.Construction.Select.Select.BF2e.data_last b bp
    · exact Tile.Construction.Select.Select.BF3e.data_last b bp
  | true =>
    simp only [if_true]
    change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots _).getLast?).map Prod.fst = _
    rw [elbow_last_cell]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF0o.data_last b bp
    · exact Tile.Construction.Select.Select.BF1o.data_last b bp
    · exact Tile.Construction.Select.Select.BF2o.data_last b bp
    · exact Tile.Construction.Select.Select.BF3o.data_last b bp

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

/-- The fork of column `c` is the predecessor of the next column's LU. -/
theorem cbp_next_column_cell (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c + 1 < len) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c)
        (Tile.Checker.TreeStock.pos 31 1 0) =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len
          (c + 1))
        (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [cbpStationOrigin_val side odd len c (by omega),
    cbpStationOrigin_val side odd len (c + 1) hc]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val]'r.slot.isLt).1) := by
  dsimp only [SelectStationRole.position, SelectStationRole.localPosition,
    SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot, slotsOf]

theorem cbp_pred_succ (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : 0 < r.slot.val) :
    r.predecessorPosition =
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.row.b
          r.row.bp)[r.slot.val - 1]'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_neg (by omega)]

theorem cbp_pred_zero (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : r.slot.val = 0) :
    r.predecessorPosition = Tile.Checker.TreeStock.pos (-1) 1 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_pos h]

theorem station_pred_succ (r : SelectStationRole) (h : 0 < r.slot.val) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_succ r.station h]
  rfl

theorem station_pred_zero (r : SelectStationRole) (h : r.slot.val = 0) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_zero r.station h]

theorem sourcePrefix_cell (r : SelectStationRole) (k : Nat) (hk : k ≤ r.slot.val) :
    (r.sourcePrefix[k]?).map Prod.fst = some (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[k]'(Nat.lt_of_le_of_lt hk r.slot.isLt)).1)) := by
  have hlt : k < (slotsOf r).length := Nat.lt_of_le_of_lt hk r.slot.isLt
  unfold SelectStationRole.sourcePrefix
  simp only
  rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt]
  rfl

/-- PC along a serial SELECT station edge. -/
theorem select_serial_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_succ after (by omega), column, frame]
  have hl : slotsOf before = slotsOf after := by
    simp only [slotsOf]; rw [row, side, odd]
  have hget := get_congr_list hl before.slot
    ⟨after.slot.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) after.slot.isLt⟩ (by simp only; omega)
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  have e2 := congrArg Prod.fst hget
  simp only [List.get_eq_getElem] at e2
  exact congrArg₂ (fun o x => after.frame.place (Position.translate (o after.column.val) x)) e1 e2

/-- PC along a pending SELECT refinement. -/
theorem select_pending_predCell (before after : SelectStationRole)
    (refinement : before.PendingRefinement after)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, hprefix⟩ := refinement
  have h1 := sourcePrefix_cell before before.slot.val le_rfl
  have h2 := sourcePrefix_cell after before.slot.val (by omega)
  rw [hprefix, List.getElem?_take_of_lt (by omega), h2] at h1
  rw [station_position, station_pred_succ after (by omega)]
  have hidx : after.slot.val - 1 = before.slot.val := by omega
  simp only [hidx]
  exact (Option.some.inj h1).symm

/-- PC along a SELECT next-column edge. -/
theorem select_nextColumn_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (last : before.slot.val + 1 = (slotsOf before).length)
    (first : after.slot.val = 0) (column : after.column.val = before.column.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_zero after first,
    cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val last, frame]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hlen : before.column.val + 1 < before.word.bits.length := by
    have := after.column.isLt
    omega
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  rw [cbp_next_column_cell before.side before.odd _ _ hlen, e1, column]

/-- PC along the SELECT station → extra fork. -/
theorem select_reset_predCell (before : SelectStationRole) (after : SelectReturnRole)
    (edge : SelectStationToReturn before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, last, extra, index⟩ := edge
  rw [station_position, cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val
      last]
  have hp : after.predecessorPosition = after.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin after.word.bits.length
          (after.word.bits.length - 1))
      (Tile.Checker.TreeStock.pos 31 1 0)) := by
    unfold SelectReturnRole.predecessorPosition SelectReturnRole.predecessorLocal
    rw [dif_pos index, if_pos extra]
  rw [hp, frame, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hc : before.column.val = after.word.bits.length - 1 := by
    rw [column]; have := after.exit.final; omega
  rw [hc, hw]

/-- The moves of a SELECT return role depend only on its exit row, column, key and extra flag. -/
theorem return_moves_eq (a b : SelectReturnRole) (word : a.word = b.word)
    (side : a.side = b.side) (odd : a.odd = b.odd)
    (column : a.exit.column.val = b.exit.column.val) (row : a.exit.trace.row = b.exit.trace.row)
    (key : a.exit.key = b.exit.key) (extra : a.extra = b.extra) : a.moves = b.moves := by
  unfold SelectReturnRole.moves
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
  rw [extra, column, row, key]
  have hw : a.word.bits.length = b.word.bits.length := by rw [word]
  rw [hw, side, odd]

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

/-- PC along a SELECT return edge. -/
theorem select_return_predCell (before after : SelectReturnRole)
    (edge : SelectReturnEdge before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, row, key, -, -, step⟩ := edge
  simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal]
  rcases step with ⟨extra, next⟩ | ⟨bextra, aextra, blast, first⟩
  · rw [dif_neg (by omega), return_position, frame, List.get_eq_getElem]
    have hm := return_moves_eq before after word side odd column row key extra
    exact congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm (i := before.index.val) (j := after.index.val - 1) (by omega) _ _)
  · rw [dif_pos first, if_neg (by simp [aextra]), return_position, frame]
    have hm : before.moves = before.exit.extraMoves := by
      unfold SelectReturnRole.moves; exact if_pos bextra
    have hl : before.exit.extraMoves.length = 1 := by
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]
    have hi : before.index.val = 0 := by
      have := blast.trans (congrArg List.length hm)
      omega
    refine (congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm hi before.index.isLt (by omega))).trans ?_
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
        List.getElem_cons_zero,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
    have hw : before.word.bits.length = after.word.bits.length := by rw [word]
    have hc : before.exit.column.val = after.word.bits.length - 1 := by
      rw [column]; have := after.exit.final; omega
    rw [hc, hw]

/-- PC along the SELECT return → dispatch seam. -/
theorem select_dispatch_predCell (before : SelectReturnRole)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
        (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0) (first : after.index.val = 0) :
    before.position = after.predecessorPosition := by
  have hm : before.moves = before.exit.returnMoves := by
    unfold SelectReturnRole.moves; exact if_neg (by simp [body])
  have hlast : (before.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← bodyM_last (before.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (before.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [return_position]
  have e := getElem_congr_list hm (i := before.index.val) (j := before.index.val) rfl
    before.index.isLt (by omega)
  refine (congrArg (fun x => before.frame.place x.1) e).trans ?_
  refine (congrArg before.frame.place (cell_of_last hlast before.index.val last')).trans ?_
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame]
  rw [dif_pos first, piece]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame]
  rw [columnZero, cbpStationOrigin_zero, phaseZero, shift_place, frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

/-- **Lemma PC** (paper §1.2): along every native source edge, the parent's source cell is
the child's predecessor cell.  Only the two cross-family seams are hypotheses. -/
theorem edge_predCell (hcd : CdSelectSeam code hcode hseed) (htdn : TdnGateSeam code)
    {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell := by
  cases h with
  | receiver context before after edge => exact receiver_edge_predCell edge
  | receiverSelect context index after last word side parity frame column first =>
    show ((context.cdMoves hcode hseed).get index).1 = after.predecessorPosition
    rw [hcd context index last, station_pred_zero after first, frame, column,
      cbpStationOrigin_zero]
    congr 1
    funext axis
    simp [Position.translate]
  | selectStation before after oldChoice newChoice edge choice =>
    show before.position = after.predecessorPosition
    cases edge with
    | serial word side odd frame column row control written next =>
      exact select_serial_predCell before after word side odd frame column row next
    | pending refinement next => exact select_pending_predCell before after refinement next
    | nextColumn word side odd frame last first column control written =>
      exact select_nextColumn_predCell before after word side odd frame last first column
  | selectReset before after choice edge => exact select_reset_predCell before after edge
  | selectReturn before after choice edge => exact select_return_predCell before after edge
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact select_dispatch_predCell before after root phase column trace piece body last frame
      phaseZero columnZero first
  | dispatch before after edge => exact edge.position
  | dispatchOutgoing before after edge => exact edge.position
  | outgoing before after edge => exact edge.position
  | outgoingReceiver before context column index target last gate firstColumn first =>
    show before.position = receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column index)
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact htdn before context target last

/-- **PC at the seed entry**: an `Initial` source is a receiver source whose predecessor
cell is its context's gate cell. -/
theorem initial_predCell {par self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s : AuthSource code hcode hseed} (h : s.Initial par self) :
    ∃ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      s = .receiver context role ∧ s.predCell = context.gatePosition := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 c i =>
      obtain ⟨_, _, _, _, _, _, _, _, hc, hi⟩ := h
      refine ⟨context, .q6 c i, rfl, ?_⟩
      show receiverPred (hcode := hcode) (hseed := hseed) context (.q6 c i) = _
      rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    | _ => exact False.elim h
  | _ => exact False.elim h

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

/-- **SeedGate.** The seed Q6 first frame places the local gate `(-1,1,0)` at the seed gate
position of the same branch. -/
theorem seed_gate (b : Fin 4) :
    (seedQ6FirstFrame code hseed b).place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      seedQ6GatePosition code hseed b := by
  unfold seedQ6FirstFrame seedQ6GatePosition Tile.Construction.Seed.MacroSeedDecode.placeR5
      Tile.Construction.Seed.Columns.gateCell
  simp only [NativeFrame.place]
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.rho,
      Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, Tile.Checker.TreeStock.pos,
          Matrix.vecHead,
      Matrix.vecTail, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos] <;> ring

/-- An `Initial` source has no source-earlier cell. -/
theorem initial_prior {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) {q : Position 3} (hq : q ∈ s.prior) : False := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
      simp only [receiverPrior] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
        omega
      · exact cellsBefore_zero hi hq
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- An `Initial` source's predecessor cell is the seed gate of its anchor. -/
theorem initial_gate {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) :
    ∃ anchor : SeedQ6Anchor code hcode hseed,
      s.predCell = seedQ6GatePosition code hseed anchor.branch := by
  obtain ⟨context, role, hs, hpred⟩ := initial_predCell h
  subst hs
  cases role with
  | q6 column index =>
    obtain ⟨anchor, -, -, -, hframe, -⟩ := h
    refine ⟨anchor, ?_⟩
    rw [hpred]
    unfold ReceiverContext.gatePosition
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, hframe, seed_gate]
  | _ => exact (h : False).elim

/-- Every recipe of a need is sited at the need: its writer's cell is the need cell, or the
need cell is a seed cell. -/
theorem recipe_site {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∃ s, r.writer = some s ∧ s.move.1 = need.position) ∨
      ∃ tile, (simulator code hcode hseed).seed need.position = some tile := by
  cases r with
  | receiver context phase need writer allowed site => exact Or.inl ⟨_, rfl, site⟩
  | selectReceiver context data need writer allowed word side parity frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    right
    refine ⟨tile, ?_⟩
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt at present
    exact present
  | dispatchPrevious root phase need writer previous site => exact Or.inl ⟨_, rfl, site⟩
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site => exact Or.inl ⟨_, rfl, site⟩
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site => exact Or.inl ⟨_, rfl, site⟩
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site => exact Or.inl ⟨_, rfl, site⟩

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem node_move {c : history.NonseedOccurrence} (reg : AuthRegistration history c) :
    reg.source.move.1 = (history.placement c).position :=
  congrArg Prod.fst reg.node_eq

/-- An occurrence of smaller rank is placed in every finite past. -/
theorem placed_present {a c : history.NonseedOccurrence} (h : history.rank a < history.rank c)
    (past : history.FinitePast c) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  exact prun.final_value_of_mem (simulator code hcode hseed)
    (Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history (a := a) (b := c) h)

/-- Seed cells are occupied in every finite past. -/
theorem seed_present {c : history.NonseedOccurrence} (past : history.FinitePast c)
    {x : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed x = some t) : past.state.1 x = some t := by
  obtain ⟨state, prun⟩ := past
  exact prun.isSubconfiguration (simulator code hcode hseed) x t h

/-- **PriorCellsEarlier** (the source analysis §6.2). On the corrected tower, every source-earlier
cell of a registered occurrence `p` is the cell of an occurrence of smaller rank. -/
theorem prior_cells_earlier {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k → ∀ q ∈ (T.1 p hp).source.prior,
        ∃ a : history.NonseedOccurrence, history.rank a < history.rank p ∧
          (history.placement a).position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a => exact (initial_prior (hseedC a href) hq).elim
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rcases prior_step he hq with h | h
      · obtain ⟨a, ha, hpos⟩ := ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl q h
        exact ⟨a, lt_trans ha hpp, hpos⟩
      · exact ⟨par, hpp, (node_move _).symm.trans h.symm⟩

/-- **Lemma M** (`docs/r5-sender-fibre-proof.md` §2.3, the source analysis §6.2). On the corrected
tower, every blocked cell of a registered occurrence `p` is occupied in every finite past of every
later occurrence `c`. -/
theorem blk_occupied {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p c : history.NonseedOccurrence) (hp : history.rank p < N)
    (hpc : history.rank p < history.rank c) (past : history.FinitePast c) (q : Position 3)
    (hq : q ∈ (T.1 p hp).source.Blk) : past.state.1 q ≠ none := by
  have occ : ∀ a : history.NonseedOccurrence, history.rank a < history.rank c →
      past.state.1 (history.placement a).position ≠ none := by
    intro a ha
    rw [placed_present ha past]
    exact Option.some_ne_none _
  have seedocc : ∀ x t, (simulator code hcode hseed).seed x = some t → past.state.1 x ≠ none := by
    intro x t h
    rw [seed_present past h]
    exact Option.some_ne_none _
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, hmat⟩ := T.2 p hp
  unfold AuthSource.Blk at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      obtain ⟨anchor, hg⟩ := initial_gate (hseedC a href)
      rw [hg]
      exact seedocc _ _ anchor.gate_present
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rw [← Tile.Construction.Tower.PredSeams.edge_predCell' he, node_move]
      exact occ par (lt_trans hpp hpc)
  rcases List.mem_append.mp hq with hq | hq
  · cases hst : stage (T.1 p hp).source with
    | none =>
      rw [hst] at hq
      simp at hq
    | some target =>
      rw [hst] at hq
      simp only [Option.elim] at hq
      obtain ⟨need, hneed, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, rfl⟩ := List.get_of_mem hneed
      obtain ⟨mp⟩ := hmat target hst
      rcases recipe_site (mp.recipe i) with ⟨s, hw, hsite⟩ | ⟨tile, hseedp⟩
      · have w := (mp.realized i).writer s hw
        rw [← hsite, ← w.source_eq, node_move]
        exact occ w.occurrence
          (lt_of_lt_of_le w.earlier (le_trans mp.at_or_before (le_of_lt hpc)))
      · exact seedocc _ _ hseedp
  · obtain ⟨a, ha, rfl⟩ := prior_cells_earlier T _ p hp rfl q hq
    exact occ a (lt_trans ha hpc)

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Family.FProbeSource
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK)

open Tile.Construction.Family.ProbeTailFCombinedTransport (heads)

/-- No installed F frame presents a framed PROBE label. -/
theorem probe_absent (j k : Fin 4) (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
      (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Prefix.ProbeReader.labelSpell
          l)) :=
  Tile.Construction.Family.ProbeTailFCombinedTransport.probe_absent f_source_ok j k l

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Intake.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Chain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem place_step (c : ReceiverContext code) (p : Position 3) (d : Direction 3) :
    c.place (Position.translate d.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ c.turn d).step (c.place p) :=
  (Tile.Construction.Family.FamNativeIntake.laneFrame code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side)).step p d

end

end Tile.Construction.Intake.Chain



end

-- source: Tile.Construction.Chain.Render
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Render

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT exitT walkA chainPieces pmA routeA Ann)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem pmS_eq (s : Fin 4) (x : Tile.Construction.Prefix.Q6serGen.CKind × ℤ) :
    Tile.Construction.Prefix.ProbeTailDrivers.pmS s x =
        (pmA x).map (fun a => Tile.Construction.Prefix.ProbeTailDrivers.renderMove s a.move) := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.pmS pmA
  rw [List.map_zipWith]
  rfl

theorem routeS_eq (s : Fin 4) :
    ∀ xs, Tile.Construction.Prefix.ProbeTailDrivers.routeS s xs =
      (routeA xs).map (fun a => Tile.Construction.Prefix.ProbeTailDrivers.renderMove s a.move)
  | [] => rfl
  | x :: xs => by
    rw [Tile.Construction.Prefix.ProbeTailDrivers.routeS, routeA, List.map_append, pmS_eq,
        routeS_eq s xs]

theorem walkMovesS_eq (s : Fin 4) (n m : ℕ) :
    Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS s n m =
        (walkMovesT n m).map (Tile.Construction.Prefix.ProbeTailDrivers.renderMove s) := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS walkMovesT walkA chainPieces
  rw [routeS_eq, List.map_map]
  rfl

theorem turnJ_zm (j : Fin 4) : Tile.Construction.Family.OwnedFrame.turnJ j zmD = zmD := by
  fin_cases j <;> rfl

theorem turnJ_zp (j : Fin 4) : Tile.Construction.Family.OwnedFrame.turnJ j zpD = zpD := by
  fin_cases j <;> rfl

theorem frame_zm (j : Fin 4) (u : PhysicalTile 3 String) :
    Tile.Construction.Frames.Frozen.tile j u zmD = (u zmD).map
        (Tile.Construction.Frames.Frozen.label j) := by
  conv_lhs => rw [← turnJ_zm j]
  exact Tile.Construction.Family.OwnedFrame.tile_face j u zmD

theorem frame_zp (j : Fin 4) (u : PhysicalTile 3 String) :
    Tile.Construction.Frames.Frozen.tile j u zpD = (u zpD).map
        (Tile.Construction.Frames.Frozen.label j) := by
  conv_lhs => rw [← turnJ_zp j]
  exact Tile.Construction.Family.OwnedFrame.tile_face j u zpD

theorem oldFork_zm (j : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p zmD = none := by
  unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork
  rw [frame_zm]
  simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork, GlueLift.liftTile,
    Tile.Construction.Race.Race55Source.nativeTile, zmD, Tile.Checker.TreeStock.yp,
        Tile.Checker.TreeStock.xm,
    Tile.Checker.TreeStock.zp, Tile.Construction.Race.Race55Source.xm,
        Tile.Construction.Race.Race55Source.yp, Tile.Construction.Race.Race55Source.zp]

theorem oldFork_zp (j : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p zpD ≠ none := by
  unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork
  rw [frame_zp]
  simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork, GlueLift.liftTile,
    Tile.Construction.Race.Race55Source.nativeTile, zpD, Tile.Checker.TreeStock.yp,
        Tile.Checker.TreeStock.xm,
    Tile.Checker.TreeStock.zp, Tile.Construction.Race.Race55Source.xm,
        Tile.Construction.Race.Race55Source.yp, Tile.Construction.Race.Race55Source.zp]

theorem fixed_of_zm (j : Fin 4) (u : PhysicalTile 3 String) (h : u zmD ≠ none) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j u) = Tile.Construction.Frames.Frozen.tile j u := by
  apply Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro k p he
  have hz := congrFun he zmD
  rw [frame_zm, oldFork_zm] at hz
  exact h (Option.map_eq_none_iff.mp hz)

theorem fixed_of_zp (j : Fin 4) (u : PhysicalTile 3 String) (h : u zpD = none) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j u) = Tile.Construction.Frames.Frozen.tile j u := by
  apply Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro k p he
  have hz := congrFun he zpD
  rw [frame_zp, h] at hz
  exact oldFork_zp k p hz.symm

theorem frame_cover (j : Fin 4) (u : PhysicalTile 3 String)
    (h : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover u) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Frames.Frozen.tile j u) :=
  Tile.Construction.Passes.Delay.DepositRepairStock.cover_image
      (Tile.Construction.Frames.Frozen.label j)
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)) u h

theorem fixed_of_cover (j : Fin 4) (u : PhysicalTile 3 String)
    (h : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover u) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j u) = Tile.Construction.Frames.Frozen.tile j u := by
  apply Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne
  intro k p he
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
      (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three k p)
    (he ▸ frame_cover j u h)

theorem cover_map {α β : Type} (f : α → β) (u : PhysicalTile 3 α)
    (h : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover u) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover (fun e => (u e).map f) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, fun e he => h e ((Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none f
      _).mp he)⟩

theorem cover_two {α : Type} (a b : Direction 3) (u : PhysicalTile 3 α)
    (h : ∀ e, e ≠ a → e ≠ b → u e = none) :
        Tile.Construction.Passes.Delay.DepositRepairStock.PortCover u :=
  ⟨a, b, fun e he => by
    by_contra hc
    push Not at hc
    exact he (h e hc.1 hc.2)⟩

theorem tile2_cover (a b : Direction 3) (ga gb : Tile.Construction.Prefix.Return.Port) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Prefix.Return.tile2 a ga b gb) :=
  cover_two a b _ fun e h1 h2 => by simp [Tile.Construction.Prefix.Return.tile2, h1, h2]

theorem reset_cover (p : Tile.Construction.Prefix.Stitch.ResetPhase)
    (i : Fin (Tile.Construction.Prefix.Stitch.points p).length) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Prefix.WorkingReset.resetTile p i) := by
  by_cases h : i.val + 1 < (Tile.Construction.Prefix.Stitch.points p).length
  · refine cover_two (Tile.Construction.Prefix.NativeReturn.toward
      (Tile.Construction.Prefix.Stitch.points p)[i.val]
        (if h0 : i.val = 0 then Tile.Construction.Prefix.WorkingReset.producer p
          else (Tile.Construction.Prefix.Stitch.points p)[i.val - 1]'(by omega)))
      (Tile.Construction.Prefix.NativeReturn.toward (Tile.Construction.Prefix.Stitch.points
          p)[i.val]
        ((Tile.Construction.Prefix.Stitch.points p)[i.val + 1]'h)) _ fun e h1 h2 => ?_
    simp only [Tile.Construction.Prefix.WorkingReset.resetTile]
    rw [if_neg h1, dif_pos h, if_neg h2]
  · refine cover_two (Tile.Construction.Prefix.NativeReturn.toward
      (Tile.Construction.Prefix.Stitch.points p)[i.val]
        (if h0 : i.val = 0 then Tile.Construction.Prefix.WorkingReset.producer p
          else (Tile.Construction.Prefix.Stitch.points p)[i.val - 1]'(by omega)))
      (Tile.Construction.Prefix.WorkingReset.finalDirection p) _ fun e h1 h2 => ?_
    simp only [Tile.Construction.Prefix.WorkingReset.resetTile]
    rw [if_neg h1, dif_neg h, if_neg h2]

theorem seal_serial_cover (p : Tile.Construction.Prefix.SealLN.Phase)
    (i : Fin (Tile.Construction.Prefix.SealLN.points p).length) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Prefix.SealLN.serialTile p i) := by
  by_cases h : i.val + 1 < (Tile.Construction.Prefix.SealLN.points p).length
  · refine cover_two (Tile.Construction.Prefix.NativeReturn.toward
      (Tile.Construction.Prefix.SealLN.points p)[i.val]
        ((Tile.Construction.Prefix.SealLN.points p)[i.val + 1]'h))
      (Tile.Construction.Prefix.NativeReturn.toward (Tile.Construction.Prefix.SealLN.points
          p)[i.val]
        (if h0 : i.val = 0 then Tile.Construction.Prefix.SealLN.producer p
          else (Tile.Construction.Prefix.SealLN.points p)[i.val - 1]'(by omega))) _ fun e h1 h2 =>
              ?_
    simp only [Tile.Construction.Prefix.SealLN.serialTile]
    rw [dif_pos h, if_neg h1, if_neg h2]
  · refine cover_two Tile.Checker.TreeStock.zp
      (Tile.Construction.Prefix.NativeReturn.toward (Tile.Construction.Prefix.SealLN.points
          p)[i.val]
        (if h0 : i.val = 0 then Tile.Construction.Prefix.SealLN.producer p
          else (Tile.Construction.Prefix.SealLN.points p)[i.val - 1]'(by omega))) _ fun e h1 h2 =>
              ?_
    simp only [Tile.Construction.Prefix.SealLN.serialTile]
    rw [dif_neg h, if_neg h1, if_neg h2]

/-- **The seam repair fixes every framed CHAIN role.** -/
theorem role_fixed (j : Fin 4) (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Passes.Lift.ChainStock.faces
        r)) =
      Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Passes.Lift.ChainStock.faces
          r) := by
  rcases r with (⟨p, i⟩ | first) | (r | r)
  · exact fixed_of_cover j _ (reset_cover p i)
  · apply fixed_of_zm
    cases first <;> simp [Tile.Construction.Passes.Lift.ChainStock.faces,
        Tile.Construction.Prefix.WorkingReset.faces,
      Tile.Construction.Prefix.WorkingReset.resetFork, zmD, Tile.Construction.Prefix.Return.xp,
          Tile.Construction.Prefix.Return.zm]
  · cases r with
    | fork =>
      apply fixed_of_zm
      simp [Tile.Construction.Passes.Lift.ChainStock.faces, Tile.Construction.Prefix.Return.faces,
          Tile.Construction.Prefix.Return.facesWith,
        Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.forkTile, zmD,
            Tile.Construction.Prefix.Return.zm]
    | entrance i =>
      apply fixed_of_cover
      show Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (fun e => (Tile.Construction.Prefix.Return.entranceTile i e).map
            Tile.Construction.Prefix.Return.spell)
      apply cover_map
      unfold Tile.Construction.Prefix.Return.entranceTile
      split_ifs <;> exact tile2_cover _ _ _ _
    | middle i =>
      apply fixed_of_cover
      show Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (fun e => (Tile.Construction.Prefix.Return.middleTile i e).map
            Tile.Construction.Prefix.Return.spell)
      apply cover_map
      unfold Tile.Construction.Prefix.Return.middleTile
      split_ifs <;> exact tile2_cover _ _ _ _
    | terminal i =>
      apply fixed_of_cover
      show Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (fun e => (Tile.Construction.Prefix.Return.terminalTile i e).map
            Tile.Construction.Prefix.Return.spell)
      apply cover_map
      unfold Tile.Construction.Prefix.Return.terminalTile
      split_ifs <;> exact tile2_cover _ _ _ _
  · cases r with
    | fork =>
      apply fixed_of_zm
      simp [Tile.Construction.Passes.Lift.ChainStock.faces, Tile.Construction.Prefix.SealLN.faces,
          Tile.Construction.Prefix.SealLN.typedFaces,
        Tile.Construction.Prefix.SealLN.forkTile, zmD, Tile.Checker.TreeStock.zm]
    | west i =>
      apply fixed_of_cover
      exact cover_map _ _ (seal_serial_cover _ _)
    | head i =>
      apply fixed_of_cover
      exact cover_map _ _ (seal_serial_cover _ _)
    | cap i =>
      by_cases h0 : i.val = 0
      · apply fixed_of_zp
        show (Tile.Construction.Prefix.SealLN.capTile i zpD).map
            Tile.Construction.Prefix.SealLN.spell = none
        simp [Tile.Construction.Prefix.SealLN.capTile, h0, zpD, Tile.Checker.TreeStock.zp]
      · apply fixed_of_cover
        show Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
          (fun e => (Tile.Construction.Prefix.SealLN.capTile i e).map
              Tile.Construction.Prefix.SealLN.spell)
        apply cover_map
        have : Tile.Construction.Prefix.SealLN.capTile i =
            Tile.Construction.Prefix.SealLN.serialTile .cap
                (Tile.Construction.Prefix.SealLN.capIndex i) := by
          funext e
          simp [Tile.Construction.Prefix.SealLN.capTile, h0]
        rw [this]
        exact seal_serial_cover _ _

theorem mem_zipWith_ex {α β γ : Type} (f : α → β → γ) :
    ∀ (l : List α) (l' : List β) (x : γ), x ∈ List.zipWith f l l' → ∃ a b, x = f a b
  | [], _, x, h => by simp at h
  | _ :: _, [], x, h => by simp at h
  | a :: l, b :: l', x, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, b, rfl⟩
    · exact mem_zipWith_ex f l l' x h

theorem chainMoves_eq (c : ReceiverContext code) :
    c.chainMoves = (walkMovesT c.C c.M).map
      (fun a => (c.place a.1, Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side a.2)) := by
  unfold ReceiverContext.chainMoves
  rw [walkMovesS_eq, List.map_map]
  rfl

end

end Tile.Construction.Chain.Render



end

-- source: Tile.Construction.Chain.ForkGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ForkGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Prefix.ProbeTailDrivers (pmS routeS)

variable {code : CanonicalTargetCode 2}

/-- The original strict source prefix is already part of this same role's
blocked set; no independent occupancy or material assumption is used. -/
theorem prior_mem_Blk {hcode : code.Valid} {hseed : code.seed.length = 1}
    (context : ReceiverContext code) (index : Fin context.chainMoves.length)
    (point : Position 3)
    (prior : point ∈ (context.chainMoves.take index.val).map Prod.fst) :
    point ∈ (AuthSource.receiver context (.chain index) : AuthSource code hcode hseed).Blk := by
  simp only [AuthSource.Blk, AuthSource.prior,
    Tile.Construction.Tower.PredCell.receiverPrior, Tile.Construction.Tower.PredCell.cellsBefore,
    List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr prior)

open Tile.Construction.Chain.Chain

end Tile.Construction.Chain.ForkGeometry



end

-- source: Tile.Construction.Intake.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ForwardBoundaries

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Chain.Render

open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT headA exitT)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2}

theorem exit_tile (n m : ℕ) :
    (exitT n m).2 = Tile.Construction.Probe.Lu.sourceLu false .head false := rfl

theorem exit_pos (n m : ℕ) :
    (exitT n m).1 = pos (32 * ((n : ℤ) - m) - 1) 18 (-13) := by
  change Tile.Construction.Chain.Chain.cellPos
    (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col ((n : ℤ) - m))
      (Tile.Construction.Chain.Chain.headE .X).cell) = _
  rw [Tile.Construction.Chain.Chain.headE_X]
  funext axis
  fin_cases axis <;>
    simp [Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
      Tile.Construction.Chain.Chain.col, Tile.Construction.Chain.Chain.Entry.cell, pos] <;> ring

theorem exit_fixed (s : Fin 4) (n m : ℕ) : Fixed s (exitT n m).2 := by
  unfold Fixed
  rw [exit_tile]
  apply fixed_of_zm
  change Tile.Construction.Probe.Lu.sourceLu false .head false zm ≠ none
  rw [Tile.Construction.Probe.Lu.sourceLu_zm] <;> simp

/-- Only the row-zero head is inspected; no PROBE/reset chain is reproved. -/
theorem probe_zero_head (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) :
    (c.probeMoves hcode hseed (0 : Fin (c.height + 1))).head? =
      some (p5Image c (exitT c.C c.M)) := by
  let S := simulator code hcode hseed
  let D := Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS c.side c.C c.M c.fields.ds 0
  let w := Tile.Construction.Probe.RowFrame.probeTail c.fields.ds 0
  let p := Position.translate (D.origin w.length)
    (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds 0)
      (pos (-1) 1 1))
  let pl : S.Placement :=
    ⟨p, Tile.Construction.Prefix.ProbeTailDrivers.luS c.side .even .head⟩
  have hstation : (D.stationSchedule S Tile.Construction.Prefix.ProbeState.State.head
      true w.length).head? = some pl := by
    rfl
  have hw : c.probeWord 0 = true :: w := by
    rfl
  have hraw : (D.passSchedule S Tile.Construction.Prefix.ProbeState.State.head
      (c.probeWord 0)).head? = some pl := by
    have hcons : D.passSchedule S Tile.Construction.Prefix.ProbeState.State.head (true :: w) =
        D.stationSchedule S Tile.Construction.Prefix.ProbeState.State.head true w.length ++
          D.passSchedule S (Tile.Construction.Prefix.ProbeState.step .head true).2 w := rfl
    rw [hw, hcons, List.head?_append, hstation]
    rfl
  have hp : p = (exitT c.C c.M).1 := by
    rw [exit_pos]
    change Position.translate (D.origin w.length)
      (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds 0)
        (pos (-1) 1 1)) =
      pos (32 * ((c.C : ℤ) - c.M) - 1) 18 (-13)
    funext axis
    rw [Position.translate_apply, Position.translate_apply,
      Tile.Construction.Passes.Driver.Driver.origin_apply]
    fin_cases axis <;>
      simp [D, Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS,
          Tile.Construction.Passes.Driver.Driver.offset,
        Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS,
            Tile.Construction.Probe.RowFrame.rowOffset,
        Tile.Construction.Probe.RowFrame.rowParity, w, pos] <;> ring
  have ht : pl.tile = (p5Image c (exitT c.C c.M)).2 := by
    change Tile.Construction.Prefix.ProbeTailDrivers.luS c.side .even .head =
      Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side (exitT c.C c.M).2
    rw [exit_tile]
    change Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side
        (Tile.Construction.FrameZero.Probe.repair
          (Tile.Construction.Probe.Lu.sourceLu false .head false)) =
      Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side
        (Tile.Construction.Probe.Lu.sourceLu false .head false)
    exact congrArg (Tile.Construction.Prefix.ProbeTailDrivers.renderS c.side)
      (Tile.Construction.Probe.Lu.sourceLu_repair false .head false)
  have hm : (c.place pl.position, pl.tile) = p5Image c (exitT c.C c.M) :=
    Prod.ext (congrArg c.place hp) ht
  unfold ReceiverContext.probeMoves
  change ((D.passSchedule S Tile.Construction.Prefix.ProbeState.State.head
      (c.probeWord 0)).map
        (fun x : S.Placement => (c.place x.position, x.tile))).head? = _
  rw [List.head?_map, hraw]
  change some (c.place pl.position, pl.tile) = some (p5Image c (exitT c.C c.M))
  exact congrArg some hm

end

end Tile.Construction.Intake.ForwardBoundaries

namespace Tile.Construction.Intake.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Prefix.ProbeState (State step)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Intake.Parents



end

-- source: Tile.Construction.Select.SeamLifts
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

end SeedShape

end

end Tile.Construction.Select.SeamLifts



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

/-- The inherited HEAD witness of a receiver successor (a successor never re-enters the
initial Q6 role). -/
theorem receiver_rootBound (context : ReceiverContext code)
    (before after : ReceiverRole hcode hseed context)
    (hs : (prevOf T c hc p hp).source = .receiver context before)
    (edge : ReceiverEdge before after) :
    (AuthSource.receiver context after : AuthSource code hcode hseed).RootBound history c := by
  have hroot := (prevOf T c hc p hp).root_bound
  rw [hs] at hroot
  obtain ⟨⟨head, href, hle, hhp, hht⟩, -⟩ := hroot
  refine ⟨⟨head, href, le_trans hle (le_of_lt hp), hhp, hht⟩, ?_⟩
  cases edge with
  | q6 c' i j next =>
    intro _ hj
    exact absurd (hj ▸ next) (by omega)
  | q6Column c' d i j column last first =>
    intro hd _
    exact absurd (hd ▸ column) (by omega)
  | _ => trivial

include hpar in
/-- **Receiver source-lift half.** Every receiver successor of the parent's registered role
whose move is the actual node admits `c`. -/
theorem receiver_lift (context : ReceiverContext code)
    (before after : ReceiverRole hcode hseed context)
    (hs : (prevOf T c hc p hp).source = .receiver context before)
    (edge : ReceiverEdge before after)
    (node : after.move = ((history.placement c).position, (history.placement c).tile)) :
    Admitted raw c (prevOf T c hc) := by
  apply admit_birth raw c p hp (prevOf T c hc) hpar (.receiver context after) node trivial
    (receiver_rootBound T c hc p hp context before after hs edge) trivial
  · rw [hs]
    exact AuthSourceEdge.receiver context before after edge
  · intro d h
    cases h

include hpar in
/-- **Receiver interior registration.** A birth whose parent is registered as a receiver role
with the receiver contact is admitted. -/
theorem receiver_interior (context : ReceiverContext code)
    (before : ReceiverRole hcode hseed context)
    (hs : (prevOf T c hc p hp).source = .receiver context before)
    (contact : ReceiverContact context before) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨hq, hstock, hbond, hfree⟩ := birth_contact T c hc p hp hpar
  rw [hs] at hq hbond hfree
  change (history.placement c).position = nbr before.move.1 _ at hq
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw before.move.2
      _ _ at hbond
  rcases contact _ _ hstock hbond with hblk | ⟨after, edge, hmove⟩
  · rw [← hq] at hblk
    exact absurd hblk hfree
  · rw [← hq] at hmove
    exact receiver_lift T c hc p hp hpar context before after hs edge hmove

end Receiver

end

end Tile.Construction.Select.InteriorLift



end

-- source: Tile.Construction.Chain.Registration
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Select.InteriorLift Tile.Construction.Tower.PredCell

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Chain.ProbeTailRouteChain (Ann walkA walkMovesT exitT exitA WalkRel NodeRel EntryBlocked chainBlockers routeA pmA)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)

open Tile.Construction.Family.OwnedFrame (turnJ)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Every annotated CHAIN occurrence is a CHAIN role. -/
theorem routeA_role :
    ∀ (xs : List (Tile.Construction.Prefix.Q6serGen.CKind × ℤ)) (a : Ann), a ∈ routeA xs →
      ∃ r : Tile.Construction.Passes.Lift.ChainStock.Role, a.node = .role r
  | [], a, h => by simp [routeA] at h
  | y :: ys, a, h => by
    rw [routeA, List.mem_append] at h
    rcases h with h | h
    · unfold pmA at h
      obtain ⟨_, r, rfl⟩ := Tile.Construction.Chain.Render.mem_zipWith_ex _ _ _ _ h
      exact ⟨r, rfl⟩
    · exact routeA_role ys a h

theorem walk_role (n m : ℕ) (k : ℕ) (hk : k < (walkA n m).length) :
    ∃ r : Tile.Construction.Passes.Lift.ChainStock.Role, ((walkA n m)[k]).node = .role r :=
  routeA_role _ _ (List.getElem_mem hk)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem chain_moves_walk (context : ReceiverContext code) :
    context.chainMoves = (walkA context.C context.M).map
      (fun a => (context.place a.pos, Tile.Construction.Prefix.ProbeTailDrivers.renderS context.side
                  (nodeTile a.node))) := by
  rw [Tile.Construction.Chain.Render.chainMoves_eq]
  unfold walkMovesT
  rw [List.map_map]
  rfl

theorem chain_length (context : ReceiverContext code) :
    context.chainMoves.length = (walkA context.C context.M).length := by
  rw [chain_moves_walk, List.length_map]

theorem chain_get (context : ReceiverContext code) (k : ℕ)
    (hk : k < context.chainMoves.length) :
    context.chainMoves[k] =
      (context.place ((walkA context.C context.M)[k]'(by rw [← chain_length]; exact hk)).pos,
        Tile.Construction.Prefix.ProbeTailDrivers.renderS context.side
          (nodeTile ((walkA context.C context.M)[k]'(by rw [← chain_length]; exact hk)).node)) := by
  have hw : k < (walkA context.C context.M).length := by rw [← chain_length]; exact hk
  have h := congrArg (fun l => l[k]?) (chain_moves_walk context)
  rw [List.getElem?_map, List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hk] at h
  exact Option.some.inj h

/-- The installed tile of a CHAIN role is its framed role tile. -/
theorem render_role (context : ReceiverContext code)
    (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    Tile.Construction.Prefix.ProbeTailDrivers.renderS context.side (nodeTile (.role r)) =
      Tile.Construction.Frames.Frozen.tile context.turn
          (Tile.Construction.Passes.Lift.ChainStock.faces r) :=
  Tile.Construction.Chain.Render.role_fixed (context.side + 2) r

theorem place_nbr (context : ReceiverContext code) (p : Position 3) (d : Direction 3) :
    nbr (context.place p) (turnJ context.turn d) = context.place (nbr p d) :=
  (Tile.Construction.Intake.Chain.place_step context p d).symm

/-- A CHAIN blocker, placed, is a receiver need of every CHAIN role. -/
theorem blocker_mem_Blk (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (p : Position 3) (hp : p ∈ Tile.Construction.Chain.Chain.blockerSet context.C context.M) :
    context.place p ∈
      (AuthSource.receiver context (.chain i) : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  change _ ∈ (needs hcode hseed (.receiver context .chain)).map Need.position
  unfold needs
  have need : (⟨.cut, context.place p⟩ : Need) ∈
      receiverNeeds hcode hseed context .chain := by
    unfold receiverNeeds
    exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩
  exact List.mem_map.mpr ⟨_, need, rfl⟩

/-- A placed earlier walk cell is a source-earlier CHAIN move. -/
theorem walk_prior_mem_Blk (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (p : Position 3) (hp : p ∈ ((walkA context.C context.M).take i.val).map Ann.pos) :
    context.place p ∈
      (AuthSource.receiver context (.chain i) : AuthSource code hcode hseed).Blk := by
  apply Tile.Construction.Chain.ForkGeometry.prior_mem_Blk context i
  have key : ∀ k : ℕ, p ∈ ((walkA context.C context.M).take k).map Ann.pos →
      context.place p ∈ (context.chainMoves.take k).map Prod.fst := by
    intro k hk
    rw [chain_moves_walk, ← List.map_take, List.map_map]
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  exact key i.val hp

theorem frame_blocked_mem_Blk (context : ReceiverContext code)
    (i : Fin context.chainMoves.length) (p : Position 3)
    (hp : p ∈ chainBlockers context.C context.M ∨
      p ∈ ((walkA context.C context.M).take i.val).map Ann.pos) :
    context.place p ∈
      (AuthSource.receiver context (.chain i) : AuthSource code hcode hseed).Blk := by
  rcases hp with hp | hp
  · exact blocker_mem_Blk context i p hp
  · exact walk_prior_mem_Blk context i p hp

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Chain.Registration



end

-- source: Tile.Construction.Chain.ProbeRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Select.InteriorLift Tile.Construction.Tower.PredCell

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Chain.Registration

open Tile.Construction.Chain.ProbeTailRouteChain (Ann walkA walkMovesT exitT exitA chainBlockers)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Chain.Render (zmD zpD)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

section NewTiles

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem launch_eq : launchS = Tile.Construction.Prefix.ProbeReader.labelSpell launchLabel := rfl

theorem launch_ne_query (turn : Fin 4) (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn launchS ≠
        Tile.Construction.Family.F0DelayTagged.render (g, j) :=
  ((probe_label_head launchLabel).frame turn).ne_query (foreign_query_rendered μ p g hg j)

theorem launch_ne_final (turn : Fin 4) (a : Params) (j : Fin 4)
    (d : Direction 3) (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d, l)) :
    Tile.Construction.Frames.Frozen.label turn launchS ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j := by
  obtain ⟨ph, bit, first, final, hk⟩ := key_deposit a
  rw [hk] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply launch_ne_query turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl ⟨.deposit ph bit first false, by rfl, rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply launch_ne_query turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem new_no_launch (turn : Fin 4) (a : Params) (j : Fin 4)
    (i : Fin (newPoints a).length) (e : Direction 3) :
    newTile a j i e ≠ some (Tile.Construction.Frames.Frozen.label turn launchS) := by
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_, _, hspell⟩ | ⟨n, hfresh⟩ | ⟨d, l, hf, _, hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact launch_ne_query turn a.1 a.2.1 _
      (Or.inl ⟨key a, Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a, rfl⟩) j hspell
  · have hold : Tile.Construction.Frames.Frozen.tile turn exitTileT ∈
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ (exit_mem_U5 turn)
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      (Tile.Construction.Frames.Frozen.tile turn exitTileT) hold Tile.Checker.TreeStock.zm
      (Tile.Construction.Frames.Frozen.label turn launchS)
      (Tile.Construction.Probe.Lu.framed_sourceLu_zm turn false .head false) hfresh.symm
  · exact launch_ne_final turn a j d l hf hspell

theorem N_no_launch (turn : Fin 4) (x : PhysicalTile 3 String) (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn launchS) := by
  obtain ⟨a, j, i, rfl⟩ := (mem_N_iff x).mp hx
  exact new_no_launch turn a j i e

end NewTiles

theorem platSystem_on : Tile.Construction.Probe.TailOwnPlatform.OnPlatform platSystem where
  tileSet _ := Iff.rfl
  bond := Tile.Construction.Native.RotatedRef.pos_bond_iff
      Tile.Construction.Platform.TileNumbering.glue (fun _ => Nat.one_pos)

theorem own_turn_zp (j : Fin 4) : Tile.Construction.FrameZero.ProbeTailOwnFibre.turn j zpD =
    zpD := by
  fin_cases j <;> rfl

/-- The decoded PROBE receiver of the launch label: the even HEAD LU on `zm`. -/
theorem launch_recv :
    Tile.Construction.FrameZero.ProbeTailRouteProbeChain.Recv
        (Tile.Construction.Prefix.ProbeReader.rawTile false .head false .lu)
      zpD.opposite launchLabel :=
  ⟨rfl, rfl, rfl⟩

theorem lu_mem_TS :
    Tile.Construction.Prefix.ProbeReader.rawTile false .head false .lu ∈
        Tile.Construction.FrameZero.ProbeTailRouteProbeChain.TS :=
  Tile.Construction.Family.Family.mem_stock.mpr ⟨Tile.Construction.Probe.Lu.luIndex false .head
      false,
    Tile.Construction.Probe.Lu.stationTile_luIndex false .head false⟩

theorem lu_map :
    Tile.Construction.FrameZero.ProbeTailProbeMappedCore.mapTile
        (Tile.Construction.Prefix.ProbeReader.rawTile false .head false .lu) =
      exitTileT :=
  Tile.Construction.Probe.Lu.sourceLu_repair false .head false

/-- **The U5 receivers of the launch label.** -/
theorem U5_launch_receiver (turn : Fin 4) (u : PhysicalTile 3 String)
    (hu : u zpD = some launchS) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hface : x zmD = some (Tile.Construction.Frames.Frozen.label turn launchS)) :
    x = Tile.Construction.Probe.TailOwnPlatform.inst turn exitTileT := by
  have hinst : Tile.Construction.Probe.TailOwnPlatform.inst turn u
      (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn zpD) =
      some (Tile.Construction.Frames.Frozen.label turn launchS) :=
    Tile.Construction.FrameZero.ProbeTailOwnFibre.inst_face turn u zpD launchS
      (Tile.Construction.Chain.ProbeTailProbeWorldConnector.probe_closed launchLabel) hu
  have hmem : x ∈ incomingTiles platSystem (Tile.Construction.Probe.TailOwnPlatform.inst turn u)
      (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn zpD) := by
    rw [Tile.Construction.Probe.TailOwnPlatform.mem_incoming platSystem_on, hinst]
    refine ⟨hx, ?_, rfl⟩
    rw [own_turn_zp]
    exact hface
  have hclass := Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn launchLabel
  rw [Tile.Construction.Probe.TailOwnPlatform.platform_fibre platSystem_on turn u zpD launchS hu
    (Tile.Construction.Chain.ProbeTailProbeWorldConnector.probe_closed launchLabel) hclass
    (fun k hk => Tile.Construction.Family.ProbeTailOwnForeign.foreign_absent k hk _
      (Tile.Construction.FrameZero.ProbeTailOwnClass.p5Cls_append _ _ hclass))
    (fun j' => Tile.Construction.Family.FProbe.probe_absent j' turn launchLabel)] at hmem
  rw [launch_eq, Tile.Construction.FrameZero.ProbeTailProbeMappedFibre.base_decoded_fibre _ _ _
      launch_recv lu_mem_TS,
    Tile.Construction.FrameZero.ProbeTailProbeMappedFibre.q6e_decoded_fibre _ _ _ launch_recv
        lu_mem_TS,
    Finset.union_self, Finset.image_singleton, Finset.mem_singleton, lu_map] at hmem
  exact hmem

/-- **Whole-U* launch receiver.** Every U* tile carrying the framed launch label on the image of
`zm` is the framed PROBE exit LU. -/
theorem star_launch_receiver (turn : Fin 4) (u : PhysicalTile 3 String)
    (hu : u zpD = some launchS) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hface : x zmD = some (Tile.Construction.Frames.Frozen.label turn launchS)) :
    x = Tile.Construction.Frames.Frozen.tile turn exitTileT := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff x).mp hx with
      ⟨hold, _⟩ | hnew
  · rw [U5_launch_receiver turn u hu x hold hface]
    apply Tile.Construction.Chain.Render.fixed_of_zm
    change Tile.Construction.Probe.Lu.sourceLu false .head false zmD ≠ none
    rw [show zmD = Tile.Checker.TreeStock.zm from rfl, Tile.Construction.Probe.Lu.sourceLu_zm]
    simp
  · exact absurd hface (N_no_launch turn x hnew _)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem probe_zero_pos (context : ReceiverContext code) :
    0 < (context.probeMoves hcode hseed (0 : Fin (context.height + 1))).length := by
  have h := Tile.Construction.Intake.ForwardBoundaries.probe_zero_head hcode hseed context
  cases hl : context.probeMoves hcode hseed (0 : Fin (context.height + 1)) with
  | nil =>
    rw [hl] at h
    cases h
  | cons a l => simp

theorem probe_zero_get (context : ReceiverContext code)
    (h0 : 0 < (context.probeMoves hcode hseed (0 : Fin (context.height + 1))).length) :
    (context.probeMoves hcode hseed (0 : Fin (context.height + 1)))[0] =
      Tile.Construction.Intake.ForwardBoundaries.p5Image context (exitT context.C context.M) := by
  have h := Tile.Construction.Intake.ForwardBoundaries.probe_zero_head hcode hseed context
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at h
  exact Option.some.inj h

/-- **Receiver contact of the last CHAIN role.** -/
theorem chain_probe_contact (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (hlast : i.val + 1 = context.chainMoves.length) :
    ReceiverContact (hcode := hcode) (hseed := hseed) context (.chain i) := by
  intro e x hx hpos
  have hwi : i.val + 1 = (walkA context.C context.M).length := by
    rw [← chain_length]; exact hlast
  obtain ⟨r, hr⟩ := walk_role context.C context.M i.val (by omega)
  have hparent : (ReceiverRole.chain i : ReceiverRole hcode hseed context).move =
      (context.place ((walkA context.C context.M)[i.val]'(by omega)).pos,
        Tile.Construction.Frames.Frozen.tile context.turn
            (Tile.Construction.Passes.Lift.ChainStock.faces r)) := by
    change context.chainMoves.get i = _
    rw [List.get_eq_getElem, chain_get context i.val i.isLt, hr, render_role]
  rw [hparent] at hpos ⊢
  dsimp only at hpos ⊢
  obtain ⟨d, rfl⟩ : ∃ d : Direction 3, e = turnJ context.turn d :=
    ⟨(turnJ context.turn).symm e, by simp⟩
  rw [place_nbr]
  obtain ⟨label, parentFace, childFace⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  rw [Tile.Construction.Family.OwnedFrame.tile_face] at parentFace
  obtain ⟨l0, hl0, hlab⟩ := Option.map_eq_some_iff.mp parentFace
  have hl0' := hl0
  rw [Tile.Construction.Prefix.ProbeTailRouteChainTyped.faces_eq] at hl0'
  change ((Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW r) d).map spellW = some l0 at hl0'
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hl0'
  rcases Tile.Construction.Prefix.ProbeTailRouteChainTyped.ioT_cases _ _ _ _ _ hw with
      ⟨hin, -⟩ | hout
  · -- the input face
    left
    have hentry := walk_entry context.C context.M i.val (by omega)
    rw [hr] at hentry
    change nbr _ (Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF r) ∈ _ ∨
      nbr _ (Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF r) ∈ _ at hentry
    rw [← hin] at hentry
    exact frame_blocked_mem_Blk context i _ hentry
  · obtain ⟨q, hq, hqw, hqf⟩ := Tile.Construction.Prefix.ProbeTailRouteChainReceiver.output_target
      hout
    rcases zero_contact_last context.C context.M i.val hwi r hr d w hl0 q hq hqw hqf with
      hblk | ⟨hposEq, htileEq⟩
    · left
      exact frame_blocked_mem_Blk context i _ hblk
    · right
      -- the receiver of the exit face is the exit node: the wire is the launch, the face `zp`
      have hqe : (Node.exit : Node) = q :=
        Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_eq_of_receiver_face hq (by
          change nodeTile Node.exit (nodeInF q) = _
          rw [show nodeTile Node.exit = nodeTile q from htileEq.symm,
            Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_input, hqw])
      subst hqe
      have hwl : w = .launch := hqw.symm
      subst hwl
      have hdz : d = zpD := by
        have h := congrArg Direction.opposite hqf
        rw [Direction.opposite_opposite] at h
        exact h.symm
      subst hdz
      have hchild : x zmD = some (Tile.Construction.Frames.Frozen.label context.turn launchS) := by
        have h := childFace
        rw [Tile.Construction.Chain.Render.turnJ_zp, ← hlab] at h
        exact h
      have hxt := star_launch_receiver context.turn _ hl0 x hx hchild
      have h0 := probe_zero_pos (hcode := hcode) (hseed := hseed) context
      refine ⟨.probe 0 ⟨0, h0⟩, ReceiverEdge.chainProbe i 0 ⟨0, h0⟩ hlast rfl rfl, ?_⟩
      change (context.probeMoves hcode hseed 0).get ⟨0, h0⟩ = _
      rw [List.get_eq_getElem, probe_zero_get context h0, hxt, hposEq]
      unfold Tile.Construction.Intake.ForwardBoundaries.p5Image
      congr 1
      exact Tile.Construction.Intake.ForwardBoundaries.exit_fixed context.side context.C context.M

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Last CHAIN parent.** A birth whose registered raw parent is the last CHAIN role of a
receiver context is admitted (as the first move of PROBE row 0). -/
theorem raw_chain_probe_admitted_proof (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (hlast : i.val + 1 = context.chainMoves.length)
    (hs : (prevOf T c hc p hp).source = .receiver context (.chain i)) :
    Admitted raw c (prevOf T c hc) :=
  receiver_interior T c hc p hp hpar context (.chain i) hs (chain_probe_contact context i hlast)

end

end Tile.Construction.Chain.ProbeRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Chain in
open Tile.Construction.Chain.ProbeRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Chain.ProbeTailRouteChain (Ann walkA walkMovesT exitT exitA chainBlockers) in
open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT) in
open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Chain.Render (zmD zpD) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.DepositRepairStock in
open Tile.Construction.Passes.Delay.DepositPrefixForeign in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (hlast : i.val + 1 = context.chainMoves.length)
    (hs : (prevOf T c hc p hp).source = .receiver context (.chain i)),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Chain.ProbeRegistration.raw_chain_probe_admitted_proof
end
