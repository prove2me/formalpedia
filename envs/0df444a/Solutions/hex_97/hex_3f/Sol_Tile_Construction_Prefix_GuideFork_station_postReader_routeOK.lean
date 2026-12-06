-- Prove2me | solution 1 for Tile.Construction.Prefix.GuideFork.station_postReader_routeOK
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:33:13.18463+00:00
-- url     : https://prove2.me/submissions/acbf1568-7948-49cd-b849-be10fb13ece5

import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Theorems.hex_f5.hex_57.Thm_Tile_Construction_Prefix_ReturnLocalStep_store_return_routeOK
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic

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

-- source: Tile.Construction.Prefix.Transition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.State

theorem trigger_iff (s : State) (b : Bool) :
    isTrigger s b = true ↔
      ∃ p : Prefix bodyWords, s = .body p ∧ p.1 = [false, false] ∧ b = false := by
  cases s <;> simp [isTrigger]

end Tile.Construction.Prefix.Transition



end

-- source: Tile.Construction.Prefix.ReturnLoTransition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnLoTransition

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

theorem symbolStep_normal (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    symbolStep words options p b output cont finish=
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => (b,.bad)
      | some w => if h : p.1 ++ [b] ∈ prefixes words then
          ((output w).getD p.1.length b,cont ⟨p.1 ++ [b],h⟩)
        else ((output w).getD p.1.length b,finish w) := rfl

/-- A symbol step fails, extends exactly the observed prefix, or finishes. -/
theorem symbolStep_next_cases (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).2=.bad ∨
    (∃ h : p.1 ++ [b] ∈ prefixes words,
      (symbolStep words options p b output cont finish).2=cont ⟨p.1 ++ [b],h⟩) ∨
    (∃ w,(symbolStep words options p b output cont finish).2=finish w) := by
  rw [symbolStep_normal]
  split
  · exact Or.inl rfl
  · rename_i w hw
    split_ifs with hp
    · exact Or.inr (Or.inl ⟨hp,rfl⟩)
    · exact Or.inr (Or.inr ⟨w,rfl⟩)

theorem emptyBody_ne_entryPrefix : emptyBody ≠ entryPrefix := by
  intro h
  have hv := congrArg Subtype.val h
  simp [emptyBody, entryPrefix] at hv

theorem append_entry (p : List Bool) (b : Bool)
    (h : p ++ [b]=[false,false,false]) : p=[false,false] ∧ b=false := by
  cases p with
  | nil => simp at h
  | cons a p =>
      cases p with
      | nil => simp at h
      | cons c p =>
          cases p with
          | nil =>
              simp only [List.cons_append,List.nil_append,List.cons.injEq,and_true] at h
              simpa [h.1,h.2.1,h.2.2]
          | cons d p =>
              have hl := congrArg List.length h
              simp at hl

theorem symbol_entry_cont {words : Finset Word} {options : List Word}
    {p : Prefix words} {b : Bool} {output : Word → Word}
    {cont : Prefix words → State} {finish : Word → State}
    (hn : (symbolStep words options p b output cont finish).2=.body entryPrefix)
    (hf : ∀ w,finish w≠.body entryPrefix) :
    ∃ h : p.1 ++ [b] ∈ prefixes words,cont ⟨p.1 ++ [b],h⟩=.body entryPrefix := by
  rcases symbolStep_next_cases words options p b output cont finish with he | ⟨hp,he⟩ | ⟨w,he⟩
  · rw [hn] at he; cases he
  · exact ⟨hp,he.symm.trans hn⟩
  · exact False.elim (hf w (he.symm.trans hn))

/-- Only the BODY-prefix continuation can enter the nonempty prefix 000.
The proof splits control constructors and inverts symbolStep; no state census. -/
theorem entry_predecessor (s : State) (b : Bool)
    (hnext : (step s b).2=.body entryPrefix) : isTrigger s b=true := by
  cases s <;> simp only [step] at hnext
  all_goals first
    | (solve | cases b <;> cases hnext)
    | (obtain ⟨hp,he⟩ := symbol_entry_cont hnext (by
         intro w
         first | (solve | simp [emptyBody_ne_entryPrefix]) | (split_ifs <;> simp [emptyBody_ne_entryPrefix]))
       first
       | (solve | simp [entryPrefix] at he)
       | (simp only [State.body.injEq] at he
          have hv := congrArg Subtype.val he
          obtain ⟨hprefix,hbit⟩ := append_entry _ _ hv
          simp [isTrigger,hprefix,hbit]))

/-- A trigger's actual source transition enters precisely BODY prefix 000. -/
theorem trigger_next_entry (s : State) (b : Bool) (ht : isTrigger s b=true) :
    (step s b).2=.body entryPrefix := by
  obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp ht
  simp only [step]
  rw [symbolStep_normal]
  have hh : (bodyOptions.filter fun w => p.1 ++ [false] <+: w).head?=
      some (separatorWord false) := by rw [hp]; rfl
  rw [hh]
  have hm : p.1 ++ [false] ∈ prefixes bodyWords := by
    rw [hp]
    exact separator_prefix_mem ⟨3,by decide⟩
  dsimp only
  rw [dif_pos hm]
  apply congrArg State.body
  apply Subtype.ext
  simpa [entryPrefix] using congrArg (fun xs => xs ++ [false]) hp

/-- LO successor equality preserves the trigger patch. No predecessor
injectivity is assumed; both transitions are inverted through the prefix grammar. -/
theorem isTrigger_eq_of_next_eq (s s' : State) (b b' : Bool)
    (hn : (step s b).2=(step s' b').2) : isTrigger s b=isTrigger s' b' := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro ht
    apply entry_predecessor s' b'
    rw [← hn]
    exact trigger_next_entry s b ht
  · intro ht
    apply entry_predecessor s b
    rw [hn]
    exact trigger_next_entry s' b' ht

end Tile.Construction.Prefix.ReturnLoTransition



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

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

end KernelSnapshot

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Backwrite
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Backwrite

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- The bounds of every source segment. -/
theorem segBounds_of_mem {ab : Pt × Pt} (h : ab ∈ waypoints.zip waypoints.tail) :
    max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 ∧
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).1 ab.2.1 ≤ 8 ∧
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 ≤ 25 ∧
      -98 ≤ min (Tile.Geometry.Segments.firstStep ab.1 ab.2).1 ab.2.1 ∧
      ∀ c ∈ offCells, boxOff (Tile.Geometry.Segments.firstStep ab.1 ab.2) ab.2 c = true := by
  have h0 := profile_ok
  simp only [profile, Bool.and_eq_true, List.all_eq_true] at h0
  have hs := h0.1 ab h
  simp only [segBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  exact ⟨hs.1.1.1.1.1, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2⟩

end Tile.Construction.Prefix.Backwrite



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

/-- Exact marker source identity, retaining all ninety roles. Only the new
one-cell LO-to-role-zero segment is reduced; the other segments stay opaque. -/
theorem marker_source_segments :
    Tile.Construction.Prefix.Tail.markerPoints =
      (markerCorners.zip markerCorners.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  rfl

/-- The sixty-three guide roles and their fork are exactly the half-open source
segments after LO. This identity leaves the segment interpolator opaque. -/
theorem guide_source_segments :
    Tile.Construction.Prefix.Guide.guidePoints.drop 1 =
      (guideCorners.zip guideCorners.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  exact polyline_drop_one_eq_pairSegments guideCorners

/-- The eight original BACKWRITE pieces meet at shared source waypoints. Their
concatenation is the single seventy-eight-segment source path, not a cell table. -/
theorem backwrite_source_segments :
    Tile.Construction.Prefix.Backwrite.backwritePoints =
      (Tile.Construction.Prefix.Backwrite.waypoints.zip
          Tile.Construction.Prefix.Backwrite.waypoints.tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
  unfold Tile.Construction.Prefix.Backwrite.backwritePoints
  simp only [Tile.Construction.Prefix.Backwrite.part0, Tile.Construction.Prefix.Backwrite.part1,
    Tile.Construction.Prefix.Backwrite.part2, Tile.Construction.Prefix.Backwrite.part3,
    Tile.Construction.Prefix.Backwrite.part4, Tile.Construction.Prefix.Backwrite.part5,
    Tile.Construction.Prefix.Backwrite.part6, Tile.Construction.Prefix.Backwrite.part7,
    Tile.Construction.Prefix.Backwrite.part, polyline_drop_one_eq_pairSegments]
  simp only [← List.flatMap_append]
  congr 1

/-- Nine marker segment boxes are disjoint, including the preserved role-zero
segment. This finite check is over source corners, not ninety source cells. -/
theorem marker_segments_apart :
    (markerCorners.zip markerCorners.tail).Pairwise SegmentApart := by decide

/-- Twelve guide segment boxes are disjoint, including the final fork. -/
theorem guide_segments_apart :
    (guideCorners.zip guideCorners.tail).Pairwise SegmentApart := by decide

/-- Seventy-eight BACKWRITE segment boxes are disjoint. The checked objects are
source corner intervals; the 534 interpolated cells are never enumerated here. -/
theorem backwrite_segments_apart :
    (Tile.Construction.Prefix.Backwrite.waypoints.zip
        Tile.Construction.Prefix.Backwrite.waypoints.tail).Pairwise
      SegmentApart := by decide

/-- The actual ninety-cell marker source path has no repeated position. This
supplies the prefix-freshness invariant for its post-LO route. -/
theorem markerPoints_nodup : Tile.Construction.Prefix.Tail.markerPoints.Nodup := by
  rw [marker_source_segments]
  exact pairSegments_nodup _ marker_segments_apart

/-- The actual guide roles and final fork have no repeated position after LO. -/
theorem guidePoints_drop_one_nodup : (Tile.Construction.Prefix.Guide.guidePoints.drop 1).Nodup := by
  rw [guide_source_segments]
  exact pairSegments_nodup _ guide_segments_apart

/-- The actual 534-cell BACKWRITE source path has no repeated position. This
supplies the prefix-freshness invariant for the trigger detour. -/
theorem backwritePoints_nodup : Tile.Construction.Prefix.Backwrite.backwritePoints.Nodup := by
  rw [backwrite_source_segments]
  exact pairSegments_nodup _ backwrite_segments_apart

/-- The double source stays in its fixed x/z rectangle. Its three arithmetic
runs and three explicit turning cells establish this without role enumeration. -/
theorem doublePoints_rectangle (y : Int) (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.Tail.doublePoints y) :
    2 ≤ q.1 ∧ q.1 ≤ 4 ∧ -14 ≤ q.2.2 ∧ q.2.2 ≤ -1 := by
  simp only [Tile.Construction.Prefix.Tail.doublePoints, List.mem_append] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := List.mem_range.mp hk
    dsimp
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := List.mem_range.mp hk
    dsimp
    omega
  · simp only [List.mem_singleton] at hq
    subst q
    norm_num
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := List.mem_range.mp hk
    dsimp
    omega

/-- Every marker cell is below the plane occupied by the preceding native
return and the non-double station prefix. -/
theorem marker_z_neg (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) : q.2.2 <
    0 := by
  have hb : ∀ ab ∈ markerCorners.zip markerCorners.tail,
      max (firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 := by decide
  rw [marker_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact lt_of_le_of_lt hr.2.2.2.2.2 (hb ab hab)

/-- Every trigger-detour source cell has negative z. The trigger's no-tail
transition removes the double rectangle from its incoming occupied prefix. -/
theorem backwrite_z_neg (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    q.2.2 < 0 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.Backwrite.waypoints.zip
      Tile.Construction.Prefix.Backwrite.waypoints.tail,
      max (firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 :=
    fun _ hab => (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).1
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact lt_of_le_of_lt hr.2.2.2.2.2 (hb ab hab)

/-- The marker turns across the double path's x range only below its z range.
This separates all ninety marker cells from either written-bit double path. -/
theorem marker_avoids_double_rectangle (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) :
    q.1 < 2 ∨ 4 < q.1 ∨ q.2.2 < -14 ∨ -1 < q.2.2 := by
  have hb : ∀ ab ∈ markerCorners.zip markerCorners.tail,
      max (firstStep ab.1 ab.2).1 ab.2.1 < 2 ∨
      4 < min (firstStep ab.1 ab.2).1 ab.2.1 ∨
      max (firstStep ab.1 ab.2).2.2 ab.2.2.2 < -14 ∨
      -1 < min (firstStep ab.1 ab.2).2.2 ab.2.2.2 := by decide
  rw [marker_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hb := hb ab hab
  simp only [InBox, Tile.Geometry.Segments.InBox] at hr
  rcases hb with hb | hb | hb | hb <;> omega

/-- All guide cells and the fork lie at x at least eight and nonnegative z.
These bounds separate them from native return and either negative-z detour. -/
theorem guide_bounds (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Guide.guidePoints.drop 1) :
    8 ≤ q.1 ∧ 0 ≤ q.2.2 := by
  have hb : ∀ ab ∈ guideCorners.zip guideCorners.tail,
      8 ≤ min (firstStep ab.1 ab.2).1 ab.2.1 ∧
      0 ≤ min (firstStep ab.1 ab.2).2.2 ab.2.2.2 := by decide
  rw [guide_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact ⟨le_trans (hb ab hab).1 hr.1, le_trans (hb ab hab).2 hr.2.2.2.2.1⟩

/-- Both explicit fork blockers are outside all guide source segment boxes.
The selected blocker is already present before the station starts. -/
theorem guide_avoids_blockers (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Guide.guidePoints.drop
    1) :
    q ≠ (31,1,1) ∧ q ≠ (31,2,0) := by
  have hb : ∀ ab ∈ guideCorners.zip guideCorners.tail,
      ¬ InBox (firstStep ab.1 ab.2) ab.2 (31,1,1) ∧
      ¬ InBox (firstStep ab.1 ab.2) ab.2 (31,2,0) := by
    decide
  rw [guide_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  constructor
  · intro he
    exact (hb ab hab).1 (he ▸ hr)
  · intro he
    exact (hb ab hab).2 (he ▸ hr)

end Tile.Construction.Prefix.PathGeometry



end

-- source: Tile.Construction.Prefix.Station
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Backwrite

theorem fork_guide_bond (p : Parity) (s : State) (b : Bool) :
    forkTile p s b xm = some (.guide p (step s b).2 .fork) := by
  simp [forkTile, xm]

end Tile.Construction.Prefix.Station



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

theorem goodSegments_append (xs ys : List (Pt × Pt))
    (hx : GoodSegments xs) (hy : GoodSegments ys)
    (hb : ∀ ab cd, xs.getLast? = some ab → ys.head? = some cd →
      ab.2 = cd.1) : GoodSegments (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons ab xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact hx
      | cons cd rest =>
        exact ⟨hx,hb ab cd rfl rfl,hy⟩
    | cons cd rest =>
      have hg : GoodSegment ab := hx.1
      have hj : ab.2 = cd.1 := hx.2.1
      have ht : GoodSegments (cd :: rest) := hx.2.2
      have hb' : ∀ uv wx, (cd :: rest).getLast? = some uv →
          ys.head? = some wx → uv.2 = wx.1 := by
        intro uv wx hu hw
        exact hb uv wx hu hw
      exact ⟨hg,hj,ih ht hb'⟩

theorem goodSegments_take_drop (xs : List (Pt × Pt)) (n : Nat)
    (hfirst : GoodSegments (xs.take n))
    (hrest : GoodSegments (xs.drop n))
    (hjoin : (xs.take n).getLast?.map Prod.snd =
      (xs.drop n).head?.map Prod.fst) :
    GoodSegments xs := by
  simpa only [List.take_append_drop] using
    goodSegments_append (xs.take n) (xs.drop n) hfirst hrest
      (by
        intro ab cd hab hcd
        rw [hab,hcd] at hjoin
        exact Option.some.inj hjoin)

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

/-- Finite checks are over the nine source waypoint pairs, never stock rows. -/
theorem marker_goodSegments :
    GoodSegments (Tile.Construction.Prefix.PathGeometry.markerCorners.zip
      Tile.Construction.Prefix.PathGeometry.markerCorners.tail) := by decide

theorem markerPoints_chain : Chain Tile.Construction.Prefix.Tail.markerPoints := by
  have hc := flatMap_axisSegment_chain _ marker_goodSegments
  have he : Tile.Construction.Prefix.Tail.markerPoints =
      (Tile.Construction.Prefix.PathGeometry.markerCorners.zip
        Tile.Construction.Prefix.PathGeometry.markerCorners.tail).flatMap
          (fun ab => axisSegment ab.1 ab.2) := by
    rw [← Tile.Construction.Prefix.PathGeometry.polyline_drop_one_eq_pairSegments]
    rfl
  rw [he]
  exact hc

theorem marker_indexed_geometry (j : Nat) (hj : j + 1 < 90) :
    let q := Tile.Construction.Prefix.Tail.markerPoint ⟨j,by omega⟩
    let r := Tile.Construction.Prefix.Tail.markerPoint ⟨j+1,hj⟩
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hl := chain_indexed Tile.Construction.Prefix.Tail.markerPoints markerPoints_chain j
    (by simpa [Tile.Construction.Prefix.Tail.marker_length] using hj)
  exact ⟨Link.geometry hl,hl.2.2.2⟩

/-- The trigger check similarly ranges over its 78 source waypoint pairs. -/
theorem backwrite_goodSegments :
    GoodSegments (Tile.Construction.Prefix.Backwrite.waypoints.zip
      Tile.Construction.Prefix.Backwrite.waypoints.tail) := by
  apply goodSegments_take_drop _ 10
  · decide

  · apply goodSegments_take_drop _ 10
    · decide
    · apply goodSegments_take_drop _ 10
      · decide
      · apply goodSegments_take_drop _ 10
        · decide
        · apply goodSegments_take_drop _ 10
          · decide
          · apply goodSegments_take_drop _ 10
            · decide
            · apply goodSegments_take_drop _ 10
              · decide
              · decide
              · decide
            · decide
          · decide
        · decide
      · decide
    · decide
  · decide

theorem backwritePoints_chain : Chain Tile.Construction.Prefix.Backwrite.backwritePoints := by
  have hc := flatMap_axisSegment_chain _ backwrite_goodSegments
  have he : Tile.Construction.Prefix.Backwrite.backwritePoints =
      (Tile.Construction.Prefix.Backwrite.waypoints.zip
          Tile.Construction.Prefix.Backwrite.waypoints.tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
    unfold Tile.Construction.Prefix.Backwrite.backwritePoints
    simp only [Tile.Construction.Prefix.Backwrite.part0, Tile.Construction.Prefix.Backwrite.part1,
      Tile.Construction.Prefix.Backwrite.part2, Tile.Construction.Prefix.Backwrite.part3,
      Tile.Construction.Prefix.Backwrite.part4, Tile.Construction.Prefix.Backwrite.part5,
      Tile.Construction.Prefix.Backwrite.part6, Tile.Construction.Prefix.Backwrite.part7,
      Tile.Construction.Prefix.Backwrite.part,
      Tile.Construction.Prefix.PathGeometry.polyline_drop_one_eq_pairSegments]
    simp only [← List.flatMap_append]
    congr 1
  rw [he]
  exact hc

theorem backwrite_indexed_geometry (j : Nat) (hj : j + 1 < 534) :
    let q := Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j,by omega⟩
    let r := Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j+1,hj⟩
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hl := chain_indexed Tile.Construction.Prefix.Backwrite.backwritePoints
    backwritePoints_chain j
    (by simpa [Tile.Construction.Prefix.Backwrite.backwrite_length] using hj)
  exact ⟨Link.geometry hl,hl.2.2.2⟩

end Tile.Construction.Prefix.PolylineAdjacency



end

-- source: Tile.Construction.Prefix.OddCoverage
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.Spelling

/-- Every raw odd store source occurrence has a semantic role with the same
state/input and the same position and physical tile. -/
theorem rawStore_source_role (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Tile.Construction.Prefix.Store.rawStorePiece true s b) :
    ∃ a : StoreAtom (s,b), rawStoreRoleCell ⟨(s,b),a⟩ = (q,t) := by
  unfold Tile.Construction.Prefix.Store.rawStorePiece at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp only [if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((h | h) | (h | h))
      · exact ⟨.inl .start, h.symm⟩
      · exact ⟨.inl .second, h.symm⟩
      · exact ⟨.inl .bridgeStart, h.symm⟩
      · exact ⟨.inl .northCorner, h.symm⟩
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact ⟨.inr (.inl i),he⟩
  · simp only [if_true, Tile.Construction.Prefix.Store.oddTerminal,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · exact ⟨.inr (.inr .topDrop),h.symm⟩
    · exact ⟨.inr (.inr .lowerTurn),h.symm⟩
    · exact ⟨.inr (.inr .eastZero),h.symm⟩
    · exact ⟨.inr (.inr .eastOne),h.symm⟩
    · exact ⟨.inr (.inr .eastDrop),h.symm⟩
    · exact ⟨.inr (.inr .returnPort),h.symm⟩

end Tile.Construction.Prefix.OddCoverage



end

-- source: Tile.Construction.Prefix.StoreRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.OddCoverage

theorem sourceStartY_lt (b w : Bool) : sourceStartY b+1 < sourceStoreY w := by
  cases b <;> cases w <;> decide

/-- None of the four initial roles lies at the north-shift or native terminal
patch. This normalization is consumed by their source route geometry. -/
theorem initialCell_eq (s : State) (b : Bool) (k : StoreInitialRole) :
    initialCell s b k =
      ((storeInitialCell (s,b) k).1,wrapNative s (storeInitialCell (s,b) k).2) := by
  let q := (storeInitialCell (s,b) k).1
  let y := sourceStoreY (step s b).1
  have hqy : q 1=sourceStartY b := by cases k <;> rfl
  have hlt : q 1+1<y := by rw [hqy]; exact sourceStartY_lt b (step s b).1
  have hshift : northShift y q=q := by
    have hc : ¬ y ≤ q 1 := by omega
    ext i
    fin_cases i <;> simp [northShift,hc,pos]
  have hp0 : q ≠ pos (storeX true) y 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    change q 1=y at hy
    omega
  have hp1 : q ≠ pos (storeX true) (y-1) 2 := by
    intro he
    have hy := congrArg (fun p : Position 3 => p 1) he
    change q 1=y-1 at hy
    omega
  have hn : q ≠ storeSite s b := by
    intro he
    have hx := congrArg (fun p : Position 3 => p 0) he
    cases k <;> simp [q,storeInitialCell,storeSite,storeX,pos] at hx
  change (northShift y q,nativeStoreTile true s b (northShift y q)
    (shiftedStoreTile true s b q (storeInitialCell (s,b) k).2)) = _
  rw [hshift]
  have hshiftTile : shiftedStoreTile true s b q (storeInitialCell (s,b) k).2 =
      (storeInitialCell (s,b) k).2 := by
    funext e
    change (if q=pos (storeX true) (y-1) 2 ∧ e=yp then _ else
      if q=pos (storeX true) y 2 ∧ e=ym then _ else _) = _
    simp [hp0,hp1]
  rw [hshiftTile]
  apply Prod.ext
  · rfl
  · funext e
    simp [nativeStoreTile,hn]

/-- The dependent run length ends exactly one cell below the source crossing. -/
theorem northRun_height (b w : Bool) :
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w := by
  cases b <;> cases w <;> decide

theorem north_raw_below (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    sourceStartY b+1+(i.val : Int)<sourceStoreY (step s b).1 := by
  have hh := northRun_height b (step s b).1
  have hi := i.isLt
  omega

/-- North-run positions are below the shifted crossing, so their coordinates
are unchanged. Only the final output face is patched to the bridge. -/
theorem northCell_position (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    (northCell s b i).1=pos (storeX true) (sourceStartY b+1+(i.val : Int)) 2 := by
  have hi := north_raw_below s b i
  change northShift (sourceStoreY (step s b).1)
    (pos (storeX true) (sourceStartY b+1+(i.val : Int)) 2)=_
  ext a
  fin_cases a <;> simp [northShift,pos,not_le.mpr hi]

end Tile.Construction.Prefix.StoreRoute



end

-- source: Tile.Construction.Prefix.StoreSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.ResetReceivers

/-- Compose a source-indexed finite schedule from its adjacent steps and
exact occupied-prefix recurrence. This lemma makes no inventory assumptions. -/
theorem route_ofFn (S : System 3 Label) (index : PortIndex 3 Label)
    (n : Nat) (move : Fin n → Position 3 × PhysicalTile 3 Label)
    (occupied : Nat → Finset (Position 3))
    (hstep : ∀ j (hj : j+1<n), ∃ out,
      LocalStepOK S index (occupied j)
        ⟨move ⟨j,by omega⟩,out,move ⟨j+1,hj⟩⟩)
    (hoccupied : ∀ j (hj : j<n), occupied (j+1)=insert (move ⟨j,hj⟩).1 (occupied j)) :
    RouteOK S index (occupied 0) (List.ofFn move) := by
  induction n generalizing occupied with
  | zero => simp [List.ofFn_zero,RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.ofFn_succ,List.ofFn_zero,RouteOK]
    | succ n =>
      have ht := ih (fun i => move i.succ) (fun j => occupied (j+1))
        (by
          intro j hj
          simpa [Nat.add_assoc] using hstep (j+1) (by omega))
        (by
          intro j hj
          simpa [Nat.add_assoc] using hoccupied (j+1) (by omega))
      have hh := hstep 0 (by omega)
      have ho := hoccupied 0 (by omega)
      have hz (h : 0<n+2) : (⟨0,h⟩ : Fin (n+2))=0 := by
        apply Fin.ext
        simp
      have h1 (h : 0+1<n+2) : (⟨0+1,h⟩ : Fin (n+2))=(0 : Fin (n+1)).succ := by
        apply Fin.ext
        simp
      simpa only [List.ofFn_succ,RouteOK,ho,hz,h1] using And.intro hh ht

/-- The occupied source prefix grows by exactly the current run position. -/
theorem northOccupied_succ (b final : Bool) (j : Nat) :
    northOccupied b final (j+1)=insert (northPos b j) (northOccupied b final j) := by
  simp [northOccupied,Finset.range_add_one,Finset.image_insert,Finset.union_insert]

end Tile.Construction.Prefix.StoreSchedule



end

-- source: Tile.Construction.Prefix.StoreComposition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StoreComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

/-- Join two checked routes at their common endpoint, inserting only the
strict prefix of the first route into the second route's occupied set. -/
theorem route_join (S : System 3 Label) (index : PortIndex 3 Label)
    (xs ys : List (Position 3 × PhysicalTile 3 Label))
    (middle : Position 3 × PhysicalTile 3 Label) (occupied : Finset (Position 3))
    (hfirst : RouteOK S index occupied (xs ++ [middle]))
    (hsecond : RouteOK S index
      (xs.foldl (fun o m => insert m.1 o) occupied) (middle :: ys)) :
    RouteOK S index occupied (xs ++ middle :: ys) := by
  induction xs generalizing occupied with
  | nil => exact hsecond
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨hfirst.1,hsecond⟩
    | cons b xs => exact ⟨hfirst.1,ih _ hfirst.2 hsecond⟩

/-- The indexed occupancy recurrence is precisely the fold used by RouteOK. -/
theorem fold_ofFn (n : Nat)
    (move : Fin n → Position 3 × PhysicalTile 3 Label)
    (occupied : Nat → Finset (Position 3))
    (ho : ∀ j (hj : j<n), occupied (j+1)=insert (move ⟨j,hj⟩).1 (occupied j)) :
    (List.ofFn move).foldl (fun o m => insert m.1 o) (occupied 0)=occupied n := by
  induction n generalizing occupied with
  | zero => rfl
  | succ n ih =>
    have hz (h : 0<n+1) : (⟨0,h⟩ : Fin (n+1))=0 := by apply Fin.ext; simp
    have hzero := ho 0 (by omega)
    simp only [hz] at hzero
    rw [List.ofFn_succ,List.foldl_cons,←hzero]
    exact ih (fun i => move i.succ) (fun j => occupied (j+1)) (by
      intro j hj
      simpa [Nat.add_assoc] using ho (j+1) (by omega))

/-- Append a checked continuation after the last indexed source move. The
only new edge is the last move to the continuation's first move. -/
theorem route_extend_ofFn (S : System 3 Label) (index : PortIndex 3 Label)
    (n : Nat) (hn : 0<n) (move : Fin n → Position 3 × PhysicalTile 3 Label)
    (occupied : Nat → Finset (Position 3))
    (next : Position 3 × PhysicalTile 3 Label) (tail : List (Position 3 × PhysicalTile 3 Label))
    (ho : ∀ j (hj : j<n), occupied (j+1)=insert (move ⟨j,hj⟩).1 (occupied j))
    (hr : RouteOK S index (occupied 0) (List.ofFn move))
    (hl : ∀ i : Fin n, i.val+1=n → ∃ out,LocalStepOK S index (occupied i.val) ⟨move i,out,next⟩)
    (ht : RouteOK S index (occupied n) (next::tail)) :
    RouteOK S index (occupied 0) (List.ofFn move ++ next::tail) := by
  cases n with
  | zero => omega
  | succ n =>
    have hf := fold_ofFn n (fun i => move i.castSucc) occupied (by
      intro j hj
      exact ho j (by omega))
    have hlast := hl (Fin.last n) rfl
    have hnext := ho n (by omega)
    rw [List.ofFn_succ'] at hr ⊢
    simp only [List.concat_eq_append,List.append_assoc,List.singleton_append] at hr ⊢
    apply route_join S index (List.ofFn (fun i => move i.castSucc)) (next::tail)
      (move (Fin.last n)) (occupied 0) hr
    rw [hf]
    refine ⟨hlast,?_⟩
    have hlastEq (h : n<n+1) : (⟨n,h⟩ : Fin (n+1))=Fin.last n := by
      apply Fin.ext
      rfl
    simpa only [hnext,hlastEq] using ht

end Tile.Construction.Prefix.StoreComposition



end

-- source: Tile.Construction.Prefix.DoubleSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.DoubleSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.StoreSchedule Tile.Construction.Prefix.StoreRoute

theorem doubleOccupied_succ (b final w : Bool) (n : Nat) (hn : n<30) :
    doubleOccupied b final w (n+1)=
      insert (doublePos w ⟨n,hn⟩) (doubleOccupied b final w n) := by
  have hf : Finset.univ.filter (fun i : Fin 30 => i.val<n+1)=
      insert ⟨n,hn⟩ (Finset.univ.filter (fun i : Fin 30 => i.val<n)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  simp only [doubleOccupied,hf,Finset.image_insert,Finset.union_insert]

theorem nonneg_insert (o : Finset (Position 3)) (p : Position 3)
    (ho : ∀ q ∈ o,0≤q 2) (hp : 0≤p 2) : ∀ q ∈ insert p o,0≤q 2 := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hp
  · exact ho q hq

theorem nonneg_fold {α : Type} (xs : List α) (f : α → Position 3)
    (o : Finset (Position 3)) (ho : ∀ q ∈ o,0≤q 2) (hf : ∀ a,0≤(f a) 2) :
    ∀ q ∈ xs.foldl (fun acc a => insert (f a) acc) o,0≤q 2 := by
  induction xs generalizing o with
  | nil => exact ho
  | cons a xs ih => exact ih _ (nonneg_insert o (f a) ho (hf a))

theorem reader_nonneg (b final : Bool) :
    ∀ q ∈ insert (readerPos b .branchLow) (entryOccupied b final),0≤q 2 := by
  have hr : ∀ r,0≤(readerPos b r) 2 := by
    intro r
    cases r <;> cases b <;> decide
  have hb : ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final,0≤q 2 := by
    cases b <;> cases final <;>
      simp [Tile.Construction.Prefix.ReaderSchedule.initialOccupied,Finset.forall_mem_insert,pos]
  have hf : ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.occupied b final .back,0≤q 2 := by
    unfold Tile.Construction.Prefix.ReaderSchedule.occupied
    rw [List.foldl_map]
    exact nonneg_fold _ (readerPos b) _ hb hr
  exact nonneg_insert _ _ (nonneg_insert _ _ hf (hr .branchBack)) (hr .branchLow)

theorem north_nonneg (b final : Bool) (n : Nat) :
    ∀ q ∈ northOccupied b final n,0≤q 2 := by
  have hi : ∀ r,0≤(initialPos b r) 2 := by
    intro r
    cases r <;> simp [initialPos,pos]
  have hb : ∀ q ∈ northBaseOccupied b final,0≤q 2 :=
    nonneg_fold initialRoles (initialPos b) _ (reader_nonneg b final) hi
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact hb q hq
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    simp [northPos,pos]

theorem doubleBase_nonneg (b final w : Bool) :
    ∀ q ∈ doubleBase b final w, 0≤q 2 := by
  have ht : ∀ r,0≤(terminalPos w r) 2 := by
    intro r
    cases r <;> simp [terminalPos,pos]
  have hb : ∀ q ∈ terminalBaseOccupied b final w,0≤q 2 :=
    nonneg_insert _ _ (north_nonneg b final _) (by simp [pos])
  have hf : ∀ q ∈ terminalOccupied b final w .returnPort,0≤q 2 :=
    nonneg_fold _ (terminalPos w) _ hb ht
  exact nonneg_insert _ _ (nonneg_insert _ _ hf (ht .eastDrop)) (ht .returnPort)

end Tile.Construction.Prefix.DoubleSchedule



end

-- source: Tile.Construction.Prefix.DoubleComposition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.DoubleComposition

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreComposition Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.DoubleSchedule

theorem initial_position (s : State) (b : Bool) (r : StoreInitialRole) :
    (initialCell s b r).1=initialPos b r := by
  rw [initialCell_eq]
  cases r <;> rfl

theorem terminal_position (s : State) (b : Bool) (r : StoreTerminalRole) :
    (terminalCell s b r).1=terminalPos (step s b).1 r := by
  cases r <;> simp [terminalCell,storeTerminalCell,storeTerminalIndex,oddTerminal,
    terminalPos,Tile.Construction.Prefix.StationShift.northShift,pos]

/-- The strict source store prefix produces precisely the occupancy required
by store_exit_localStep, with no extra placements or missing store role. -/
theorem storePrefix_occupied (s : State) (b final : Bool) :
    (storePrefix s b).foldl (fun o m => insert m.1 o)
      (insert (readerPos b .branchLow) (entryOccupied b final)) =
      exitOccupied b final (step s b).1 := by
  have hinit : (initialRoles.map (initialCell s b)).foldl (fun o m => insert m.1 o)
      (insert (readerPos b .branchLow) (entryOccupied b final))=northBaseOccupied b final := by
    simp only [List.foldl_map,initial_position]
    rfl
  have hfin : (List.finRange (northRunCount b (step s b).1)).map (northCell s b)=
      List.ofFn (northCell s b) := by
    change (List.ofFn (fun i : Fin (northRunCount b (step s b).1) => i)).map _=_
    rw [List.map_ofFn]
    rfl
  have hn := Tile.Construction.Prefix.StoreComposition.fold_ofFn (northRunCount b (step s b).1)
    (northCell s b) (northOccupied b final) (by
      intro j hj
      rw [northCell_position]
      exact northOccupied_succ b final j)
  have hzero : northOccupied b final 0=northBaseOccupied b final := by
    simp [northOccupied]
  rw [hzero] at hn
  have hbridge : (bridgeCell s b).1=pos (storeX true) (sourceStoreY (step s b).1) 2 := rfl
  unfold storePrefix
  simp only [List.foldl_append,hinit,hfin,hn,List.foldl_cons,List.foldl_nil,hbridge,List.foldl_map,
    terminal_position]
  rfl

end Tile.Construction.Prefix.DoubleComposition



end

-- source: Tile.Construction.Prefix.ReturnSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.StoreRoute

open Tile.Construction.Prefix.StoreSchedule Tile.Construction.Prefix.StoreExit

open Tile.Construction.Prefix.DoubleRoute Tile.Construction.Prefix.DoubleSchedule

open Tile.Construction.Prefix.ReturnRoute

theorem preserves_insert (P : Position 3 → Prop) (o : Finset (Position 3)) (p : Position 3)
    (ho : ∀ q ∈ o,P q) (hp : P p) : ∀ q ∈ insert p o,P q := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hp
  · exact ho q hq

theorem preserves_fold {α : Type} (P : Position 3 → Prop)
    (xs : List α) (f : α → Position 3) (o : Finset (Position 3))
    (ho : ∀ q ∈ o,P q) (hf : ∀ a,P (f a)) :
    ∀ q ∈ xs.foldl (fun acc a => insert (f a) acc) o,P q := by
  induction xs generalizing o with
  | nil => exact ho
  | cons a xs ih => exact ih _ (preserves_insert P o (f a) ho (hf a))

theorem reader_before (b final : Bool) :
    ∀ q ∈ insert (readerPos b .branchLow) (entryOccupied b final),BeforeReturn q := by
  have hr : ∀ r,BeforeReturn (readerPos b r) := by
    intro r
    cases r <;> cases b <;> simp [BeforeReturn,readerPos,pos]
  have hb : ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final,
      BeforeReturn q := by
    cases b <;> cases final <;>
      simp [Tile.Construction.Prefix.ReaderSchedule.initialOccupied,BeforeReturn,pos]
  have hf : ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.occupied b final .back,
      BeforeReturn q := by
    unfold Tile.Construction.Prefix.ReaderSchedule.occupied
    rw [List.foldl_map]
    exact preserves_fold BeforeReturn _ (readerPos b) _ hb hr
  exact preserves_insert _ _ _ (preserves_insert _ _ _ hf (hr .branchBack)) (hr .branchLow)

theorem north_before (b final : Bool) (n : Nat) :
    ∀ q ∈ northOccupied b final n,BeforeReturn q := by
  have hi : ∀ r,BeforeReturn (initialPos b r) := by
    intro r
    cases r <;> simp [BeforeReturn,initialPos,pos]
  have hb : ∀ q ∈ northBaseOccupied b final,BeforeReturn q :=
    preserves_fold BeforeReturn initialRoles (initialPos b) _ (reader_before b final) hi
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact hb q hq
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    simp [BeforeReturn,northPos,storeX,pos]

theorem doubleBase_before (b final w : Bool) :
    ∀ q ∈ doubleBase b final w,BeforeReturn q := by
  have ht : ∀ r,BeforeReturn (terminalPos w r) := by
    intro r
    cases r <;> simp [BeforeReturn,terminalPos,pos]
  have hb : ∀ q ∈ terminalBaseOccupied b final w,BeforeReturn q :=
    preserves_insert _ _ _ (north_before b final _) (by simp [BeforeReturn,pos,storeX])
  have hf : ∀ q ∈ terminalOccupied b final w .returnPort,BeforeReturn q :=
    preserves_fold BeforeReturn _ (terminalPos w) _ hb ht
  exact preserves_insert _ _ _ (preserves_insert _ _ _ hf (ht .eastDrop)) (ht .returnPort)

end Tile.Construction.Prefix.ReturnSchedule



end

-- source: Tile.Construction.Prefix.ReturnFaces
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnFaces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnInternal Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.ReturnPath

/-- The final native LO patch preserves its westward successor-state input. -/
theorem lo_input (s : State) (b : Bool) :
    (loCell s b).2 xm=some (wrapped s (.north (.lo true (step s b).2 0))) := by
  by_cases hs : hasTail s=true <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,wrapNative,wrapped,hs,tile2,xm,xp,zp,zm]

end Tile.Construction.Prefix.ReturnFaces



end

-- source: Tile.Construction.Prefix.ReturnOrder
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnOrder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces

open Tile.Construction.Prefix.ResetReceivers

theorem map_ordered {α β : Type} (f : α → β) (w : Bool)
    (path : Fin (returnPoints true w).length → α) (bridge lo : α) (j : Fin (Count w)) :
    f (ordered w path bridge lo j)=ordered w (fun i => f (path i)) (f bridge) (f lo) j := by
  unfold ordered
  split_ifs <;> rfl

/-- Source face patches do not change this geometry projection. -/
theorem move_position (s : State) (b : Bool) (j : Fin (Count (step s b).1)) :
    (move s b j).1=point (step s b).1 j :=
  map_ordered Prod.fst (step s b).1 (pathCell s b) (bridgeCell s b) (loCell s b) j

theorem point_bounds (w : Bool) : ∀ j : Fin (Count w),
    3≤point w j 0 ∧ point w j 0≤7 ∧ 0≤point w j 2 := by
  cases w <;> decide

/-- Adding the current cell advances precisely one source-prefix index. -/
theorem occupied_succ (base : Finset (Position 3)) (w : Bool) (n : Nat) (hn : n<Count w) :
    occupied base w (n+1)=insert (point w ⟨n,hn⟩) (occupied base w n) := by
  have hf : Finset.univ.filter (fun i : Fin (Count w) => i.val<n+1)=
      insert ⟨n,hn⟩ (Finset.univ.filter (fun i : Fin (Count w) => i.val<n)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  simp only [occupied,hf,Finset.image_insert,Finset.union_insert]

end Tile.Construction.Prefix.ReturnOrder



end

-- source: Tile.Construction.Prefix.PostLoRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PostLoRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.ResetReceivers Tile.Construction.Prefix.ReturnPath

/-- Source membership of every final patched guide role. -/
theorem guide_mem (s : State) (b : Bool) (i : Fin 63) :
    (guideCell s b i).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(guideCell s b i).1,?_⟩
  unfold stationPiece
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨(_,guideTile true (step s b).2 i),?_,rfl⟩
  exact List.mem_map.mpr ⟨i,by simp,rfl⟩

/-- Source membership carries the actual tail producer condition. -/
theorem marker_mem (s : State) (b : Bool) (hs : hasTail s=true) (i : Fin 90) :
    (markerCell s b i).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(markerCell s b i).1,?_⟩
  unfold stationPiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  simp only [hs,ite_true]
  exact List.mem_map.mpr ⟨i,by simp,rfl⟩

/-- Source membership carries the actual trigger producer condition. -/
theorem backwrite_mem (s : State) (b : Bool) (hs : isTrigger s b=true) (i : Fin 534) :
    (backwriteCell i).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,(backwriteCell i).1,?_⟩
  unfold stationPiece
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  simp only [hs,ite_true]
  exact List.mem_map.mpr ⟨i,by simp,rfl⟩

/-- The three real target positions of the first post-LO edge. -/
theorem entrance_positions (s : State) (b : Bool) :
    (guideCell s b 0).1=pos 8 1 0 ∧
    (markerCell s b 0).1=pos 7 1 (-1) ∧
    (backwriteCell 0).1=pos 7 1 (-1) := by
  exact ⟨rfl,rfl,rfl⟩

/-- The source patches select ordinary, tail, then trigger output in that order. -/
theorem lo_outputs (s : State) (b : Bool) :
    (loCell s b).2 xp=(if hasTail s || isTrigger s b then none
      else some (.guide true (step s b).2 .entrance)) ∧
    (loCell s b).2 zm=(if hasTail s then some (.markIn true (step s b).2)
      else if isTrigger s b then some .backwriteIn else none) := by
  cases hw : (step s b).1 <;>
    by_cases ht : hasTail s=true <;> by_cases hb : isTrigger s b=true <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,wrapNative,
        Tile.Construction.Prefix.StationShift.northShift,
      Tile.Construction.Prefix.Store.sourceStoreY,Tile.Construction.Prefix.Store.tile2,hw,ht,hb,xp,
          xm,zm,zp,pos]

/-- Guide role0 keeps only the entrance appropriate to its original station. -/
theorem guide_inputs (s : State) (b : Bool) :
    (guideCell s b 0).2 xm=(if hasTail s || isTrigger s b then none
      else some (.guide true (step s b).2 .entrance)) ∧
    (guideCell s b 0).2 zm=(if hasTail s then some (.guide true (step s b).2 .entrance)
      else if isTrigger s b then some .backwriteResume else none) := by
  have hp : thisPoint 0=(8,1,0) := rfl
  have hi : Tile.Construction.Prefix.NativeReturn.toward (8,1,0) (prevPoint 0)=xm := rfl
  have ho : Tile.Construction.Prefix.NativeReturn.toward (8,1,0) (nextPoint 0)=xp := rfl
  by_cases ht : hasTail s=true <;> by_cases hb : isTrigger s b=true <;>
    simp [guideCell,patchedGuideRoleTile,firstGuideTile,guideTile,hp,hi,ho,
      Tile.Construction.Prefix.Guide.incoming,ht,hb,xm,zm,xp,pos]

/-- Both downward detours receive the LO output from their upper face. -/
theorem detour_inputs (s : State) (b : Bool) :
    (markerCell s b 0).2 zp=some (.markIn true (step s b).2) ∧
    (backwriteCell 0).2 zp=some .backwriteIn := by
  exact ⟨rfl,rfl⟩

theorem backwrite_last : Tile.Construction.Prefix.Backwrite.backwritePoint
    533=(8,1,-1) := by
  simp only [Tile.Construction.Prefix.Backwrite.backwritePoint,
    Tile.Construction.Prefix.Backwrite.backwritePoints,List.getElem_append,List.length_append,
    Tile.Construction.Prefix.Backwrite.part0_length,Tile.Construction.Prefix.Backwrite.part1_length,
    Tile.Construction.Prefix.Backwrite.part2_length,Tile.Construction.Prefix.Backwrite.part3_length,
    Tile.Construction.Prefix.Backwrite.part4_length,Tile.Construction.Prefix.Backwrite.part5_length,
    Tile.Construction.Prefix.Backwrite.part6_length,Tile.Construction.Prefix.Backwrite.part7_length]
  decide

theorem backwrite_penultimate : Tile.Construction.Prefix.Backwrite.backwritePoint
    532=(8,1,-2) := by
  simp only [Tile.Construction.Prefix.Backwrite.backwritePoint,
    Tile.Construction.Prefix.Backwrite.backwritePoints,List.getElem_append,List.length_append,
    Tile.Construction.Prefix.Backwrite.part0_length,Tile.Construction.Prefix.Backwrite.part1_length,
    Tile.Construction.Prefix.Backwrite.part2_length,Tile.Construction.Prefix.Backwrite.part3_length,
    Tile.Construction.Prefix.Backwrite.part4_length,Tile.Construction.Prefix.Backwrite.part5_length,
    Tile.Construction.Prefix.Backwrite.part6_length,Tile.Construction.Prefix.Backwrite.part7_length]
  decide

/-- The marker resumes with guide entrance; BACKWRITE resumes with its own
private label. Both outputs point upward into the repaired guide role0. -/
theorem detour_outputs (s : State) (b : Bool) :
    (markerCell s b 89).2 zp=some (.guide true (step s b).2 .entrance) ∧
    (backwriteCell 533).2 zp=some .backwriteResume := by
  constructor
  · rfl
  · dsimp only [backwriteCell]
    simp only [Tile.Construction.Prefix.Backwrite.backwriteTile,
        Tile.Construction.Prefix.Backwrite.predecessor,
      Tile.Construction.Prefix.Backwrite.successor,Tile.Construction.Prefix.Backwrite.outgoing]
    simp [backwrite_last,backwrite_penultimate,Tile.Construction.Prefix.NativeReturn.toward,zp,zm,
        pos]

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.OddCoverage

theorem downDown_none (l : Label) (_h : detourKey l=none) :
    detourKey (.downDown l)=none := rfl

theorem wrap_noDetour (s : State) (t : PhysicalTile 3 Label) (h : NoDetour t) :
    NoDetour (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp only [ht,Option.map_none,Option.map_some,Option.bind_none,
                          Option.bind_some] <;> rfl
  · exact h d

theorem rawReader_noDetour (s : State) (b : Bool) (r : Role) :
    NoDetour (rawTile true s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

theorem reader_noDetour (s : State) (b : Bool) (r : Role) :
    NoDetour (readerTile true s b r) := by
  intro d
  have hr := rawReader_noDetour s b r d
  have hm : ((rawTile true s b r d).map Label.downDown).bind detourKey=none := by
    cases ht : rawTile true s b r d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at hr
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l hr
  unfold readerTile
  split_ifs <;> first | exact hr | exact hm | rfl

theorem rawStore_noDetour (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoDetour (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp only [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,Bool.true_eq,↓reduceIte,tile2] <;> split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i => dsimp only [rawStoreRoleCell,northRunTile,tile2]; split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
          oddTerminal,List.getElem_cons_zero,List.getElem_cons_succ,tile2] <;>
        dsimp <;> simp only [tile2] <;> split_ifs <;> rfl

theorem shiftedStore_noDetour (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDetour t) : NoDetour (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

theorem nativeStore_noDetour (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDetour t) : NoDetour (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noDetour s t h d

theorem store_source_noDetour (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoDetour (nativeStoreTile true s b q t) := by
  apply nativeStore_noDetour
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoDetour t0 := by simpa only [ha] using rawStore_noDetour s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noDetour s b q0 t0 ht
  · cases hm
    exact shiftedStore_noDetour s b q0 t0 ht

theorem double_noDetour (s : State) (b : Bool) (i : Fin 30) :
    NoDetour (doubleTile true s b i) := by
  intro d
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem guide_noDetour (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoDetour (firstGuideTile true s b q (guideTile true (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noDetour (s : State) (b : Bool) : NoDetour (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

theorem return_path_noDetour (s : State) (b : Bool) (i : PathIndex s b) :
    NoDetour (shiftedReturnTile true s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturn_noDetour (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoDetour t) :
    NoDetour (nativeReturnTile true s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noDetour s t h d

theorem return_source_noDetour (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoDetour (nativeReturnTile true s b q t) := by
  apply nativeReturn_noDetour
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact return_path_noDetour s b i
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact return_path_noDetour s b i

theorem lo_noDetour_zp (s : State) (b : Bool) :
    ((loCell s b).2 zp).bind detourKey=none := by
  cases hw : (step s b).1 <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,northShift,sourceStoreY,hw,pos,zp]

theorem native_noDetour_zp (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) :
    (t zp).bind detourKey=none := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noDetour s b r zp
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noDetour s b q0 t0 hm zp
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noDetour s b i zp
    · simp at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact return_source_noDetour s b q0 t0 hm zp
  · have he : t=(loCell s b).2 := by
      simpa [shiftedLoTail,oddLoTail,loCell,oddLoRoleTile] using congrArg Prod.snd
        (List.mem_singleton.mp (show (q,t) ∈ [loCell s b] from h))
    rw [he]
    exact lo_noDetour_zp s b

theorem marker_detour_receiver (s : State) (i : Fin 90) (l : Label)
    (hl : ∃ next,l=.markIn true next) (h : markerTile true s i zp=some l) :
    i=0 ∧ l=.markIn true s := by
  obtain ⟨next,rfl⟩ := hl
  unfold markerTile at h
  split_ifs at h
  · unfold markerIncoming at h
    split_ifs at h with hi
    · exact ⟨Fin.ext hi,by cases h; rfl⟩
    · cases h
  · unfold markerOutgoing at h
    split_ifs at h <;> cases h

theorem marker_not_backwrite (s : State) (i : Fin 90) :
    markerTile true s i zp≠some .backwriteIn := by
  intro h
  unfold markerTile at h
  split_ifs at h
  · unfold markerIncoming at h
    split_ifs at h <;> cases h
  · unfold markerOutgoing at h
    split_ifs at h <;> cases h

theorem backwrite_detour_receiver (i : Fin 534) (l : Label)
    (hl : l=.backwriteIn) (h : Tile.Construction.Prefix.Backwrite.backwriteTile i zp=some l) :
    i=0 ∧ l=.backwriteIn := by
  subst l
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile at h
  split_ifs at h
  · unfold Tile.Construction.Prefix.Backwrite.incoming at h
    split_ifs at h with hi
    · exact ⟨Fin.ext hi,rfl⟩
    · cases h
  · unfold Tile.Construction.Prefix.Backwrite.outgoing at h
    split_ifs at h <;> cases h

theorem backwrite_not_marker (next : State) (i : Fin 534) :
    Tile.Construction.Prefix.Backwrite.backwriteTile i zp≠some (.markIn true next) := by
  intro h
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile at h
  split_ifs at h
  · unfold Tile.Construction.Prefix.Backwrite.incoming at h
    split_ifs at h <;> cases h
  · unfold Tile.Construction.Prefix.Backwrite.outgoing at h
    split_ifs at h <;> cases h

theorem station_detour_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock) (l : Label)
    (hk : detourKey l≠none) (h : t zp=some l) :
    (∃ s b i,t=markerTile true (step s b).2 i) ∨
      ∃ i,t=Tile.Construction.Prefix.Backwrite.backwriteTile i := by
  have hn : (t zp).bind detourKey≠none := by simpa only [h,Option.bind_some] using hk
  obtain ⟨s,b,q,ht⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece,List.mem_append] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · exact False.elim (hn (native_noDetour_zp s b q t ht))
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      exact Or.inl ⟨s,b,i,(congrArg Prod.snd he).symm⟩
    · simp at ht
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      exact Or.inr ⟨i,(congrArg Prod.snd he).symm⟩
    · simp at ht
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    cases he
    exact False.elim (hn (guide_noDetour s b _ i zp))
  · have he := List.mem_singleton.mp ht
    cases he
    exact False.elim (hn (fork_noDetour s b zp))

/-- The downward tail entrance has exactly its actual marker role0 as receiver
in the full typed odd station stock, with the real tail producer premise. -/
theorem marker_entry_fibre (s : State) (b : Bool) (hs : hasTail s=true) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre zp (some (.markIn true (step s b).2))=
      {(markerCell s b 0).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,h⟩
    have hk : detourKey (.markIn true (step s b).2)≠none := by intro h; cases h
    rcases station_detour_source t ht _ hk h with ⟨s',b',i,he⟩ | ⟨i,he⟩
    · rw [he] at h
      obtain ⟨hi,hl⟩ := marker_detour_receiver _ i _ ⟨_,rfl⟩ h
      have hn : (step s b).2=(step s' b').2 := by injection hl
      simpa only [hi,markerCell,hn] using he
    · rw [he] at h
      exact False.elim (backwrite_not_marker _ i h)
  · intro he
    subst t
    exact ⟨marker_mem s b hs 0,(detour_inputs s b).1⟩

/-- The trigger entrance receives exactly BACKWRITE role0 in the full typed
odd station stock. Its presence is proved from the supplied source trigger. -/
theorem backwrite_entry_fibre (s : State) (b : Bool) (hs : isTrigger s b=true) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre zp (some .backwriteIn)=
      {(backwriteCell 0).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,h⟩
    have hk : detourKey .backwriteIn≠none := by intro h; cases h
    rcases station_detour_source t ht _ hk h with ⟨s',b',i,he⟩ | ⟨i,he⟩
    · rw [he] at h
      exact False.elim (marker_not_backwrite _ i h)
    · rw [he] at h
      obtain ⟨hi,hl⟩ := backwrite_detour_receiver i _ (by rfl) h
      simpa only [hi,backwriteCell] using he
  · intro he
    subst t
    exact ⟨backwrite_mem s b hs 0,(detour_inputs s b).2⟩

open Tile.Construction.Prefix.DoubleSchedule Tile.Construction.Prefix.ReturnOrder

open Tile.Construction.Prefix.PathGeometry

theorem source_point_of_pos_eq {q r : Tile.Construction.Prefix.NativeReturn.Pt}
    (h : pos q.1 q.2.1 q.2.2 = pos r.1 r.2.1 r.2.2) : q = r := by
  apply Prod.ext
  · simpa [pos] using congr_fun h 0
  · apply Prod.ext
    · simpa [pos] using congr_fun h 1
    · simpa [pos] using congr_fun h 2

theorem marker_position_injective (s : State) (b : Bool) :
    Function.Injective (fun i : Fin 90 => (markerCell s b i).1) := by
  intro i j he
  have hp : markerPoint i = markerPoint j := source_point_of_pos_eq he
  exact Fin.ext (markerPoints_nodup.getElem_inj_iff.mp hp)

theorem backwrite_position_injective :
    Function.Injective (fun i : Fin 534 => (backwriteCell i).1) := by
  intro i j he
  have hp : Tile.Construction.Prefix.Backwrite.backwritePoint i =
      Tile.Construction.Prefix.Backwrite.backwritePoint j := source_point_of_pos_eq he
  exact Fin.ext (backwritePoints_nodup.getElem_inj_iff.mp hp)

/-- Every marker source role avoids the actual incoming tail-station inventory,
including its double path. The source interval proof separates that rectangle. -/
theorem marker_fresh_from_postLo (s : State) (b final : Bool) (i : Fin 90) :
    (markerCell s b i).1 ∉ postLoOccupied b final (step s b).1 true := by
  have hm : markerPoint i ∈ markerPoints := List.getElem_mem _
  have hz := marker_z_neg _ hm
  have hr := marker_avoids_double_rectangle _ hm
  intro hin
  rcases Finset.mem_union.mp hin with hin | hin
  · change (markerCell s b i).1 ∈ doubleOccupied b final (step s b).1 30 at hin
    rcases Finset.mem_union.mp hin with hin | hin
    · have hn := doubleBase_nonneg b final (step s b).1 _ hin
      change 0 ≤ (markerPoint i).2.2 at hn
      omega
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hin
      have hp : doublePoint (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1) j =
          markerPoint i := source_point_of_pos_eq he
      have hd := doublePoints_rectangle
        (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1)
        (doublePoint (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1) j)
            (List.getElem_mem _)
      change 2 ≤ (doublePoint (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1) j).1 ∧
        (doublePoint (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1) j).1 ≤ 4 ∧
        -14 ≤ (doublePoint (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1) j).2.2 ∧
        (doublePoint (Tile.Construction.Prefix.Store.sourceStoreY (step s b).1 + 1) j).2.2 ≤
            -1 at hd
      rw [hp] at hd
      rcases hr with hr | hr | hr | hr <;> omega
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hin
    have hn := (point_bounds (step s b).1 j).2.2
    rw [he] at hn
    change 0 ≤ (markerPoint i).2.2 at hn
    omega

/-- Every BACKWRITE source role avoids the actual no-tail incoming inventory.
The trigger producer supplies this branch before the detour is installed. -/
theorem backwrite_fresh_from_postLo (b final w : Bool) (i : Fin 534) :
    (backwriteCell i).1 ∉ postLoOccupied b final w false := by
  have hm : Tile.Construction.Prefix.Backwrite.backwritePoint i ∈
      Tile.Construction.Prefix.Backwrite.backwritePoints :=
    List.getElem_mem _
  have hz := backwrite_z_neg _ hm
  intro hin
  rcases Finset.mem_union.mp hin with hin | hin
  · change (backwriteCell i).1 ∈ doubleBase b final w at hin
    have hn := doubleBase_nonneg b final w _ hin
    change 0 ≤ (Tile.Construction.Prefix.Backwrite.backwritePoint i).2.2 at hn
    omega
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hin
    have hn := (point_bounds w j).2.2
    rw [he] at hn
    change 0 ≤ (Tile.Construction.Prefix.Backwrite.backwritePoint i).2.2 at hn
    omega

/-- A marker role is fresh after LO and every earlier marker role have been
inserted into the actual tail-station occupied prefix. -/
theorem marker_occupied_prefix_fresh (s : State) (b final : Bool) (i : Fin 90) :
    (markerCell s b i).1 ∉
      insert (pos 7 1 0) (postLoOccupied b final (step s b).1 true) ∪
        ((Finset.univ.filter (fun j : Fin 90 => j.val < i.val)).image
          (fun j => (markerCell s b j).1)) := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · rcases Finset.mem_insert.mp hm with he | hm
    · have hz := marker_z_neg (markerPoint i) (List.getElem_mem _)
      have he := congr_fun he 2
      change (markerPoint i).2.2 = 0 at he
      omega
    · exact marker_fresh_from_postLo s b final i hm
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
    have hij := marker_position_injective s b he
    have hj := (Finset.mem_filter.mp hj).2
    subst j
    omega

/-- A BACKWRITE role is fresh after LO and every earlier BACKWRITE role have
been inserted into the actual no-tail occupied prefix. -/
theorem backwrite_occupied_prefix_fresh (b final w : Bool) (i : Fin 534) :
    (backwriteCell i).1 ∉
      insert (pos 7 1 0) (postLoOccupied b final w false) ∪
        ((Finset.univ.filter (fun j : Fin 534 => j.val < i.val)).image
          (fun j => (backwriteCell j).1)) := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · rcases Finset.mem_insert.mp hm with he | hm
    · have hz := backwrite_z_neg (Tile.Construction.Prefix.Backwrite.backwritePoint i)
        (List.getElem_mem _)
      have he := congr_fun he 2
      change (Tile.Construction.Prefix.Backwrite.backwritePoint i).2.2 = 0 at he
      omega
    · exact backwrite_fresh_from_postLo b final w i hm
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
    have hij := backwrite_position_injective he
    have hj := (Finset.mem_filter.mp hj).2
    subst j
    omega

theorem double_x_le_four (w : Bool) : ∀ i : Fin 30,
    Tile.Construction.Prefix.DoubleSchedule.doublePos w i 0≤4 := by
  cases w <;> decide

theorem postLoBase_x (b final w tail : Bool) (q : Position 3)
    (h : q ∈ if tail then doubleOccupied b final w 30 else doubleBase b final w) :
    q 0≤4 ∨ q 0=31 := by
  split_ifs at h
  · rcases Finset.mem_union.mp h with h | h
    · rcases Tile.Construction.Prefix.ReturnSchedule.doubleBase_before b final w q h with h | h
      · left; omega
      · exact Or.inr h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Or.inl (double_x_le_four w i)
  · rcases Tile.Construction.Prefix.ReturnSchedule.doubleBase_before b final w q h with h | h
    · left; omega
    · exact Or.inr h

theorem guide_fresh (b final w tail : Bool) :
    pos 8 1 0 ∉ postLoOccupied b final w tail := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · have hb := postLoBase_x b final w tail _ h
    change (8 : Int)≤4 ∨ 8=31 at hb
    omega
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    have hx := (point_bounds w i).2.1
    rw [he] at hx
    change (8 : Int)≤7 at hx
    omega

theorem lo_parent_occupied (b final w tail : Bool) :
    pos 6 1 0 ∈ postLoOccupied b final w tail := by
  have hc : 2≤Count w := by cases w <;> decide
  let i : Fin (Count w) := ⟨Count w-2,by omega⟩
  have hp : point w i=pos 6 1 0 := by cases w <;> rfl
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨i,?_,hp⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change Count w-2<Count w-1
  omega

theorem lo_cell_position (s : State) (b : Bool) :
    (loCell s b).1=pos 7 1 0 := by
  cases hw : (step s b).1 <;> simp [loCell,northShift,sourceStoreY,hw,pos]

theorem lo_detour_other (s : State) (b : Bool)
    (hs : hasTail s=true ∨ isTrigger s b=true) (d : Direction 3) (hx : d≠xm) (hz : d≠zm) :
    (loCell s b).2 d=none := by
  cases hw : (step s b).1 <;> by_cases ht : hasTail s=true <;>
    by_cases hb : isTrigger s b=true <;>
    rcases d with ⟨a,sgn⟩ <;> fin_cases a <;> cases sgn <;>
    simp_all [loCell,oddLoRoleTile,nativeLoTile,northShift,sourceStoreY,wrapNative,tile2,
      xp,xm,ym,yp,zm,zp,pos]

/-- Actual tail LO-to-marker LocalStep, with freshness and blocked input
proved from the concrete store/double/return source prefix. -/
theorem marker_entry_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=true)
    (hstrength : 0<S.glue.strength (.markIn true (step s b).2)) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (postLoOccupied b final (step s b).1 (hasTail s))
      ⟨loCell s b,zm,markerCell s b 0⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [lo_cell_position,(entrance_positions s b).2.1]
    change nbr (pos 7 1 0) zm=pos 7 1 (-1)
    decide
  · simpa only [hs] using marker_fresh_from_postLo s b final 0
  · change indexedIncoming S _ (loCell s b).2 zm=_
    have ho : (loCell s b).2 zm=some (.markIn true (step s b).2) := by
      simpa only [hs,ite_true] using (lo_outputs s b).2
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup (zm.opposite,some (.markIn true (step s b).2))=
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre zp
            (some (.markIn true (step s b).2)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
      rfl
    rw [hi,marker_entry_fibre s b hs]
  · intro d hd
    by_cases hx : d=xm
    · left
      rw [hx,lo_cell_position]
      have hn : nbr (pos 7 1 0) xm=pos 6 1 0 := by decide
      rw [hn]
      exact lo_parent_occupied b final _ _
    · right
      change indexedIncoming S _ (loCell s b).2 d=∅
      rw [indexedIncoming,lo_detour_other s b (Or.inl hs) d hx hd]

theorem trigger_not_tail (s : State) (b : Bool) (hs : isTrigger s b=true) :
    hasTail s=false := by
  obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp hs
  simp only [hasTail,hp]
  rfl

/-- Actual trigger LO-to-BACKWRITE LocalStep, with its occupied return parent
and fresh source target proved from the exact preceding source prefix. -/
theorem backwrite_entry_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b=true)
    (hstrength : 0<S.glue.strength .backwriteIn) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (postLoOccupied b final (step s b).1 (hasTail s))
      ⟨loCell s b,zm,backwriteCell 0⟩ := by
  have ht := trigger_not_tail s b hs
  refine ⟨?_,?_,?_,?_⟩
  · rw [lo_cell_position,(entrance_positions s b).2.2]
    change nbr (pos 7 1 0) zm=pos 7 1 (-1)
    decide
  · simpa only [ht] using backwrite_fresh_from_postLo b final (step s b).1 0
  · change indexedIncoming S _ (loCell s b).2 zm=_
    have ho : (loCell s b).2 zm=some .backwriteIn := by
      simpa only [ht,hs,Bool.false_eq_true,ite_false,ite_true] using (lo_outputs s b).2
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup (zm.opposite,some .backwriteIn)=
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre zp (some .backwriteIn) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
      rfl
    rw [hi,backwrite_entry_fibre s b hs]
  · intro d hd
    by_cases hx : d=xm
    · left
      rw [hx,lo_cell_position]
      have hn : nbr (pos 7 1 0) xm=pos 6 1 0 := by decide
      rw [hn]
      exact lo_parent_occupied b final _ _
    · right
      change indexedIncoming S _ (loCell s b).2 d=∅
      rw [indexedIncoming,lo_detour_other s b (Or.inr hs) d hx hd]

theorem guide_downDown_none (l : Label) (_h : guideEntryKey l=none) :
    guideEntryKey (.downDown l)=none := rfl

theorem wrap_noGuideEntry (s : State) (t : PhysicalTile 3 Label) (h : NoGuideEntry t) :
    NoGuideEntry (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp only [ht,Option.map_none,Option.map_some,Option.bind_none,
                          Option.bind_some] <;> rfl
  · exact h d

theorem rawReader_noGuideEntry (s : State) (b : Bool) (r : Role) :
    NoGuideEntry (rawTile true s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

theorem reader_noGuideEntry (s : State) (b : Bool) (r : Role) :
    NoGuideEntry (readerTile true s b r) := by
  intro d
  have hr := rawReader_noGuideEntry s b r d
  have hm : ((rawTile true s b r d).map Label.downDown).bind guideEntryKey=none := by
    cases ht : rawTile true s b r d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at hr
      simpa only [ht,Option.map_some,Option.bind_some] using guide_downDown_none l hr
  unfold readerTile
  split_ifs <;> first | exact hr | exact hm | rfl

theorem rawStore_noGuideEntry (s : State) (b : Bool) (a : StoreAtom (s,b)) :
    NoGuideEntry (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp only [rawStoreRoleCell,storeInitialCell,startTile,startSecondTile,
      bridgeStartTile,northCornerTile,Bool.true_eq,↓reduceIte,tile2] <;> split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i => dsimp only [rawStoreRoleCell,northRunTile,tile2]; split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell,storeTerminalCell,storeTerminalIndex,
          oddTerminal,List.getElem_cons_zero,List.getElem_cons_succ,tile2] <;>
        dsimp <;> simp only [tile2] <;> split_ifs <;> rfl

theorem shiftedStore_noGuideEntry (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoGuideEntry t) : NoGuideEntry
        (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

theorem nativeStore_noGuideEntry (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoGuideEntry t) : NoGuideEntry
        (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noGuideEntry s t h d

theorem store_source_noGuideEntry (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoGuideEntry (nativeStoreTile true s b q t) := by
  apply nativeStore_noGuideEntry
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoGuideEntry t0 := by simpa only [ha] using rawStore_noGuideEntry s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noGuideEntry s b q0 t0 ht
  · cases hm
    exact shiftedStore_noGuideEntry s b q0 t0 ht

theorem double_noGuideEntry (s : State) (b : Bool) (i : Fin 30) :
    NoGuideEntry (doubleTile true s b i) := by
  intro d
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem fork_noGuideEntry (s : State) (b : Bool) : NoGuideEntry (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

theorem return_path_noGuideEntry (s : State) (b : Bool) (i : PathIndex s b) :
    NoGuideEntry (shiftedReturnTile true s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturn_noGuideEntry (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoGuideEntry t) :
    NoGuideEntry (nativeReturnTile true s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noGuideEntry s t h d

theorem return_source_noGuideEntry (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoGuideEntry (nativeReturnTile true s b q t) := by
  apply nativeReturn_noGuideEntry
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact return_path_noGuideEntry s b i
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact return_path_noGuideEntry s b i

theorem marker_noGuideEntry_face (s : State) (i : Fin 90) (d : Direction 3)
    (hd : d=xm ∨ d=zm) : (markerTile true s i d).bind guideEntryKey=none := by
  unfold markerTile
  split_ifs with hin hout
  · unfold markerIncoming
    split_ifs <;> rfl
  · unfold markerOutgoing
    split_ifs with hi
    · rfl
    · have he : i=89 := Fin.ext (by have := i.isLt; omega)
      subst i
      have ho : toward (markerPoint 89) (markerNext 89)=zp := rfl
      rw [ho] at hout
      rcases hd with rfl | rfl <;> simp [xm,zm,zp] at hout
  · rfl

theorem backwrite_noGuideEntry_face (i : Fin 534) (d : Direction 3)
    (hd : d=xm ∨ d=zm) : (Tile.Construction.Prefix.Backwrite.backwriteTile i d).bind
        guideEntryKey=none := by
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
  split_ifs with hin hout
  · unfold Tile.Construction.Prefix.Backwrite.incoming
    split_ifs <;> rfl
  · unfold Tile.Construction.Prefix.Backwrite.outgoing
    split_ifs with hi
    · rfl
    · have he : i=533 := Fin.ext (by have := i.isLt; omega)
      subst i
      have ho : toward (Tile.Construction.Prefix.Backwrite.backwritePoint 533)
          (Tile.Construction.Prefix.Backwrite.successor 533)=zp := by
        simp [Tile.Construction.Prefix.Backwrite.successor,backwrite_last,toward,zp]
      rw [ho] at hout
      rcases hd with rfl | rfl <;> simp [xm,zm,zp] at hout
  · rfl

theorem lo_noGuideEntry_face (s : State) (b : Bool) (d : Direction 3)
    (hd : d=xm ∨ d=zm) : ((loCell s b).2 d).bind guideEntryKey=none := by
  rcases hd with rfl | rfl
  · rw [Tile.Construction.Prefix.ReturnFaces.lo_input]
    unfold Tile.Construction.Prefix.ReturnFaces.wrapped
    split_ifs <;> rfl
  · rw [(lo_outputs s b).2]
    split_ifs <;> rfl

theorem native_noGuideEntry_face (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b) (d : Direction 3)
        (hd : d=xm ∨ d=zm) :
    (t d).bind guideEntryKey=none := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noGuideEntry s b r d
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noGuideEntry s b q0 t0 hm d
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noGuideEntry s b i d
    · simp at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact return_source_noGuideEntry s b q0 t0 hm d
  · have he : t=(loCell s b).2 := by
      simpa [shiftedLoTail,oddLoTail,loCell,oddLoRoleTile] using congrArg Prod.snd
        (List.mem_singleton.mp (show (q,t) ∈ [loCell s b] from h))
    rw [he]
    exact lo_noGuideEntry_face s b d hd

theorem guide_first_position : ∀ i : Fin 63,
    pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2=pos 8 1 0 → i=0 := by
  decide

theorem guide_nonzero_noEntry (s : State) (b : Bool) (i : Fin 63) (hi : i≠0) :
    NoGuideEntry (guideCell s b i).2 := by
  intro d
  have hq : pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2≠pos 8 1 0 := by
    intro h
    exact hi (guide_first_position i h)
  have hn : i.val≠0 := by intro h; exact hi (Fin.ext h)
  simp only [guideCell,patchedGuideRoleTile,firstGuideTile,hq,false_and,↓reduceIte]
  unfold guideTile Tile.Construction.Prefix.Guide.incoming Tile.Construction.Prefix.Guide.outgoing
  split_ifs <;> first | rfl | contradiction

/-- Only the actual repaired first-guide source role can receive an entrance
or BACKWRITE resume on xm/zm in the complete typed station inventory. -/
theorem station_guide_entry_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock) (l : Label)
    (hk : l=.backwriteResume ∨ ∃ next,l=.guide true next .entrance)
    (d : Direction 3) (hd : d=xm ∨ d=zm) (h : t d=some l) :
    ∃ s b,t=(guideCell s b 0).2 := by
  have hkey : guideEntryKey l≠none := by
    rcases hk with rfl | ⟨next,rfl⟩ <;> intro hf <;> cases hf
  have hn : (t d).bind guideEntryKey≠none := by simpa only [h,Option.bind_some] using hkey
  obtain ⟨s,b,q,ht⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece,List.mem_append] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · exact False.elim (hn (native_noGuideEntry_face s b q t ht d hd))
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      cases he
      exact False.elim (hn (marker_noGuideEntry_face _ i d hd))
    · simp at ht
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      cases he
      exact False.elim (hn (backwrite_noGuideEntry_face i d hd))
    · simp at ht
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    cases he
    have hz : i=0 := by
      by_contra hz
      exact hn (guide_nonzero_noEntry s b i hz d)
    subst i
    exact ⟨s,b,rfl⟩
  · have he := List.mem_singleton.mp ht
    cases he
    exact False.elim (hn (fork_noGuideEntry s b d))

theorem guide_eq_of_shape (s s' : State) (b b' : Bool)
    (ht : hasTail s=hasTail s') (hn : (step s b).2=(step s' b').2) :
    (guideCell s b 0).2=(guideCell s' b' 0).2 := by
  have htrigger := Tile.Construction.Prefix.ReturnLoTransition.isTrigger_eq_of_next_eq s s' b b' hn
  simp only [guideCell,patchedGuideRoleTile,firstGuideTile,guideTile,ht,hn,htrigger]

/-- Ordinary stations receive guide entrance on xm; detour-patched first
roles have that face removed and cannot be additional receivers. -/
theorem ordinary_guide_entry_fibre (s : State) (b : Bool)
    (hs : hasTail s=false) (hb : isTrigger s b=false) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm
        (some (.guide true (step s b).2 .entrance))=
      {(guideCell s b 0).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨s',b',he⟩ := station_guide_entry_source t ht _ (Or.inr ⟨_,rfl⟩) xm (Or.inl rfl) h
    rw [he,(guide_inputs s' b').1] at h
    by_cases hm : (hasTail s' || isTrigger s' b')=true
    · rw [if_pos hm] at h
      cases h
    · rw [if_neg hm] at h
      have hf : hasTail s'=false := Bool.eq_false_iff.mpr (by
        intro hh
        exact hm (by simp only [hh,Bool.true_or]))
      have hn : (step s' b').2=(step s b).2 := by
        have hl := Option.some.inj h
        injection hl
      exact he.trans (guide_eq_of_shape s' s b' b (hf.trans hs.symm) hn)
  · intro he
    subst t
    refine ⟨guide_mem s b 0,?_⟩
    simpa only [hs,hb,Bool.false_or,Bool.false_eq_true,ite_false] using (guide_inputs s b).1

/-- Tail stations alone receive guide entrance on zm after marker role89.
The source last-marker output on zp is excluded directionally. -/
theorem tail_guide_entry_fibre (s : State) (b : Bool) (hs : hasTail s=true) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre zm
        (some (.guide true (step s b).2 .entrance))=
      {(guideCell s b 0).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨s',b',he⟩ := station_guide_entry_source t ht _ (Or.inr ⟨_,rfl⟩) zm (Or.inr rfl) h
    rw [he,(guide_inputs s' b').2] at h
    by_cases hh : hasTail s'=true
    · rw [if_pos hh] at h
      have hn : (step s' b').2=(step s b).2 := by
        have hl := Option.some.inj h
        injection hl
      exact he.trans (guide_eq_of_shape s' s b' b (hh.trans hs.symm) hn)
    · rw [if_neg hh] at h
      split_ifs at h <;> cases h
  · intro he
    subst t
    refine ⟨guide_mem s b 0,?_⟩
    simpa only [hs,ite_true] using (guide_inputs s b).2

/-- The state-free BACKWRITE resume still has one physical receiver: every
source trigger has the same successor, and the tail patch is excluded by its face. -/
theorem trigger_guide_entry_fibre (s : State) (b : Bool) (hs : isTrigger s b=true) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre zm (some .backwriteResume)=
      {(guideCell s b 0).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨s',b',he⟩ := station_guide_entry_source t ht _ (Or.inl rfl) zm (Or.inr rfl) h
    rw [he,(guide_inputs s' b').2] at h
    by_cases hh : hasTail s'=true
    · rw [if_pos hh] at h
      cases h
    · rw [if_neg hh] at h
      by_cases hb' : isTrigger s' b'=true
      · have hn : (step s' b').2=(step s b).2 :=
          (Tile.Construction.Prefix.ReturnLoTransition.trigger_next_entry s' b' hb').trans
            (Tile.Construction.Prefix.ReturnLoTransition.trigger_next_entry s b hs).symm
        exact he.trans (guide_eq_of_shape s' s b' b
          ((Bool.eq_false_iff.mpr hh).trans (trigger_not_tail s b hs).symm) hn)
      · rw [if_neg hb'] at h
        cases h
  · intro he
    subst t
    refine ⟨guide_mem s b 0,?_⟩
    simpa only [trigger_not_tail s b hs,hs,Bool.false_eq_true,ite_false,ite_true] using
      (guide_inputs s b).2

theorem lo_ordinary_other (s : State) (b : Bool)
    (hs : hasTail s=false) (hb : isTrigger s b=false)
    (d : Direction 3) (hx : d≠xm) (hp : d≠xp) : (loCell s b).2 d=none := by
  cases hw : (step s b).1 <;> rcases d with ⟨a,sgn⟩ <;> fin_cases a <;> cases sgn <;>
    simp_all [loCell,oddLoRoleTile,nativeLoTile,northShift,sourceStoreY,wrapNative,tile2,
      xp,xm,ym,yp,zm,zp,pos]

/-- The ordinary LO-to-guide LocalStep uses the exact completed return prefix. -/
theorem ordinary_guide_entry_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s=false) (hb : isTrigger s b=false)
    (hstrength : 0<S.glue.strength (.guide true (step s b).2 .entrance)) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (postLoOccupied b final (step s b).1 (hasTail s))
      ⟨loCell s b,xp,guideCell s b 0⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [lo_cell_position,(entrance_positions s b).1]
    change nbr (pos 7 1 0) xp=pos 8 1 0
    decide
  · rw [(entrance_positions s b).1]
    exact guide_fresh b final _ _
  · change indexedIncoming S _ (loCell s b).2 xp=_
    have ho : (loCell s b).2 xp=some (.guide true (step s b).2 .entrance) := by
      simpa only [hs,hb,Bool.false_or,Bool.false_eq_true,ite_false] using (lo_outputs s b).1
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup (xp.opposite,
        some (.guide true (step s b).2 .entrance))=
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm
            (some (.guide true (step s b).2 .entrance)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
          Tile.Construction.Family.Family.mem_fibre,hstock]
      rfl
    rw [hi,ordinary_guide_entry_fibre s b hs hb]
  · intro d hd
    by_cases hx : d=xm
    · left
      rw [hx,lo_cell_position]
      have hn : nbr (pos 7 1 0) xm=pos 6 1 0 := by decide
      rw [hn]
      exact lo_parent_occupied b final _ _
    · right
      change indexedIncoming S _ (loCell s b).2 d=∅
      rw [indexedIncoming,lo_ordinary_other s b hs hb d hx hd]

open Tile.Construction.Prefix.StoreComposition Tile.Construction.Prefix.DoubleComposition

open Tile.Construction.Prefix.ReturnLocalStep

theorem selected_entry_localStep (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hstrength : ∀ l,0<S.glue.strength l) :
    ∃ out,LocalStepOK S (canonicalIndex S.tileSet)
      (postLoOccupied b final (step s b).1 (hasTail s)) ⟨loCell s b,out,postLoNext s b⟩ := by
  by_cases hs : hasTail s=true
  · simpa only [postLoNext,hs,ite_true] using
      (show ∃ out,LocalStepOK S (canonicalIndex S.tileSet)
        (postLoOccupied b final (step s b).1 (hasTail s)) ⟨loCell s b,out,markerCell s b 0⟩ from
        ⟨zm,marker_entry_localStep S hstock s b final hs (hstrength _)⟩)
  · by_cases hb : isTrigger s b=true
    · simpa only [postLoNext,hs,hb,Bool.false_eq_true,ite_false,ite_true] using
        (show ∃ out,LocalStepOK S (canonicalIndex S.tileSet)
          (postLoOccupied b final (step s b).1 (hasTail s)) ⟨loCell s b,out,backwriteCell 0⟩ from
          ⟨zm,backwrite_entry_localStep S hstock s b final hb (hstrength _)⟩)
    · simpa only [postLoNext,hs,hb,Bool.false_eq_true,ite_false] using
        (show ∃ out,LocalStepOK S (canonicalIndex S.tileSet)
          (postLoOccupied b final (step s b).1 (hasTail s)) ⟨loCell s b,out,guideCell s b 0⟩ from
          ⟨xp,ordinary_guide_entry_localStep S hstock s b final
            (Bool.eq_false_iff.mpr hs) (Bool.eq_false_iff.mpr hb) (hstrength _)⟩)

theorem native_last (s : State) (b : Bool) :
    move s b (Fin.last ((returnPoints true (step s b).1).length+1))=loCell s b := by
  have hc : crossing (step s b).1<(returnPoints true (step s b).1).length := by
    cases hw : (step s b).1 <;> decide
  dsimp only [move,ordered,Fin.last]
  split_ifs <;> first | rfl | omega

theorem native_split_last (s : State) (b : Bool) :
    List.ofFn (move s b)=
      List.ofFn (fun i : Fin ((returnPoints true (step s b).1).length+1) => move s b i.castSucc) ++
        [loCell s b] := by
  rw [List.ofFn_succ']
  simp only [native_last,List.concat_eq_append]

theorem native_prefix_fold (s : State) (b : Bool) (base : Finset (Position 3)) :
    (List.ofFn (fun i : Fin ((returnPoints true (step s b).1).length+1) =>
        move s b i.castSucc)).foldl
      (fun o m => insert m.1 o) base=occupied base (step s b).1 (Count (step s b).1-1) := by
  have hf := fold_ofFn ((returnPoints true (step s b).1).length+1)
    (fun i => move s b i.castSucc) (occupied base (step s b).1) (by
      intro j hj
      have hj' : j<Count (step s b).1 := by dsimp only [Count]; omega
      have hi : (⟨j,hj⟩ : Fin ((returnPoints true (step s b).1).length+1)).castSucc=
          (⟨j,hj'⟩ : Fin (Count (step s b).1)) := Fin.ext rfl
      simpa only [move_position,hi] using occupied_succ base (step s b).1 j hj')
  simpa [occupied,Count] using hf

theorem double_fold (s : State) (b final : Bool) :
    (List.ofFn (doubleCell s b)).foldl (fun o m => insert m.1 o)
      (doubleBase b final (step s b).1)=doubleOccupied b final (step s b).1 30 := by
  have hf := fold_ofFn 30 (doubleCell s b) (doubleOccupied b final (step s b).1) (by
    intro j hj
    exact doubleOccupied_succ b final (step s b).1 j hj)
  simpa [doubleOccupied] using hf

/-- The actual store/optional-double/return route now crosses its patched LO
endpoint into the selected ordinary guide, tail marker, or trigger BACKWRITE.
No detour-interior route is claimed by this one-edge extension. -/
theorem store_return_postLo_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hstrength : ∀ l,0<S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      ((storePrefix s b ++ terminalCell s b .returnPort ::
        ((if hasTail s then List.ofFn (doubleCell s b) else []) ++ List.ofFn (move s b))) ++
          [postLoNext s b]) := by
  let pre := storePrefix s b ++ terminalCell s b .returnPort ::
    ((if hasTail s then List.ofFn (doubleCell s b) else []) ++
      List.ofFn (fun i : Fin ((returnPoints true (step s b).1).length+1) => move s b i.castSucc))
  have hr := store_return_routeOK S hstock s b final hstrength
  rw [native_split_last] at hr ⊢
  have hshape : storePrefix s b ++ terminalCell s b .returnPort ::
      ((if hasTail s then List.ofFn (doubleCell s b) else []) ++
        (List.ofFn (fun i : Fin ((returnPoints true (step s b).1).length+1) =>
            move s b i.castSucc) ++
          [loCell s b]))=pre ++ [loCell s b] := by
    simp only [pre,List.append_assoc,List.cons_append]
  rw [hshape] at hr ⊢
  rw [List.append_assoc]
  apply route_join S (canonicalIndex S.tileSet) pre [postLoNext s b] (loCell s b) _ hr
  have hf : pre.foldl (fun o m => insert m.1 o)
      (insert (readerPos b .branchLow) (entryOccupied b final))=
        postLoOccupied b final (step s b).1 (hasTail s) := by
    simp only [pre,List.foldl_append,List.foldl_cons,storePrefix_occupied,terminal_position]
    change (List.ofFn (fun i : Fin ((returnPoints true (step s b).1).length+1) =>
        move s b i.castSucc)).foldl
      (fun o m => insert m.1 o)
      ((if hasTail s then List.ofFn (doubleCell s b) else []).foldl
        (fun o m => insert m.1 o) (doubleBase b final (step s b).1))=_
    by_cases hs : hasTail s=true
    · simp only [hs,ite_true,double_fold,native_prefix_fold,postLoOccupied]
    · simp only [hs,Bool.false_eq_true,ite_false,List.foldl_nil,native_prefix_fold,postLoOccupied]
  rw [hf]
  exact ⟨selected_entry_localStep S hstock s b final hstrength,True.intro⟩

end Tile.Construction.Prefix.PostLoRoute



end

-- source: Tile.Construction.Prefix.OddContinuation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.OddContinuation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PostLoRoute

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

theorem edgeKey_none_of_detourKey_none (l : Label)
    (h : detourKey l=none) : edgeKey l=none := by
  cases l <;> try rfl
  case markEdge p next i =>
    cases p
    · rfl
    · change (some false : Option Bool)=none at h
      cases h
  case backwriteEdge i =>
    change (some true : Option Bool)=none at h
    cases h

theorem noDetour_noEdge (t : PhysicalTile 3 Label)
    (h : NoDetour t) (d : Direction 3) : (t d).bind edgeKey=none := by
  have hd := h d
  cases ht : t d with
  | none => rfl
  | some l =>
    have hl : detourKey l=none := by simpa only [ht,Option.bind_some] using hd
    simpa only [ht,Option.bind_some] using edgeKey_none_of_detourKey_none l hl

theorem lo_noEdge (s : State) (b : Bool) (d : Direction 3) :
    ((loCell s b).2 d).bind edgeKey=none := by
  cases hw : (step s b).1 <;> by_cases ht : hasTail s=true <;>
    by_cases hb : isTrigger s b=true <;>
    rcases d with ⟨a,sgn⟩ <;> fin_cases a <;> cases sgn <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,Tile.Construction.Prefix.StationShift.northShift,
      Tile.Construction.Prefix.Store.sourceStoreY,wrapNative,Tile.Construction.Prefix.Store.tile2,
      hw,ht,hb,edgeKey,xp,xm,zm,zp,pos]

theorem native_noEdge (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ nativePiece true s b)
    (d : Direction 3) : (t d).bind edgeKey=none := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact noDetour_noEdge _ (reader_noDetour s b r) d
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact noDetour_noEdge _ (store_source_noDetour s b q0 t0 hm) d
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact noDetour_noEdge _ (double_noDetour s b i) d
    · simp at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact noDetour_noEdge _ (return_source_noDetour s b q0 t0 hm) d
  · have he : t=(loCell s b).2 := by
      simpa [Tile.Construction.Prefix.StationShift.shiftedLoTail,
          Tile.Construction.Prefix.NativeReturn.oddLoTail,
        loCell,oddLoRoleTile] using congrArg Prod.snd
          (List.mem_singleton.mp (show (q,t) ∈ [loCell s b] from h))
    rw [he]
    exact lo_noEdge s b d

/-- An internal marker or BACKWRITE edge in the full odd station stock must
come from one of those two source path constructors. -/
theorem station_edge_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (l : Label) (hl : edgeKey l≠none) (h : t d=some l) :
    (∃ s b i,t=markerTile true (step s b).2 i) ∨
      ∃ i,t=Tile.Construction.Prefix.Backwrite.backwriteTile i := by
  have hn : (t d).bind edgeKey≠none := by simpa only [h,Option.bind_some] using hl
  obtain ⟨s,b,q,ht⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece,List.mem_append] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · exact False.elim (hn (native_noEdge s b q t ht d))
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      exact Or.inl ⟨s,b,i,(congrArg Prod.snd he).symm⟩
    · simp at ht
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      exact Or.inr ⟨i,(congrArg Prod.snd he).symm⟩
    · simp at ht
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    cases he
    exact False.elim (hn (noDetour_noEdge _ (guide_noDetour s b _ i) d))
  · have he := List.mem_singleton.mp ht
    cases he
    exact False.elim (hn (noDetour_noEdge _ (fork_noDetour s b) d))

theorem backwrite_not_markEdge (i : Fin 534) (d : Direction 3)
    (next : State) (j : Nat) :
    Tile.Construction.Prefix.Backwrite.backwriteTile i d ≠ some (.markEdge true next j) := by
  intro h
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile at h
  split_ifs at h
  · unfold Tile.Construction.Prefix.Backwrite.incoming at h
    split_ifs at h <;> cases h
  · unfold Tile.Construction.Prefix.Backwrite.outgoing at h
    split_ifs at h <;> cases h

theorem marker_not_backwriteEdge (next : State) (i : Fin 90)
    (d : Direction 3) (j : Fin 533) :
    markerTile true next i d ≠ some (.backwriteEdge j) := by
  intro h
  unfold markerTile at h
  split_ifs at h
  · unfold markerIncoming at h
    split_ifs at h <;> cases h
  · unfold markerOutgoing at h
    split_ifs at h <;> cases h

/-- Full-stock source ownership of every indexed marker interior receiver. -/
theorem marker_edge_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (next : State) (j : Nat)
    (h : t d=some (.markEdge true next j)) :
    ∃ s b i,t=markerTile true (step s b).2 i := by
  rcases station_edge_source t ht d _ (by simp [edgeKey]) h with hm | ⟨i,he⟩
  · exact hm
  · rw [he] at h
    exact False.elim (backwrite_not_markEdge i d next j h)

/-- Full-stock source ownership of every indexed BACKWRITE interior receiver. -/
theorem backwrite_edge_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (j : Fin 533)
    (h : t d=some (.backwriteEdge j)) :
    ∃ i,t=Tile.Construction.Prefix.Backwrite.backwriteTile i := by
  rcases station_edge_source t ht d _ (by simp [edgeKey]) h with ⟨s,b,i,he⟩ | hb
  · rw [he] at h
    exact False.elim (marker_not_backwriteEdge _ i d j h)
  · exact hb

theorem marker_edge_index (next₀ : State) (i : Fin 90)
    (d : Direction 3) (next : State) (j : Nat)
    (h : markerTile true next₀ i d=some (.markEdge true next j)) :
    next₀=next ∧ (i.val=j ∨ i.val=j+1) := by
  unfold markerTile at h
  split_ifs at h
  · unfold markerIncoming at h
    split_ifs at h with hi
    · cases h
    · have he := Option.some.inj h
      cases he
      exact ⟨rfl,Or.inr (by omega)⟩
  · unfold markerOutgoing at h
    split_ifs at h with hi
    · have he := Option.some.inj h
      cases he
      exact ⟨rfl,Or.inl rfl⟩
    · cases h

theorem backwrite_edge_index (i : Fin 534) (d : Direction 3)
    (j : Fin 533)
    (h : Tile.Construction.Prefix.Backwrite.backwriteTile i d=some (.backwriteEdge j)) :
    i.val=j.val ∨ i.val=j.val+1 := by
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile at h
  split_ifs at h
  · unfold Tile.Construction.Prefix.Backwrite.incoming at h
    split_ifs at h with hi
    · cases h

    · have he := Option.some.inj h
      cases he
      apply Or.inr
      change i.val = (i.val - 1) + 1
      omega
  · unfold Tile.Construction.Prefix.Backwrite.outgoing at h
    split_ifs at h with hi
    · have he := Option.some.inj h
      cases he
      exact Or.inl rfl
    · cases h

/-- The full stock has at most the producer and successor source indices for
an internal marker edge; the queried face will select the successor. -/
theorem marker_edge_candidates (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (next : State) (j : Nat)
    (h : t d=some (.markEdge true next j)) :
    ∃ s b i, t=markerTile true (step s b).2 i ∧
      (step s b).2=next ∧ (i.val=j ∨ i.val=j+1) := by
  obtain ⟨s,b,i,he⟩ := marker_edge_source t ht d next j h
  have hi := marker_edge_index (step s b).2 i d next j (by simpa only [he] using h)
  exact ⟨s,b,i,he,hi⟩

/-- The analogous two-index reduction for every BACKWRITE interior edge. -/
theorem backwrite_edge_candidates (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (j : Fin 533)
    (h : t d=some (.backwriteEdge j)) :
    ∃ i, t=Tile.Construction.Prefix.Backwrite.backwriteTile i ∧
      (i.val=j.val ∨ i.val=j.val+1) := by
  obtain ⟨i,he⟩ := backwrite_edge_source t ht d j h
  exact ⟨i,he,backwrite_edge_index i d j (by simpa only [he] using h)⟩

/-- A producer marker's incoming face cannot carry its own outgoing edge key.
This is a source-constructor fact and does not inspect generated tiles. -/
theorem marker_producer_not_receiver (next : State) (i : Fin 90)
    (d : Direction 3)
    (hd : d ≠ toward (markerPoint i) (markerNext i)) :
    markerTile true next i d ≠ some (.markEdge true next i.val) := by
  intro h
  unfold markerTile at h
  split_ifs at h with hin hout
  · unfold markerIncoming at h
    split_ifs at h with hz
    · cases h
    · have he := Option.some.inj h
      injection he with _ _ heIdx
      omega

/-- On a face distinct from the producer's outgoing face, the only source
index carrying marker edge j is its successor j+1. -/
theorem marker_edge_successor (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (next : State) (j : Nat) (hj : j + 1 < 90)
    (hd : d ≠ toward (markerPoint ⟨j, by omega⟩)
      (markerNext ⟨j, by omega⟩))
    (h : t d = some (.markEdge true next j)) :
    t = markerTile true next ⟨j+1,hj⟩ := by
  obtain ⟨s,b,i,he,hn,hi⟩ := marker_edge_candidates t ht d next j h
  rcases hi with hi | hi
  · have hie : i = ⟨j, by omega⟩ := Fin.ext hi
    rw [hie,hn] at he
    rw [he] at h
    exact False.elim (marker_producer_not_receiver next ⟨j,by omega⟩ d hd h)
  · have hie : i = ⟨j+1,hj⟩ := Fin.ext hi
    simpa only [hie,hn] using he

theorem backwrite_producer_not_receiver (j : Fin 533)
    (d : Direction 3)
    (hd : d ≠ toward
      (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val, by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨j.val, by omega⟩)) :
    Tile.Construction.Prefix.Backwrite.backwriteTile ⟨j.val, by omega⟩ d ≠
      some (.backwriteEdge j) := by
  intro h
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile at h
  split_ifs at h with hin hout
  · unfold Tile.Construction.Prefix.Backwrite.incoming at h
    split_ifs at h with hz
    · cases h
    · have he := Option.some.inj h
      injection he with heIdx
      have hv := congrArg Fin.val heIdx
      change j.val - 1 = j.val at hv
      change j.val ≠ 0 at hz
      omega

/-- The queried nonproducer face narrows every BACKWRITE edge receiver to its
unique successor source index. -/
theorem backwrite_edge_successor (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (j : Fin 533)
    (hd : d ≠ toward
      (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val, by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨j.val, by omega⟩))
    (h : t d = some (.backwriteEdge j)) :
    t = Tile.Construction.Prefix.Backwrite.backwriteTile ⟨j.val+1,by omega⟩ := by
  obtain ⟨i,he,hi⟩ := backwrite_edge_candidates t ht d j h
  rcases hi with hi | hi
  · have hie : i = ⟨j.val,by omega⟩ := Fin.ext hi
    rw [hie] at he
    rw [he] at h
    exact False.elim (backwrite_producer_not_receiver j d hd h)
  · have hie : i = ⟨j.val+1,by omega⟩ := Fin.ext hi
    simpa only [hie] using he

/-- Source ownership yields the full-stock marker edge fibre once geometry
supplies the opposite queried face and the successor input face. -/
theorem marker_edge_fibre_of_faces (s : State) (b : Bool)
    (hs : hasTail s = true) (j : Nat) (hj : j + 1 < 90)
    (d : Direction 3)
    (hd : d ≠ toward (markerPoint ⟨j,by omega⟩)
      (markerNext ⟨j,by omega⟩))
    (hrecv : (markerCell s b ⟨j+1,hj⟩).2 d =
      some (.markEdge true (step s b).2 j)) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre d
      (some (.markEdge true (step s b).2 j)) =
      {(markerCell s b ⟨j+1,hj⟩).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact marker_edge_successor t ht d _ j hj hd hf
  · intro he
    subst t
    exact ⟨marker_mem s b hs _,hrecv⟩

/-- The same exact full-stock fibre reduction for BACKWRITE source edges. -/
theorem backwrite_edge_fibre_of_faces (s : State) (b : Bool)
    (hs : isTrigger s b = true) (j : Fin 533) (d : Direction 3)
    (hd : d ≠ toward
      (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩))
    (hrecv : (backwriteCell ⟨j.val+1,by omega⟩).2 d =
      some (.backwriteEdge j)) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre d (some (.backwriteEdge j)) =
      {(backwriteCell ⟨j.val+1,by omega⟩).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact backwrite_edge_successor t ht d j hd hf
  · intro he
    subst t
    exact ⟨backwrite_mem s b hs _,hrecv⟩

/-- For the actual outgoing face, only the successor input-face equation
remains; the producer-face exclusion follows from direction reversal. -/
theorem marker_edge_fibre_of_successor_input (s : State) (b : Bool)
    (hs : hasTail s = true) (j : Nat) (hj : j + 1 < 90)
    (hrecv : (markerCell s b ⟨j+1,hj⟩).2
      (toward (markerPoint ⟨j,by omega⟩)
        (markerNext ⟨j,by omega⟩)).opposite =
      some (.markEdge true (step s b).2 j)) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre
      (toward (markerPoint ⟨j,by omega⟩)
        (markerNext ⟨j,by omega⟩)).opposite
      (some (.markEdge true (step s b).2 j)) =
      {(markerCell s b ⟨j+1,hj⟩).2} := by
  apply marker_edge_fibre_of_faces s b hs j hj _
  · exact Direction.opposite_ne_self _
  · exact hrecv

theorem backwrite_edge_fibre_of_successor_input (s : State) (b : Bool)
    (hs : isTrigger s b = true) (j : Fin 533)
    (hrecv : (backwriteCell ⟨j.val+1,by omega⟩).2
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite =
      some (.backwriteEdge j)) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite
      (some (.backwriteEdge j)) =
      {(backwriteCell ⟨j.val+1,by omega⟩).2} := by
  apply backwrite_edge_fibre_of_faces s b hs j _
  · exact Direction.opposite_ne_self _
  · exact hrecv

/-- The marker source emits the same indexed glue that its next source role
receives on the geometric opposite face. -/
theorem marker_successor_input (s : State) (b : Bool)
    (j : Nat) (hj : j + 1 < 90) :
    (markerCell s b ⟨j+1,hj⟩).2
      (toward (markerPoint ⟨j,by omega⟩)
        (markerNext ⟨j,by omega⟩)).opposite =
      some (.markEdge true (step s b).2 j) := by
  have hnext : markerNext ⟨j,by omega⟩ = markerPoint ⟨j+1,hj⟩ := by
    unfold markerNext
    simp only [hj,dite_true]
  have hprev : markerPrev ⟨j+1,hj⟩ = markerPoint ⟨j,by omega⟩ := by
    unfold markerPrev
    simp only [show j+1 ≠ 0 by omega,ite_false]
    congr 1
  have hface := (Tile.Construction.Prefix.PolylineAdjacency.marker_indexed_geometry j hj).2
  have hinput :
      (toward (markerPoint ⟨j,by omega⟩)
        (markerNext ⟨j,by omega⟩)).opposite =
      toward (markerPoint ⟨j+1,hj⟩) (markerPrev ⟨j+1,hj⟩) := by
    rw [hnext,hprev]
    exact hface.symm
  change markerTile true (step s b).2 ⟨j+1,hj⟩
    (toward (markerPoint ⟨j,by omega⟩)
      (markerNext ⟨j,by omega⟩)).opposite = _
  rw [hinput]
  simp [markerTile,markerIncoming]

theorem backwrite_successor_input (j : Fin 533) :
    (backwriteCell ⟨j.val+1,by omega⟩).2
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite =
      some (.backwriteEdge j) := by
  have hnext : Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩ =
      Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,by omega⟩ := by
    unfold Tile.Construction.Prefix.Backwrite.successor
    simp only [show j.val + 1 < 534 by omega,dite_true]
  have hprev : Tile.Construction.Prefix.Backwrite.predecessor ⟨j.val+1,by omega⟩ =
      Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩ := by
    unfold Tile.Construction.Prefix.Backwrite.predecessor
    simp only [show j.val + 1 ≠ 0 by omega,ite_false]
    congr 1
  have hface :=
    (Tile.Construction.Prefix.PolylineAdjacency.backwrite_indexed_geometry j.val (by omega)).2
  have hinput :
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite =
      toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.predecessor ⟨j.val+1,by omega⟩) := by
    rw [hnext,hprev]
    exact hface.symm
  change Tile.Construction.Prefix.Backwrite.backwriteTile ⟨j.val+1,by omega⟩
    (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite = _
  rw [hinput]
  simp [Tile.Construction.Prefix.Backwrite.backwriteTile,
      Tile.Construction.Prefix.Backwrite.incoming]

/-- Exact full-stock marker interior receiver at every source index. -/
theorem marker_edge_fibre (s : State) (b : Bool)
    (hs : hasTail s = true) (j : Nat) (hj : j + 1 < 90) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre
      (toward (markerPoint ⟨j,by omega⟩)
        (markerNext ⟨j,by omega⟩)).opposite
      (some (.markEdge true (step s b).2 j)) =
      {(markerCell s b ⟨j+1,hj⟩).2} := by
  exact marker_edge_fibre_of_successor_input s b hs j hj
    (marker_successor_input s b j hj)

/-- Exact full-stock BACKWRITE interior receiver at every source index. -/
theorem backwrite_edge_fibre (s : State) (b : Bool)
    (hs : isTrigger s b = true) (j : Fin 533) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite
      (some (.backwriteEdge j)) =
      {(backwriteCell ⟨j.val+1,by omega⟩).2} := by
  exact backwrite_edge_fibre_of_successor_input s b hs j
    (backwrite_successor_input j)

/-- Advancing an indexed source route inserts precisely its current cell. -/
theorem prefixOccupied_succ {n : Nat} (base : Finset (Position 3))
    (move : Fin n → Position 3 ×
        PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (j : Nat) (hj : j < n) :
    prefixOccupied base move (j + 1) =
      insert (move ⟨j, hj⟩).1 (prefixOccupied base move j) := by
  ext q
  simp only [prefixOccupied, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro (h | ⟨i, hi, he⟩)
    · exact Or.inr (Or.inl h)
    · by_cases hij : i.val = j
      · left
        have hi' : i = ⟨j, hj⟩ := Fin.ext hij
        simpa [hi'] using he.symm
      · right; right
        exact ⟨i, by omega, he⟩
  · rintro (h | h | ⟨i, hi, he⟩)
    · right
      exact ⟨⟨j, hj⟩, by simp, h.symm⟩
    · exact Or.inl h
    · right
      exact ⟨i, by omega, he⟩

theorem prefixOccupied_zero {n : Nat} (base : Finset (Position 3))
    (move : Fin n → Position 3 ×
        PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    prefixOccupied base move 0 = base := by
  simp [prefixOccupied]

/-- Every marker role is fresh against its actual post-LO base and strict
source prefix. -/
theorem marker_prefix_fresh (s : State) (b final : Bool) (i : Fin 90) :
    (markerCell s b i).1 ∉
      prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true)) (markerCell s b) i.val := by
  exact marker_occupied_prefix_fresh s b final i

/-- The same source-indexed freshness holds on the trigger BACKWRITE branch. -/
theorem backwrite_prefix_fresh (b final w : Bool) (i : Fin 534) :
    (backwriteCell i).1 ∉
      prefixOccupied (insert (pos 7 1 0) (postLoOccupied b final w false))
        backwriteCell i.val := by
  exact backwrite_occupied_prefix_fresh b final w i

theorem pt_of_pos_eq {q r : Tile.Construction.Prefix.NativeReturn.Pt}
    (h : pos q.1 q.2.1 q.2.2 = pos r.1 r.2.1 r.2.2) : q = r := by
  apply Prod.ext
  · simpa [pos] using congr_fun h 0
  · apply Prod.ext
    · simpa [pos] using congr_fun h 1
    · simpa [pos] using congr_fun h 2

/-- A simple adjacent source chain cannot immediately reverse direction: its
predecessor and successor occur at distinct source indices. -/
theorem chain_noUturn (xs : List Pt)
    (hc : Tile.Construction.Prefix.PolylineAdjacency.Chain xs) (hn : xs.Nodup)
    (j : Nat) (hj : j + 2 < xs.length) :
    toward (xs[j+1]'(by omega)) (xs[j]'(by omega)) ≠
      toward (xs[j+1]'(by omega)) (xs[j+2]'hj) := by
  have hl := Tile.Construction.Prefix.PolylineAdjacency.chain_indexed xs hc j (by omega)
  have hr := Tile.Construction.Prefix.PolylineAdjacency.chain_indexed xs hc (j+1) (by omega)
  have hprev := Tile.Construction.Prefix.PolylineAdjacency.Link.geometry hl
  have hnext := Tile.Construction.Prefix.PolylineAdjacency.Link.geometry hr
  change nbr (pos (xs[j]'(by omega)).1 (xs[j]'(by omega)).2.1
      (xs[j]'(by omega)).2.2)
    (toward (xs[j]'(by omega)) (xs[j+1]'(by omega))) =
    pos (xs[j+1]'(by omega)).1 (xs[j+1]'(by omega)).2.1
      (xs[j+1]'(by omega)).2.2 at hprev
  change nbr (pos (xs[j+1]'(by omega)).1 (xs[j+1]'(by omega)).2.1
      (xs[j+1]'(by omega)).2.2)
    (toward (xs[j+1]'(by omega)) (xs[j+2]'hj)) =
    pos (xs[j+2]'hj).1 (xs[j+2]'hj).2.1 (xs[j+2]'hj).2.2 at hnext
  have hrev := hl.2.2.2
  intro he
  have hback :
      nbr (pos (xs[j+1]'(by omega)).1 (xs[j+1]'(by omega)).2.1
        (xs[j+1]'(by omega)).2.2)
        (toward (xs[j+1]'(by omega)) (xs[j]'(by omega))) =
      pos (xs[j]'(by omega)).1 (xs[j]'(by omega)).2.1
        (xs[j]'(by omega)).2.2 := by
    rw [hrev,← hprev]
    exact nbr_nbr_opposite _ _
  rw [he] at hback
  have hp : xs[j]'(by omega) = xs[j+2]'hj := pt_of_pos_eq (hback.symm.trans hnext)
  have hi := hn.getElem_inj_iff.mp hp
  omega

theorem marker_noUturn (j : Fin 90) (hj : j.val + 1 < 90) :
    toward (markerPoint j) (markerPrev j) ≠
      toward (markerPoint j) (markerNext j) := by
  by_cases hz : j.val = 0
  · have he : j = 0 := Fin.ext hz
    subst j
    decide
  · have h := chain_noUturn markerPoints
      Tile.Construction.Prefix.PolylineAdjacency.markerPoints_chain
      Tile.Construction.Prefix.PathGeometry.markerPoints_nodup (j.val-1)
      (by simpa [marker_length] using (show j.val - 1 + 2 < 90 by omega))
    have he1 : j.val - 1 + 1 = j.val := by omega
    have he2 : j.val - 1 + 2 = j.val + 1 := by omega
    simp only [he1,he2] at h
    have hp : markerPrev j = markerPoint ⟨j.val-1,by omega⟩ := by
      simp [markerPrev,hz]
    have hn : markerNext j = markerPoint ⟨j.val+1,hj⟩ := by
      simp [markerNext,hj]
    rw [hp,hn]
    exact h

theorem backwrite_noUturn (j : Fin 534) (hj : j.val + 1 < 534) :
    toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
      (Tile.Construction.Prefix.Backwrite.predecessor j) ≠
    toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
      (Tile.Construction.Prefix.Backwrite.successor j) := by
  by_cases hz : j.val = 0
  · have he : j = 0 := Fin.ext hz
    subst j
    decide
  · have h := chain_noUturn Tile.Construction.Prefix.Backwrite.backwritePoints
      Tile.Construction.Prefix.PolylineAdjacency.backwritePoints_chain
      Tile.Construction.Prefix.PathGeometry.backwritePoints_nodup (j.val-1)
      (by simpa [Tile.Construction.Prefix.Backwrite.backwrite_length] using
        (show j.val - 1 + 2 < 534 by omega))
    have he1 : j.val - 1 + 1 = j.val := by omega
    have he2 : j.val - 1 + 2 = j.val + 1 := by omega
    simp only [he1,he2] at h
    have hp : Tile.Construction.Prefix.Backwrite.predecessor j =
        Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩ := by
      simp [Tile.Construction.Prefix.Backwrite.predecessor,hz]
    have hn : Tile.Construction.Prefix.Backwrite.successor j =
        Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,hj⟩ := by
      simp [Tile.Construction.Prefix.Backwrite.successor,hj]
    rw [hp,hn]
    exact h

/-- Exact source glue on every marker interior output face. -/
theorem marker_edge_output (s : State) (b : Bool) (j : Fin 90)
    (hj : j.val + 1 < 90) :
    (markerCell s b j).2
      (toward (markerPoint j) (markerNext j)) =
      some (.markEdge true (step s b).2 j.val) := by
  change markerTile true (step s b).2 j
    (toward (markerPoint j) (markerNext j)) = _
  have hd : toward (markerPoint j) (markerNext j) ≠
      toward (markerPoint j) (markerPrev j) := (marker_noUturn j hj).symm
  simp [markerTile,hd,markerOutgoing,hj]

/-- Exact source glue on every BACKWRITE interior output face. -/
theorem backwrite_edge_output (j : Fin 533) :
    (backwriteCell ⟨j.val,by omega⟩).2
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)) =
      some (.backwriteEdge j) := by
  change Tile.Construction.Prefix.Backwrite.backwriteTile ⟨j.val,by omega⟩
    (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)) = _
  have hj : j.val + 1 < 534 := by have := j.isLt; omega
  have hd : toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩) ≠
      toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.predecessor ⟨j.val,by omega⟩) :=
    (backwrite_noUturn ⟨j.val,by omega⟩ hj).symm
  simp [Tile.Construction.Prefix.Backwrite.backwriteTile,hd,
    Tile.Construction.Prefix.Backwrite.outgoing,hj]

/-- The marker input face points to LO at role zero and to the immediately
preceding source marker at every later role, both already occupied. -/
theorem marker_predecessor_occupied (s : State) (b final : Bool)
    (j : Fin 90) :
    nbr (markerCell s b j).1 (toward (markerPoint j) (markerPrev j)) ∈
      prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true)) (markerCell s b) j.val := by
  by_cases hz : j.val = 0
  · have he : j = 0 := Fin.ext hz
    subst j
    have hp : nbr (markerCell s b 0).1
        (toward (markerPoint 0) (markerPrev 0)) = pos 7 1 0 := by
      change nbr (pos (markerPoint 0).1 (markerPoint 0).2.1
        (markerPoint 0).2.2) (toward (markerPoint 0) (markerPrev 0)) = _
      decide
    rw [hp]
    change pos 7 1 0 ∈ insert (pos 7 1 0)
      (postLoOccupied b final (step s b).1 true) ∪ _
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · have hj : j.val - 1 + 1 < 90 := by have := j.isLt; omega
    have hg := Tile.Construction.Prefix.PolylineAdjacency.marker_indexed_geometry
      (j.val-1) hj
    have hprev : markerPrev j = markerPoint ⟨j.val-1,by omega⟩ := by
      simp [markerPrev,hz]
    have he : j.val - 1 + 1 = j.val := by omega
    have hrev : nbr (markerCell s b j).1
        (toward (markerPoint j) (markerPrev j)) =
        (markerCell s b ⟨j.val-1,by omega⟩).1 := by
      rw [hprev]
      have hpos := hg.1
      have hdir := hg.2
      simp only [he] at hpos hdir
      change nbr (pos (markerPoint ⟨j.val-1,by omega⟩).1
        (markerPoint ⟨j.val-1,by omega⟩).2.1
        (markerPoint ⟨j.val-1,by omega⟩).2.2)
        (toward (markerPoint ⟨j.val-1,by omega⟩) (markerPoint j)) =
        pos (markerPoint j).1 (markerPoint j).2.1
          (markerPoint j).2.2 at hpos
      change nbr (pos (markerPoint j).1 (markerPoint j).2.1
        (markerPoint j).2.2)
        (toward (markerPoint j) (markerPoint ⟨j.val-1,by omega⟩)) = _
      rw [hdir,← hpos]
      exact nbr_nbr_opposite _ _
    rw [hrev]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨j.val-1,by omega⟩,?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega

/-- Every BACKWRITE input points to the occupied LO parent or an earlier source role. -/
theorem backwrite_predecessor_occupied (b final w : Bool)
    (j : Fin 534) :
    nbr (backwriteCell j).1 (toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
        (Tile.Construction.Prefix.Backwrite.predecessor j)) ∈
      prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final w false)) (backwriteCell) j.val := by
  by_cases hz : j.val = 0
  · have he : j = 0 := Fin.ext hz
    subst j
    have hp : nbr (backwriteCell 0).1
        (toward (Tile.Construction.Prefix.Backwrite.backwritePoint 0)
            (Tile.Construction.Prefix.Backwrite.predecessor 0)) = pos 7 1 0 := by
      change nbr (pos (Tile.Construction.Prefix.Backwrite.backwritePoint 0).1
          (Tile.Construction.Prefix.Backwrite.backwritePoint 0).2.1
        (Tile.Construction.Prefix.Backwrite.backwritePoint 0).2.2)
            (toward (Tile.Construction.Prefix.Backwrite.backwritePoint 0)
            (Tile.Construction.Prefix.Backwrite.predecessor 0)) = _
      decide
    rw [hp]
    change pos 7 1 0 ∈ insert (pos 7 1 0)
      (postLoOccupied b final w false) ∪ _
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · have hj : j.val - 1 + 1 < 534 := by have := j.isLt; omega
    have hg := Tile.Construction.Prefix.PolylineAdjacency.backwrite_indexed_geometry
      (j.val-1) hj
    have hprev : Tile.Construction.Prefix.Backwrite.predecessor j =
        Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩ := by
      simp [Tile.Construction.Prefix.Backwrite.predecessor,hz]
    have he : j.val - 1 + 1 = j.val := by omega
    have hrev : nbr (backwriteCell j).1
        (toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
            (Tile.Construction.Prefix.Backwrite.predecessor j)) =
        (backwriteCell ⟨j.val-1,by omega⟩).1 := by
      rw [hprev]
      have hpos := hg.1
      have hdir := hg.2
      simp only [he] at hpos hdir
      change nbr (pos (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩).1
        (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩).2.1
        (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩).2.2)
        (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩)
            (Tile.Construction.Prefix.Backwrite.backwritePoint j)) =
        pos (Tile.Construction.Prefix.Backwrite.backwritePoint j).1
            (Tile.Construction.Prefix.Backwrite.backwritePoint j).2.1
          (Tile.Construction.Prefix.Backwrite.backwritePoint j).2.2 at hpos
      change nbr (pos (Tile.Construction.Prefix.Backwrite.backwritePoint j).1
          (Tile.Construction.Prefix.Backwrite.backwritePoint j).2.1
        (Tile.Construction.Prefix.Backwrite.backwritePoint j).2.2)
        (toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
            (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val-1,by omega⟩)) = _
      rw [hdir,← hpos]
      exact nbr_nbr_opposite _ _
    rw [hrev]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨j.val-1,by omega⟩,?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega

/-- Every non-output marker port is either its occupied input or blank. -/
theorem marker_edge_other (S : System 3 Label)
    (s : State) (b final : Bool) (j : Fin 90)
    (hj : j.val + 1 < 90) (d : Direction 3)
    (hd : d ≠ toward (markerPoint j) (markerNext j)) :
    nbr (markerCell s b j).1 d ∈
      prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true)) (markerCell s b) j.val ∨
      indexedIncoming S (canonicalIndex S.tileSet) (markerCell s b j).2 d = ∅ := by
  by_cases hi : d = toward (markerPoint j) (markerPrev j)
  · left
    simpa only [hi] using marker_predecessor_occupied s b final j
  · right
    have hb : (markerCell s b j).2 d = none := by
      change markerTile true (step s b).2 j d = none
      simp [markerTile,hi,hd]
    simp [indexedIncoming,hb]

/-- Every non-output BACKWRITE port is either its occupied input or blank. -/
theorem backwrite_edge_other (S : System 3 Label)
    (b final w : Bool) (j : Fin 534)
    (d : Direction 3)
    (hd : d ≠ toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
      (Tile.Construction.Prefix.Backwrite.successor j)) :
    nbr (backwriteCell j).1 d ∈
      prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final w false)) backwriteCell j.val ∨
      indexedIncoming S (canonicalIndex S.tileSet) (backwriteCell j).2 d = ∅ := by
  by_cases hi : d = toward (Tile.Construction.Prefix.Backwrite.backwritePoint j)
      (Tile.Construction.Prefix.Backwrite.predecessor j)
  · left
    simpa only [hi] using backwrite_predecessor_occupied b final w j
  · right
    have hb : (backwriteCell j).2 d = none := by
      change Tile.Construction.Prefix.Backwrite.backwriteTile j d = none
      simp [Tile.Construction.Prefix.Backwrite.backwriteTile,hi,hd]
    simp [indexedIncoming,hb]

/-- Source-indexed marker interior, conditional only on physical glue strength. -/
theorem marker_edge_localStep (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s = true)
    (j : Fin 90) (hj : j.val + 1 < 90)
    (hstrength : 0 < S.glue.strength (.markEdge true (step s b).2 j.val)) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true)) (markerCell s b) j.val)
      ⟨markerCell s b j,toward (markerPoint j) (markerNext j),
        markerCell s b ⟨j.val+1,hj⟩⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · have hn : markerNext j = markerPoint ⟨j.val+1,hj⟩ := by
      simp [markerNext,hj]
    rw [hn]
    have hg := (Tile.Construction.Prefix.PolylineAdjacency.marker_indexed_geometry j.val hj).1
    change nbr (pos (markerPoint j).1 (markerPoint j).2.1 (markerPoint j).2.2)
      (toward (markerPoint j) (markerPoint ⟨j.val+1,hj⟩)) =
      pos (markerPoint ⟨j.val+1,hj⟩).1
        (markerPoint ⟨j.val+1,hj⟩).2.1
        (markerPoint ⟨j.val+1,hj⟩).2.2
    exact hg
  · have hf := marker_prefix_fresh s b final ⟨j.val+1,hj⟩
    rw [prefixOccupied_succ _ _ j.val j.isLt] at hf
    exact fun hm => hf (Finset.mem_insert_of_mem hm)
  · change indexedIncoming S _ (markerCell s b j).2 _ = _
    have ho := marker_edge_output s b j hj
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup
        ((toward (markerPoint j) (markerNext j)).opposite,
          some (.markEdge true (step s b).2 j.val)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre
          (toward (markerPoint j) (markerNext j)).opposite
          (some (.markEdge true (step s b).2 j.val)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
        Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hi]
    exact marker_edge_fibre s b hs j.val hj
  · exact marker_edge_other S s b final j hj

/-- Source-indexed BACKWRITE interior, conditional only on physical glue strength. -/
theorem backwrite_edge_localStep (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (j : Fin 533)
    (hstrength : 0 < S.glue.strength (.backwriteEdge j)) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 false)) backwriteCell j.val)
      ⟨backwriteCell ⟨j.val,by omega⟩,
        toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
          (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩),
        backwriteCell ⟨j.val+1,by omega⟩⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · have hj : j.val + 1 < 534 := by have := j.isLt; omega
    have hn : Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩ =
        Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,hj⟩ := by
      simp [Tile.Construction.Prefix.Backwrite.successor,hj]
    rw [hn]
    have hg := (Tile.Construction.Prefix.PolylineAdjacency.backwrite_indexed_geometry j.val hj).1
    change nbr (pos (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩).1
      (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩).2.1
      (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩).2.2)
      (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
        (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,hj⟩)) =
      pos (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,hj⟩).1
        (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,hj⟩).2.1
        (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val+1,hj⟩).2.2
    exact hg
  · have hf := backwrite_prefix_fresh b final (step s b).1 ⟨j.val+1,by omega⟩
    rw [prefixOccupied_succ _ _ j.val (by omega : j.val < 534)] at hf
    exact fun hm => hf (Finset.mem_insert_of_mem hm)
  · change indexedIncoming S _ (backwriteCell ⟨j.val,by omega⟩).2 _ = _
    have ho := backwrite_edge_output j
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hi : (canonicalIndex S.tileSet).lookup
        ((toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
          (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite,
          some (.backwriteEdge j)) =
        Tile.Construction.Prefix.OddFamily.stationFamily.fibre
          (toward (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨j.val,by omega⟩)
            (Tile.Construction.Prefix.Backwrite.successor ⟨j.val,by omega⟩)).opposite
          (some (.backwriteEdge j)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
        Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hi]
    exact backwrite_edge_fibre s b hs j
  · intro d hd
    exact backwrite_edge_other S b final (step s b).1 ⟨j.val,by omega⟩
      d hd

/-- Entire source-indexed marker interior route, starting at marker role zero. -/
theorem marker_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s = true)
    (hstrength : ∀ j : Fin 90, j.val + 1 < 90 →
      0 < S.glue.strength (.markEdge true (step s b).2 j.val)) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (pos 7 1 0) (postLoOccupied b final (step s b).1 true))
      (List.ofFn (markerCell s b)) := by
  let base := insert (pos 7 1 0) (postLoOccupied b final (step s b).1 true)
  let occupied := prefixOccupied base (markerCell s b)
  have hstep : ∀ j (hj : j+1<90), ∃ out,
      LocalStepOK S (canonicalIndex S.tileSet) (occupied j)
        ⟨markerCell s b ⟨j,by omega⟩,out,markerCell s b ⟨j+1,hj⟩⟩ := by
    intro j hj
    exact ⟨toward (markerPoint ⟨j,by omega⟩)
      (markerNext ⟨j,by omega⟩),
      marker_edge_localStep S hstock s b final hs ⟨j,by omega⟩ hj
        (hstrength ⟨j,by omega⟩ hj)⟩
  have hoccupied : ∀ j (hj : j<90), occupied (j+1) =
      insert (markerCell s b ⟨j,hj⟩).1 (occupied j) := by
    intro j hj
    exact prefixOccupied_succ _ _ j hj
  have hr := Tile.Construction.Prefix.StoreSchedule.route_ofFn S (canonicalIndex S.tileSet) 90
    (markerCell s b) occupied hstep hoccupied
  simpa only [occupied,prefixOccupied_zero,base] using hr

/-- The source guide positions identify their indices, independent of the
first-role input patch. -/
theorem guide_position_injective (s : State) (b : Bool) :
    Function.Injective (fun i : Fin 63 => (guideCell s b i).1) := by
  intro i j he
  have hp : Tile.Construction.Prefix.Guide.thisPoint i =
      Tile.Construction.Prefix.Guide.thisPoint j :=
    pt_of_pos_eq he
  have hnodup := Tile.Construction.Prefix.PathGeometry.guidePoints_drop_one_nodup
  have hi : i.val < (Tile.Construction.Prefix.Guide.guidePoints.drop 1).length := by
    simp [Tile.Construction.Prefix.Guide.guide_length]
    omega
  have hj : j.val < (Tile.Construction.Prefix.Guide.guidePoints.drop 1).length := by
    simp [Tile.Construction.Prefix.Guide.guide_length]
    omega
  have hp' : (Tile.Construction.Prefix.Guide.guidePoints.drop 1)[i.val]'hi =
      (Tile.Construction.Prefix.Guide.guidePoints.drop 1)[j.val]'hj := by
    simpa only [List.getElem_drop, Tile.Construction.Prefix.Guide.thisPoint,
      Tile.Construction.Prefix.Guide.sourcePoint, Nat.add_comm] using hp
  exact Fin.ext (hnodup.getElem_inj_iff.mp hp')

/-- Every guide role is fresh relative to earlier guide source roles. -/
theorem guide_strict_prefix_fresh (s : State) (b : Bool) (i : Fin 63) :
    (guideCell s b i).1 ∉
      ((Finset.univ.filter (fun j : Fin 63 => j.val < i.val)).image
        (fun j => (guideCell s b j).1)) := by
  intro hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hij := guide_position_injective s b he
  have hj := (Finset.mem_filter.mp hj).2
  subst j
  omega

end Tile.Construction.Prefix.OddContinuation



end

-- source: Tile.Construction.Prefix.GuideInterior
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.GuideInterior

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.PolylineAdjacency Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PostLoRoute

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.OddCoverage

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.ReturnPath

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.OddContinuation

open Tile.Construction.Prefix.ReaderSchedule Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreExit Tile.Construction.Prefix.DoubleSchedule

open Tile.Construction.Prefix.ReturnOrder

theorem guide_goodSegments :
    GoodSegments (guideCorners.zip guideCorners.tail) := by decide

theorem guidePoints_drop_one_chain :
    Chain (guidePoints.drop 1) := by
  have hc := flatMap_axisSegment_chain _ guide_goodSegments
  have he : guidePoints.drop 1 =
      (guideCorners.zip guideCorners.tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
    exact polyline_drop_one_eq_pairSegments guideCorners
  rw [he]
  exact hc

theorem guide_indexed_geometry (j : Nat) (hj : j + 1 < 63) :
    let q := thisPoint ⟨j, by omega⟩
    let r := thisPoint ⟨j + 1, hj⟩
    nbr (pos q.1 q.2.1 q.2.2) (toward q r) =
      pos r.1 r.2.1 r.2.2 ∧
    toward r q = (toward q r).opposite := by
  dsimp
  have hl := chain_indexed (guidePoints.drop 1)
    guidePoints_drop_one_chain j (by simp [guide_length]; omega)
  have hq : (guidePoints.drop 1)[j]'(by simp [guide_length]; omega) =
      thisPoint ⟨j, by omega⟩ := by
    simp [thisPoint, sourcePoint, guide_length]
  have hr : (guidePoints.drop 1)[j+1]'(by simp [guide_length]; omega) =
      thisPoint ⟨j+1, hj⟩ := by
    simp [thisPoint, sourcePoint, guide_length]
  rw [hq, hr] at hl
  exact ⟨hl.geometry, hl.2.2.2⟩

theorem guide_noUturn (i : Fin 63) :
    toward (thisPoint i) (prevPoint i) ≠
      toward (thisPoint i) (nextPoint i) := by
  have h : ∀ j : Fin 63,
      toward (thisPoint j) (prevPoint j) ≠
        toward (thisPoint j) (nextPoint j) := by decide
  exact h i

theorem guide_nonzero_position (i : Fin 63) (hi : i ≠ 0) :
    pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2 ≠ pos 8 1 0 := by
  have h : ∀ j : Fin 63,
      pos (thisPoint j).1 (thisPoint j).2.1 (thisPoint j).2.2 = pos 8 1 0 →
        j = 0 := by decide
  exact fun he => hi (h i he)

theorem guide_interior_output (s : State) (b : Bool) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    (guideCell s b i).2 (toward (thisPoint i) (nextPoint i)) =
      some (.guide true (step s b).2 (.edge ⟨i.val, by omega⟩)) := by
  have hdir := guide_noUturn i
  by_cases hz : i = 0
  · subst i
    have h0 : toward (thisPoint 0) (nextPoint 0) = xp := by decide
    have hface : toward (thisPoint 0) (prevPoint 0) = xm := by decide
    have hpos0 : pos (thisPoint 0).1 (thisPoint 0).2.1 (thisPoint 0).2.2 =
        pos 8 1 0 := by decide
    rw [h0]
    simp [guideCell, Tile.Construction.Prefix.ResetReceivers.patchedGuideRoleTile,
      firstGuideTile, guideTile, Tile.Construction.Prefix.Guide.outgoing, hface, hpos0,
      h0, xp, xm, zm]
  · have hpos := guide_nonzero_position i hz
    simp [guideCell, Tile.Construction.Prefix.ResetReceivers.patchedGuideRoleTile,
      firstGuideTile, guideTile, hpos, hdir.symm, Tile.Construction.Prefix.Guide.outgoing, hi]

theorem guide_interior_input (s : State) (b : Bool) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    (guideCell s b ⟨i.val + 1, hi⟩).2
      (toward (thisPoint i) (nextPoint i)).opposite =
      some (.guide true (step s b).2 (.edge ⟨i.val, by omega⟩)) := by
  let j : Fin 63 := ⟨i.val + 1,hi⟩
  have hpos : (guideCell s b j).2 = guideTile true (step s b).2 j := by
    simp [guideCell, Tile.Construction.Prefix.ResetReceivers.patchedGuideRoleTile,
      firstGuideTile, guide_nonzero_position j (by simp [j])]
  change (guideCell s b j).2 _ = _
  rw [hpos]
  have hpt : prevPoint j = thisPoint i := by
    simp [prevPoint, thisPoint, sourcePoint, j]
  have hdir := (guide_indexed_geometry i.val hi).2
  have hrev : (toward (thisPoint i) (nextPoint i)).opposite =
      toward (thisPoint j) (prevPoint j) := by
    have hn : nextPoint i = thisPoint j := by
      simp [nextPoint, thisPoint, sourcePoint, j]
    rw [hn, hpt]
    simpa only [j] using hdir.symm
  rw [hrev]
  simp [guideTile, Tile.Construction.Prefix.Guide.incoming, j]

theorem wrap_noGuideEdge (s : State) (t : PhysicalTile 3 Label)
    (h : NoGuideEdge t) : NoGuideEdge (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp [ht, guideEdgeKey]
  · exact h d

theorem rawReader_noGuideEdge (s : State) (b : Bool) (r : Role) :
    NoGuideEdge (rawTile true s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

theorem reader_noGuideEdge (s : State) (b : Bool) (r : Role) :
    NoGuideEdge (readerTile true s b r) := by
  intro d
  have hr := rawReader_noGuideEdge s b r d
  unfold readerTile
  split_ifs <;> first | exact hr | rfl | simpa [guideEdgeKey] using hr

theorem rawStore_noGuideEdge (s : State) (b : Bool)
    (a : StoreAtom (s,b)) : NoGuideEdge (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp only [rawStoreRoleCell, storeInitialCell,
      startTile, startSecondTile, bridgeStartTile, northCornerTile,
      Bool.true_eq, ↓reduceIte, tile2] <;> split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i =>
      simp only [rawStoreRoleCell, northRunTile, tile2]
      split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell, storeTerminalCell, storeTerminalIndex,
          oddTerminal, List.getElem_cons_zero, List.getElem_cons_succ, tile2] <;>
        dsimp <;> simp only [tile2] <;> split_ifs <;> rfl

theorem shiftedStore_noGuideEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoGuideEdge t) :
    NoGuideEdge (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

theorem nativeStore_noGuideEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoGuideEdge t) :
    NoGuideEdge (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noGuideEdge s t h d

theorem store_source_noGuideEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoGuideEdge (nativeStoreTile true s b q t) := by
  apply nativeStore_noGuideEdge
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoGuideEdge t0 := by simpa only [ha] using rawStore_noGuideEdge s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noGuideEdge s b q0 t0 ht
  · cases hm
    exact shiftedStore_noGuideEdge s b q0 t0 ht

theorem double_noGuideEdge (s : State) (b : Bool) (i : Fin 30) :
    NoGuideEdge (doubleTile true s b i) := by
  intro d
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem return_path_noGuideEdge (s : State) (b : Bool)
    (i : PathIndex s b) : NoGuideEdge (shiftedReturnTile true s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturn_noGuideEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoGuideEdge t) :
    NoGuideEdge (nativeReturnTile true s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noGuideEdge s t h d

theorem return_source_noGuideEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoGuideEdge (nativeReturnTile true s b q t) := by
  apply nativeReturn_noGuideEdge
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact return_path_noGuideEdge s b i
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact return_path_noGuideEdge s b i

theorem lo_noGuideEdge (s : State) (b : Bool) :
    NoGuideEdge (loCell s b).2 := by
  intro d
  cases hw : (step s b).1 <;> by_cases ht : hasTail s=true <;>
    by_cases hb : isTrigger s b=true <;>
    rcases d with ⟨a,sgn⟩ <;> fin_cases a <;> cases sgn <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,northShift,
      sourceStoreY,wrapNative,tile2,hw,ht,hb,guideEdgeKey,
      xp,xm,yp,ym,zm,zp,pos]

theorem native_noGuideEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) : NoGuideEdge t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noGuideEdge s b r
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noGuideEdge s b q0 t0 hm
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noGuideEdge s b i
    · simp at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact return_source_noGuideEdge s b q0 t0 hm
  · have he : t=(loCell s b).2 := by
      simpa [shiftedLoTail,oddLoTail,loCell,oddLoRoleTile] using congrArg Prod.snd
        (List.mem_singleton.mp (show (q,t) ∈ [loCell s b] from h))
    rw [he]
    exact lo_noGuideEdge s b

theorem marker_noGuideEdge (next : State) (i : Fin 90) :
    NoGuideEdge (markerTile true next i) := by
  intro d
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noGuideEdge (i : Fin 534) :
    NoGuideEdge (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro d
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem fork_noGuideEdge (s : State) (b : Bool) :
    NoGuideEdge (forkTile true s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

/-- A guide edge in the complete original odd station stock comes from one
of its source-positioned guide roles. -/
theorem station_guide_edge_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (d : Direction 3) (next : State) (j : Fin 62)
    (h : t d = some (.guide true next (.edge j))) :
    ∃ s b i, t = (guideCell s b i).2 := by
  have hn : (t d).bind guideEdgeKey ≠ none := by
    simpa [h, guideEdgeKey]
  obtain ⟨s,b,q,ht⟩ := (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece,List.mem_append] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · exact False.elim (hn (native_noGuideEdge s b q t ht d))
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      cases he
      exact False.elim (hn (marker_noGuideEdge (step s b).2 i d))
    · simp at ht
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      cases he
      exact False.elim (hn (backwrite_noGuideEdge i d))
    · simp at ht
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    cases he
    exact ⟨s,b,i,rfl⟩
  · have he := List.mem_singleton.mp ht
    cases he
    exact False.elim (hn (fork_noGuideEdge s b d))

theorem patched_edge_raw (s : State) (b : Bool) (j : Fin 63)
    (d : Direction 3) (next : State) (i : Fin 62)
    (h : (guideCell s b j).2 d = some (.guide true next (.edge i))) :
    guideTile true (step s b).2 j d = some (.guide true next (.edge i)) := by
  change firstGuideTile true s b
    (pos (thisPoint j).1 (thisPoint j).2.1 (thisPoint j).2.2)
    (guideTile true (step s b).2 j) d = _ at h
  unfold firstGuideTile at h
  split_ifs at h <;> first | exact h | cases h

theorem raw_guide_receiver_index (next next' : State)
    (i : Fin 63) (hi : i.val + 1 < 63) (j : Fin 63)
    (h : guideTile true next' j
        (toward (thisPoint i) (nextPoint i)).opposite =
          some (.guide true next (.edge ⟨i.val, by omega⟩))) :
    next' = next ∧ j.val = i.val + 1 := by
  let d := toward (thisPoint i) (nextPoint i)
  change guideTile true next' j d.opposite = _ at h
  by_cases hin : d.opposite = toward (thisPoint j) (prevPoint j)
  · simp only [guideTile, hin, ↓reduceIte] at h
    have he := Label.guide.inj (Option.some.inj h)
    have hnext : next' = next := he.2.1
    have hp : Tile.Construction.Prefix.Guide.incoming j = .edge ⟨i.val, by omega⟩ := he.2.2
    by_cases hz : j.val = 0
    · simp [Tile.Construction.Prefix.Guide.incoming, hz] at hp
    · simp [Tile.Construction.Prefix.Guide.incoming, hz] at hp
      exact ⟨hnext, by omega⟩
  · by_cases hout : d.opposite = toward (thisPoint j) (nextPoint j)
    · unfold guideTile at h
      rw [if_neg hin, if_pos hout] at h
      have he := Label.guide.inj (Option.some.inj h)
      have hp : Tile.Construction.Prefix.Guide.outgoing j = .edge ⟨i.val, by omega⟩ := he.2.2
      by_cases hj : j.val + 1 < 63
      · simp [Tile.Construction.Prefix.Guide.outgoing, hj] at hp
        have hji : j = i := Fin.ext (by omega)
        subst j
        exact False.elim (Direction.opposite_ne_self d hout)
      · simp [Tile.Construction.Prefix.Guide.outgoing, hj] at hp
    · simp [guideTile, hin, hout] at h

theorem guide_nonzero_tile (s : State) (b : Bool)
    (j : Fin 63) (hj : j ≠ 0) :
    (guideCell s b j).2 = guideTile true (step s b).2 j := by
  simp [guideCell, Tile.Construction.Prefix.ResetReceivers.patchedGuideRoleTile,
    firstGuideTile, guide_nonzero_position j hj]

/-- The full original odd station family has exactly the next guide tile in
the incoming fibre of an indexed guide edge. -/
theorem guide_edge_fibre (s : State) (b : Bool) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre
      (toward (thisPoint i) (nextPoint i)).opposite
      (some (.guide true (step s b).2 (.edge ⟨i.val, by omega⟩))) =
      {(guideCell s b ⟨i.val + 1, hi⟩).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨s',b',j,rfl⟩ := station_guide_edge_source t ht
      _ (step s b).2 ⟨i.val,by omega⟩ hface
    have hr := raw_guide_receiver_index (step s b).2 (step s' b').2 i hi j
      (patched_edge_raw s' b' j _ (step s b).2 ⟨i.val,by omega⟩ hface)
    have hj : j = ⟨i.val + 1,hi⟩ := Fin.ext hr.2
    subst j
    have hpos : (⟨i.val + 1,hi⟩ : Fin 63) ≠ 0 := by simp
    rw [guide_nonzero_tile s' b' _ hpos,
      guide_nonzero_tile s b _ hpos, hr.1]
    exact Finset.mem_singleton.mpr rfl
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨guide_mem s b ⟨i.val + 1,hi⟩,
      guide_interior_input s b i hi⟩

theorem guide_prefix_fresh (s : State) (b : Bool)
    (base : Finset (Position 3))
    (hbase : ∀ i : Fin 63, (guideCell s b i).1 ∉ base)
    (i : Fin 63) :
    (guideCell s b i).1 ∉
      prefixOccupied base (guideCell s b) i.val := by
  intro hm
  rcases Finset.mem_union.mp hm with hb | hp
  · exact hbase i hb
  · exact guide_strict_prefix_fresh s b i hp

/-- A guide role's raw predecessor is the LO position at role zero and the
previous source guide position thereafter. -/
theorem guide_predecessor_occupied (s : State) (b : Bool)
    (base : Finset (Position 3)) (hlo : pos 7 1 0 ∈ base)
    (i : Fin 63) :
    nbr (guideCell s b i).1 (toward (thisPoint i) (prevPoint i)) ∈
      prefixOccupied base (guideCell s b) i.val := by
  by_cases hz : i.val = 0
  · have he : i = 0 := Fin.ext hz
    subst i
    have hp : nbr (guideCell s b 0).1
        (toward (thisPoint 0) (prevPoint 0)) = pos 7 1 0 := by
      change nbr (pos 8 1 0) xm = pos 7 1 0
      decide
    rw [hp]
    exact Finset.mem_union_left _ hlo
  · have hj : i.val - 1 + 1 < 63 := by omega
    have hg := guide_indexed_geometry (i.val-1) hj
    have he : i.val-1+1=i.val := by omega
    have hprev : prevPoint i = thisPoint ⟨i.val-1,by omega⟩ := by
      simp [prevPoint,thisPoint,sourcePoint,he]
    have hrev : nbr (guideCell s b i).1
        (toward (thisPoint i) (prevPoint i)) =
        (guideCell s b ⟨i.val-1,by omega⟩).1 := by
      rw [hprev]
      have hpos := hg.1
      have hdir := hg.2
      simp only [he] at hpos hdir
      change nbr (pos (thisPoint i).1 (thisPoint i).2.1
        (thisPoint i).2.2)
        (toward (thisPoint i) (thisPoint ⟨i.val-1,by omega⟩)) = _
      rw [hdir,←hpos]
      exact nbr_nbr_opposite _ _
    rw [hrev]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨i.val-1,by omega⟩,?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega

/-- Other guide faces either point to an already occupied parent or carry no
output glue. The first role uses the actual source LO/detour entrance patch. -/
theorem guide_edge_other (S : System 3 Label) (s : State) (b : Bool)
    (base : Finset (Position 3))
    (hlo : pos 7 1 0 ∈ base)
    (hdet : hasTail s || isTrigger s b = true → pos 8 1 (-1) ∈ base)
    (i : Fin 63) (hi : i.val + 1 < 63)
    (d : Direction 3) (hd : d ≠ toward (thisPoint i) (nextPoint i)) :
    nbr (guideCell s b i).1 d ∈
      prefixOccupied base (guideCell s b) i.val ∨
    indexedIncoming S (canonicalIndex S.tileSet) (guideCell s b i).2 d = ∅ := by
  by_cases hz : i = 0
  · subst i
    have hout : toward (thisPoint 0) (nextPoint 0) = xp := by decide
    have hin : toward (thisPoint 0) (prevPoint 0) = xm := by decide
    by_cases hx : d = xm
    · left
      have hp : nbr (guideCell s b 0).1 xm = pos 7 1 0 := by
        change nbr (pos 8 1 0) xm = pos 7 1 0
        decide
      rw [hx,hp]
      exact Finset.mem_union_left _ hlo
    · by_cases hz : d = zm
      · by_cases ha : hasTail s || isTrigger s b = true
        · left
          have hp : nbr (guideCell s b 0).1 zm = pos 8 1 (-1) := by
            change nbr (pos 8 1 0) zm = pos 8 1 (-1)
            decide
          rw [hz,hp]
          exact Finset.mem_union_left _ (hdet ha)
        · right
          have hb : (guideCell s b 0).2 d = none := by
            rw [hz, (guide_inputs s b).2]
            have ht : hasTail s = false := by
              cases h : hasTail s <;> simp [h] at ha ⊢
            have hr : isTrigger s b = false := by
              cases h : isTrigger s b <;> simp [ht,h] at ha ⊢
            simp [ht,hr]
          simp [indexedIncoming,hb]
      · right
        have hb : (guideCell s b 0).2 d = none := by
          have hxp : d ≠ xp := by simpa only [hout] using hd
          have hpos0 : pos (thisPoint 0).1 (thisPoint 0).2.1
              (thisPoint 0).2.2 = pos 8 1 0 := by decide
          rcases d with ⟨a,sgn⟩
          fin_cases a <;> cases sgn <;>
            simp_all [guideCell,Tile.Construction.Prefix.ResetReceivers.patchedGuideRoleTile,
              firstGuideTile,guideTile,hpos0,hin,hout,xp,xm,yp,ym,zm,zp]
        simp [indexedIncoming,hb]
  · by_cases hin : d = toward (thisPoint i) (prevPoint i)
    · left
      simpa only [hin] using guide_predecessor_occupied s b base hlo i
    · right
      have hb : (guideCell s b i).2 d = none := by
        rw [guide_nonzero_tile s b i hz]
        simp [guideTile,hin,hd]
      simp [indexedIncoming,hb]

/-- Every indexed interior guide move is a real local step in the complete
odd station stock, given the source cut's LO/detour occupancy and freshness. -/
theorem guide_edge_localStep (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b : Bool) (base : Finset (Position 3))
    (hbase : ∀ i : Fin 63, (guideCell s b i).1 ∉ base)
    (hlo : pos 7 1 0 ∈ base)
    (hdet : hasTail s || isTrigger s b = true → pos 8 1 (-1) ∈ base)
    (i : Fin 63) (hi : i.val + 1 < 63)
    (hstrength : 0 < S.glue.strength
      (.guide true (step s b).2 (.edge ⟨i.val, by omega⟩))) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (prefixOccupied base (guideCell s b) i.val)
      ⟨guideCell s b i, toward (thisPoint i) (nextPoint i),
        guideCell s b ⟨i.val + 1,hi⟩⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (guide_indexed_geometry i.val hi).1
  · have hf := guide_prefix_fresh s b base hbase ⟨i.val+1,hi⟩
    rw [prefixOccupied_succ _ _ i.val i.isLt] at hf
    exact fun hm => hf (Finset.mem_insert_of_mem hm)
  · change indexedIncoming S _ (guideCell s b i).2 _ = _
    have ho := guide_interior_output s b i hi
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hlookup : (canonicalIndex S.tileSet).lookup
        ((toward (thisPoint i) (nextPoint i)).opposite,
          some (.guide true (step s b).2 (.edge ⟨i.val,by omega⟩))) =
      Tile.Construction.Prefix.OddFamily.stationFamily.fibre
        (toward (thisPoint i) (nextPoint i)).opposite
        (some (.guide true (step s b).2 (.edge ⟨i.val,by omega⟩))) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
        Tile.Construction.Family.Family.mem_fibre,hstock]
    rw [hlookup]
    exact guide_edge_fibre s b i hi
  · intro d hd
    exact guide_edge_other S s b base hlo hdet i hi d hd

/-- The complete 63-role indexed guide interior follows from its source
fibre and occupied-prefix proofs, independently of the exit fork. -/
theorem guide_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b : Bool) (base : Finset (Position 3))
    (hbase : ∀ i : Fin 63, (guideCell s b i).1 ∉ base)
    (hlo : pos 7 1 0 ∈ base)
    (hdet : hasTail s || isTrigger s b = true → pos 8 1 (-1) ∈ base)
    (hstrength : ∀ i : Fin 63, (hi : i.val + 1 < 63) →
      0 < S.glue.strength
        (.guide true (step s b).2 (.edge ⟨i.val, by omega⟩))) :
    RouteOK S (canonicalIndex S.tileSet) base
      (List.ofFn (guideCell s b)) := by
  let occupied := prefixOccupied base (guideCell s b)
  have hstep : ∀ j (hj : j+1<63), ∃ out,
      LocalStepOK S (canonicalIndex S.tileSet) (occupied j)
        ⟨guideCell s b ⟨j,by omega⟩,out,
          guideCell s b ⟨j+1,hj⟩⟩ := by
    intro j hj
    exact ⟨toward (thisPoint ⟨j,by omega⟩)
      (nextPoint ⟨j,by omega⟩),
      guide_edge_localStep S hstock s b base hbase hlo hdet
        ⟨j,by omega⟩ hj (hstrength ⟨j,by omega⟩ hj)⟩
  have hoccupied : ∀ j (hj : j<63), occupied (j+1) =
      insert (guideCell s b ⟨j,hj⟩).1 (occupied j) := by
    intro j hj
    exact prefixOccupied_succ _ _ j hj
  have hr := Tile.Construction.Prefix.StoreSchedule.route_ofFn S (canonicalIndex S.tileSet) 63
    (guideCell s b) occupied hstep hoccupied
  simpa only [occupied,prefixOccupied_zero] using hr

theorem beforeGuide_fold {α : Type} (xs : List α)
    (f : α → Position 3) (base : Finset (Position 3))
    (hb : ∀ q ∈ base, BeforeGuide q)
    (hf : ∀ a, BeforeGuide (f a)) :
    ∀ q ∈ xs.foldl (fun acc a => insert (f a) acc) base,
      BeforeGuide q := by
  induction xs generalizing base with
  | nil => exact hb
  | cons a xs ih =>
    exact ih _ (by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hf a
      · exact hb q hq)

theorem reader_initial_before (b final : Bool) :
    ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.initialOccupied b final,
      BeforeGuide q := by
  cases b <;> cases final <;> intro q h <;>
    simp only [Tile.Construction.Prefix.ReaderSchedule.initialOccupied,
      Finset.mem_insert, Finset.mem_singleton] at h <;>
    rcases h with h | h | h <;> subst q <;>
    simp [BeforeGuide,pos]

theorem reader_pos_before (b : Bool) (r : Role) :
    BeforeGuide (readerPos b r) := by
  unfold BeforeGuide
  cases b <;> cases r <;> decide

theorem store_initial_pos_before (b : Bool)
    (r : StoreInitialRole) : BeforeGuide (initialPos b r) := by
  unfold BeforeGuide
  cases b <;> cases r <;> decide

theorem north_pos_before (b : Bool) (j : Nat) :
    BeforeGuide (northPos b j) := by
  left
  simp [northPos,storeX,pos]

theorem terminal_pos_before (w : Bool) (r : StoreTerminalRole) :
    BeforeGuide (terminalPos w r) := by
  unfold BeforeGuide
  cases w <;> cases r <;> decide

theorem double_pos_before (w : Bool) (i : Fin 30) :
    BeforeGuide (doublePos w i) := by
  left
  have h : ∀ j : Fin 30, doublePos w j 0 ≤ 4 := by
    cases w <;> decide
  exact h i

theorem beforeGuide_insert (base : Finset (Position 3))
    (p : Position 3) (hb : ∀ q ∈ base, BeforeGuide q)
    (hp : BeforeGuide p) : ∀ q ∈ insert p base, BeforeGuide q := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hp
  · exact hb q hq

theorem beforeGuide_union (a b : Finset (Position 3))
    (ha : ∀ q ∈ a, BeforeGuide q)
    (hb : ∀ q ∈ b, BeforeGuide q) :
    ∀ q ∈ a ∪ b, BeforeGuide q := by
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · exact ha q hq
  · exact hb q hq

theorem reader_occupied_before (b final : Bool)
    (k : Tile.Construction.Prefix.ReaderSchedule.Edge) :
    ∀ q ∈ Tile.Construction.Prefix.ReaderSchedule.occupied b final k,
      BeforeGuide q := by
  unfold Tile.Construction.Prefix.ReaderSchedule.occupied
  rw [List.foldl_map]
  exact beforeGuide_fold _ _ _ (reader_initial_before b final)
    (reader_pos_before b)

theorem entry_before (b final : Bool) :
    ∀ q ∈ entryOccupied b final, BeforeGuide q := by
  unfold entryOccupied
  exact beforeGuide_insert _ _ (reader_occupied_before b final .back)
    (reader_pos_before b .branchBack)

theorem north_base_before (b final : Bool) :
    ∀ q ∈ northBaseOccupied b final, BeforeGuide q := by
  unfold northBaseOccupied
  apply beforeGuide_fold
  · exact beforeGuide_insert _ _
      (entry_before b final) (reader_pos_before b .branchLow)
  · exact store_initial_pos_before b

theorem north_occupied_before (b final : Bool) (n : Nat) :
    ∀ q ∈ northOccupied b final n, BeforeGuide q := by
  unfold northOccupied
  apply beforeGuide_union _ _ (north_base_before b final)
  intro q hq
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
  exact north_pos_before b j

theorem terminal_base_before (b final w : Bool) :
    ∀ q ∈ terminalBaseOccupied b final w, BeforeGuide q := by
  unfold terminalBaseOccupied
  apply beforeGuide_insert _ _ (north_occupied_before b final _)
  left
  simp [storeX,pos]

theorem terminal_occupied_before (b final w : Bool)
    (k : TerminalBodyRole) :
    ∀ q ∈ terminalOccupied b final w k, BeforeGuide q := by
  unfold terminalOccupied
  exact beforeGuide_fold _ _ _ (terminal_base_before b final w)
    (terminal_pos_before w)

theorem exit_before (b final w : Bool) :
    ∀ q ∈ exitOccupied b final w, BeforeGuide q := by
  unfold exitOccupied
  exact beforeGuide_insert _ _ (terminal_occupied_before b final w .returnPort)
    (terminal_pos_before w .eastDrop)

theorem double_base_before (b final w : Bool) :
    ∀ q ∈ doubleBase b final w, BeforeGuide q := by
  unfold doubleBase
  exact beforeGuide_insert _ _ (exit_before b final w)
    (terminal_pos_before w .returnPort)

theorem double_occupied_before (b final w : Bool) (n : Nat) :
    ∀ q ∈ doubleOccupied b final w n, BeforeGuide q := by
  unfold doubleOccupied
  apply beforeGuide_union _ _ (double_base_before b final w)
  intro q hq
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
  exact double_pos_before w i

theorem guide_point_mem (i : Fin 63) :
    thisPoint i ∈ guidePoints.drop 1 := by
  have hi : i.val < (guidePoints.drop 1).length := by
    simp only [List.length_drop,guide_length]
    omega
  have he : (guidePoints.drop 1)[i.val]'hi = thisPoint i := by
    simp [thisPoint,sourcePoint]
  rw [←he]
  exact List.getElem_mem hi

theorem point_of_pos_eq {q r : Pt}
    (h : pos q.1 q.2.1 q.2.2 = pos r.1 r.2.1 r.2.2) : q = r := by
  apply Prod.ext
  · simpa [pos] using congr_fun h 0
  · apply Prod.ext
    · simpa [pos] using congr_fun h 1
    · simpa [pos] using congr_fun h 2

theorem guide_not_before (i : Fin 63) :
    ¬ BeforeGuide (pos (thisPoint i).1 (thisPoint i).2.1
        (thisPoint i).2.2) := by
  have hm := guide_point_mem i
  have hx := (guide_bounds _ hm).1
  have ha := guide_avoids_blockers _ hm
  intro hb
  rcases hb with hb | hb | hb
  · change (thisPoint i).1 ≤ 4 at hb
    omega
  · exact ha.1 (point_of_pos_eq hb)
  · exact ha.2 (point_of_pos_eq hb)

/-- The actual post-LO source cut is disjoint from every guide role: the
store/double prefix lies west apart from its two named blockers, and the
native return has x at most seven. -/
theorem guide_postLo_fresh (b final w tail : Bool) (i : Fin 63) :
    pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2 ∉
      postLoOccupied b final w tail := by
  intro hm
  simp only [postLoOccupied,Tile.Construction.Prefix.ReturnOrder.occupied,
    Finset.mem_union] at hm
  rcases hm with hm | hm
  · have hb : BeforeGuide
        (pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2) := by
      split_ifs at hm
      · exact double_occupied_before b final w 30 _ hm
      · exact double_base_before b final w _ hm
    exact guide_not_before i hb
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    have hx := (Tile.Construction.Prefix.ReturnOrder.point_bounds w j).2.1
    have hg := (guide_bounds _ (guide_point_mem i)).1
    have he0 := congrFun he 0
    change Tile.Construction.Prefix.ReturnOrder.point w j 0 = (thisPoint i).1 at he0
    omega

/-- The actual post-LO occupied prefix stays west of the guide/fork, apart
from its two explicit exit blockers. -/
theorem postLo_occupied_bound (b final w tail : Bool)
    (q : Position 3) (hq : q ∈ postLoOccupied b final w tail) :
    q 0 ≤ 7 ∨ q = pos 31 1 1 ∨ q = pos 31 2 0 := by
  simp only [postLoOccupied,Tile.Construction.Prefix.ReturnOrder.occupied,
    Finset.mem_union] at hq
  rcases hq with hq | hq
  · have hb : BeforeGuide q := by
      split_ifs at hq
      · exact double_occupied_before b final w 30 q hq
      · exact double_base_before b final w q hq
    rcases hb with hb | hb | hb
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hb)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    exact Or.inl (Tile.Construction.Prefix.ReturnOrder.point_bounds w j).2.1

theorem guide_marker_fresh (s : State) (b : Bool)
    (i : Fin 63) (n : Nat) :
    (guideCell s b i).1 ∉
      (Finset.univ.filter (fun j : Fin 90 => j.val < n)).image
        (fun j => (markerCell s b j).1) := by
  intro hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hz := Tile.Construction.Prefix.PathGeometry.marker_z_neg (markerPoint j)
    (List.getElem_mem _)
  have hg := (guide_bounds _ (guide_point_mem i)).2
  have he2 := congrFun he 2
  change (markerPoint j).2.2 = (thisPoint i).2.2 at he2
  omega

theorem guide_backwrite_fresh (s : State) (b : Bool)
    (i : Fin 63) (n : Nat) :
    (guideCell s b i).1 ∉
      (Finset.univ.filter (fun j : Fin 534 => j.val < n)).image
        (fun j => (backwriteCell j).1) := by
  intro hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hz := Tile.Construction.Prefix.PathGeometry.backwrite_z_neg
    (Tile.Construction.Prefix.Backwrite.backwritePoint j) (List.getElem_mem _)
  have hg := (guide_bounds _ (guide_point_mem i)).2
  have he2 := congrFun he 2
  change (Tile.Construction.Prefix.Backwrite.backwritePoint j).2.2 =
    (thisPoint i).2.2 at he2
  omega

theorem guide_loBase_fresh (s : State) (b final : Bool)
    (i : Fin 63) :
    (guideCell s b i).1 ∉ insert (pos 7 1 0)
      (postLoOccupied b final (step s b).1 (hasTail s)) := by
  intro hm
  rcases Finset.mem_insert.mp hm with he | hm
  · have hx := (guide_bounds _ (guide_point_mem i)).1
    have he0 := congrFun he 0
    change (thisPoint i).1 = (7 : Int) at he0
    omega
  · exact guide_postLo_fresh b final (step s b).1 (hasTail s) i hm

theorem guide_marker_extend_fresh (s : State) (b : Bool)
    (i : Fin 63) (base : Finset (Position 3))
    (hb : (guideCell s b i).1 ∉ base) :
    (guideCell s b i).1 ∉
      prefixOccupied base (markerCell s b) 90 := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · exact hb hm
  · exact guide_marker_fresh s b i 90 hm

theorem guide_backwrite_extend_fresh (s : State) (b : Bool)
    (i : Fin 63) (base : Finset (Position 3))
    (hb : (guideCell s b i).1 ∉ base) :
    (guideCell s b i).1 ∉
      prefixOccupied base backwriteCell 534 := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · exact hb hm
  · exact guide_backwrite_fresh s b i 534 hm

theorem guideBase_fresh (s : State) (b final : Bool) (i : Fin 63) :
    (guideCell s b i).1 ∉ guideBase s b final := by
  by_cases ht : hasTail s = true
  · have h0 : (guideCell s b i).1 ∉ insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true) := by
      simpa only [ht] using guide_loBase_fresh s b final i
    have h1 := guide_marker_extend_fresh s b i _ h0
    by_cases hr : isTrigger s b = true
    · have h2 := guide_backwrite_extend_fresh s b i _ h1
      simpa [guideBase,ht,hr] using h2
    · simpa [guideBase,ht,hr] using h1
  · have h0 : (guideCell s b i).1 ∉ insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 false) := by
      simpa only [ht] using guide_loBase_fresh s b final i
    by_cases hr : isTrigger s b = true
    · have h1 := guide_backwrite_extend_fresh s b i _ h0
      simpa [guideBase,ht,hr] using h1
    · simpa [guideBase,ht,hr] using h0

theorem guideBase_lo_mem (s : State) (b final : Bool) :
    pos 7 1 0 ∈ guideBase s b final := by
  by_cases ht : hasTail s = true <;>
    by_cases hr : isTrigger s b = true <;>
    simp [guideBase,prefixOccupied,ht,hr]

theorem marker_last_position (s : State) (b : Bool) :
    (markerCell s b 89).1 = pos 8 1 (-1) := by
  change pos (markerPoint 89).1 (markerPoint 89).2.1
    (markerPoint 89).2.2 = pos 8 1 (-1)
  decide

set_option backward.isDefEq.respectTransparency false in
theorem backwrite_last_position :
    (backwriteCell 533).1 = pos 8 1 (-1) := by
  have hp : Tile.Construction.Prefix.Backwrite.backwritePoint 533 = (8,1,-1) := by
    unfold Tile.Construction.Prefix.Backwrite.backwritePoint
        Tile.Construction.Prefix.Backwrite.backwritePoints
    simp only [List.getElem_append,List.length_append,
      Tile.Construction.Prefix.Backwrite.part0_length,
          Tile.Construction.Prefix.Backwrite.part1_length,
      Tile.Construction.Prefix.Backwrite.part2_length,
          Tile.Construction.Prefix.Backwrite.part3_length,
      Tile.Construction.Prefix.Backwrite.part4_length,
          Tile.Construction.Prefix.Backwrite.part5_length,
      Tile.Construction.Prefix.Backwrite.part6_length,
          Tile.Construction.Prefix.Backwrite.part7_length]
    decide
  simp [backwriteCell,hp]

theorem marker_last_mem (s : State) (b : Bool)
    (base : Finset (Position 3)) :
    pos 8 1 (-1) ∈ prefixOccupied base (markerCell s b) 90 := by
  rw [←marker_last_position s b]
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨(89 : Fin 90),?_,rfl⟩
  simp [Finset.mem_filter]

theorem backwrite_last_mem (base : Finset (Position 3)) :
    pos 8 1 (-1) ∈ prefixOccupied base backwriteCell 534 := by
  rw [←backwrite_last_position]
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨(533 : Fin 534),?_,rfl⟩
  simp [Finset.mem_filter]

theorem guideBase_detour_mem (s : State) (b final : Bool)
    (ha : hasTail s || isTrigger s b = true) :
    pos 8 1 (-1) ∈ guideBase s b final := by
  by_cases ht : hasTail s = true
  · by_cases hr : isTrigger s b = true
    · simp only [guideBase,ht,hr,ite_true]
      apply Finset.mem_union_left
      exact marker_last_mem s b _
    · simpa [guideBase,ht,hr] using
        marker_last_mem s b
          (insert (pos 7 1 0)
            (postLoOccupied b final (step s b).1 true))
  · have hr : isTrigger s b = true := by
      cases h : isTrigger s b <;> simp [ht,h] at ha ⊢
    simpa [guideBase,ht,hr] using
      backwrite_last_mem
        (insert (pos 7 1 0)
          (postLoOccupied b final (step s b).1 false))

/-- The real odd source prefix, including any marker or BACKWRITE detour,
discharges every guide-route occupancy premise. -/
theorem source_guide_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ i : Fin 63, (hi : i.val + 1 < 63) →
      0 < S.glue.strength
        (.guide true (step s b).2 (.edge ⟨i.val, by omega⟩))) :
    RouteOK S (canonicalIndex S.tileSet) (guideBase s b final)
      (List.ofFn (guideCell s b)) :=
  guide_routeOK S hstock s b (guideBase s b final)
    (guideBase_fresh s b final) (guideBase_lo_mem s b final)
    (guideBase_detour_mem s b final) hstrength

end Tile.Construction.Prefix.GuideInterior



end

-- source: Tile.Construction.Prefix.GuideFork
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.GuideInterior

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PostLoRoute

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.OddCoverage

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.ReturnPath

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.OddContinuation

open Tile.Construction.Prefix.ReaderSchedule Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.DoubleComposition

open Tile.Construction.Prefix.StoreExit Tile.Construction.Prefix.DoubleSchedule

open Tile.Construction.Prefix.ReturnOrder

theorem wrap_noGuideFork (s : State) (t : PhysicalTile 3 Label)
    (h : NoGuideFork t) : NoGuideFork (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d <;> simp [ht, guideForkKey]
  · exact h d

theorem rawReader_noGuideFork (s : State) (b : Bool) (r : Role) :
    NoGuideFork (rawTile true s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

theorem reader_noGuideFork (s : State) (b : Bool) (r : Role) :
    NoGuideFork (readerTile true s b r) := by
  intro d
  have hr := rawReader_noGuideFork s b r d
  unfold readerTile
  split_ifs <;> first | exact hr | rfl | simpa [guideForkKey] using hr

theorem rawStore_noGuideFork (s : State) (b : Bool)
    (a : StoreAtom (s,b)) : NoGuideFork (rawStoreRoleCell ⟨(s,b),a⟩).2 := by
  intro d
  cases a with
  | inl a =>
    cases a <;> simp only [rawStoreRoleCell, storeInitialCell,
      startTile, startSecondTile, bridgeStartTile, northCornerTile,
      Bool.true_eq, ↓reduceIte, tile2] <;> split_ifs <;> rfl
  | inr a =>
    cases a with
    | inl i =>
      simp only [rawStoreRoleCell, northRunTile, tile2]
      split_ifs <;> rfl
    | inr a =>
      cases a <;>
        simp only [rawStoreRoleCell, storeTerminalCell, storeTerminalIndex,
          oddTerminal, List.getElem_cons_zero, List.getElem_cons_succ, tile2] <;>
        dsimp <;> simp only [tile2] <;> split_ifs <;> rfl

theorem shiftedStore_noGuideFork (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoGuideFork t) :
    NoGuideFork (shiftedStoreTile true s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact h d

theorem nativeStore_noGuideFork (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoGuideFork t) :
    NoGuideFork (nativeStoreTile true s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noGuideFork s t h d

theorem store_source_noGuideFork (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece true s b) :
    NoGuideFork (nativeStoreTile true s b q t) := by
  apply nativeStore_noGuideFork
  obtain ⟨⟨q0,t0⟩,hr,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha⟩ := rawStore_source_role s b q0 t0 hr
  have ht : NoGuideFork t0 := by simpa only [ha] using rawStore_noGuideFork s b a
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      intro d
      simp only [storeBridge,tile2]
      split_ifs <;> rfl
    · cases hm
      exact shiftedStore_noGuideFork s b q0 t0 ht
  · cases hm
    exact shiftedStore_noGuideFork s b q0 t0 ht

theorem double_noGuideFork (s : State) (b : Bool) (i : Fin 30) :
    NoGuideFork (doubleTile true s b i) := by
  intro d
  unfold doubleTile doubleIncoming doubleOutgoing
  split_ifs <;> rfl

theorem return_path_noGuideFork (s : State) (b : Bool)
    (i : PathIndex s b) : NoGuideFork (shiftedReturnTile true s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturn_noGuideFork (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoGuideFork t) :
    NoGuideFork (nativeReturnTile true s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noGuideFork s t h d

theorem return_source_noGuideFork (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece true s b) :
    NoGuideFork (nativeReturnTile true s b q t) := by
  apply nativeReturn_noGuideFork
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact return_path_noGuideFork s b i
    · cases hm
      intro d
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · cases hm; exact return_path_noGuideFork s b i

theorem lo_noGuideFork (s : State) (b : Bool) :
    NoGuideFork (loCell s b).2 := by
  intro d
  cases hw : (step s b).1 <;> by_cases ht : hasTail s=true <;>
    by_cases hb : isTrigger s b=true <;>
    rcases d with ⟨a,sgn⟩ <;> fin_cases a <;> cases sgn <;>
    simp [loCell,oddLoRoleTile,nativeLoTile,northShift,
      sourceStoreY,wrapNative,tile2,hw,ht,hb,guideForkKey,
      xp,xm,yp,ym,zm,zp,pos]

theorem native_noGuideFork (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ nativePiece true s b) : NoGuideFork t := by
  simp only [nativePiece,List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact reader_noGuideFork s b r
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact store_source_noGuideFork s b q0 t0 hm
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact double_noGuideFork s b i
    · simp at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact return_source_noGuideFork s b q0 t0 hm
  · have he : t=(loCell s b).2 := by
      simpa [shiftedLoTail,oddLoTail,loCell,oddLoRoleTile] using congrArg Prod.snd
        (List.mem_singleton.mp (show (q,t) ∈ [loCell s b] from h))
    rw [he]
    exact lo_noGuideFork s b

theorem marker_noGuideFork (next : State) (i : Fin 90) :
    NoGuideFork (markerTile true next i) := by
  intro d
  unfold markerTile markerIncoming markerOutgoing
  split_ifs <;> rfl

theorem backwrite_noGuideFork (i : Fin 534) :
    NoGuideFork (Tile.Construction.Prefix.Backwrite.backwriteTile i) := by
  intro d
  unfold Tile.Construction.Prefix.Backwrite.backwriteTile
      Tile.Construction.Prefix.Backwrite.incoming
    Tile.Construction.Prefix.Backwrite.outgoing
  split_ifs <;> rfl

theorem guide_not_fork_xm (s : State) (b : Bool) (i : Fin 63)
    (next : State) :
    (guideCell s b i).2 xm ≠
      some (.guide true next .fork) := by
  by_cases hz : i = 0
  · subst i
    rw [(guide_inputs s b).1]
    split_ifs <;> simp
  · have hp : pos (thisPoint i).1 (thisPoint i).2.1
        (thisPoint i).2.2 ≠ pos 8 1 0 := by
      intro h
      have hall : ∀ j : Fin 63,
          pos (thisPoint j).1 (thisPoint j).2.1 (thisPoint j).2.2 =
            pos 8 1 0 → j = 0 := by decide
      exact hz (hall i h)
    have hraw : (guideCell s b i).2 =
        guideTile true (step s b).2 i := by
      simp [guideCell,patchedGuideRoleTile,firstGuideTile,hp]
    rw [hraw]
    unfold guideTile
    split_ifs with hin hout
    · have hi : i.val ≠ 0 := fun h => hz (Fin.ext h)
      simp [Tile.Construction.Prefix.Guide.incoming,hi]
    · by_cases hi : i.val + 1 < 63
      · simp [Tile.Construction.Prefix.Guide.outgoing,hi]
      · have hlast : i = 62 := Fin.ext (by omega)
        subst i
        have hface : toward (thisPoint (62 : Fin 63))
            (nextPoint (62 : Fin 63)) = xp := by decide
        simp [hface,xm,xp] at hout
    · simp

/-- A fork input on xm in the complete odd station stock comes from the
source fork constructor. -/
theorem station_fork_source (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (next : State)
    (h : t xm = some (.guide true next .fork)) :
    ∃ s b, t = forkTile true s b := by
  have hn : (t xm).bind guideForkKey ≠ none := by
    simpa [h,guideForkKey]
  obtain ⟨s,b,q,ht⟩ :=
    (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece,List.mem_append] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · exact False.elim (hn (native_noGuideFork s b q t ht xm))
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      cases he
      exact False.elim (hn (marker_noGuideFork (step s b).2 i xm))
    · simp at ht
  · split_ifs at ht
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp ht
      cases he
      exact False.elim (hn (backwrite_noGuideFork i xm))
    · simp at ht
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    cases he
    exact False.elim (guide_not_fork_xm s b i next h)
  · have he := List.mem_singleton.mp ht
    cases he
    exact ⟨s,b,rfl⟩

theorem fork_mem (s : State) (b : Bool) :
    (forkCell s b).2 ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock := by
  apply (Tile.Construction.Prefix.OddFamily.mem_stationFamily_stock_iff _).mpr
  refine ⟨s,b,pos 31 1 0,?_⟩
  unfold stationPiece
  apply List.mem_append_right
  exact List.mem_cons_self

theorem fork_fibre (s : State) (b : Bool) :
    Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm
      (some (.guide true (step s b).2 .fork)) =
      {(forkCell s b).2} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨s',b',rfl⟩ := station_fork_source t ht (step s b).2 hface
    rw [fork_guide_bond] at hface
    have hn : (step s' b').2 = (step s b).2 :=
      (Label.guide.inj (Option.some.inj hface)).2.1
    have he : forkTile true s' b' = forkTile true s b := by
      simp [forkTile,hn]
    exact Finset.mem_singleton.mpr he
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨fork_mem s b,fork_guide_bond true s b⟩

theorem terminal_guide_geometry :
    thisPoint (62 : Fin 63) = (30,1,0) ∧
    nextPoint (62 : Fin 63) = (31,1,0) ∧
    toward (thisPoint (62 : Fin 63))
      (nextPoint (62 : Fin 63)) = xp := by decide

theorem terminal_guide_output (s : State) (b : Bool) :
    (guideCell s b 62).2 xp =
      some (.guide true (step s b).2 .fork) := by
  have hraw : (guideCell s b 62).2 =
      guideTile true (step s b).2 62 := by
    have hp : pos (thisPoint (62 : Fin 63)).1
        (thisPoint (62 : Fin 63)).2.1
        (thisPoint (62 : Fin 63)).2.2 ≠ pos 8 1 0 := by
      simp [terminal_guide_geometry.1,pos]
    simp [guideCell,patchedGuideRoleTile,firstGuideTile,hp]
  rw [hraw]
  have hi : toward (thisPoint (62 : Fin 63))
      (prevPoint (62 : Fin 63)) ≠ xp := by decide
  simp [guideTile,terminal_guide_geometry.2.2,hi.symm,
    Tile.Construction.Prefix.Guide.outgoing]

theorem fork_postLo_fresh (b final w tail : Bool) :
    pos 31 1 0 ∉ postLoOccupied b final w tail := by
  intro hm
  rcases postLo_occupied_bound b final w tail _ hm with hm | hm | hm
  · norm_num [pos] at hm
  · exact (by decide : pos 31 1 0 ≠ pos 31 1 1) hm
  · exact (by decide : pos 31 1 0 ≠ pos 31 2 0) hm

theorem fork_marker_fresh (s : State) (b : Bool) :
    pos 31 1 0 ∉
      (Finset.univ.filter (fun j : Fin 90 => j.val < 90)).image
        (fun j => (markerCell s b j).1) := by
  intro hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hz := marker_z_neg (markerPoint j) (List.getElem_mem _)
  have he2 := congrFun he 2
  change (markerPoint j).2.2 = (0 : Int) at he2
  omega

theorem fork_backwrite_fresh :
    pos 31 1 0 ∉
      (Finset.univ.filter (fun j : Fin 534 => j.val < 534)).image
        (fun j => (backwriteCell j).1) := by
  intro hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hz := backwrite_z_neg
    (Tile.Construction.Prefix.Backwrite.backwritePoint j) (List.getElem_mem _)
  have he2 := congrFun he 2
  change (Tile.Construction.Prefix.Backwrite.backwritePoint j).2.2 = (0 : Int) at he2
  omega

theorem forkBase_fresh (s : State) (b final : Bool) :
    (forkCell s b).1 ∉ guideBase s b final := by
  change pos 31 1 0 ∉ guideBase s b final
  have hbase : pos 31 1 0 ∉ insert (pos 7 1 0)
      (postLoOccupied b final (step s b).1 (hasTail s)) := by
    intro hm
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact (by decide : pos 31 1 0 ≠ pos 7 1 0) hm
    · exact fork_postLo_fresh b final (step s b).1 (hasTail s) hm
  by_cases ht : hasTail s = true
  · have h0 : pos 31 1 0 ∉ insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true) := by
      simpa only [ht] using hbase
    have hm : pos 31 1 0 ∉
        prefixOccupied
          (insert (pos 7 1 0)
            (postLoOccupied b final (step s b).1 true))
          (markerCell s b) 90 := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact h0 h
      · exact fork_marker_fresh s b h
    by_cases hr : isTrigger s b = true
    · simp only [guideBase,ht,hr,ite_true]
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hm h
      · exact fork_backwrite_fresh h
    · simpa [guideBase,ht,hr] using hm
  · have h0 : pos 31 1 0 ∉ insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 false) := by
      simpa only [ht] using hbase
    by_cases hr : isTrigger s b = true
    · simp only [guideBase,ht,hr,ite_false,ite_true]
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact h0 h
      · exact fork_backwrite_fresh h
    · simpa [guideBase,ht,hr] using h0

theorem fork_not_guide_position (s : State) (b : Bool)
    (i : Fin 63) :
    (forkCell s b).1 ≠ (guideCell s b i).1 := by
  intro he
  have hp : thisPoint i = (31,1,0) := by
    apply Prod.ext
    · simpa [forkCell,guideCell,pos] using (congrFun he 0).symm
    · apply Prod.ext
      · simpa [forkCell,guideCell,pos] using (congrFun he 1).symm
      · simpa [forkCell,guideCell,pos] using (congrFun he 2).symm
  have hnodup := guidePoints_drop_one_nodup
  have hi : i.val < (guidePoints.drop 1).length := by
    simp [guide_length]
    omega
  have hf : 63 < (guidePoints.drop 1).length := by
    simp [guide_length]
  have hleft : (guidePoints.drop 1)[i.val]'hi = thisPoint i := by
    simp [thisPoint,sourcePoint]
  have hright : (guidePoints.drop 1)[63]'hf = (31,1,0) := by
    change guidePoints[64]'(by decide) = (31,1,0)
    decide
  have hsame : (guidePoints.drop 1)[i.val]'hi =
      (guidePoints.drop 1)[63]'hf := hleft.trans (hp.trans hright.symm)
  have hidx := hnodup.getElem_inj_iff.mp hsame
  omega

theorem fork_guide_prefix_fresh (s : State) (b final : Bool) :
    (forkCell s b).1 ∉
      prefixOccupied (guideBase s b final) (guideCell s b) 63 := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · exact forkBase_fresh s b final hm
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
    exact fork_not_guide_position s b i he.symm

theorem terminal_guide_other (S : System 3 Label)
    (s : State) (b final : Bool)
    (d : Direction 3) (hd : d ≠ xp) :
    nbr (guideCell s b 62).1 d ∈
      prefixOccupied (guideBase s b final) (guideCell s b) 62 ∨
    indexedIncoming S (canonicalIndex S.tileSet)
      (guideCell s b 62).2 d = ∅ := by
  by_cases hm : d = xm
  · left
    have hpos : nbr (guideCell s b 62).1 xm =
        (guideCell s b 61).1 := by
      change nbr (pos 30 1 0) xm =
        pos (thisPoint (61 : Fin 63)).1
          (thisPoint (61 : Fin 63)).2.1
          (thisPoint (61 : Fin 63)).2.2
      have h61 : thisPoint (61 : Fin 63) = (29,1,0) := by decide
      have hstep : nbr (pos 30 1 0) xm = pos 29 1 0 := by decide
      rw [h61]
      exact hstep
    rw [hm,hpos]
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨(61 : Fin 63),?_,rfl⟩
    simp [Finset.mem_filter]
  · right
    have hraw : (guideCell s b 62).2 =
        guideTile true (step s b).2 62 := by
      have hp : pos (thisPoint (62 : Fin 63)).1
          (thisPoint (62 : Fin 63)).2.1
          (thisPoint (62 : Fin 63)).2.2 ≠ pos 8 1 0 := by
        simp [terminal_guide_geometry.1,pos]
      simp [guideCell,patchedGuideRoleTile,firstGuideTile,hp]
    have hin : toward (thisPoint (62 : Fin 63))
        (prevPoint (62 : Fin 63)) = xm := by decide
    have hout := terminal_guide_geometry.2.2
    have hnone : (guideCell s b 62).2 d = none := by
      rw [hraw]
      simp [guideTile,hin,hout,hm,hd]
    simp [indexedIncoming,hnone]

/-- The terminal guide has exactly the source fork as its receiver, and the
fork position is fresh after the actual post-LO/detour/guide prefix. -/
theorem terminal_guide_localStep (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : 0 < S.glue.strength
      (.guide true (step s b).2 .fork)) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (prefixOccupied (guideBase s b final) (guideCell s b) 62)
      ⟨guideCell s b 62,xp,forkCell s b⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (pos 30 1 0) xp = pos 31 1 0
    decide
  · have hf := fork_guide_prefix_fresh s b final
    rw [prefixOccupied_succ _ _ 62 (by decide : 62 < 63)] at hf
    exact fun hm => hf (Finset.mem_insert_of_mem hm)
  · change indexedIncoming S _ (guideCell s b 62).2 xp = _
    have ho := terminal_guide_output s b
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hlookup : (canonicalIndex S.tileSet).lookup
        (xm,some (.guide true (step s b).2 .fork)) =
      Tile.Construction.Prefix.OddFamily.stationFamily.fibre xm
        (some (.guide true (step s b).2 .fork)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
        Tile.Construction.Family.Family.mem_fibre,hstock]
    simpa [xp,xm,Direction.opposite,AxisSign.opposite] using
      hlookup.trans (fork_fibre s b)
  · intro d hd
    exact terminal_guide_other S s b final d hd

/-- All 63 guide cells and their actual fork form one checked source route
after the post-LO and optional detour prefix. -/
theorem source_guide_fork_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet) (guideBase s b final)
      (List.ofFn (guideCell s b) ++ [forkCell s b]) := by
  have hr : RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied (guideBase s b final) (guideCell s b) 0)
      (List.ofFn (guideCell s b) ++ [forkCell s b]) := by
    apply Tile.Construction.Prefix.StoreComposition.route_extend_ofFn S
      (canonicalIndex S.tileSet) 63 (by decide) (guideCell s b)
      (prefixOccupied (guideBase s b final) (guideCell s b))
      (forkCell s b) []
    · intro j hj
      exact prefixOccupied_succ _ _ j hj
    · simpa only [prefixOccupied_zero] using
        source_guide_routeOK S hstock s b final
          (fun i hi => hstrength _)
    · intro i hi
      have he : i = 62 := Fin.ext (by omega)
      subst i
      exact ⟨xp,terminal_guide_localStep S hstock s b final
        (hstrength _)⟩
    · trivial
  simpa only [prefixOccupied_zero] using hr

theorem backwrite_segment_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (lo len : Nat) (hbound : lo + len ≤ 534) :
    RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied
        (insert (pos 7 1 0)
          (postLoOccupied b final (step s b).1 false))
        backwriteCell lo)
      (backwriteSegment lo len hbound) := by
  let base := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 false)
  let occupied := fun j => prefixOccupied base backwriteCell (lo + j)
  let move : Fin len → Position 3 × PhysicalTile 3 Label :=
    fun i => backwriteCell ⟨lo + i.val,by omega⟩
  have hstep : ∀ j (hj : j + 1 < len), ∃ out,
      LocalStepOK S (canonicalIndex S.tileSet) (occupied j)
        ⟨move ⟨j,by omega⟩,out,move ⟨j+1,hj⟩⟩ := by
    intro j hj
    have hk : lo + j < 533 := by omega
    exact ⟨toward
      (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨lo+j,by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨lo+j,by omega⟩),
      Tile.Construction.Prefix.OddContinuation.backwrite_edge_localStep S hstock s b final
        hs ⟨lo+j,hk⟩ (hstrength _)⟩
  have hoccupied : ∀ j (hj : j < len), occupied (j+1) =
      insert (move ⟨j,hj⟩).1 (occupied j) := by
    intro j hj
    simpa only [occupied,Nat.add_assoc] using
      prefixOccupied_succ base backwriteCell (lo+j)
        (by omega : lo+j < 534)
  have hr : RouteOK S (canonicalIndex S.tileSet) (occupied 0)
      (List.ofFn move) := by
    exact Tile.Construction.Prefix.StoreSchedule.route_ofFn S (canonicalIndex S.tileSet)
      len move occupied hstep hoccupied
  simpa only [occupied,base,move,backwriteSegment,Nat.add_zero] using hr

theorem backwriteSegment_append (lo m n : Nat)
    (hbound : lo + (m+n) ≤ 534) :
    backwriteSegment lo (m+n) hbound =
      backwriteSegment lo m (by omega) ++
      backwriteSegment (lo+m) n (by omega) := by
  unfold backwriteSegment
  rw [List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg backwriteCell
  apply Fin.ext
  simp [Fin.natAdd,Nat.add_assoc]

theorem backwriteSegment_cons (lo n : Nat)
    (hbound : lo + (n+1) ≤ 534) :
    backwriteSegment lo (n+1) hbound =
      backwriteCell ⟨lo,by omega⟩ ::
        backwriteSegment (lo+1) n (by omega) := by
  unfold backwriteSegment
  rw [List.ofFn_succ]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg backwriteCell
  apply Fin.ext
  simp only [Fin.val_mk,Fin.val_succ]
  omega

/-- Prepend one bounded source segment to any certified continuation. The
single edge at the join uses its global BACKWRITE index. -/
theorem backwrite_segment_prepend (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (lo len : Nat) (hlen : 0 < len) (hbound : lo + len < 534)
    (tail : List (Position 3 × PhysicalTile 3 Label))
    (hrest : RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied
        (insert (pos 7 1 0)
          (postLoOccupied b final (step s b).1 false))
        backwriteCell (lo+len))
      (backwriteCell ⟨lo+len,by omega⟩ :: tail)) :
    RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied
        (insert (pos 7 1 0)
          (postLoOccupied b final (step s b).1 false))
        backwriteCell lo)
      (backwriteSegment lo len (by omega) ++
        backwriteCell ⟨lo+len,by omega⟩ :: tail) := by
  let base := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 false)
  let occupied := fun j => prefixOccupied base backwriteCell (lo+j)
  let move : Fin len → Position 3 × PhysicalTile 3 Label :=
    fun i => backwriteCell ⟨lo+i.val,by omega⟩
  have hrec : ∀ j (hj : j < len), occupied (j+1) =
      insert (move ⟨j,hj⟩).1 (occupied j) := by
    intro j hj
    simpa only [occupied,Nat.add_assoc] using
      prefixOccupied_succ base backwriteCell (lo+j)
        (by omega : lo+j < 534)
  have hfirst : RouteOK S (canonicalIndex S.tileSet) (occupied 0)
      (List.ofFn move) := by
    simpa only [occupied,Nat.add_zero,move,backwriteSegment] using
      backwrite_segment_routeOK S hstock s b final hs hstrength
        lo len (by omega)
  have hlast : ∀ i : Fin len, i.val+1=len → ∃ out,
      LocalStepOK S (canonicalIndex S.tileSet) (occupied i.val)
        ⟨move i,out,backwriteCell ⟨lo+len,by omega⟩⟩ := by
    intro i hi
    have hk : lo+i.val < 533 := by omega
    refine ⟨toward
      (Tile.Construction.Prefix.Backwrite.backwritePoint ⟨lo+i.val,by omega⟩)
      (Tile.Construction.Prefix.Backwrite.successor ⟨lo+i.val,by omega⟩),?_⟩
    simpa only [move,occupied,hi,Nat.add_assoc] using
      Tile.Construction.Prefix.OddContinuation.backwrite_edge_localStep S hstock s b final
        hs ⟨lo+i.val,hk⟩ (hstrength _)
  have hr := Tile.Construction.Prefix.StoreComposition.route_extend_ofFn S
    (canonicalIndex S.tileSet) len hlen move occupied
    (backwriteCell ⟨lo+len,by omega⟩) tail hrec hfirst hlast hrest
  simpa only [occupied,Nat.add_zero,move,backwriteSegment] using hr

theorem backwrite_segment_join (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (lo len nextLen : Nat) (hlen : 0 < len) (hnext : 0 < nextLen)
    (hbound : lo + len + nextLen ≤ 534)
    (tail : List (Position 3 × PhysicalTile 3 Label))
    (hrest : RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied
        (insert (pos 7 1 0)
          (postLoOccupied b final (step s b).1 false))
        backwriteCell (lo+len))
      (backwriteSegment (lo+len) nextLen (by omega) ++ tail)) :
    RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied
        (insert (pos 7 1 0)
          (postLoOccupied b final (step s b).1 false))
        backwriteCell lo)
      (backwriteSegment lo len (by omega) ++
        backwriteSegment (lo+len) nextLen (by omega) ++ tail) := by
  have hcons : backwriteSegment (lo+len) nextLen (by omega) =
      backwriteCell ⟨lo+len,by omega⟩ ::
        backwriteSegment (lo+len+1) (nextLen-1) (by omega) := by
    cases nextLen with
    | zero => omega
    | succ n =>
      simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel_right] using
        backwriteSegment_cons (lo+len) n (by omega)
  rw [hcons] at hrest ⊢
  simpa only [List.cons_append,List.append_assoc] using
    backwrite_segment_prepend S hstock s b final hs hstrength
      lo len hlen (by omega)
      (backwriteSegment (lo+len+1) (nextLen-1) (by omega) ++ tail) hrest

theorem bwSegment_pos (i : Nat) (hi : i < 8) :
    0 < bwLength i := by
  interval_cases i <;> decide

theorem bwSegment_join_index (i : Nat) (hi : i < 7) :
    bwStart i + bwLength i = bwStart (i+1) := by
  interval_cases i <;> decide

theorem bwTail_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (k : Nat) (hk : k ≤ 8) :
    RouteOK S (canonicalIndex S.tileSet)
      (BWOcc s b final (bwStart (8-k))) (bwTail k hk) := by
  induction k with
  | zero =>
    simp [bwTail,RouteOK]
  | succ k ih =>
    cases k with
    | zero =>
      have h := backwrite_segment_routeOK S hstock s b final hs
        hstrength 457 77 (by decide)
      simpa [bwTail,bwSegment,bwStart,bwLength,BWOcc,BWBase]
        using h
    | succ j =>
      have hj : j < 7 := by omega
      have hprev := ih (by omega : j+1 ≤ 8)
      have hidx : bwStart (6-j) + bwLength (6-j) =
          bwStart (7-j) := by
        simpa only [show (6-j)+1=7-j by omega] using
          bwSegment_join_index (6-j) (by omega)
      have hbound : bwStart (6-j) + bwLength (6-j) +
          bwLength (7-j) ≤ 534 := by
        rw [hidx]
        exact bwSegment_bound (7-j) (by omega)
      have hrest : RouteOK S (canonicalIndex S.tileSet)
          (BWOcc s b final (bwStart (7-j)))
          (bwSegment (7-j) (by omega) ++ bwTail j (by omega)) := by
        simpa only [bwTail,show 8-(j+1)=7-j by omega] using hprev
      have hjoin := backwrite_segment_join S hstock s b final hs
        hstrength (bwStart (6-j)) (bwLength (6-j))
        (bwLength (7-j)) (bwSegment_pos (6-j) (by omega))
        (bwSegment_pos (7-j) (by omega)) hbound
        (bwTail j (by omega))
      have hresult := hjoin (by
        simpa only [BWOcc,BWBase,bwSegment,hidx] using hrest)
      simpa only [bwTail,show 8-(j+2)=6-j by omega,
        show 7-(j+1)=6-j by omega,
        BWOcc,BWBase,bwSegment,hidx,List.append_assoc] using hresult

/-- The indexed eight-segment expression is exactly the source's complete
BACKWRITE role order. This is an append recurrence, not a tile census. -/
theorem bwTail_full_eq_segment :
    bwTail 8 (by decide) = backwriteSegment 0 534 (by decide) := by
  simp only [bwTail,bwSegment,bwStart,bwLength,
    Nat.reduceSub,Nat.reduceAdd]
  rw [backwriteSegment_append 0 15 519 (by decide)]
  rw [backwriteSegment_append 15 105 414 (by decide)]
  rw [backwriteSegment_append 120 71 343 (by decide)]
  rw [backwriteSegment_append 191 76 267 (by decide)]
  rw [backwriteSegment_append 267 72 195 (by decide)]
  rw [backwriteSegment_append 339 52 143 (by decide)]
  rw [backwriteSegment_append 391 66 77 (by decide)]
  rfl

theorem prefixOccupied_mono_bound {n : Nat}
    (base : Finset (Position 3))
    (cell : Fin n → Position 3 × PhysicalTile 3 Label)
    {i j : Nat} (hij : i ≤ j) :
    prefixOccupied base cell i ⊆ prefixOccupied base cell j := by
  intro q hq
  rcases Finset.mem_union.mp hq with hb | hm
  · exact Finset.mem_union_left _ hb
  · obtain ⟨k,hk,hq⟩ := Finset.mem_image.mp hm
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨k,?_,hq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    omega

theorem marker_terminal_localStep (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s = true)
    (hstrength : 0 < S.glue.strength
      (.guide true (step s b).2 .entrance)) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 true)) (markerCell s b) 89)
      ⟨markerCell s b 89, zp, guideCell s b 0⟩ := by
  let base := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 true)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change nbr (pos (markerPoint 89).1 (markerPoint 89).2.1
      (markerPoint 89).2.2) zp = pos 8 1 0
    decide
  · have hf := guideBase_fresh s b final 0
    intro hm
    apply hf
    have hm90 := prefixOccupied_mono_bound base (markerCell s b)
      (show 89 ≤ 90 by omega) hm
    by_cases hr : isTrigger s b = true
    · simp only [guideBase,hs,hr,ite_true] at hf
      exact False.elim (hf (Finset.mem_union_left _ hm90))
    · simp only [guideBase,hs,hr,ite_true,ite_false] at hf
      exact False.elim (hf hm90)
  · change indexedIncoming S _ (markerCell s b 89).2 zp = _
    have ho := (detour_outputs s b).1
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hlookup : (canonicalIndex S.tileSet).lookup
        (zm,some (.guide true (step s b).2 .entrance)) =
      Tile.Construction.Prefix.OddFamily.stationFamily.fibre zm
        (some (.guide true (step s b).2 .entrance)) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
        Tile.Construction.Family.Family.mem_fibre,hstock]
    simpa [zp,zm,Direction.opposite,AxisSign.opposite] using
      hlookup.trans (tail_guide_entry_fibre s b hs)
  · intro d hd
    let input := toward (markerPoint 89) (markerPrev 89)
    by_cases hz : d=input
    · left
      simpa only [hz,input, show (89 : Fin 90).val = 89 by decide] using
        marker_predecessor_occupied s b final 89
    · right
      have hout : toward (markerPoint 89) (markerNext 89) = zp := by decide
      have hdz : d ≠ zp := by simpa only using hd
      have hn : (markerCell s b 89).2 d = none := by
        change markerTile true (step s b).2 89 d = none
        simp [markerTile,input,hz,hout,hdz]
      simp [indexedIncoming,hn]

theorem backwrite_terminal_localStep (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : 0 < S.glue.strength .backwriteResume) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (prefixOccupied (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 false)) backwriteCell 533)
      ⟨backwriteCell 533, zp, guideCell s b 0⟩ := by
  let base := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 false)
  have ht : hasTail s = false := by
    obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp hs
    simp only [hasTail,hp]
    rfl
  -- Lean 4.33: `unfold` leaves the bound proof typed against the folded list, so the
  -- `getElem_append` simp no longer fires; the closed point is a direct kernel decision.
  have hp : Tile.Construction.Prefix.Backwrite.backwritePoint 533 = (8,1,-1) := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · change nbr (pos (Tile.Construction.Prefix.Backwrite.backwritePoint 533).1
      (Tile.Construction.Prefix.Backwrite.backwritePoint 533).2.1
      (Tile.Construction.Prefix.Backwrite.backwritePoint 533).2.2) zp = pos 8 1 0
    rw [hp]
    decide
  · have hf := guideBase_fresh s b final 0
    intro hm
    have hm534 := prefixOccupied_mono_bound base backwriteCell
      (show 533 ≤ 534 by omega) hm
    simp only [guideBase,ht,hs,ite_false,ite_true] at hf
    exact False.elim (hf hm534)
  · change indexedIncoming S _ (backwriteCell 533).2 zp = _
    have ho := (detour_outputs s b).2
    simp only [indexedIncoming,ho,hstrength,↓reduceIte]
    have hlookup : (canonicalIndex S.tileSet).lookup
        (zm,some .backwriteResume) =
      Tile.Construction.Prefix.OddFamily.stationFamily.fibre zm
        (some .backwriteResume) := by
      ext t
      rw [PortIndex.mem_lookup_iff _ _ (canonicalIndex_checkB S.tileSet),
        Tile.Construction.Family.Family.mem_fibre,hstock]
    simpa [zp,zm,Direction.opposite,AxisSign.opposite] using
      hlookup.trans (trigger_guide_entry_fibre s b hs)
  · intro d hd
    let input := toward (Tile.Construction.Prefix.Backwrite.backwritePoint 533)
      (Tile.Construction.Prefix.Backwrite.predecessor 533)
    by_cases hz : d=input
    · left
      simpa only [hz,input, show (533 : Fin 534).val = 533 by decide] using
        backwrite_predecessor_occupied b final (step s b).1 533
    · right
      have hout : toward (Tile.Construction.Prefix.Backwrite.backwritePoint 533)
          (Tile.Construction.Prefix.Backwrite.successor 533) = zp := by
        rw [hp]
        change toward (8,1,-1) (8,1,0) = zp
        decide
      have hdz : d ≠ zp := by simpa only using hd
      have hn : (backwriteCell 533).2 d = none := by
        dsimp only [backwriteCell, Tile.Construction.Prefix.Backwrite.backwriteTile]
        rw [if_neg hz, hout, if_neg hdz]
      simp [indexedIncoming,hn]

theorem tail_not_trigger (s : State) (b : Bool)
    (ht : hasTail s = true) : isTrigger s b = false := by
  by_cases hb : isTrigger s b = true
  · obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp hb
    simp only [hasTail,hp] at ht
    cases ht
  · exact Bool.eq_false_iff.mpr hb

theorem marker_guide_fork_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : hasTail s = true)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (pos 7 1 0) (postLoOccupied b final (step s b).1 true))
      (List.ofFn (markerCell s b) ++ List.ofFn (guideCell s b) ++ [forkCell s b]) := by
  let base := insert (pos 7 1 0)
    (postLoOccupied b final (step s b).1 true)
  have hg : guideBase s b final = prefixOccupied base (markerCell s b) 90 := by
    simp [guideBase,base,hs,tail_not_trigger s b hs]
  have hsplit : guideCell s b 0 :: (List.ofFn (guideCell s b)).drop 1 =
      List.ofFn (guideCell s b) := by
    have hhead : (List.ofFn (guideCell s b))[0] = guideCell s b 0 := by
      simp
    simpa only [Nat.zero_add, List.drop_zero,hhead] using
      (List.cons_getElem_drop_succ
        (l := List.ofFn (guideCell s b)) (n := 0)
        (h := by simp))
  have hr : RouteOK S (canonicalIndex S.tileSet)
      (prefixOccupied base (markerCell s b) 0)
      (List.ofFn (markerCell s b) ++
        (guideCell s b 0 ::
          ((List.ofFn (guideCell s b)).drop 1 ++ [forkCell s b]))) := by
    apply Tile.Construction.Prefix.StoreComposition.route_extend_ofFn S
      (canonicalIndex S.tileSet) 90 (by decide) (markerCell s b)
      (prefixOccupied base (markerCell s b)) (guideCell s b 0)
      ((List.ofFn (guideCell s b)).drop 1 ++ [forkCell s b])
    · intro j hj
      exact prefixOccupied_succ _ _ j hj
    · simpa only [prefixOccupied_zero,base] using
        marker_routeOK S hstock s b final hs (fun j hj => hstrength _)
    · intro i hi
      have he : i = 89 := Fin.ext (by omega)
      subst i
      exact ⟨zp,marker_terminal_localStep S hstock s b final hs (hstrength _)⟩
    · rw [←hg]
      have hguide := source_guide_fork_routeOK S hstock s b final hstrength
      simpa only [←List.cons_append,hsplit] using hguide
  have hshape : List.ofFn (markerCell s b) ++
      (guideCell s b 0 :: ((List.ofFn (guideCell s b)).drop 1 ++ [forkCell s b])) =
      (List.ofFn (markerCell s b) ++ List.ofFn (guideCell s b)) ++ [forkCell s b] := by
    rw [←List.cons_append,hsplit,List.append_assoc]
  simpa only [prefixOccupied_zero,base,hshape] using hr

theorem bwTail_guide_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (k : Nat) (hk : k ≤ 8) :
    RouteOK S (canonicalIndex S.tileSet)
      (BWOcc s b final (bwStart (8-k)))
      (bwTail k hk ++ bwGuideTail s b) := by
  have ht : hasTail s = false := by
    obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp hs
    simp only [hasTail,hp]
    rfl
  have hg : guideBase s b final = BWOcc s b final 534 := by
    simp [guideBase,BWOcc,BWBase,ht,hs]
  induction k with
  | zero =>
    simpa only [bwTail,bwGuideTail,List.nil_append,bwStart,
      Nat.sub_zero,←hg] using
      source_guide_fork_routeOK S hstock s b final hstrength
  | succ k ih =>
    cases k with
    | zero =>
      let occupied := fun j : Nat => BWOcc s b final (457+j)
      have hr : RouteOK S (canonicalIndex S.tileSet)
          (occupied 0)
          (backwriteSegment 457 77 (by decide) ++ bwGuideTail s b) := by
        have hseg := backwrite_segment_routeOK S hstock s b final hs
          hstrength 457 77 (by decide)
        have hguide : RouteOK S (canonicalIndex S.tileSet)
            (occupied 77) (bwGuideTail s b) := by
          simpa only [occupied,Nat.reduceAdd,←hg,bwGuideTail] using
            source_guide_fork_routeOK S hstock s b final hstrength
        have hsplit : guideCell s b 0 :: (List.ofFn (guideCell s b)).drop 1 =
            List.ofFn (guideCell s b) := by
          have hhead : (List.ofFn (guideCell s b))[0] = guideCell s b 0 := by simp
          simpa only [Nat.zero_add,List.drop_zero,hhead] using
            (List.cons_getElem_drop_succ
              (l := List.ofFn (guideCell s b)) (n := 0) (h := by simp))
        have hcore : RouteOK S (canonicalIndex S.tileSet) (occupied 0)
            (backwriteSegment 457 77 (by decide) ++
              (guideCell s b 0 ::
                ((List.ofFn (guideCell s b)).drop 1 ++ [forkCell s b]))) := by
          apply Tile.Construction.Prefix.StoreComposition.route_extend_ofFn S
            (canonicalIndex S.tileSet) 77 (by decide)
            (fun i : Fin 77 => backwriteCell ⟨457+i.val,by omega⟩)
            occupied (guideCell s b 0)
            ((List.ofFn (guideCell s b)).drop 1 ++ [forkCell s b])
          · intro j hj
            simpa only [occupied,Nat.add_assoc] using
              prefixOccupied_succ (BWBase s b final) backwriteCell
                (457+j) (by omega)
          · simpa only [occupied,BWOcc,backwriteSegment,Nat.add_zero]
              using hseg
          · intro i hi
            have he : i = 76 := Fin.ext (by omega)
            subst i
            have hval : 457 + (76 : Fin 77).val = 533 := by decide
            refine ⟨zp,?_⟩
            convert backwrite_terminal_localStep S hstock s b final hs
              (hstrength _) using 1
            · simp only [occupied,BWOcc,BWBase,hval]
            · congr 1
          · simpa only [occupied,bwGuideTail,←List.cons_append,hsplit]
              using hguide
        simpa only [bwGuideTail,←List.cons_append,hsplit] using hcore
      simpa only [bwTail,bwSegment,bwStart,bwLength,
        Nat.reduceSub,Nat.reduceAdd,List.append_nil,occupied,BWOcc] using hr
    | succ j =>
      have hj : j < 7 := by omega
      have hprev := ih (by omega : j+1 ≤ 8)
      have hidx : bwStart (6-j) + bwLength (6-j) =
          bwStart (7-j) := by
        simpa only [show (6-j)+1=7-j by omega] using
          bwSegment_join_index (6-j) (by omega)
      have hbound : bwStart (6-j) + bwLength (6-j) +
          bwLength (7-j) ≤ 534 := by
        rw [hidx]
        exact bwSegment_bound (7-j) (by omega)
      have hrest : RouteOK S (canonicalIndex S.tileSet)
          (BWOcc s b final (bwStart (7-j)))
          (bwSegment (7-j) (by omega) ++
            (bwTail j (by omega) ++ bwGuideTail s b)) := by
        simpa only [bwTail,show 8-(j+1)=7-j by omega,
          List.append_assoc] using hprev
      have hjoin := backwrite_segment_join S hstock s b final hs
        hstrength (bwStart (6-j)) (bwLength (6-j))
        (bwLength (7-j)) (bwSegment_pos (6-j) (by omega))
        (bwSegment_pos (7-j) (by omega)) hbound
        (bwTail j (by omega) ++ bwGuideTail s b)
      have hresult := hjoin (by
        simpa only [BWOcc,BWBase,bwSegment,hidx] using hrest)
      simpa only [bwTail,show 8-(j+2)=6-j by omega,
        show 7-(j+1)=6-j by omega,
        BWOcc,BWBase,bwSegment,hidx,List.append_assoc] using hresult

theorem backwrite_guide_fork_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hs : isTrigger s b = true)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (pos 7 1 0) (postLoOccupied b final (step s b).1 false))
      (bwTail 8 (by decide) ++
        List.ofFn (guideCell s b) ++ [forkCell s b]) := by
  simpa only [bwGuideTail,BWOcc,BWBase,bwStart,Nat.sub_self,
    prefixOccupied_zero,List.append_assoc] using
    bwTail_guide_routeOK S hstock s b final hs hstrength 8 (by decide)

theorem double_full_fold (s : State) (b final : Bool) :
    (List.ofFn (doubleCell s b)).foldl (fun o m => insert m.1 o)
      (doubleBase b final (step s b).1) =
      doubleOccupied b final (step s b).1 30 := by
  have hf := Tile.Construction.Prefix.StoreComposition.fold_ofFn 30 (doubleCell s b)
    (doubleOccupied b final (step s b).1) (by
      intro j hj
      exact doubleOccupied_succ b final (step s b).1 j hj)
  simpa [doubleOccupied] using hf

theorem move_full_fold (s : State) (b : Bool)
    (base : Finset (Position 3)) :
    (List.ofFn (move s b)).foldl (fun o m => insert m.1 o) base =
      insert (pos 7 1 0)
        (Tile.Construction.Prefix.ReturnOrder.occupied base (step s b).1
          (Count (step s b).1 - 1)) := by
  let w := (step s b).1
  have hp : 0 < Count w := by cases w <;> decide
  have hl : Count w - 1 + 1 = Count w := by omega
  have hlast : Tile.Construction.Prefix.ReturnOrder.point w
      ⟨Count w - 1,by omega⟩ = pos 7 1 0 := by
    have hcross : crossing w < (returnPoints true w).length := by
      cases w <;> decide
    have hlen : Count w = (returnPoints true w).length + 2 := rfl
    have hval : (⟨Count w - 1,by omega⟩ : Fin (Count w)).val =
        Count w - 1 := rfl
    unfold Tile.Construction.Prefix.ReturnOrder.point Tile.Construction.Prefix.ReturnOrder.ordered
    split_ifs <;> try omega
    cases w <;> decide
  have hf := Tile.Construction.Prefix.StoreComposition.fold_ofFn (Count w)
    (move s b) (Tile.Construction.Prefix.ReturnOrder.occupied base w) (by
      intro j hj
      simpa only [w,move_position] using
        Tile.Construction.Prefix.ReturnOrder.occupied_succ base w j hj)
  have hzero : Tile.Construction.Prefix.ReturnOrder.occupied base w 0 = base := by
    simp [Tile.Construction.Prefix.ReturnOrder.occupied]
  have hs := Tile.Construction.Prefix.ReturnOrder.occupied_succ base w
    (Count w - 1) (by omega)
  have hfinal : Tile.Construction.Prefix.ReturnOrder.occupied base w (Count w) =
      insert (pos 7 1 0)
        (Tile.Construction.Prefix.ReturnOrder.occupied base w (Count w - 1)) := by
    simpa only [hl,hlast] using hs
  simpa only [hzero] using hf.trans hfinal

theorem nativeThroughLo_fold (s : State) (b final : Bool) :
    (nativeThroughLo s b).foldl (fun o m => insert m.1 o)
      (insert (readerPos b .branchLow) (entryOccupied b final)) =
      insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 (hasTail s)) := by
  simp only [nativeThroughLo,List.foldl_append,List.foldl_cons,
    storePrefix_occupied,Tile.Construction.Prefix.DoubleComposition.terminal_position]
  change (List.ofFn (move s b)).foldl (fun o m => insert m.1 o)
      ((if hasTail s then List.ofFn (doubleCell s b) else []).foldl
        (fun o m => insert m.1 o)
        (doubleBase b final (step s b).1)) = _
  by_cases ht : hasTail s = true
  · simp only [ht,ite_true,double_full_fold,move_full_fold,postLoOccupied]
  · simp only [ht,Bool.false_eq_true,ite_false,List.foldl_nil,
      move_full_fold,postLoOccupied]

theorem stationContinuation_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 (hasTail s)))
      (stationContinuation s b) := by
  by_cases ht : hasTail s = true
  · simpa only [stationContinuation,ht,ite_true] using
      marker_guide_fork_routeOK S hstock s b final ht hstrength
  · by_cases hb : isTrigger s b = true
    · simpa only [stationContinuation,ht,hb,Bool.false_eq_true,
        ite_false,ite_true] using
        backwrite_guide_fork_routeOK S hstock s b final hb hstrength
    · have hg : guideBase s b final =
          insert (pos 7 1 0)
            (postLoOccupied b final (step s b).1 false) := by
        simp [guideBase,ht,hb]
      simpa only [stationContinuation,ht,hb,Bool.false_eq_true,
        ite_false,←hg] using
        source_guide_fork_routeOK S hstock s b final hstrength

theorem ofFn_first_split {α : Type} {n : Nat} (hn : 0 < n)
    (f : Fin n → α) :
    List.ofFn f = f ⟨0,hn⟩ :: (List.ofFn f).drop 1 := by
  have hlen : 0 < (List.ofFn f).length := by simpa only [List.length_ofFn] using hn
  have hhead : (List.ofFn f)[0]'hlen = f ⟨0,hn⟩ := by simp
  simpa only [Nat.zero_add,List.drop_zero,hhead] using
    (List.cons_getElem_drop_succ (l := List.ofFn f) (n := 0)
      (h := hlen)).symm

theorem bwTail_first_split :
    bwTail 8 (by decide) = backwriteCell 0 ::
      (bwTail 8 (by decide)).drop 1 := by
  have h := bwTail_full_eq_segment
  rw [backwriteSegment_cons 0 533 (by decide)] at h
  have he : bwTail 8 (by decide) = backwriteCell 0 ::
      backwriteSegment 1 533 (by decide) := by
    convert h using 1
    congr 1
  rw [he]
  simp only [List.drop_succ_cons,List.drop_zero]

theorem stationContinuation_first (s : State) (b : Bool) :
    stationContinuation s b = postLoNext s b ::
      (stationContinuation s b).drop 1 := by
  by_cases ht : hasTail s = true
  · simp only [stationContinuation,postLoNext,ht,ite_true]
    rw [ofFn_first_split (by decide : 0 < 90) (markerCell s b)]
    rfl
  · by_cases hb : isTrigger s b = true
    · simp only [stationContinuation,postLoNext,ht,hb,ite_false,ite_true]
      rw [bwTail_first_split]
      rfl
    · simp only [stationContinuation,postLoNext,ht,hb,ite_false]
      rw [ofFn_first_split (by decide : 0 < 63) (guideCell s b)]
      rfl

/-- Source route from the reader's last cell through store, optional double,
return, patched LO, the actual detour choice, guide, and fork. -/
theorem station_postReader_routeOK_proof (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (nativeThroughLo s b ++ stationContinuation s b) := by
  have hfirst : RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (nativeThroughLo s b ++ [postLoNext s b]) := by
    simpa only [nativeThroughLo] using
      store_return_postLo_routeOK S hstock s b final hstrength
  have hsecond : RouteOK S (canonicalIndex S.tileSet)
      (insert (pos 7 1 0)
        (postLoOccupied b final (step s b).1 (hasTail s)))
      (postLoNext s b :: (stationContinuation s b).drop 1) := by
    have hc := stationContinuation_routeOK S hstock s b final hstrength
    rw [stationContinuation_first] at hc
    exact hc
  have hr := Tile.Construction.Prefix.StoreComposition.route_join S
    (canonicalIndex S.tileSet) (nativeThroughLo s b)
    ((stationContinuation s b).drop 1) (postLoNext s b)
    (insert (readerPos b .branchLow) (entryOccupied b final)) hfirst (by
      rw [nativeThroughLo_fold]
      exact hsecond)
  rw [stationContinuation_first]
  exact hr

end Tile.Construction.Prefix.GuideFork



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.GuideFork in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Prefix.Guide in
open Tile.Construction.Prefix.GuideInterior in
open Tile.Construction.Prefix.NativeReturn (Pt toward) in
open Tile.Construction.Prefix.PathGeometry in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PostLoRoute in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Tail in
open Tile.Construction.Prefix.StoreRoute in
open Tile.Construction.Prefix.ReturnPath in
open Tile.Construction.Prefix.ResetReceivers in
open Tile.Construction.Prefix.OddContinuation in
open Tile.Construction.Prefix.ReaderSchedule in
open Tile.Construction.Prefix.StoreSchedule in
open Tile.Construction.Prefix.DoubleComposition in
open Tile.Construction.Prefix.StoreExit in
open Tile.Construction.Prefix.DoubleSchedule in
open Tile.Construction.Prefix.ReturnOrder in
theorem solution :
    ∀ (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l),
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (nativeThroughLo s b ++ stationContinuation s b) :=
  @Tile.Construction.Prefix.GuideFork.station_postReader_routeOK_proof
end
