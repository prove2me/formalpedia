-- Prove2me | solution 1 for Tile.Construction.Orientation.OddCore.hin
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T11:06:42.823645+00:00
-- url     : https://prove2.me/submissions/4e740f2c-2e1c-4c49-b86e-e5bd0c5a1fd8

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp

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

/-- The one-time port-index check identifies the fast receiver query with the
repository's full-inventory `incomingTiles` semantics. -/
theorem indexedIncoming_eq_incomingTiles
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    indexedIncoming S index producer out = incomingTiles S producer out := by
  ext candidate
  simp only [mem_incomingTiles]
  cases hport : producer out with
  | none =>
      simp [indexedIncoming, hport, GluePhysics.interactionLaw,
        GluePhysics.bond]
  | some label =>
      by_cases hpositive : 0 < S.glue.strength label
      · simp [indexedIncoming, hport, hpositive,
          PortIndex.mem_lookup_iff index S.tileSet hindex,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]
      · simp [indexedIncoming, hport, hpositive,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]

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

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts
section

set_option autoImplicit false

namespace Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) := by
  simp only [resetTile, incomingDir, if_pos rfl]

end Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts



end

-- source: Tile.Construction.Reset.ProbeTailWorkingResetGeometryCompat
section

set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.WorkingReset

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) :=
  Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts.resetTile_incoming p i

end Tile.Construction.Reset.WorkingResetGeometry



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

open Tile.Construction.Prefix.ProbeTailRoutePt (UnitStep)

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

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

end Tile.Construction.Prefix.ProbeTailRouteChainReceiver



end

-- source: Tile.Construction.Prefix.PeriodicReturnContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.PeriodicReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

open Tile.Construction.Prefix.WorkingReset (returnExit)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem entrance_eq (i : Fin 35) : entranceTile i =
    tile2 (entIn i) (if i.val = 0 then .fromHead else .entrance i.val) (entOut i)
      (if i.val = 34 then .forkIn else .entrance (i.val + 1)) := by
  unfold entranceTile entIn entOut
  split_ifs <;> rfl

theorem middle_eq (i : Fin 35) : middleTile i =
    tile2 (midIn i) (if i.val = 0 then .continuePort else .middle i.val) (midOut i)
      (if i.val = 34 then .forkIn else .middle (i.val + 1)) := by
  unfold middleTile midIn midOut
  split_ifs <;> rfl

theorem terminal_eq (i : Fin 36) : terminalTile i =
    tile2 (termIn i) (if i.val = 0 then .stopPort else .terminal i.val) (termOut i)
      (if i.val = 35 then .toQ0 else .terminal (i.val + 1)) := by
  unfold terminalTile termIn termOut
  split_ifs <;> first | rfl | (exfalso; omega)

end Tile.Construction.Prefix.PeriodicReturnContact



end

-- source: Tile.Construction.Prefix.SealReceivers
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.SealReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls chainHeads)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (ioT spellTile TW inF inW outs sealInF sealInW sealOuts sOutW sInW)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node recv nodeTile nodeInF nodeInW)

open Tile.Construction.Prefix.SealLN (Role Phase)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Every seal role carries its input wire on its input face. -/
theorem input_face (r : Role) :
    Tile.Construction.Prefix.SealLN.faces r (sealInF r) = some (spellW (sealInW r)) :=
  Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_input (.role (cr r))

end Tile.Construction.Prefix.SealReceivers



end

-- source: Tile.Construction.Family.OwnedSource
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Native.RotatedRef (FaceRel pos_bond_iff unitGlue)

open Tile.Construction.Passes.Choice (mapMoveR)

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Transition (hasTail isTrigger step)

open Tile.Construction.Prefix.PrefixStructuralReader (Label readerTile readerPos readerPiece)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.Station (stationPiece forkTile nativePiece patchedGuidePiece)

open Tile.Construction.Prefix.Tail (markerPiece)

open Tile.Construction.Prefix.Backwrite (backwritePiece)

open Tile.Construction.Prefix.OddFamily (stationFamily stringFamily)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Generic

theorem SL_tileSet : SL.tileSet = stationFamily.stock := rfl

theorem SL_strength (l : Label) : 0 < SL.glue.strength l := Nat.one_pos

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedSource



end

-- source: Tile.Construction.Prefix.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationSupport

open Tile.Construction.Family.OwnedSource (SL SL_tileSet SL_strength occAtG)

theorem outDir_spec (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    LocalStepOK SL idx (occAtG (Tile.Construction.Prefix.ReaderSchedule.initialOccupied b false)
      (route s b) k) ⟨(route s b)[k], outDir s b k, (route s b)[k + 1]⟩ := by
  unfold outDir
  rw [dif_pos hk]
  exact Classical.choose_spec (step_exists_defemb s b k hk)

theorem SL_bond (a c : GluePort Label) :
    0 < SL.glue.interactionLaw.strength a c ↔ a = c ∧ c.isSome :=
  Tile.Construction.Native.RotatedRef.pos_bond_iff _ SL_strength a c

theorem mem_idx_iff (u x : PhysicalTile 3 Label) (d : Direction 3) :
    x ∈ indexedIncoming SL idx u d ↔
      x ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock ∧ x d.opposite = u d ∧
          (u d).isSome := by
  rw [indexedIncoming_eq_incomingTiles SL idx (canonicalIndex_checkB _), mem_incomingTiles,
    SL_bond, SL_tileSet]

/-- The typed whole-station-stock receiver fibre of a checked output. -/
theorem out_fibre (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length)
    (x : PhysicalTile 3 Label) :
    (x ∈ Tile.Construction.Prefix.OddFamily.stationFamily.stock ∧
      x (outDir s b k).opposite = ((route s b)[k]).2 (outDir s b k)) ↔
      x = ((route s b)[k + 1]).2 := by
  have h3 := (outDir_spec s b k hk).2.2.1
  have hmem : ((route s b)[k + 1]).2 ∈ indexedIncoming SL idx ((route s b)[k]).2
      (outDir s b k) := by
    rw [h3]; exact Finset.mem_singleton_self _
  have hsome := ((mem_idx_iff _ _ _).mp hmem).2.2
  constructor
  · rintro ⟨hx, hf⟩
    have hm : x ∈ indexedIncoming SL idx ((route s b)[k]).2 (outDir s b k) :=
      (mem_idx_iff _ _ _).mpr ⟨hx, hf, hsome⟩
    rw [h3] at hm
    exact Finset.mem_singleton.mp hm
  · rintro rfl
    exact ⟨((mem_idx_iff _ _ _).mp hmem).1, ((mem_idx_iff _ _ _).mp hmem).2.1⟩

theorem out_face (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    ((route s b)[k]).2 (outDir s b k) ≠ none := by
  have h3 := (outDir_spec s b k hk).2.2.1
  have hmem : ((route s b)[k + 1]).2 ∈ indexedIncoming SL idx ((route s b)[k]).2
      (outDir s b k) := by
    rw [h3]; exact Finset.mem_singleton_self _
  have hsome := ((mem_idx_iff _ _ _).mp hmem).2.2
  intro h; rw [h] at hsome; cases hsome

theorem next_input (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length) :
    ((route s b)[k + 1]).2 (inDir s b (k + 1)) = ((route s b)[k]).2 (outDir s b k) :=
  ((out_fibre s b k hk _).mpr rfl).2

theorem route_zero (s : State) (b : Bool) (h : 0 < (route s b).length) :
    (route s b)[0] = (readerPos b .lu, readerTile true s b .lu) := rfl

theorem lu_input (s : State) (b : Bool) (h : 0 < (route s b).length) :
    ((route s b)[0]).2 (inDir s b 0) ≠ none := by
  rw [route_zero s b h]
  change readerTile true s b .lu zm ≠ none
  simp [readerTile, rawTile, zm, xp]

theorem in_face (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    ((route s b)[k]).2 (inDir s b k) ≠ none := by
  cases k with
  | zero => exact lu_input s b hk
  | succ k =>
      rw [next_input s b k hk]
      exact out_face s b k hk

end Tile.Construction.Prefix.StationRoute



end

-- source: Tile.Construction.Prefix.StationContact
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationRoute

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

noncomputable section

theorem frameTile_face (turn : Fin 4) (u : PhysicalTile 3 Label) (d : Direction 3) :
    frameTile turn u (turnJ turn d) = ((u d).map labelSpell).map
        (Tile.Construction.Frames.Frozen.label turn) :=
  tile_face turn (physicalSpell u) d

end

end Tile.Construction.Prefix.StationContact



end

-- source: Tile.Construction.Orientation.OddCore
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.OddCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem hin_proof : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station turn s b k hk => by
      simp only [tileRaw, input, Tile.Construction.Prefix.StationContact.frameTile_face]
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (Tile.Construction.Prefix.StationRoute.in_face
          s b k hk)
      rw [hl]; rfl
  | .reset turn (.inl ⟨p, i⟩) => by
      simp only [tileRaw, input, Tile.Construction.Prefix.WorkingResetContact.frameRole, tile_face,
        Tile.Construction.Prefix.WorkingResetContact.roleIn,
            Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Reset.WorkingResetGeometry.resetTile_incoming]
      rfl
  | .reset turn (.inr first) => by
      simp [tileRaw, input, Tile.Construction.Prefix.WorkingResetContact.frameRole, tile_face,
        Tile.Construction.Prefix.WorkingResetContact.roleIn,
            Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetFork]
  | .ret turn r => by
      simp only [tileRaw, input, Tile.Construction.Prefix.PeriodicReturnContact.frameRole,
          tile_face,
        Tile.Construction.Prefix.Return.faces, Tile.Construction.Prefix.Return.facesWith]
      cases r with
      | entrance i =>
          simp
              [Tile.Construction.Prefix.Return.typedFaces,
              Tile.Construction.Prefix.PeriodicReturnContact.roleIn,
            Tile.Construction.Prefix.PeriodicReturnContact.entrance_eq,
                Tile.Construction.Prefix.Return.tile2]
      | fork =>
          simp
              [Tile.Construction.Prefix.Return.typedFaces,
              Tile.Construction.Prefix.PeriodicReturnContact.roleIn,
            Tile.Construction.Prefix.Return.forkTile]
      | middle i =>
          simp
              [Tile.Construction.Prefix.Return.typedFaces,
              Tile.Construction.Prefix.PeriodicReturnContact.roleIn,
            Tile.Construction.Prefix.PeriodicReturnContact.middle_eq,
                Tile.Construction.Prefix.Return.tile2]
      | terminal i =>
          simp
              [Tile.Construction.Prefix.Return.typedFaces,
              Tile.Construction.Prefix.PeriodicReturnContact.roleIn,
            Tile.Construction.Prefix.PeriodicReturnContact.terminal_eq,
                Tile.Construction.Prefix.Return.tile2]
  | .seal turn r => by
      simp only [tileRaw, input, Tile.Construction.Prefix.SealReceivers.frameRole, tile_face,
        Tile.Construction.Prefix.SealReceivers.input_face]
      rfl

end Tile.Construction.Orientation.OddCore



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.OddCore in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank) in
theorem solution :
    ∀ s : Src, (tileRaw s (input s)).isSome = true :=
  @Tile.Construction.Orientation.OddCore.hin_proof
end
