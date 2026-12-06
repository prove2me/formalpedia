-- Prove2me | solution 1 for Tile.Construction.Prefix.EvenTailReceivers.Fork.stitch_reset_receiver
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:51:48.006511+00:00
-- url     : https://prove2.me/submissions/83729e72-73f7-49db-b76c-a46376124085

import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
import Definitions.hex_84.hex_9e.Def_Tile_Construction_Prefix_EvenStationHeads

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

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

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

-- source: Tile.Construction.Prefix.Stitch
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Stitch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

/-- Family-local receiver boundary, retaining the semantic source witness
through physical deduplication. Full-U4 still requires cross-family containment. -/
theorem mem_fibre_iff (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ family.fibre d (some l) ↔
      ∃ r : StitchRole, faces r = t ∧ t d = some l := by
  rw [Tile.Construction.Family.Family.mem_fibre]
  change (t ∈ recipe.family.stock ∧ t d = some l) ↔ _
  rw [Recipe.family_stock, Recipe.mem_stock_iff]
  exact ⟨fun ⟨⟨r,hr⟩,he⟩ => ⟨r,hr,he⟩, fun ⟨r,hr,he⟩ => ⟨⟨r,hr⟩,he⟩⟩

end Tile.Construction.Prefix.Stitch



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

-- source: Tile.Construction.Prefix.ProbeTailRouteChainTyped
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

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

-- source: Tile.Construction.Prefix.EvenWire
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenWire

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW Tag tag num ofTag ofTag_tag num_inj Incomparable prefix_cases preT)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (ioT ioOut ioT_cases TW inF inW outs firstW finalW rInF rInW rOutF rOutW rPrev retW retInF retInW retOuts)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node recv nodeInF output_target recv_inW direction_ne_opposite)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

theorem spellE_eq (w : W) : spellE w = preE (tag w) ++ restE w := by
  cases w with
  | rEdge p k =>
      show Tile.Construction.Prefix.Stitch.edge p k = ("c43-r1-Q6SER-working-reset-even[" ++
          "c43-r1-edge[" ++
        Tile.Construction.Prefix.Stitch.edgeStem p ++ ",") ++ (toString k ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Stitch.edge Tile.Construction.Prefix.Stitch.namespaceReset
      simp only [String.append_assoc]
  | retE i =>
      show "c43-r1-Q6RET-even[" ++ Tile.Construction.Prefix.Return.lab "entrance" i ++ "]" =
        ("c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++
          (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retM i =>
      show "c43-r1-Q6RET-even[" ++ Tile.Construction.Prefix.Return.lab "middle" i ++ "]" =
        ("c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++
          (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retT i =>
      show "c43-r1-Q6RET-even[" ++ Tile.Construction.Prefix.Return.lab "terminal" i ++ "]" =
        ("c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++
          (toString i ++ "]" ++ "]")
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

/-- **The even closed prefixes of distinct tags are incomparable.** -/
theorem preE_incomparable : ∀ t t' : Tag, t ≠ t' →
    Incomparable (preE t).toList (preE t').toList := by
  decide +kernel

theorem tag_eq_of_spellE {w w' : W} (h : spellE w = spellE w') : tag w = tag w' := by
  by_contra hne
  rw [spellE_eq, spellE_eq] at h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  obtain ⟨h1, h2⟩ := preE_incomparable _ _ hne
  rcases prefix_cases _ _ hl with h3 | h3
  · exact h1 h3
  · exact h2 h3

theorem restE_eq (w : W) : restE w = restTE (tag w) (num w) := by
  cases w <;> simp only [restE, restTE, tag, num, String.append_assoc]

theorem num_eq_of_restE (t : Tag) (k k' : ℕ) (h : restTE t k = restTE t k') :
    num (ofTag t k) = num (ofTag t k') := by
  cases t <;> simp only [restTE] at h <;> simp only [ofTag, num] <;>
    try exact num_inj _ h

/-- **The even spelling of wires is injective.** -/
theorem spellE_injective : Function.Injective spellE := by
  intro w w' h
  have ht := tag_eq_of_spellE h
  rw [spellE_eq, spellE_eq, ht, String.append_right_inj, restE_eq, restE_eq, ht] at h
  have hn := num_eq_of_restE _ _ _ h
  rw [← ht, Tile.Construction.Prefix.ProbeTailRouteChainWire.num_ofTag] at hn
  rw [ht, Tile.Construction.Prefix.ProbeTailRouteChainWire.num_ofTag] at hn
  rw [← ofTag_tag w, ← ofTag_tag w', ht, hn]

theorem spellE_firstW (p : ResetPhase) :
    spellE (firstW p) = Tile.Construction.Prefix.Stitch.firstLabel p := by cases p <;> rfl

theorem spellE_finalW (p : ResetPhase) :
    spellE (finalW p) = Tile.Construction.Prefix.Stitch.finalLabel p := by cases p <;> rfl

theorem spellE_rEdge (p : ResetPhase) (k : ℕ) :
    spellE (.rEdge p k) = Tile.Construction.Prefix.Stitch.edge p k := rfl

theorem spellE_retW (p : Tile.Construction.Prefix.Return.Port) :
    spellE (retW p) = Tile.Construction.Prefix.Return.spellEven p := by cases p <;> rfl

theorem producer_eq (p : ResetPhase) :
    Tile.Construction.Prefix.Stitch.producer p = Tile.Construction.Prefix.WorkingReset.producer
        p := by cases p <;> rfl

theorem finalDirection_eq (p : ResetPhase) :
    Tile.Construction.Prefix.Stitch.finalDirection p =
        Tile.Construction.Prefix.WorkingReset.finalDirection p := by
  cases p <;> rfl

theorem reset_eq (p : ResetPhase) (i : Fin (points p).length) :
    Tile.Construction.Prefix.Stitch.resetTile p i = spellTileE (TW (.inl (.inl ⟨p, i⟩))) := by
  funext d
  simp only [Tile.Construction.Prefix.Stitch.resetTile, spellTileE, TW, inF, inW, outs, ioT, ioOut,
    rInF, rInW, rOutF, rOutW, rPrev, producer_eq, finalDirection_eq]
  by_cases h : i.val + 1 < (points p).length
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spellE_firstW, spellE_rEdge]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spellE_firstW, spellE_finalW, spellE_rEdge]

theorem fork_eq (b : Bool) :
    Tile.Construction.Prefix.Stitch.resetFork b = spellTileE (TW (.inl (.inr b))) := by
  funext d
  cases b <;>
    simp only [Tile.Construction.Prefix.Stitch.resetFork, spellTileE, TW, inF, inW, outs, ioT,
        ioOut,
      Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all <;> rfl

theorem ret_eq (r : Tile.Construction.Prefix.Return.Role) :
    Tile.Construction.Prefix.Return.evenFaces r = spellTileE (TW (.inr (.inl r))) := by
  funext e
  show (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spellEven = _
  simp only
      [spellTileE, TW, inF, inW,
      outs, ← Tile.Construction.Prefix.ProbeTailRouteChainTyped.ret_typed_eq,
    Option.map_map]
  congr 1
  funext p
  exact (spellE_retW p).symm

theorem faces_eq (r : Tile.Construction.Prefix.Stitch.StitchRole)
    (c : Tile.Construction.Passes.Lift.ChainStock.Role)
    (h : toChain r = some c) : Tile.Construction.Prefix.Stitch.faces r = spellTileE (TW c) := by
  cases r with
  | workingReset p i => cases h; exact reset_eq p i
  | resetFork b => cases h; exact fork_eq b
  | periodicReturn r => cases h; exact ret_eq r
  | capReentry => cases h

end Tile.Construction.Prefix.EvenWire



end

-- source: Tile.Construction.Prefix.EvenTailReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling (labelSpell)

open Tile.Construction.Prefix.EvenStoreStart (evenEdgeChars)

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment polyline guideTile thisPoint)

open Tile.Construction.Prefix.PathGeometry Tile.Construction.Prefix.PolylineAdjacency

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible]
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.segStart
  Tile.Construction.Prefix.EvenRoute.outDir
  Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide.position

attribute [local irreducible] Tile.Construction.Prefix.EvenRoute.inDir
  Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide.move

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.Guide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

open Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

namespace Tile.Construction.Prefix.EvenTailReceivers.Fork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station (forkTile resetKey)

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

open Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem stitch_reset_receiver_proof (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Stitch.family.stock)
    (hf : t ym = some Tile.Construction.Prefix.Stitch.resetEntry) :
    t = Tile.Construction.Prefix.Stitch.faces firstReset := by
  obtain ⟨r,rfl,_⟩ :=
    (Tile.Construction.Prefix.Stitch.mem_fibre_iff ym Tile.Construction.Prefix.Stitch.resetEntry
        t).mp
      (Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hf⟩)
  change Tile.Construction.Prefix.Stitch.faces r ym = some _ at hf
  cases hc : Tile.Construction.Prefix.EvenWire.toChain r with
  | none =>
    cases r with
    | capReentry =>
      change Tile.Construction.Prefix.Stitch.capReentry ym = some _ at hf
      have hn : Tile.Construction.Prefix.Stitch.capReentry ym = none := rfl
      rw [hn] at hf
      cases hf
    | _ => cases hc
  | some c =>
    rw [Tile.Construction.Prefix.EvenWire.faces_eq r c hc] at hf ⊢
    change (Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW c ym).map
        Tile.Construction.Prefix.EvenWire.spellE =
      some (Tile.Construction.Prefix.EvenWire.spellE .resetEntry) at hf
    obtain ⟨w,hw,he⟩ := Option.map_eq_some_iff.mp hf
    have hwe : w = .resetEntry := Tile.Construction.Prefix.EvenWire.spellE_injective he
    subst w
    let n := Tile.Construction.Prefix.ProbeTailRouteChainReceiver.resetSerialNode .tail
      ⟨0,Tile.Construction.Prefix.ProbeTailRouteChainReceiver.reset_length_pos .tail⟩
    have hn : Tile.Construction.Prefix.ProbeTailRouteChainReceiver.recv .resetEntry = some n := rfl
    have hdir : Tile.Construction.Prefix.ProbeTailRouteChainReceiver.nodeInF n = ym := rfl
    have hface : Tile.Construction.Prefix.ProbeTailRouteChainReceiver.nodeTile (.role c)
        (Tile.Construction.Prefix.ProbeTailRouteChainReceiver.nodeInF n) =
        some (Tile.Construction.Prefix.ProbeTailRouteChainWire.spellW .resetEntry) := by
      rw [hdir]
      change Tile.Construction.Passes.Lift.ChainStock.faces c ym = _
      rw [Tile.Construction.Prefix.ProbeTailRouteChainTyped.faces_eq]
      change (Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW c ym).map
          Tile.Construction.Prefix.ProbeTailRouteChainWire.spellW = _
      rw [hw]
      rfl
    have heq := Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_eq_of_receiver_face hn
        hface
    have hc' : c = .inl (.inl ⟨.tail,
        ⟨0,Tile.Construction.Prefix.ProbeTailRouteChainReceiver.reset_length_pos .tail⟩⟩) :=
      Tile.Construction.Prefix.ProbeTailRouteChainReceiver.Node.role.inj heq
    subst c
    exact (Tile.Construction.Prefix.EvenWire.faces_eq firstReset _ rfl).symm

end Tile.Construction.Prefix.EvenTailReceivers.Fork

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.Handoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers.Handoff



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.EvenTailReceivers in
open Tile.Construction.Prefix.EvenTailReceivers.Fork in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.Spelling (labelSpell) in
open Tile.Construction.Prefix.EvenStoreStart (evenEdgeChars) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.NativeReturn (Pt toward) in
open Tile.Construction.Prefix.Guide (axisSegment polyline guideTile thisPoint) in
open Tile.Construction.Prefix.PathGeometry in
open Tile.Construction.Prefix.PolylineAdjacency in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Guide in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.NativeReturn (toward) in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Tail in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.Guide in
open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Guide in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide in
open Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep) in
open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn) in
open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.Guide in
open Tile.Construction.Prefix.Tail in
open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Station (forkTile resetKey) in
open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep) in
open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE) in
open Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork in
theorem solution :
    ∀ (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Stitch.family.stock)
    (hf : t ym = some Tile.Construction.Prefix.Stitch.resetEntry),
    t = Tile.Construction.Prefix.Stitch.faces firstReset :=
  @Tile.Construction.Prefix.EvenTailReceivers.Fork.stitch_reset_receiver_proof
end
