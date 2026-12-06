-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.WholeSchedule.round_positions_nodup
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:08:32.348796+00:00
-- url     : https://prove2.me/submissions/fb810c48-bf87-4e3a-980b-1595515bf7db

import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
import Definitions.hex_28.hex_b7.Def_Tile_Construction_Probe_RowHistorySeparation
import Definitions.hex_9c.hex_1f.Def_Tile_Construction_Prefix_ReaderProbeLedgerSeparation
import Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp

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

/-- The polyline through `a, b, …`: `a`, the segment to `b`, then the polyline from `b` without
its first cell (the recursive form of the source geometries' `polyline`). -/
theorem polyline_cons_cons (a b : Pt) (rest : List Pt) :
    polyline (a :: b :: rest) = a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 := rfl

end Tile.Geometry.Segments



end

-- source: Tile.Geometry.SegmentBoxes
section

set_option autoImplicit false

namespace Tile.Checker.SegmentBoxes

/-- `inBoxB` as six inequalities (proved on variables; callers state the components of a
concrete box or cell by `show`, so no tuple projection is left to `simp`). -/
theorem inBoxB_iff (b : Box) (c : Pt3) :
    inBoxB b c = true ↔
      ((((b.1.1 ≤ c.1 ∧ c.1 ≤ b.2.1) ∧ b.1.2.1 ≤ c.2.1) ∧ c.2.1 ≤ b.2.2.1) ∧
        b.1.2.2 ≤ c.2.2) ∧ c.2.2 ≤ b.2.2.2 := by
  simp only [inBoxB, Bool.and_eq_true, decide_eq_true_eq, iff_self]

theorem Cover.sub {L M : List Pt3} {S : List Box} (h : Cover M S) (hLM : ∀ c ∈ L, c ∈ M) :
    Cover L S := fun c hc => h c (hLM c hc)

theorem Cover.append {L M : List Pt3} {S T : List Box} (hL : Cover L S) (hM : Cover M T) :
    Cover (L ++ M) (S ++ T) := fun c hc => by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨b, hb, hcb⟩ := hL c hc
    exact ⟨b, List.mem_append.mpr (Or.inl hb), hcb⟩
  · obtain ⟨b, hb, hcb⟩ := hM c hc
    exact ⟨b, List.mem_append.mpr (Or.inr hb), hcb⟩

/-- **Soundness of the box test**: a cell of `s` and a cell of `t` do not clash. -/
theorem boxSepB_sound {bad : Int → Bool} {s t : Box} (h : boxSepB bad s t = true)
    {p q : Pt3} (hp : inBoxB s p = true) (hq : inBoxB t q = true) :
    colClashB bad p q = false := by
  simp only [inBoxB, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  obtain ⟨⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩ := hp
  obtain ⟨⟨⟨⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩, hq5⟩, hq6⟩ := hq
  rw [Bool.eq_false_iff]
  intro hc
  simp only [colClashB, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hy, hz⟩, hx⟩, hbad⟩ := hc
  simp only [boxSepB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((h | h) | h) | h) | ⟨⟨hs1, hs2⟩, hall⟩
  · omega
  · omega
  · omega
  · omega
  · have hd : (p.1 - q.1) / 32 = -5 ∨ (p.1 - q.1) / 32 = -4 ∨ (p.1 - q.1) / 32 = -3 ∨
        (p.1 - q.1) / 32 = -2 ∨ (p.1 - q.1) / 32 = -1 ∨ (p.1 - q.1) / 32 = 0 ∨
        (p.1 - q.1) / 32 = 1 ∨ (p.1 - q.1) / 32 = 2 ∨ (p.1 - q.1) / 32 = 3 ∨
        (p.1 - q.1) / 32 = 4 ∨ (p.1 - q.1) / 32 = 5 := by
      omega
    have hmem : (p.1 - q.1) / 32 ∈ ([-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5] : List Int) := by
      rcases hd with hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv] <;> decide
    have key := List.all_eq_true.mp hall _ hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at key
    rcases key with (k | k) | k
    · omega
    · omega
    · rw [k] at hbad
      exact Bool.false_ne_true hbad

/-- **No clash between two lists covered by apart boxes** (the covers may come from a
check or from a theorem about the list's definition). -/
theorem colClashB_false_of_covers {bad : Int → Bool} {S T : List Box} {L1 L2 : List Pt3}
    (h1 : Cover L1 S) (h2 : Cover L2 T) (hst : sepAllB bad S T = true) {p q : Pt3}
    (hp : p ∈ L1) (hq : q ∈ L2) : colClashB bad p q = false := by
  obtain ⟨s, hs, hps⟩ := h1 p hp
  obtain ⟨t, ht, hqt⟩ := h2 q hq
  exact boxSepB_sound (List.all_eq_true.mp (List.all_eq_true.mp hst s hs) t ht) hps hqt

/-- **A shifted list is covered by the shifted boxes.** -/
theorem Cover.map_shift {L : List Pt3} {S : List Box} (h : Cover L S) (v : Pt3) :
    Cover (L.map fun c => shift c v) (S.map fun s => shiftBox s v) := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  obtain ⟨s, hs, hin⟩ := h c0 hc0
  refine ⟨shiftBox s v, List.mem_map.mpr ⟨s, hs, rfl⟩, (inBoxB_iff _ _).2 ?_⟩
  have h := (inBoxB_iff s c0).1 hin
  show ((((s.1.1 + v.1 ≤ c0.1 + v.1 ∧ c0.1 + v.1 ≤ s.2.1 + v.1) ∧
      s.1.2.1 + v.2.1 ≤ c0.2.1 + v.2.1) ∧ c0.2.1 + v.2.1 ≤ s.2.2.1 + v.2.1) ∧
      s.1.2.2 + v.2.2 ≤ c0.2.2 + v.2.2) ∧ c0.2.2 + v.2.2 ≤ s.2.2.2 + v.2.2
  omega

export Tile.Geometry.Segments (axisSegment polyline)

theorem inBoxB_segBox {a b c : Pt3}
    (hx : (a.1 ≤ c.1 ∧ c.1 ≤ b.1) ∨ (b.1 ≤ c.1 ∧ c.1 ≤ a.1))
    (hy : (a.2.1 ≤ c.2.1 ∧ c.2.1 ≤ b.2.1) ∨ (b.2.1 ≤ c.2.1 ∧ c.2.1 ≤ a.2.1))
    (hz : (a.2.2 ≤ c.2.2 ∧ c.2.2 ≤ b.2.2) ∨ (b.2.2 ≤ c.2.2 ∧ c.2.2 ≤ a.2.2)) :
    inBoxB (segBox a b) c = true := by
  have h1 := Int.min_le_left a.1 b.1
  have h2 := Int.min_le_right a.1 b.1
  have h3 := Int.le_max_left a.1 b.1
  have h4 := Int.le_max_right a.1 b.1
  have h5 := Int.min_le_left a.2.1 b.2.1
  have h6 := Int.min_le_right a.2.1 b.2.1
  have h7 := Int.le_max_left a.2.1 b.2.1
  have h8 := Int.le_max_right a.2.1 b.2.1
  have h9 := Int.min_le_left a.2.2 b.2.2
  have h10 := Int.min_le_right a.2.2 b.2.2
  have h11 := Int.le_max_left a.2.2 b.2.2
  have h12 := Int.le_max_right a.2.2 b.2.2
  refine (inBoxB_iff _ _).2 ?_
  show ((((min a.1 b.1 ≤ c.1 ∧ c.1 ≤ max a.1 b.1) ∧ min a.2.1 b.2.1 ≤ c.2.1) ∧
      c.2.1 ≤ max a.2.1 b.2.1) ∧ min a.2.2 b.2.2 ≤ c.2.2) ∧ c.2.2 ≤ max a.2.2 b.2.2
  omega

/-- An end coordinate lies between the ends. -/
theorem between_left (u v : Int) : (u ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ u) := by omega

theorem segBox_left (a b : Pt3) : inBoxB (segBox a b) a = true :=
  inBoxB_segBox (between_left _ _) (between_left _ _) (between_left _ _)

/-- A unit step `i + 1 ≤ |b - a|` from `a` towards `b` stays between `a` and `b`. -/
theorem step_between (a b : Int) (i : Nat) (hi : i < (b - a).natAbs) :
    (a ≤ a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ∧
        a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ≤ b) ∨
      (b ≤ a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ∧
        a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ≤ a) := by
  have hi' : (i : Int) < ((b - a).natAbs : Int) := by omega
  by_cases hp : 0 < b - a
  · rw [if_pos hp]
    have hn : (((b - a).natAbs : Nat) : Int) = b - a := Int.natAbs_of_nonneg (Int.le_of_lt hp)
    omega
  · rw [if_neg hp]
    have hn : (((b - a).natAbs : Nat) : Int) = a - b := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
      omega
    omega

/-- **An axis segment lies in the box of its ends.** -/
theorem axisSegment_inBox {a b q : Pt3} (hq : q ∈ axisSegment a b) :
    inBoxB (segBox a b) q = true := by
  simp only [axisSegment] at hq
  split at hq
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact inBoxB_segBox (step_between _ _ i (List.mem_range.mp hi)) (between_left _ _)
      (between_left _ _)
  · split at hq
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact inBoxB_segBox (between_left _ _) (step_between _ _ i (List.mem_range.mp hi))
        (between_left _ _)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact inBoxB_segBox (between_left _ _) (between_left _ _)
        (step_between _ _ i (List.mem_range.mp hi))

/-- **A polyline lies in the boxes of its corner segments.** -/
theorem cover_polyline : ∀ xs : List Pt3, Cover (polyline xs) (cornerBoxes xs)
  | [] => fun c hc => by simp [polyline] at hc
  | [a] => fun c hc => by
    simp only [Tile.Geometry.Segments.polyline, Tile.Geometry.Segments.polyFrom,
      List.mem_singleton] at hc
    refine ⟨segBox a a, by simp [cornerBoxes], ?_⟩
    rw [hc]
    exact segBox_left a a
  | a :: b :: rest => fun c hc => by
    -- `a :: axisSegment a b ++ L` is `(a :: axisSegment a b) ++ L`
    rw [Tile.Geometry.Segments.polyline_cons_cons] at hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · refine ⟨segBox a b, by simp [cornerBoxes], ?_⟩
      rw [hc]
      exact segBox_left a b
    · exact ⟨segBox a b, by simp [cornerBoxes], axisSegment_inBox hc⟩
    · obtain ⟨s, hs, hcs⟩ := cover_polyline (b :: rest) c (List.mem_of_mem_drop hc)
      exact ⟨s, by simp only [cornerBoxes, List.mem_cons]; exact Or.inr hs, hcs⟩

end Tile.Checker.SegmentBoxes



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

@[simp] theorem toPlacement_position (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) :
    (toPlacement S move).position = move.1 := rfl

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.FiniteSingletonRouteTranslation
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Translation preserves the local cut certificate, including occupancy tests. -/
theorem LocalStepOK.translate
    {S : System d Label} {index : PortIndex d Label}
    {occupied : Finset (Position d)} {row : SingletonRow d Label}
    (h : LocalStepOK S index occupied row) (v : Position d) :
    LocalStepOK S index (occupied.image (Position.translate v))
      ⟨translateMove v row.current, row.out, translateMove v row.next⟩ := by
  refine ⟨?_, ?_, h.2.2.1, ?_⟩
  · simpa [translateMove, route_nbr_translate] using congrArg (Position.translate v) h.1
  · simpa [translateMove, Finset.mem_image, (Position.translate_injective v).eq_iff] using h.2.1
  · intro out hout
    rcases h.2.2.2 out hout with hocc | hempty
    · left
      simpa only [translateMove, route_nbr_translate] using
        Finset.mem_image_of_mem (Position.translate v) hocc
    · exact Or.inr hempty

/-- The same finite template proves every translated station, independent of
its suffix length and of any unrelated occupied cells. -/
theorem RouteOK.translate
    {S : System d Label} {index : PortIndex d Label}
    (route : List (PhysicalMove (d := d) (Label := Label)))
    (occupied : Finset (Position d))
    (h : RouteOK S index occupied route) (v : Position d) :
    RouteOK S index (occupied.image (Position.translate v))
      (route.map (translateMove v)) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
      cases rest with
      | nil => trivial
      | cons next rest =>
          obtain ⟨⟨out, hlocal⟩, hrest⟩ := h
          refine ⟨⟨out, hlocal.translate v⟩, ?_⟩
          simpa [Finset.image_insert, translateMove] using
            ih (insert current.1 occupied) hrest

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.TreeStock
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

theorem blankRow_code (q : Direction 3) : blankRow.code q = 0 := by
  unfold TileRow.code blankRow
  split_ifs <;> rfl

variable (N : ℕ)

variable {N}

namespace Stock

variable (s : Stock)

/-- Buckets beyond the tree are empty. -/
theorem bucketAt_of_ge (d : Direction 3) (hwf : (s.bucket d).wfB = true) (c : Nat)
    (hc : (s.bucket d).size ≤ c) : s.bucketAt d c = [] := by
  unfold bucketAt
  rw [T.get?_eq _ hwf, List.getElem?_eq_none]
  · rfl
  · rw [← T.size_eq_length _ hwf]; exact hc

/-- Case analysis over the six directions of the cubic grid. -/
theorem dir_cases (P : Direction 3 → Prop) (h1 : P xm) (h2 : P xp) (h3 : P ym) (h4 : P yp)
    (h5 : P zm) (h6 : P zp) : ∀ d, P d := by
  rintro ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

variable {s}

variable (s)

variable {s}

/-- **A receiver query is a tree lookup.** -/
theorem indexedIncoming_tileAt (S : System 3 (Fin N)) (hphysics : S.glue = physics N)
    (h : s.OK (N := N)) (i : Nat) (out : Direction 3) :
    indexedIncoming S s.portIndex (s.tileAt i) out =
      ((s.receiversIdx (s.rowAt i) out).map (s.tileAt (N := N))).toFinset := by
  have htile : s.tileAt i out = decodePort N ((s.rowAt i).code out) := rfl
  unfold indexedIncoming receiversIdx
  rw [htile]
  generalize (s.rowAt i).code out = c
  cases c with
  | zero => simp [decodePort]
  | succ k =>
      by_cases hk : k < N
      · simp only [decodePort, hk, dif_pos, hphysics, physics, zero_lt_one, if_true,
          PortIndex.lookup, portIndex, Finset.mem_univ, portFiber]
      · -- an out-of-range code decodes to a blank face, and its bucket is empty
        have hnil : s.bucketAt out.opposite k = [] :=
          s.bucketAt_of_ge _ (h.bucket_wf _) k (le_trans (h.bucket_size _) (Nat.le_of_not_lt hk))
        simp [decodePort, hk, hnil]

variable (s)

variable {s}

/-- **Soundness of the numeric route check.** -/
theorem rawRouteCheck_sound (S : System 3 (Fin N)) (hphysics : S.glue = physics N)
    (h : s.OK (N := N)) (route : List (Position 3 × Nat)) (occupied : List (Position 3))
    (hcheck : s.rawRouteCheck occupied route = true) :
    RouteOK S s.portIndex occupied.toFinset (route.map (s.decode (N := N))) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
      cases rest with
      | nil => trivial
      | cons next rest =>
          simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          simp only [List.map_cons]
          obtain ⟨⟨⟨⟨hnbr, hfree⟩, hrecv⟩, hall⟩, hrest⟩ := hcheck
          refine ⟨⟨routeDirection current.1 next.1, ?_, ?_, ?_, ?_⟩, ?_⟩
          · exact hnbr
          · simpa [decode] using hfree
          · change indexedIncoming S s.portIndex (s.tileAt current.2) _ = {s.tileAt next.2}
            rw [indexedIncoming_tileAt S hphysics h, hrecv]
            simp
          · intro d hd
            have hh := List.all_eq_true.mp hall d (mem_directions d)
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
            rcases hh with (hh | hh) | hh
            · exact False.elim (hd hh)
            · left; simpa [decode] using hh
            · right
              change indexedIncoming S s.portIndex (s.tileAt current.2) d = ∅
              rw [indexedIncoming_tileAt S hphysics h, hh]
              simp
          · have := ih (current.1 :: occupied) hrest
            simpa [decode, List.toFinset_cons] using this

end Stock

end Tile.Checker.TreeStock



end

-- source: Tile.Checker.GenStock
section

set_option autoImplicit false

namespace Tile.Checker.IndexTree

variable {α : Type}

theorem T.ofFnAux_size (f : Nat → α) :
    ∀ (fuel lo n : Nat), n ≤ fuel → (T.ofFnAux f fuel lo n).size = n
  | 0, lo, n, h => by
      have : n = 0 := by omega
      subst this; rfl
  | fuel + 1, lo, n, _ => by
      by_cases h0 : n = 0
      · subst h0; rfl
      · simp only [T.ofFnAux, h0, if_false, T.size]

theorem T.ofFnAux_wf (f : Nat → α) :
    ∀ (fuel lo n : Nat), n ≤ fuel → (T.ofFnAux f fuel lo n).wfB = true
  | 0, lo, n, h => by
      have : n = 0 := by omega
      subst this; rfl
  | fuel + 1, lo, n, h => by
      by_cases h0 : n = 0
      · subst h0; rfl
      · have h1 : n / 2 ≤ fuel := by omega
        have h2 : n - n / 2 - 1 ≤ fuel := by omega
        simp only [T.ofFnAux, h0, if_false, T.wfB, Bool.and_eq_true, beq_iff_eq,
          T.ofFnAux_size f fuel _ _ h1, T.ofFnAux_size f fuel _ _ h2,
          T.ofFnAux_wf f fuel _ _ h1, T.ofFnAux_wf f fuel _ _ h2, and_true]
        omega

/-- **Lookup in a generated tree is the rule.** -/
theorem T.ofFnAux_get? (f : Nat → α) :
    ∀ (fuel lo n : Nat), n ≤ fuel → ∀ i,
      (T.ofFnAux f fuel lo n).get? i = if i < n then some (f (lo + i)) else none
  | 0, lo, n, h, i => by
      have : n = 0 := by omega
      subst this; simp [T.ofFnAux, T.get?]
  | fuel + 1, lo, n, h, i => by
      by_cases h0 : n = 0
      · subst h0; simp [T.ofFnAux, T.get?]
      · have h1 : n / 2 ≤ fuel := by omega
        have h2 : n - n / 2 - 1 ≤ fuel := by omega
        simp only [T.ofFnAux, h0, if_false, T.get?, T.ofFnAux_size f fuel _ _ h1]
        by_cases hl : i < n / 2
        · rw [if_pos hl, T.ofFnAux_get? f fuel lo _ h1 i, if_pos hl, if_pos (by omega)]
        · rw [if_neg hl]
          by_cases he : i = n / 2
          · rw [if_pos he, if_pos (by omega), he]
          · rw [if_neg he, T.ofFnAux_get? f fuel _ _ h2]
            by_cases hr : i - n / 2 - 1 < n - n / 2 - 1
            · rw [if_pos hr, if_pos (by omega)]
              congr 2
              omega
            · rw [if_neg hr, if_neg (by omega)]

@[simp] theorem T.ofFn_size (f : Nat → α) (n : Nat) : (T.ofFn f n).size = n :=
  T.ofFnAux_size f n 0 n le_rfl

theorem T.ofFn_wf (f : Nat → α) (n : Nat) : (T.ofFn f n).wfB = true :=
  T.ofFnAux_wf f n 0 n le_rfl

theorem T.ofFn_get? (f : Nat → α) (n i : Nat) :
    (T.ofFn f n).get? i = if i < n then some (f i) else none := by
  rw [T.ofFn, T.ofFnAux_get? f n 0 n le_rfl, Nat.zero_add]

end Tile.Checker.IndexTree

namespace Tile.Checker.TreeStock

open Tile.Geometry Tile.Checker.IndexTree

theorem TileRow.ofCodes_code (f : Direction 3 → Nat) (q : Direction 3) :
    (TileRow.ofCodes f).code q = f q := by
  revert q
  apply Stock.dir_cases (fun q => (TileRow.ofCodes f).code q = f q) <;>
    simp [TileRow.ofCodes, TileRow.code, xm, xp, ym, yp, zm, zp]

namespace Stock

variable {N : Nat} (s : Stock)

end Stock

namespace GenStock

variable {N : Nat} (g : GenStock N)

theorem count_eq : g.toStock.count = g.nR := T.ofFn_size _ _

theorem rowAt_eq (i : Nat) (hi : i < g.nR) : g.toStock.rowAt i = g.rowOf i := by
  simp [toStock, Stock.rowAt, T.ofFn_get?, hi]

theorem bucketAt_eq (d : Direction 3) (c : Nat) :
    g.toStock.bucketAt d c = if c < N then g.bucketOf d c else [] := by
  unfold Stock.bucketAt toStock
  dsimp only
  rw [T.ofFn_get?]
  split <;> rfl

theorem codeOf_eq_succ {p : Option g.Lab} {c : Nat} (h : g.codeOf p = c + 1) :
    ∃ l, p = some l ∧ g.encL l = c := by
  cases p with
  | none => exact Nat.noConfusion h
  | some l => exact ⟨l, rfl, Nat.succ.inj h⟩

/-- **The rendered stock is consistent**, at a variable rule. -/
theorem ok : g.toStock.OK (N := N) where
  rows_wf := T.ofFn_wf _ _
  bucket_wf := fun _ => T.ofFn_wf _ _
  bucket_size := fun _ => by simp [toStock]
  sound := by
    intro d c i hi
    rw [bucketAt_eq] at hi
    split at hi
    · unfold bucketOf at hi
      split at hi
      · simp at hi
      · rename_i l hl
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
        have hlt := g.encR_lt r
        refine ⟨by rw [count_eq]; exact hlt, ?_⟩
        rw [rowAt_eq g _ hlt]
        unfold rowOf
        rw [g.decR_encR r]
        dsimp only
        rw [TileRow.ofCodes_code, (g.owners_spec l d r).mp hr]
        show g.encL l + 1 = c + 1
        rw [g.encL_of_decL c l hl]
    · simp at hi
  complete := by
    intro d i hi c hc
    rw [count_eq] at hi
    rw [rowAt_eq g i hi] at hc
    unfold rowOf at hc
    split at hc
    · rw [blankRow_code] at hc; exact Nat.noConfusion hc
    · rename_i r hr
      rw [TileRow.ofCodes_code] at hc
      obtain ⟨l, hl, rfl⟩ := g.codeOf_eq_succ hc
      rw [bucketAt_eq, if_pos (g.encL_lt l)]
      unfold bucketOf
      rw [g.decL_encL l]
      dsimp only
      exact List.mem_map.mpr ⟨r, (g.owners_spec l d r).mpr hl, g.encR_of_decR i r hr⟩

end GenStock

namespace TemplateStock

variable {N : Nat} (t : TemplateStock N)

attribute [instance] TemplateStock.decLab

end TemplateStock

end Tile.Checker.TreeStock



end

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem translate_zero (p : Position d) : Position.translate 0 p = p := by
  funext i
  simp [Position.translate]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

theorem origin_one : D.origin 1 = D.shift := by
  simp [origin_succ, Position.translate]

theorem translate_origin_succ (k : ℕ) (p : Position d) :
    Position.translate (D.origin (k + 1)) p =
      Position.translate (D.origin k) (Position.translate D.shift p) := by
  funext i
  simp only [origin_succ, Position.translate_apply]
  ring

theorem translate_origin_add (i j : ℕ) (p : Position d) :
    Position.translate (D.origin (i + j)) p =
      Position.translate (D.origin i) (Position.translate (D.origin j) p) := by
  induction j generalizing p with
  | zero => simp [translate_zero]
  | succ j ih =>
      rw [← Nat.add_assoc, D.translate_origin_succ (i + j), ih, ← D.translate_origin_succ j]

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

theorem stations_length_lt (s : D.State) (w : List Bool) :
    ∀ t ∈ D.stations s w, t.2.2.length < w.length := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
      intro t ht
      rw [stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · have := ih (D.step s b) t ht
        simp only [List.length_cons]
        omega

@[simp] theorem lastStation_nil (s : D.State) (b : Bool) : D.lastStation s b [] = (s, b) := rfl

/-- Every placement of a row is a template entry of one of its stations at
that station's origin. -/
theorem mem_passSchedule (S : System d Label) (s : D.State) (w : List Bool)
    (pl : S.Placement) :
    pl ∈ D.passSchedule S s w ↔
      ∃ t ∈ D.stations s w, ∃ q ∈ D.template t.1 t.2.1,
        pl = Move.toPlacement S (translateMove (D.origin t.2.2.length) q) := by
  induction w generalizing s with
  | nil => simp [passSchedule]
  | cons b w ih =>
      rw [passSchedule_cons, List.mem_append, ih, stations_cons]
      constructor
      · rintro (h | ⟨t, ht, q, hq, rfl⟩)
        · simp only [stationSchedule, placed, List.mem_map] at h
          obtain ⟨m, ⟨q, hq, rfl⟩, rfl⟩ := h
          exact ⟨(s, b, w), List.mem_cons_self, q, hq, rfl⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht, q, hq, rfl⟩
      · rintro ⟨t, ht, q, hq, rfl⟩
        rw [List.mem_cons] at ht
        rcases ht with rfl | ht
        · left
          simp only [stationSchedule, placed, List.mem_map]
          exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · right
          exact ⟨t, ht, q, hq, rfl⟩

/-- A cell inside the slab is never hit by a template shifted `j ≥ 1`
pitches, unless `j = 1`, the template entry is on the `hi` face and the cell
is on the `lo` face. -/
theorem Extent.hit (E : D.Extent) (j : ℕ) (hj : 1 ≤ j) (s : D.State) (b : Bool)
    (q : PhysicalMove d Label) (hq : q ∈ D.template s b) (p : Position d)
    (hp : E.lo ≤ p E.axis ∧ p E.axis ≤ E.hi)
    (heq : Position.translate (D.origin j) q.1 = p) :
    j = 1 ∧ q.1 E.axis = E.hi ∧ p E.axis = E.lo := by
  have hax := congrFun heq E.axis
  rw [Position.translate_apply, D.origin_apply, E.shift_axis] at hax
  obtain ⟨hlo, hhi⟩ := E.extent s b q hq
  obtain ⟨hp1, hp2⟩ := hp
  have hpos := E.lo_lt_hi
  rcases Nat.lt_or_ge j 2 with h2 | h2
  · have hj1 : j = 1 := by omega
    subst hj1
    simp only [Nat.cast_one, one_mul] at hax
    exact ⟨rfl, by omega, by omega⟩
  · exfalso
    have hmul : (2 : ℤ) * (E.hi - E.lo) ≤ (j : ℤ) * (E.hi - E.lo) := by
      apply mul_le_mul_of_nonneg_right _ (by omega)
      exact_mod_cast h2
    have hneg : (j : ℤ) * (E.lo - E.hi) = -((j : ℤ) * (E.hi - E.lo)) := by ring
    linarith [hmul, hax, hlo, hhi, hp1, hp2, hpos, hneg]

theorem Extent.separated (E : D.Extent) :
    ∀ j, 1 ≤ j → ∀ s b s' b', ∀ q ∈ D.template s b, ∀ q' ∈ D.template s' b',
      Position.translate (D.origin j) q.1 ≠ q'.1 := by
  intro j hj s b s' b' q hq q' hq' heq
  obtain ⟨rfl, hqhi, hq'lo⟩ := Extent.hit D E j hj s b q hq q'.1 (E.extent s' b' q' hq') heq
  apply E.faces_apart _ (E.hi_face s b q hq hqhi)
  rw [← D.origin_one, heq]
  exact E.lo_face s' b' q' hq' hq'lo

end Driver

end Tile.Construction.Passes.Driver



end

-- source: Tile.Construction.Passes.Shift
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem translateMove_fst (v : Position d) (m : PhysicalMove d Label) :
    (translateMove v m).1 = Position.translate v m.1 := rfl

namespace Driver

variable (D : Driver d Label)

variable {D}

/-- **The obligations transport to every offset.** -/
theorem Obligations.offset {S : System d Label} {index : PortIndex d Label}
    (O : D.Obligations S index) (v : Position d) : (D.offset v).Obligations S index where
  head_first := by
    intro s b
    show ((D.template s b).map (translateMove v)).head? = some (translateMove v (D.first s b))
    rw [List.head?_map, O.head_first s b]
    rfl
  nodup := by
    intro s b final hlive
    have h := (O.nodup s b final hlive).map (Position.translate_injective v)
    show (((D.template s b).map (translateMove v) ++ [translateMove v (D.exit s b final)]).map
      Prod.fst).Nodup
    simpa [List.map_map, translateMove, Function.comp_def] using h
  route := by
    intro s b final hlive
    have h := RouteOK.translate _ _ (O.route s b final hlive) v
    show RouteOK S index ((D.carried s b final).image (Position.translate v) ∪
        (D.parent s b final).image (Position.translate v))
      ((D.template s b).map (translateMove v) ++ [translateMove v (D.exit s b final)])
    rw [← Finset.image_union]
    simpa [List.map_append] using h
  exit_nonfinal := by
    intro s b b'
    show translateMove v (D.first (D.step s b) b') =
      translateMove D.shift (translateMove v (D.exit s b false))
    rw [O.exit_nonfinal s b b', translateMove_comm]
  parent_produced := by
    intro s b b' final p hp
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, hqp⟩ := O.parent_produced s b b' final p0 hp0
    refine ⟨translateMove v q, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
    show Position.translate v p0 = Position.translate D.shift (Position.translate v q.1)
    rw [hqp, translate_comm]
  separated := by
    intro j hj s b s' b' q hq q' hq' heq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    obtain ⟨q0', hq0', rfl⟩ := List.mem_map.mp hq'
    apply O.separated j hj s b s' b' q0 hq0 q0' hq0'
    apply Position.translate_injective v
    have horigin : (D.offset v).origin j = D.origin j := offset_origin v j
    simp only [translateMove_fst, horigin] at heq
    rw [← heq, translate_comm]
  exit_separated := by
    intro j hj s b s' b' hlive q hq heq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    apply O.exit_separated j hj s b s' b' hlive q0 hq0
    apply Position.translate_injective v
    have horigin : (D.offset v).origin j = D.origin j := offset_origin v j
    simp only [translateMove_fst, horigin] at heq
    rw [translate_comm]
    exact heq

end Driver

end Tile.Construction.Passes.Driver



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

-- source: Tile.Construction.Prefix.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Stock

open Tile.Geometry Tile.Checker Tile.Checker.IndexTree Tile.Checker.TreeStock

open Tile.Construction.Prefix.StockTail

section Q6

open Tile.Construction.Prefix.StockStation Tile.Construction.Prefix.StockStates

open Tile.Construction.Prefix.Transition

end Q6

section Probe

open Tile.Construction.Prefix.StockProbe

end Probe

/-- `Stock.OK`, proved at a variable rule (`GenStock.ok`). -/
theorem stock_ok : stock.OK (N := N) := gen.ok

end Tile.Construction.Prefix.Stock



end

-- source: Tile.Construction.Prefix.ReaderCheckBase
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

/-- The stock is the rule-generated stock. -/
theorem stock_eq_gen : stock = Tile.Construction.Prefix.Stock.stock := rfl

/-- **The stock certificate, by rule** (`GenStock.ok` at a variable rule; no table is evaluated). -/
theorem stock_ok_gen : stock.OK (N := labelCount) := stock_eq_gen ▸ Tile.Construction.Prefix.Stock.stock_ok

theorem stock_rows_wf : stock.rows.wfB = true := stock_ok_gen.rows_wf

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirYp
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Yp : (stock.bucket yp).wfB = true := stock_ok_gen.bucket_wf yp

theorem stock_bucket_size_Yp : (stock.bucket yp).size ≤ labelCount := stock_ok_gen.bucket_size yp

theorem stock_sound_Yp :
    ∀ c i, i ∈ stock.bucketAt yp c → i < stock.count ∧ (stock.rowAt i).code yp = c + 1 :=
  stock_ok_gen.sound yp

theorem stock_complete_Yp :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code yp = c + 1 → i ∈ stock.bucketAt yp c :=
  stock_ok_gen.complete yp

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirYm
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Ym : (stock.bucket ym).wfB = true := stock_ok_gen.bucket_wf ym

theorem stock_bucket_size_Ym : (stock.bucket ym).size ≤ labelCount := stock_ok_gen.bucket_size ym

theorem stock_sound_Ym :
    ∀ c i, i ∈ stock.bucketAt ym c → i < stock.count ∧ (stock.rowAt i).code ym = c + 1 :=
  stock_ok_gen.sound ym

theorem stock_complete_Ym :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code ym = c + 1 → i ∈ stock.bucketAt ym c :=
  stock_ok_gen.complete ym

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirZp
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Zp : (stock.bucket zp).wfB = true := stock_ok_gen.bucket_wf zp

theorem stock_bucket_size_Zp : (stock.bucket zp).size ≤ labelCount := stock_ok_gen.bucket_size zp

theorem stock_sound_Zp :
    ∀ c i, i ∈ stock.bucketAt zp c → i < stock.count ∧ (stock.rowAt i).code zp = c + 1 :=
  stock_ok_gen.sound zp

theorem stock_complete_Zp :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code zp = c + 1 → i ∈ stock.bucketAt zp c :=
  stock_ok_gen.complete zp

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirXp
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Xp : (stock.bucket xp).wfB = true := stock_ok_gen.bucket_wf xp

theorem stock_bucket_size_Xp : (stock.bucket xp).size ≤ labelCount := stock_ok_gen.bucket_size xp

theorem stock_sound_Xp :
    ∀ c i, i ∈ stock.bucketAt xp c → i < stock.count ∧ (stock.rowAt i).code xp = c + 1 :=
  stock_ok_gen.sound xp

theorem stock_complete_Xp :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code xp = c + 1 → i ∈ stock.bucketAt xp c :=
  stock_ok_gen.complete xp

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirXm
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Xm : (stock.bucket xm).wfB = true := stock_ok_gen.bucket_wf xm

theorem stock_bucket_size_Xm : (stock.bucket xm).size ≤ labelCount := stock_ok_gen.bucket_size xm

theorem stock_sound_Xm :
    ∀ c i, i ∈ stock.bucketAt xm c → i < stock.count ∧ (stock.rowAt i).code xm = c + 1 :=
  stock_ok_gen.sound xm

theorem stock_complete_Xm :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code xm = c + 1 → i ∈ stock.bucketAt xm c :=
  stock_ok_gen.complete xm

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirZm
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Zm : (stock.bucket zm).wfB = true := stock_ok_gen.bucket_wf zm

theorem stock_bucket_size_Zm : (stock.bucket zm).size ≤ labelCount := stock_ok_gen.bucket_size zm

theorem stock_sound_Zm :
    ∀ c i, i ∈ stock.bucketAt zm c → i < stock.count ∧ (stock.rowAt i).code zm = c + 1 :=
  stock_ok_gen.sound zm

theorem stock_complete_Zm :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code zm = c + 1 → i ∈ stock.bucketAt zm c :=
  stock_ok_gen.complete zm

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderStockOK
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

/-- **The stock certificate**: tree sizes exact, and in each of the six
directions every bucket entry carries its label and every labelled face is in
its bucket. -/
theorem stock_ok : stock.OK (N := labelCount) where
  rows_wf := stock_rows_wf
  bucket_wf := Tile.Checker.TreeStock.Stock.dir_cases _ stock_bucket_wf_Xm stock_bucket_wf_Xp stock_bucket_wf_Ym stock_bucket_wf_Yp stock_bucket_wf_Zm stock_bucket_wf_Zp
  bucket_size := Tile.Checker.TreeStock.Stock.dir_cases _ stock_bucket_size_Xm stock_bucket_size_Xp stock_bucket_size_Ym stock_bucket_size_Yp stock_bucket_size_Zm stock_bucket_size_Zp
  sound := Tile.Checker.TreeStock.Stock.dir_cases _ stock_sound_Xm stock_sound_Xp stock_sound_Ym stock_sound_Yp stock_sound_Zm stock_sound_Zp
  complete := Tile.Checker.TreeStock.Stock.dir_cases _ stock_complete_Xm stock_complete_Xp stock_complete_Ym stock_complete_Yp stock_complete_Zm stock_complete_Zp

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.GeometrySegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

theorem probePosition_injective : Function.Injective probePosition := by
  intro ⟨x,y,z⟩ ⟨x',y',z'⟩ heq
  have hx : x = x' := congrFun heq (0 : Fin 3)
  have hy : y = y' := congrFun heq (1 : Fin 3)
  have hz : z = z' := congrFun heq (2 : Fin 3)
  exact Prod.ext hx (Prod.ext hy hz)

/-- Every geometry index other than the eight station shapes is empty. -/
theorem pgeom_mem_shape {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    ∃ p b w, q ∈ pgeom (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) := by
  match g, hq with
  | 0, hq => exact ⟨false, false, false, hq⟩
  | 1, hq => exact ⟨false, true, true, hq⟩
  | 2, hq => exact ⟨false, false, true, hq⟩
  | 3, hq => exact ⟨false, true, false, hq⟩
  | 4, hq => exact ⟨true, false, false, hq⟩
  | 5, hq => exact ⟨true, true, true, hq⟩
  | 6, hq => exact ⟨true, false, true, hq⟩
  | 7, hq => exact ⟨true, true, false, hq⟩
  | _ + 8, hq => simp [pgeom] at hq

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ResetSegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment polyline)

open Tile.Construction.Prefix.NativeReturn (Pt)

/-- A translated box. -/
theorem ResetBox.resetShift {x0 x1 y0 y1 z0 z1 : Int} {q : Pt} (d : Int)
    (h : ResetBox x0 x1 y0 y1 z0 z1 q) : ResetBox (x0 + d) (x1 + d) y0 y1 z0 z1
        (resetShift d q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, h3, h4, h5, h6⟩
  · show x0 + d ≤ q.1 + d
    omega
  · show q.1 + d ≤ x1 + d
    omega

/-- Entries whose coordinates are a translated source path lie in the translated box. -/
theorem entry_box_of_points {L : List (Int × Int × Int × Nat)} {P : List Pt}
    {d x0 x1 y0 y1 z0 z1 : Int} (hL : L.map resetEntryPt = P.map (resetShift d))
    (hP : ∀ q ∈ P, ResetBox x0 x1 y0 y1 z0 z1 q) {e : Int × Int × Int × Nat} (he : e ∈ L) :
    ResetBox (x0 + d) (x1 + d) y0 y1 z0 z1 (resetEntryPt e) := by
  have hk : resetEntryPt e ∈ L.map resetEntryPt := List.mem_map_of_mem he
  rw [hL] at hk
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hk
  rw [← hqe]
  exact (hP q hq).resetShift d

theorem resetTail_points (p : Parity) :
    (resetTail p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .tail).map (resetShift 31) ++ [(31, 8, 5)] := by
  cases p <;> rfl

theorem resetLowerFirst_points (p : Parity) :
    (resetLowerFirst p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerFirst).map (resetShift 31) := by
  cases p <;> rfl

theorem resetLowerMid_points (p : Parity) :
    (resetLowerMid p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map (resetShift 31) := by
  cases p <;> rfl

theorem resetWest_points (p : Parity) :
    (resetWest p).map resetEntryPt = (Tile.Construction.Prefix.Stitch.points .west).map
        (resetShift 31) := by
  cases p <;> rfl

theorem resetMfork_points (p : Parity) : (resetMfork p).map resetEntryPt = [(-1, 8, 5)] := by
  cases p <;> rfl

theorem resetHead_points (p : Parity) :
    (resetHead p).map resetEntryPt =
      (Tile.Construction.Prefix.ProbeResetLN.points .head).map (resetShift (-1)) := by
  cases p <;> rfl

theorem west_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .west, ResetBox (-31) (-2) 8 8 5 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points] at hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem resetWest_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetWest p) :
    0 ≤ e.1 ∧ e.1 ≤ 29 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 8 ∧ 5 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := entry_box_of_points (resetWest_points p) west_points_box he
  dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

theorem resetMfork_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetMfork p) :
    e.1 = -1 ∧ e.2.1 = 8 ∧ e.2.2.1 = 5 := by
  have hk : resetEntryPt e ∈ (resetMfork p).map resetEntryPt := List.mem_map_of_mem he
  rw [resetMfork_points] at hk
  have hfork : resetEntryPt e = (-1, 8, 5) := List.mem_singleton.mp hk
  exact ⟨congrArg Prod.fst hfork, congrArg (fun r : Pt => r.2.1) hfork,
    congrArg (fun r : Pt => r.2.2) hfork⟩

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderProbeStationSides
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

/-- Primitive source interval boxes are pairwise apart. These eight checks
compare 27–30 segment boxes, not interpolated cells or inventory rows. -/
theorem probe_segments_apart (p b w : Bool) :
    (probeSegments p b w).Pairwise SegmentApart := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- Distinctness follows from affine injectivity on every primitive segment. -/
theorem pgeom_nodup (p : Parity) (s : PState) (b : Bool) :
    (pgeom (pgeoOf p s b)).Nodup := by
  rw [pgeoOf_shape, pgeom_shape_segments]
  exact (pairSegments_nodup _ (probe_segments_apart _ _ _)).map
    probePosition_injective

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Probe.Probe
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Probe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf)

open Tile.Construction.Probe.Word

/-- A station has no repeated position, by its source line segments. -/
theorem probe_template_nodup (p : Parity) (s : PState) (b : Bool) :
    (((probeDriver p).template s b).map Prod.fst).Nodup := by
  change ((localMoves p s b).map Prod.fst).Nodup
  rw [localMoves_fst, ptemplate_fst]
  exact pgeom_nodup p s b

end Tile.Construction.Probe.Probe



end

-- source: Tile.Construction.Probe.GuideProducer
section

set_option autoImplicit false

namespace Tile.Construction.Probe.GuideProducer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

section Hits

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end Hits

theorem pgeoOf_lt (p : Parity) (s : PState) (b : Bool) : pgeoOf p s b < 8 := by
  cases p <;> cases s <;> cases b <;> decide

end Tile.Construction.Probe.GuideProducer



end

-- source: Tile.Construction.Chain.SepXBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.Checker.SegmentBoxes (Box Cover colClashB sepAllB colClashB_false_of_covers cornerBoxes cover_polyline segBox segBox_left)

/-- `sepX` is the absence of `colClashB`. -/
theorem sepX_eq_all (bad : ℤ → Bool) (L1 L2 : List Cell) :
    sepX bad L1 L2 = L1.all fun p => L2.all fun q => !colClashB bad p q := rfl

/-- **`sepX` from box covers.** -/
theorem sepX_of_covers {bad : ℤ → Bool} {L1 L2 : List Cell} {S T : List Box}
    (h1 : Cover L1 S) (h2 : Cover L2 T) (h : sepAllB bad S T = true) :
    sepX bad L1 L2 = true := by
  rw [sepX_eq_all]
  simp only [List.all_eq_true]
  intro p hp q hq
  rw [colClashB_false_of_covers h1 h2 h hp hq]
  rfl

/-- One cell, covered by its point box. -/
theorem cover_single (c : Cell) : Cover [c] [segBox c c] := by
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  exact ⟨segBox c c, List.mem_singleton.mpr rfl, segBox_left c c⟩

/-- The Q6SER `axisSegment` is the library one (same body). -/
theorem q6_axisSegment_eq (a b : Cell) :
    Tile.Construction.Prefix.Guide.axisSegment a b = Tile.Checker.SegmentBoxes.axisSegment a b :=
        rfl

/-- The Q6SER `polyline` is the library one. -/
theorem q6_polyline_eq : ∀ xs : List Cell,
    Tile.Construction.Prefix.Guide.polyline xs = Tile.Checker.SegmentBoxes.polyline xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [Tile.Geometry.Segments.polyline_cons_cons]
    simp only [Tile.Construction.Prefix.Guide.polyline]
    rw [q6_axisSegment_eq, q6_polyline_eq (b :: rest)]

/-- **A Q6SER polyline lies in the boxes of its corner segments.** -/
theorem cover_q6polyline (xs : List Cell) :
    Cover (Tile.Construction.Prefix.Guide.polyline xs) (cornerBoxes xs) := by
  rw [q6_polyline_eq]
  exact cover_polyline xs

/-- A polyline whose first step is a single cell, without its first corner, is the
polyline from its second corner. -/
theorem polyline_drop_unit {a b : Cell} {r : List Cell}
    (h : Tile.Construction.Prefix.Guide.axisSegment a b = [b]) :
    (Tile.Construction.Prefix.Guide.polyline (a :: b :: r)).drop 1 =
        Tile.Construction.Prefix.Guide.polyline (b :: r) := by
  show Tile.Construction.Prefix.Guide.axisSegment a b ++
      (Tile.Construction.Prefix.Guide.polyline (b :: r)).drop 1 = _
  rw [h]
  cases r <;> rfl

theorem mem_foldl_addNewBox : ∀ (L acc : List Box) (B : Box), B ∈ acc ∨ B ∈ L →
    B ∈ L.foldl addNewBox acc
  | [], acc, B, h => by
    rcases h with h | h
    · exact h
    · simp at h
  | C :: L, acc, B, h => by
    rw [List.foldl_cons]
    apply mem_foldl_addNewBox L
    rcases h with h | h
    · left
      unfold addNewBox
      split
      · exact h
      · exact List.mem_cons.mpr (Or.inr h)
    · rcases List.mem_cons.mp h with h | h
      · left
        rw [← h]
        unfold addNewBox
        split
        · assumption
        · exact List.mem_cons.mpr (Or.inl rfl)
      · exact Or.inr h

theorem mem_boxUnion {L : List Box} {B : Box} (h : B ∈ L) : B ∈ boxUnion L :=
  mem_foldl_addNewBox L [] B (Or.inr h)

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf headTile)

open Tile.Construction.Probe.Probe (probeDriver luTile)

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

theorem cellPos_injective : Function.Injective cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cellPos_zero, cellPos_one, cellPos_two] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem addCell_injective (v : Cell) : Function.Injective (addCell v) := by
  intro a b h
  simp only [addCell, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem dec_atE (v : Cell) (e : Entry) :
    dec (atE v e) = translateMove (cellPos v) (dec e) := by
  show (cellPos (addCell v e.cell), _) = (Position.translate (cellPos v) (cellPos e.cell), _)
  rw [cellPos_addCell]
  rfl

/-- Moving a template cell between columns. -/
theorem cp_shift (c d x y z x' : ℤ) (h : 32 * c + x = 32 * d + x') :
    cp c (x, y, z) = cp d (x', y, z) := by
  show cellPos (32 * c + x, 0 + y, 0 + z) = cellPos (32 * d + x', 0 + y, 0 + z)
  rw [h]

theorem sepX_sound {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepX bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    cp a p ≠ cp b q := by
  intro heq
  have heq' := cellPos_injective heq
  simp only [addCell, col, Prod.mk.injEq] at heq'
  obtain ⟨hx, hy, hz⟩ := heq'
  have hy' : p.2.1 = q.2.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.1 - q.1 = 32 * (b - a) := by omega
  have hmod : (p.1 - q.1) % 32 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.1 - q.1) / 32 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hy', hz', hmod, hdiv, hbad] at hh

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Probe.ResetBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ResetBoxes

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox segBox_left inBoxB_iff)

theorem tail_points_eq :
    Tile.Construction.Prefix.Stitch.points .tail =
      (Tile.Construction.Prefix.Guide.polyline
          Tile.Construction.Prefix.Stitch.tailCorners).dropLast := rfl

theorem lowerFirst_points_eq :
    Tile.Construction.Prefix.Stitch.points .lowerFirst =
      Tile.Construction.Prefix.Guide.polyline Tile.Construction.Prefix.Stitch.lowerFirstCorners :=
          rfl

theorem lowerMiddle_points_eq :
    Tile.Construction.Prefix.Stitch.points .lowerMiddle =
      Tile.Construction.Prefix.Guide.polyline Tile.Construction.Prefix.Stitch.lowerMiddleCorners :=
          rfl

theorem head_points_eq :
    Tile.Construction.Prefix.ProbeResetLN.points .head =
      Tile.Construction.Prefix.Guide.polyline Tile.Construction.Prefix.Stitch.headCorners := rfl

theorem entry_cell_map (L : List Entry) : L.map Entry.cell = L.map resetEntryPt := rfl

theorem map_resetShift (d : ℤ) (L : List Cell) :
    L.map (resetShift d) = L.map fun c => shift c (d, 0, 0) :=
  List.map_congr_left fun c _ => by
    show (c.1 + d, c.2.1, c.2.2) = (c.1 + d, c.2.1 + 0, c.2.2 + 0)
    rw [Int.add_zero, Int.add_zero]

theorem tail_covers (p : Parity) : Cover ((resetTail p).map Entry.cell) tailBoxes := by
  rw [entry_cell_map, resetTail_points, tail_points_eq, map_resetShift]
  unfold tailBoxes
  refine Tile.Checker.SegmentBoxes.Cover.append
    (Tile.Checker.SegmentBoxes.Cover.map_shift ?_ _) (cover_single _)
  exact (cover_q6polyline Tile.Construction.Prefix.Stitch.tailCorners).sub
    fun c hc => List.mem_of_mem_dropLast hc

theorem lower_covers (p : Parity) (s : Bool) :
    Cover ((if s then resetLowerFirst p else resetLowerMid p).map Entry.cell) (lowerBoxes s) := by
  cases s
  · show Cover ((resetLowerMid p).map Entry.cell)
      ((cornerBoxes Tile.Construction.Prefix.Stitch.lowerMiddleCorners).map fun b =>
          shiftBox b (31, 0, 0))
    rw [entry_cell_map, resetLowerMid_points, lowerMiddle_points_eq, map_resetShift]
    exact (cover_q6polyline _).map_shift _
  · show Cover ((resetLowerFirst p).map Entry.cell)
      ((cornerBoxes Tile.Construction.Prefix.Stitch.lowerFirstCorners).map fun b =>
          shiftBox b (31, 0, 0))
    rw [entry_cell_map, resetLowerFirst_points, lowerFirst_points_eq, map_resetShift]
    exact (cover_q6polyline _).map_shift _

theorem west_covers (p : Parity) : Cover ((resetWest p).map Entry.cell) [westBox] := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetWest_cells he
  refine ⟨westBox, List.mem_singleton.mpr rfl, (inBoxB_iff _ _).2 ?_⟩
  show ((((0 ≤ e.1 ∧ e.1 ≤ 29) ∧ 8 ≤ e.2.1) ∧ e.2.1 ≤ 8) ∧ 5 ≤ e.2.2.1) ∧ e.2.2.1 ≤ 5
  exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

theorem mfork_covers (p : Parity) :
    Cover ((resetMfork p).map Entry.cell) [segBox (-1, 8, 5) (-1, 8, 5)] := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, h2, h3⟩ := resetMfork_cells he
  have hcell : Entry.cell e = (-1, 8, 5) := by
    show (e.1, e.2.1, e.2.2.1) = (-1, 8, 5)
    rw [h1, h2, h3]
  refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  rw [hcell]
  exact segBox_left _ _

theorem head_covers (p : Parity) : Cover ((resetHead p).map Entry.cell) headBoxes := by
  rw [entry_cell_map, resetHead_points, head_points_eq, map_resetShift]
  exact (cover_q6polyline _).map_shift _

end Tile.Construction.Probe.ResetBoxes



end

-- source: Tile.Construction.Probe.ResetData
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

open Tile.Construction.Probe.ResetBoxes

open Tile.Checker.SegmentBoxes (Cover segBox)

theorem col_check (p : Parity) (s final : Bool) :
    stock.rawRouteCheck ([colGuard final, colFork].map cellPos)
      ((colT p s ++ [colExit p final]).map ent) = true := by
  cases p <;> revert s final <;> decide +kernel

theorem colT_cons (p : Parity) (s : Bool) : colT p s = colHead p s :: (colT p s).tail := by
  cases p <;> cases s <;> rfl

theorem colHead_cell (p : Parity) (s : Bool) : (colHead p s).cell = (31, 8, 4) := by
  cases p <;> cases s <;> rfl

theorem headHead_cell (p : Parity) : (headHead p).cell = (-1, 8, 6) := by
  cases p <;> rfl

/-- The cells of a piece, rewritten through the source path it translates. -/
theorem cells_of_points {L : List Entry} {P : List Cell} {d : ℤ}
    (hL : L.map resetEntryPt = P.map (resetShift d)) : L.map Entry.cell = P.map (resetShift d) := by
  rw [entry_cell_map, hL]

theorem colT_cells (p : Parity) (s : Bool) : (colT p s).map Entry.cell = colCells s := by
  cases s
  · change (resetLowerMid p ++ resetWest p ++ resetMfork p).map Entry.cell =
      (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map (resetShift 31) ++
        (Tile.Construction.Prefix.Stitch.points .west).map (resetShift 31) ++ [(-1, 8, 5)]
    rw [List.map_append, List.map_append, cells_of_points (resetLowerMid_points p),
      cells_of_points (resetWest_points p), entry_cell_map (resetMfork p), resetMfork_points p]
  · change (resetLowerFirst p ++ resetWest p ++ resetMfork p).map Entry.cell =
      (Tile.Construction.Prefix.Stitch.points .lowerFirst).map (resetShift 31) ++
        (Tile.Construction.Prefix.Stitch.points .west).map (resetShift 31) ++ [(-1, 8, 5)]
    rw [List.map_append, List.map_append, cells_of_points (resetLowerFirst_points p),
      cells_of_points (resetWest_points p), entry_cell_map (resetMfork p), resetMfork_points p]

theorem tail_cells (p : Parity) :
    (resetTail p).map Entry.cell =
      (Tile.Construction.Prefix.Stitch.points .tail).map (resetShift 31) ++ [(31, 8, 5)] := by
  rw [entry_cell_map, resetTail_points]

theorem head_cells (p : Parity) :
    (resetHead p).map Entry.cell = (Tile.Construction.Prefix.ProbeResetLN.points .head).map
        (resetShift (-1)) :=
  cells_of_points (resetHead_points p)

theorem nextLu_cell (p : Parity) : (nextLu p).cell = (-1, 18, 1) := by
  simp only [nextLu, Entry.cell]

theorem colExit_cell (p : Parity) (final : Bool) : (colExit p final).cell = colExitCell final := by
  cases final
  · change (atE (col (-1)) (colHead p false)).cell = (-1, 8, 4)
    have h := colHead_cell p false
    simp only [Entry.cell, Prod.mk.injEq] at h
    simp [atE, col, Entry.cell, h.1, h.2.1, h.2.2]
  · exact headHead_cell p

theorem tail_nodup (p : Parity) : ((resetTail p ++ [colHead p true]).map Entry.cell).Nodup := by
  have h : ((Tile.Construction.Prefix.Stitch.points .tail).map (resetShift 31) ++
      [((31, 8, 5) : Cell)] ++
      [((31, 8, 4) : Cell)]).Nodup := by
    decide +kernel
  rw [List.map_append, tail_cells, List.map_singleton, colHead_cell]
  exact h

theorem col_nodup (p : Parity) (s final : Bool) :
    ((colT p s ++ [colExit p final]).map Entry.cell).Nodup := by
  have h : (colCells s ++ [colExitCell final]).Nodup := by
    cases s <;> cases final <;> decide +kernel
  rw [List.map_append, colT_cells, List.map_singleton, colExit_cell]
  exact h

theorem head_nodup (p : Parity) : ((resetHead p ++ [nextLu p]).map Entry.cell).Nodup := by
  have h : ((Tile.Construction.Prefix.ProbeResetLN.points .head).map (resetShift (-1)) ++
      [((-1, 18, 1) : Cell)]).Nodup := by
    decide +kernel
  rw [List.map_append, head_cells, List.map_singleton, nextLu_cell]
  exact h

/-- Every column piece ends on the middle fork `(-1, 8, 5)`. -/
theorem col_fork_mem (p : Parity) (s : Bool) : ((-1, 8, 5) : Cell) ∈ (colT p s).map Entry.cell := by
  rw [colT_cells]
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem col_covers (p : Parity) (s : Bool) : Cover ((colT p s).map Entry.cell) (colBoxes s) := by
  unfold colT colBoxes
  rw [List.map_append, List.map_append]
  exact ((lower_covers p s).append (west_covers p)).append (mfork_covers p)

theorem headCells_covers (p : Parity) :
    Cover (headCells p) (headBoxes ++ [segBox (-1, 18, 1) (-1, 18, 1)]) := by
  unfold headCells
  rw [List.map_append]
  exact (head_covers p).append (cover_single _)

theorem headHead_covers (p : Parity) :
    Cover [(headHead p).cell] [segBox (-1, 8, 6) (-1, 8, 6)] := by
  rw [headHead_cell]
  exact cover_single _

theorem sep_tail_col (p : Parity) (s : Bool) :
    sepX (fun d => decide (d ≤ 0)) ((resetTail p).map Entry.cell) ((colT p s).map Entry.cell) =
      true :=
  sepX_of_covers (tail_covers p) (col_covers p s) (by cases s <;> decide +kernel)

theorem sep_tail_head (p : Parity) :
    sepX (fun d => decide (d ≤ 0)) ((resetTail p).map Entry.cell) (headCells p) = true :=
  sepX_of_covers (tail_covers p) (headCells_covers p) (by decide +kernel)

theorem sep_col_head (p : Parity) (s : Bool) :
    sepX (fun d => decide (d ≤ 0)) ((colT p s).map Entry.cell) (headCells p) = true :=
  sepX_of_covers (col_covers p s) (headCells_covers p) (by cases s <;> decide +kernel)

theorem sep_col_col (p : Parity) (s s' : Bool) :
    sepX (fun d => decide (d ≠ 0)) ((colT p s).map Entry.cell) ((colT p s').map Entry.cell) =
      true :=
  sepX_of_covers (col_covers p s) (col_covers p s')
    (by cases s <;> cases s' <;> decide +kernel)

theorem sep_col_exit (p : Parity) (s : Bool) :
    sepX (fun d => decide (d < 0)) ((colT p s).map Entry.cell) [(headHead p).cell] = true :=
  sepX_of_covers (col_covers p s) (headHead_covers p) (by cases s <;> decide +kernel)

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Probe.Reset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem cp_zero (u : Cell) : cp 0 u = cellPos u := by
  obtain ⟨x, y, z⟩ := u
  simp [cp, addCell, col]

theorem cp_congr {a b : ℤ} (h : a = b) (u : Cell) : cp a u = cp b u := by rw [h]

theorem translate_col_cp (a c : ℤ) (u : Cell) :
    Position.translate (cellPos (col a)) (cp c u) = cp (a + c) u := by
  unfold cp
  rw [← cellPos_addCell]
  congr 1
  simp only [addCell, col, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem translate_col_cellPos (a : ℤ) (u : Cell) :
    Position.translate (cellPos (col a)) (cellPos u) = cp a u := by
  rw [← cp_zero u, translate_col_cp, add_zero]

theorem translateMove_col_neg (a : ℤ) (m : PhysicalMove 3 Label) :
    translateMove (cellPos (col a)) (translateMove (cellPos (col (-a))) m) = m := by
  obtain ⟨q, t⟩ := m
  simp only [translateMove, Prod.mk.injEq, and_true]
  funext i
  fin_cases i <;> simp [cellPos, col, pos, Position.translate_apply]

theorem mem_cells_map {L : List Entry} {e : Entry} (he : e ∈ L) : e.cell ∈ L.map Entry.cell :=
  List.mem_map.mpr ⟨e, he, rfl⟩

/-- The fst of the moves of a list of entries. -/
theorem mv_fst (L : List Entry) : (mv L).map Prod.fst = L.map (fun e => cellPos e.cell) := by
  simp only [mv, List.map_map]
  rfl

theorem nodup_mv (L : List Entry) (h : (L.map Entry.cell).Nodup) : ((mv L).map Prod.fst).Nodup := by
  rw [mv_fst, show (fun e : Entry => cellPos e.cell) = cellPos ∘ Entry.cell from rfl,
    ← List.map_map]
  exact h.map cellPos_injective

theorem nodup_mv_atL (v : Cell) (L : List Entry) (h : (L.map Entry.cell).Nodup) :
    ((mv (atL v L)).map Prod.fst).Nodup := by
  apply nodup_mv
  have e : (atL v L).map Entry.cell = (L.map Entry.cell).map (addCell v) := by
    simp only [atL, List.map_map]
    rfl
  rw [e]
  exact h.map (addCell_injective v)

/-- The route of a checked entry list is a route certificate. -/
theorem routeOK_of_check (S : System 3 Label) (hphysics : S.glue = physics labelCount)
    (blk : List Cell) (L : List Entry) (e : Entry)
    (h : stock.rawRouteCheck (blk.map cellPos) ((L ++ [e]).map ent) = true) :
    RouteOK S idx ((blk.map cellPos).toFinset) (mv L ++ [dec e]) := by
  have h1 := Tile.Checker.TreeStock.Stock.rawRouteCheck_sound S hphysics stock_ok _ _ h
  have e1 : ((L ++ [e]).map ent).map (stock.decode (N := labelCount)) = mv L ++ [dec e] := by
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    rfl
  rw [e1] at h1
  exact h1

theorem return_origin (p : Parity) (k : ℕ) : (returnDriver p).origin k = cellPos (col k) := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- **The column driver owes only its checked tables.** -/
theorem return_obligations (S : System 3 Label) (hphysics : S.glue = physics labelCount)
    (p : Parity) : (returnDriver p).Obligations S idx where
  head_first := by
    intro s _
    show (mv (colT p s)).head? = some (dec (colHead p s))
    rw [colT_cons]
    rfl
  nodup := by
    intro s _ final _
    show ((mv (colT p s) ++ [dec (colExit p final)]).map Prod.fst).Nodup
    have h := nodup_mv _ (col_nodup p s final)
    simpa only [mv, List.map_append, List.map_cons, List.map_nil] using h
  route := by
    intro s b final _
    have h := routeOK_of_check S hphysics _ _ _ (col_check p s final)
    have hocc : ([colGuard final, colFork].map cellPos).toFinset =
        (returnDriver p).carried s b final ∪ (returnDriver p).parent s b final := by
      ext q
      change q ∈ ([colGuard final, colFork].map cellPos).toFinset ↔
        q ∈ ({cellPos (colGuard final)} : Finset (Position 3)) ∪ {cellPos colFork}
      simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
        Finset.mem_union, Finset.mem_singleton, List.not_mem_nil, or_false]
    rw [hocc] at h
    exact h
  exit_nonfinal := by
    intro _ _ _
    show dec (colHead p false) =
      translateMove (cellPos (col 1)) (dec (atE (col (-1)) (colHead p false)))
    rw [dec_atE, translateMove_col_neg]
  parent_produced := by
    intro s _ _ _ q hq
    have hq' : q = cellPos colFork := Finset.mem_singleton.mp hq
    obtain ⟨e, he, hce⟩ := List.mem_map.mp (col_fork_mem p s)
    refine ⟨dec e, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    rw [hq']
    show cellPos colFork = Position.translate (cellPos (col 1)) (cellPos e.cell)
    rw [translate_col_cellPos, hce, cp_shift 1 0 (-1) 8 5 31 (by norm_num), cp_zero]
    rfl
  separated := by
    intro j hj s _ s' _ q hq q' hq'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hq'
    rw [return_origin]
    show Position.translate (cellPos (col j)) (cellPos e.cell) ≠ cellPos e'.cell
    rw [translate_col_cellPos, ← cp_zero e'.cell]
    exact sepX_sound (sep_col_col p s s') (mem_cells_map he) (mem_cells_map he')
      (by simp only [decide_eq_true_eq]; omega)
  exit_separated := by
    intro j hj s _ _ _ _ q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    rw [return_origin]
    show Position.translate (cellPos (col j)) (cellPos e.cell) ≠ cellPos (headHead p).cell
    rw [translate_col_cellPos, ← cp_zero (headHead p).cell]
    exact sepX_sound (sep_col_exit p s) (mem_cells_map he) (List.mem_singleton_self _)
      (by simp only [decide_eq_true_eq]; omega)

theorem reset_obligations (S : System 3 Label) (hphysics : S.glue = physics labelCount)
    (p : Parity) (n : ℕ) : (resetDriver p n).Obligations S idx :=
  (return_obligations S hphysics p).offset _

/-- The cell `u` of the template of station `k` of the placed column driver. -/
theorem station_pos (p : Parity) (n k : ℕ) (u : Cell) :
    Position.translate ((resetDriver p n).origin k)
      (Position.translate (cellPos (col (-(n : ℤ)))) (cellPos u)) = cp ((k : ℤ) - n) u := by
  rw [resetDriver, Tile.Construction.Passes.Driver.Driver.offset_origin, return_origin,
      translate_col_cellPos,
    translate_col_cp]
  exact cp_congr (by ring) u

set_option backward.isDefEq.respectTransparency false in
theorem return_state_false (p : Parity) (n : ℕ) (u : List Bool) :
    ∀ t ∈ (resetDriver p n).stations false u, t.1 = false := by
  induction u with
  | nil => simp
  | cons b' u ih =>
      intro t ht
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · exact ih t ht

set_option backward.isDefEq.respectTransparency false in
/-- The stations of the column pass: the first (`true`) with `n` columns after
it, every later one (`false`) further west. -/
theorem reset_stations (p : Parity) (n : ℕ) :
    ∀ t ∈ (resetDriver p n).stations true (resetWord n),
      (t.1 = true ∧ t.2.2.length = n) ∨ (t.1 = false ∧ t.2.2.length < n) := by
  intro t ht
  rw [resetWord, List.replicate_succ, Tile.Construction.Passes.Driver.Driver.stations_cons,
      List.mem_cons] at ht
  rcases ht with rfl | ht
  · left
    exact ⟨rfl, by simp⟩
  · right
    refine ⟨return_state_false p n _ t ht, ?_⟩
    have := (resetDriver p n).stations_length_lt _ _ t ht
    simpa using this

/-- Every placement of the column pass is a column entry at its column. -/
theorem col_placement (S : System 3 Label) (p : Parity) (n : ℕ)
    (pl : S.Placement) (hpl : pl ∈ (resetDriver p n).passSchedule S true (resetWord n)) :
    ∃ k : ℕ, ∃ e, ((k = n ∧ e ∈ colT p true) ∨ (k < n ∧ e ∈ colT p false)) ∧
      pl.position = cp ((k : ℤ) - n) e.cell := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((resetDriver p n).mem_passSchedule S true _ pl).mp hpl
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq0
  refine ⟨t.2.2.length, e, ?_, ?_⟩
  · have he' : e ∈ colT p t.1 := he
    rcases reset_stations p n t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at he'; exact Or.inl ⟨h2, he'⟩
    · rw [h1] at he'; exact Or.inr ⟨h2, he'⟩
  · exact station_pos p n _ _

/-- A cell kept apart from both column templates is not a placement of the
column pass. -/
theorem col_miss (S : System 3 Label) (p : Parity) (n : ℕ) (L2 : List Cell) (bad : ℤ → Bool)
    (hsep : ∀ s, sepX bad ((colT p s).map Entry.cell) L2 = true) (c : Cell) (hc : c ∈ L2)
    (a : ℤ) (ha : ∀ k : ℕ, k ≤ n → bad (a - ((k : ℤ) - n)) = true) :
    ∀ pl ∈ (resetDriver p n).passSchedule S true (resetWord n), cp a c ≠ pl.position := by
  intro pl hpl heq
  obtain ⟨k, e, hke, hpos⟩ := col_placement S p n pl hpl
  have hk : k ≤ n := by rcases hke with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hs : ∃ s, e ∈ colT p s := by
    rcases hke with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨s, hes⟩ := hs
  rw [hpos] at heq
  exact sepX_sound (hsep s) (mem_cells_map hes) hc (ha k hk) heq.symm

theorem tail_placement (S : System 3 Label) (p : Parity) (pl : S.Placement)
    (hpl : pl ∈ (tailMoves p).map (Move.toPlacement S)) :
    ∃ e ∈ resetTail p, pl.position = cp 0 (Entry.cell e) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact ⟨e, he, (cp_zero _).symm⟩

theorem tail_miss (S : System 3 Label) (p : Parity) (L2 : List Cell) (bad : ℤ → Bool)
    (hsep : sepX bad ((resetTail p).map Entry.cell) L2 = true) (c : Cell) (hc : c ∈ L2)
    (a : ℤ) (ha : bad (a - 0) = true) :
    ∀ pl ∈ (tailMoves p).map (Move.toPlacement S), cp a c ≠ pl.position := by
  intro pl hpl heq
  obtain ⟨e, he, hpos⟩ := tail_placement S p pl hpl
  rw [hpos] at heq
  exact sepX_sound hsep (mem_cells_map he) hc ha heq.symm

theorem head_placement (S : System 3 Label) (p : Parity) (n : ℕ) (pl : S.Placement)
    (hpl : pl ∈ (headMoves p n).map (Move.toPlacement S)) :
    ∃ e ∈ resetHead p, pl.position = cp (-(n : ℤ)) (Entry.cell e) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  exact ⟨e, he, rfl⟩

theorem probe_origin_cp (p : Parity) (m : ℕ) (u : Cell) :
    Position.translate ((probeDriver p).origin m) (cellPos u) = cp (-(m : ℤ)) u := by
  have h : (probeDriver p).origin m = cellPos (col (-(m : ℤ))) := by
    funext i
    rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
    fin_cases i <;> simp [probeDriver, cellPos, col, pos] <;> ring
  rw [h, translate_col_cellPos]

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Probe.RowReset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Probe.GuideProducer (guideCell pgeoOf_lt)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes sepAllB shift shiftBox segBox segBox_left inBoxB_iff)

open Tile.Construction.Prefix.PathGeometry (polyline_drop_one_eq_pairSegments)

open Tile.Construction.Probe.ResetBoxes

theorem cellPos_posCell (q : Position 3) : cellPos (posCell q) = q := by
  funext i
  fin_cases i <;> rfl

theorem posCell_probePosition (r : Cell) : posCell (probePosition r) = r := by
  rcases r with ⟨x, y, z⟩
  rfl

/-- The station path of flags `p b w` is the polyline of its corners after the incoming
parent: the parent's first step is the single cell `(-1, 1, 1)`. -/
theorem pgeom_shape_polyline (p b w : Bool) :
    pgeom (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) =
      (Tile.Construction.Prefix.Guide.polyline (probeCorners p b w).tail).map probePosition := by
  rw [pgeom_shape_segments]
  congr 1
  unfold probeSegments
  rw [← polyline_drop_one_eq_pairSegments]
  have hc : probeCorners p b w = (-1, 1, 0) :: (-1, 1, 1) :: (probeCorners p b w).drop 2 := by
    cases p <;> cases b <;> cases w <;> rfl
  rw [hc, List.tail_cons]
  refine polyline_drop_unit ?_
  rfl

theorem shape_covers (p b w : Bool) :
    Cover (pgCells (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w))
        (shapeBoxes p b w) := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  rw [pgeom_shape_polyline] at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  rw [posCell_probePosition]
  exact cover_q6polyline _ r hr

theorem shapeBoxes_sub (p b w : Bool) : ∀ B ∈ shapeBoxes p b w, B ∈ probeBoxes := by
  intro B hB
  have hb : ∀ x : Bool, x ∈ [false, true] := fun x => by cases x <;> simp
  exact mem_boxUnion (List.mem_flatMap.mpr ⟨p, hb p, List.mem_flatMap.mpr
    ⟨b, hb b, List.mem_flatMap.mpr ⟨w, hb w, hB⟩⟩⟩)

theorem pgCells_covers (g : ℕ) : Cover (pgCells g) probeBoxes := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  obtain ⟨B, hB, h⟩ := shape_covers p b w (posCell q) (List.mem_map_of_mem hq)
  exact ⟨B, shapeBoxes_sub p b w B hB, h⟩

theorem probe_sep_tail (p : Parity) (g : Fin 8) :
    sepX (fun d => decide (0 ≤ d)) (pgCells g) ((resetTail p).map Entry.cell) = true :=
  sepX_of_covers (pgCells_covers g) (tail_covers p) (by decide +kernel)

theorem probe_sep_col (p : Parity) (s : Bool) (g : Fin 8) :
    sepX (fun _ => true) (pgCells g) ((colT p s).map Entry.cell) = true :=
  sepX_of_covers (pgCells_covers g) (col_covers p s) (by cases s <;> decide +kernel)

theorem probe_sep_head (p : Parity) (g : Fin 8) :
    sepX (fun d => decide (d ≤ 0)) (pgCells g) (headCells p) = true :=
  sepX_of_covers (pgCells_covers g) (headCells_covers p) (by decide +kernel)

set_option backward.isDefEq.respectTransparency false in
/-- Every placement of a PROBE6 row is a cell of one of the eight geometries
at the column `-j` of its station `j < length`. -/
theorem probe_placement (S : System 3 Label) (p : Parity) (s0 : PState) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ (probeDriver p).passSchedule S s0 w) :
    ∃ j : ℕ, j < w.length ∧ ∃ g : Fin 8, ∃ c ∈ pgCells g, pl.position = cp (-(j : ℤ)) c := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((probeDriver p).mem_passSchedule S s0 w pl).mp hpl
  refine ⟨t.2.2.length, (probeDriver p).stations_length_lt _ _ t ht,
    ⟨pgeoOf p t.1 t.2.1, pgeoOf_lt p t.1 t.2.1⟩, posCell q.1, ?_, ?_⟩
  · have hlen := plen_ok p t.1 t.2.1
    have hgeom : (localMoves p t.1 t.2.1).map Prod.fst = pgeom (pgeoOf p t.1 t.2.1) := by
      rw [localMoves_fst]
      unfold ptemplate
      rw [List.map_fst_zip (le_of_eq hlen)]
    have hmem : q.1 ∈ pgeom (pgeoOf p t.1 t.2.1) := by
      rw [← hgeom]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · show Position.translate ((probeDriver p).origin t.2.2.length) q.1 = _
    conv_lhs => rw [← cellPos_posCell q.1]
    exact probe_origin_cp p _ _

end Tile.Construction.Probe.RowReset



end

-- source: Tile.Construction.Probe.RowFrame
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Chain.ProbeCut

/-- The full word starts with the fixed true launch bit. -/
theorem probeWord_eq_cons_tail (ds : List Bool) (k : ℕ) :
    probeWord (rowWord ds k) = true :: probeTail ds k := rfl

end Tile.Construction.Probe.RowFrame



end

-- source: Tile.Construction.Probe.RowTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM.TranslationDynamics

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

/-- Every state of the shifted prefix is the corresponding translated state. -/
@[simp] theorem shiftPrefix_state {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) (i : Fin (N + 1)) :
    (shiftPrefix v F).state i = shiftState S v (F.state i) := rfl

/-- Translating a pass's schedule is the schedule of the offset driver. -/
theorem offset_passSchedule (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (s : D.State) (w : List Bool) :
    (D.offset v).passSchedule S s w =
      (D.passSchedule S s w).map (shiftPlacement S v) := by
  set_option backward.isDefEq.respectTransparency false in
    induction w generalizing s with
    | nil => rfl
    | cons b w ih =>
        rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons,
            Tile.Construction.Passes.Driver.Driver.passSchedule_cons, List.map_append]
        have htail := ih (D.step s b)
        change (D.offset v).stationSchedule S s b w.length ++
            (D.offset v).passSchedule S (D.step s b) w = _
        rw [htail]
        congr 1
        simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
            Tile.Construction.Passes.Driver.Driver.offset_placed, List.map_map]
        rfl

end Tile.Construction.Probe.RowTransport



end

-- source: Tile.Construction.Probe.RowProducers
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowProducers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowTransport

/-- A listed placement contributes its position to the driver's exact write
set. Keeping the driver abstract avoids unfolding concrete probe templates. -/
theorem placement_mem_passCells (D : Driver 3 Label) (S : System 3 Label)
    (s : D.State) (b : Bool) (w : List Bool) (pl : S.Placement)
    (hpl : pl ∈ D.passSchedule S s (b :: w)) :
    pl.position ∈ D.passCells S s b w := by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨pl, hpl, rfl⟩)

/-- The probe effect exposes precisely its offset driver's write set. This
projection identity does not inspect any concrete station template. -/
theorem probeEffect_mustWrite_eq (S : System 3 Label) (n m : ℕ)
    (ds : List Bool) (k : ℕ) :
    (probeEffect S n m ds k).mustWrite =
      ((probeDriver (rowParity k)).offset (rowOffset n m ds k)).passCells
        S pInitial true (probeTail ds k) := by
  simp only [probeEffect, rowDriver]

end Tile.Construction.Probe.RowProducers



end

-- source: Tile.Construction.Probe.RowHistorySeparation
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowHistorySeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain Tile.Construction.Probe.Probe

open Tile.Construction.Probe.Reset Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowTransport Tile.Construction.Probe.RowReset

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation

open Tile.Construction.Probe.GuideProducer (pgeoOf_lt)

/-- An absolute probe placement is one of eight geometry classes at a
station column between the first station and the final station. -/
theorem probe_schedule_cell (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (pl : S.Placement)
    (hpl : pl ∈ (rowDriver n m ds i).passSchedule S pInitial (true :: probeTail ds i)) :
    ∃ j : ℕ, j ≤ (probeTail ds i).length ∧ ∃ g : Fin 8, ∃ c ∈ pgCells g,
      pl.position = Position.translate (rowOffset n m ds i) (cp (-(j : ℤ)) c) := by
  change pl ∈ ((probeDriver (rowParity i)).offset (rowOffset n m ds i)).passSchedule
    S pInitial (true :: probeTail ds i) at hpl
  set_option backward.isDefEq.respectTransparency false in
    rw [offset_passSchedule] at hpl
  obtain ⟨pl₀, hpl₀, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨j, hj, g, c, hc, heq⟩ :=
    probe_placement S (rowParity i) pInitial (true :: probeTail ds i) pl₀ hpl₀
  refine ⟨j, by simpa only [List.length_cons, Nat.lt_succ_iff] using hj, g, c, hc, ?_⟩
  simpa only [shiftPlacement, heq]

/-- Read a probe effect cell back into its actual station geometry. -/
theorem probe_effect_cell (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (q : Position 3) (hq : q ∈ (probeEffect S n m ds i).mayWrite) :
    ∃ j : ℕ, j ≤ (probeTail ds i).length ∧ ∃ g : Fin 8, ∃ c ∈ pgCells g,
      q = Position.translate (rowOffset n m ds i) (cp (-(j : ℤ)) c) := by
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact probe_schedule_cell S n m ds i pl hpl

/-- Every reset placement belongs to one of its four write classes, with
the column restrictions derived from `resetSchedule`, not assumed. -/
theorem reset_schedule_cell (S : System 3 Label) (p : Parity) (r : ℕ)
    (pl : S.Placement) (hpl : pl ∈ resetSchedule S p r) :
    ∃ k : Fin 4, ∃ a : ℤ, ∃ c ∈ resetClassCells p k,
      resetColumn r k a ∧ pl.position = cp a c := by
  rcases List.mem_append.mp hpl with hpl | hpl
  · rcases List.mem_append.mp hpl with hpl | hpl
    · obtain ⟨e, he, hpos⟩ := tail_placement S p pl hpl
      exact ⟨0, 0, Entry.cell e, mem_cells_map he, by simp [resetColumn], hpos⟩
    · obtain ⟨j, e, he, hpos⟩ := col_placement S p r pl hpl
      rcases he with ⟨hj, he⟩ | ⟨hj, he⟩
      · refine ⟨1, (j : ℤ) - r, Entry.cell e, mem_cells_map he, ?_, hpos⟩
        subst j
        simp [resetColumn]
      · refine ⟨2, (j : ℤ) - r, Entry.cell e, mem_cells_map he, ?_, hpos⟩
        norm_num [resetColumn] <;> omega
  · obtain ⟨e, he, hpos⟩ := head_placement S p r pl hpl
    exact ⟨3, -(r : ℤ), Entry.cell e, mem_cells_map he, by simp [resetColumn], hpos⟩

/-- Read a translated reset effect cell back into its actual write class. -/
theorem reset_effect_cell (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ)
    (q : Position 3) (hq : q ∈ (resetEffectAt S v p r).mayWrite) :
    ∃ k : Fin 4, ∃ a : ℤ, ∃ c ∈ resetClassCells p k,
      resetColumn r k a ∧ q = Position.translate v (cp a c) := by
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  obtain ⟨pl₀, hpl₀, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨k, a, c, hc, ha, heq⟩ := reset_schedule_cell S p r pl₀ hpl₀
  exact ⟨k, a, c, hc, ha, congrArg (Position.translate v) heq⟩

/-- Required reset vacancies are its four schedule classes and the fifth
class containing the unplaced exit.  The exit remains at the first column. -/
theorem reset_need_cell (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ)
    (q : Position 3) (hq : q ∈ (resetNeedAt S v p r).vacant) :
    ∃ k : Fin 5, ∃ a : ℤ, ∃ c ∈ resetClassCells p k,
      resetColumn r k a ∧ q = Position.translate v (cp a c) := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨k, a, c, hc, ha, heq⟩ := reset_effect_cell S v p r q hq
    exact ⟨⟨k.val, by omega⟩, a, c, hc, ha, heq⟩
  · have heq := Finset.mem_singleton.mp hq
    exact ⟨4, -(r : ℤ), (nextLu p).cell, List.mem_singleton_self _,
      by simp [resetColumn], heq⟩

/-- The source station interval and the actual reset class imply precisely
the offset condition consumed by the finite probe/reset certificate. -/
theorem probe_reset_columns {r j k : ℕ} {b : ℤ} (hj : j ≤ r)
    (hb : resetColumn r k b) : probeResetColumns k (b - -(j : ℤ)) = true := by
  unfold probeResetColumns
  split_ifs with h0 h34
  · have := hb.2.2.1 (Or.inl h0)
    simp only [decide_eq_true_eq]
    omega
  · have := hb.2.2.2.2 h34
    simp only [decide_eq_true_eq]
    omega
  · rfl

/-- The existing same-row probe/reset certificates apply to each actual
reset class; the head certificate includes the reset exit. -/
theorem probe_same_reset_cell_ne (p : Parity) (r : ℕ) (g : Fin 8) (j : ℕ)
    (hj : j ≤ r) (c : Cell) (hc : c ∈ pgCells g) (k : Fin 5) (b : ℤ)
    (d : Cell) (hd : d ∈ resetClassCells p k) (hb : resetColumn r k b) :
    cp (-(j : ℤ)) c ≠ cp b d := by
  have hcol := probe_reset_columns hj hb
  fin_cases k
  · apply sepX_sound (probe_sep_tail p g) hc hd
    simpa [probeResetColumns] using hcol
  · exact sepX_sound (probe_sep_col p true g) hc hd rfl
  · exact sepX_sound (probe_sep_col p false g) hc hd rfl
  · have hd' : d ∈ headCells p := by
      change d ∈ (resetHead p ++ [nextLu p]).map Entry.cell
      rw [List.map_append, List.mem_append]
      exact Or.inl hd
    apply sepX_sound (probe_sep_head p g) hc hd'
    simpa [probeResetColumns] using hcol
  · have hd' : d ∈ headCells p := by
      change d ∈ (resetHead p ++ [nextLu p]).map Entry.cell
      rw [List.map_append, List.mem_append]
      exact Or.inr hd
    apply sepX_sound (probe_sep_head p g) hc hd'
    simpa [probeResetColumns] using hcol

/-- A probe's writes miss the required vacancies of the reset in its own
generation.  The proof uses the exact reset schedule and exit. -/
theorem probe_same_reset_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ) :
    Disjoint (probeEffect S n m ds i).mayWrite
      (resetNeedAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).vacant := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  obtain ⟨j, hj, g, c, hc, hp⟩ := probe_effect_cell S n m ds i q hp
  obtain ⟨k, b, d, hd, hb, hq⟩ := reset_need_cell S _ _ _ q hq
  exact probe_same_reset_cell_ne (rowParity i) _ g j hj c hc k b d hd hb
    (Position.translate_injective (rowOffset n m ds i) (hp.symm.trans hq))

end Tile.Construction.Probe.RowHistorySeparation



end

-- source: Tile.Construction.Reset.Nodup
section

set_option autoImplicit false

namespace Tile.Construction.Reset.Nodup

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

/-- Position distinctness needs only local template distinctness and geometric
separation; route and inventory certificates play no part. -/
theorem pass_positions_nodup_of_geometry
    {d : ℕ} {A : Type} [DecidableEq A]
    (S : System d A) (G : Driver d A)
    (hlocal : ∀ s b, ((G.template s b).map Prod.fst).Nodup)
    (hseparated : ∀ j, 1 ≤ j → ∀ s b s' b',
      ∀ q ∈ G.template s b, ∀ q' ∈ G.template s' b',
      Position.translate (G.origin j) q.1 ≠ q'.1) :
    ∀ s w, ((G.passSchedule S s w).map (fun pl => pl.position)).Nodup := by
  intro s w
  induction w generalizing s with
  | nil =>
      simp [Tile.Construction.Passes.Driver.Driver.passSchedule]
  | cons b w ih =>
      change ((G.stationSchedule S s b w.length ++
        G.passSchedule S (G.step s b) w).map
          (fun pl => pl.position)).Nodup
      rw [List.map_append, List.nodup_append]
      refine ⟨?_, ih (G.step s b), ?_⟩
      · have hloc := hlocal s b
        have ht := hloc.map (Position.translate_injective (G.origin w.length))
        simpa only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
            Tile.Construction.Passes.Driver.Driver.placed,
          List.map_map, Function.comp_def,
          Move.toPlacement_position, translateMove] using ht
      · intro x hx y hy he
        have hleft :
            ∃ u ∈ G.template s b,
              x = Position.translate (G.origin w.length) u.1 := by
          simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
              Tile.Construction.Passes.Driver.Driver.placed,
            List.map_map] at hx
          obtain ⟨u, hu, hx⟩ := List.mem_map.mp hx
          exact ⟨u, hu, by
            simpa only [Function.comp_def,
              Move.toPlacement_position, translateMove] using hx.symm⟩
        obtain ⟨pl, hpl, hpy⟩ := List.mem_map.mp hy
        obtain ⟨t, ht, u', hu', hplu⟩ :=
          (G.mem_passSchedule S (G.step s b) w pl).mp hpl
        have hright : y = Position.translate (G.origin t.2.2.length) u'.1 := by
          calc
            y = pl.position := hpy.symm
            _ = Position.translate (G.origin t.2.2.length) u'.1 := by
              rw [hplu]
              rfl
        obtain ⟨u, hu, hleft'⟩ := hleft
        have hlen := G.stations_length_lt (G.step s b) w t ht
        have hj : 1 ≤ w.length - t.2.2.length := by omega
        have hsum :
            t.2.2.length + (w.length - t.2.2.length) = w.length := by omega
        have hpos :
            Position.translate (G.origin (w.length - t.2.2.length)) u.1 =
              u'.1 := by
          apply Position.translate_injective (G.origin t.2.2.length)
          calc
            Position.translate (G.origin t.2.2.length)
                (Position.translate (G.origin (w.length - t.2.2.length)) u.1) =
              Position.translate (G.origin (t.2.2.length +
                (w.length - t.2.2.length))) u.1 :=
                (G.translate_origin_add _ _ _).symm
            _ = Position.translate (G.origin w.length) u.1 := by rw [hsum]
            _ = Position.translate (G.origin t.2.2.length) u'.1 :=
                hleft'.symm.trans (he.trans hright)
        exact (hseparated _ hj s b t.1 t.2.1 u hu u' hu') hpos

/-- All stations of a driver with universal separation write different cells,
without any entry-state satisfiability or run existence. -/
theorem pass_positions_nodup
    {d : ℕ} {A : Type} [DecidableEq A]
    (S : System d A) (G : Driver d A)
    (index : PortIndex d A) (O : G.Obligations S index) :
    ∀ s w, ((G.passSchedule S s w).map (fun pl => pl.position)).Nodup := by
  apply pass_positions_nodup_of_geometry S G
  · intro s b
    have h := O.nodup s b false (by intro hf; cases hf)
    exact (List.nodup_append.mp
      (show ((G.template s b).map Prod.fst ++
        ([G.exit s b false].map Prod.fst)).Nodup by
          simpa only [List.map_append] using h)).1
  · exact O.separated

/-- Translation preserves source-geometric PROBE position distinctness. -/
theorem probe_positions_nodup_offset (S : System 3 Label) (p : Parity)
    (v : Position 3) (s : PState) (w : List Bool) :
    ((((Tile.Construction.Probe.Probe.probeDriver p).offset v).passSchedule S s w).map
      (fun pl => pl.position)).Nodup := by
  set_option backward.isDefEq.respectTransparency false in
    rw [Tile.Construction.Probe.RowTransport.offset_passSchedule]
  have h := pass_positions_nodup_of_geometry S (Tile.Construction.Probe.Probe.probeDriver p)
    (Tile.Construction.Probe.Probe.probe_template_nodup p)
        (Tile.Construction.Probe.Probe.probeExtent p).separated s w
  have ht := h.map (Position.translate_injective v)
  simpa only [List.map_map, Tile.Construction.Probe.RowTransport.shiftPlacement, Function.comp_def]
      using ht

/-- A generic list-level adapter used for both reset-internal and
stage-to-stage composition. -/
theorem positions_nodup_append {A : Type} [DecidableEq A]
    (S : System 3 A) (a b : List S.Placement)
    (ha : (a.map (fun z => z.position)).Nodup)
    (hb : (b.map (fun z => z.position)).Nodup)
    (hab : ∀ x ∈ a, ∀ y ∈ b, x.position ≠ y.position) :
    ((a ++ b).map (fun z => z.position)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨ha, hb, ?_⟩
  intro x hx y hy he
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hx
  obtain ⟨q, hq, hqy⟩ := List.mem_map.mp hy
  exact hab p hp q hq (hpx.trans (he.trans hqy.symm))

/-- Tail has distinct positions by the literal tail_nodup checker. -/
theorem tail_positions_nodup (S : System 3 Label) (p : Parity) :
    (((tailMoves p).map (Move.toPlacement S)).map
      (fun z => z.position)).Nodup := by
  have ht : ((tailMoves p ++ [dec (colHead p true)]).map Prod.fst).Nodup := by
    have h := nodup_mv _ (tail_nodup p)
    simpa only [tailMoves, mv, List.map_append, List.map_cons,
      List.map_nil] using h
  have hh : ((tailMoves p).map Prod.fst).Nodup := by
    exact (List.nodup_append.mp (by
      simpa only [List.map_append] using ht)).1
  simpa only [List.map_map, Function.comp_def,
    Move.toPlacement_position] using hh

/-- Whole column-pass positions distinct for all reset lengths and parities. -/
theorem columns_positions_nodup (S : System 3 Label)
    (hphysics : S.glue = physics labelCount)
    (p : Parity) (n : ℕ) :
    (((resetDriver p n).passSchedule S true (resetWord n)).map
      (fun z => z.position)).Nodup :=
  pass_positions_nodup S (resetDriver p n) _
    (reset_obligations S hphysics p n) true (resetWord n)

/-- The final head path has pairwise distinct positions. -/
theorem head_positions_nodup (S : System 3 Label) (p : Parity) (n : ℕ) :
    (((headMoves p n).map (Move.toPlacement S)).map
      (fun z => z.position)).Nodup := by
  have hh : ((headMoves p n ++ [resetExit p n]).map Prod.fst).Nodup := by
    have h := nodup_mv_atL (col (-(n : ℤ)))
      (resetHead p ++ [nextLu p]) (head_nodup p)
    simpa only [headMoves, resetExit, mv, atL,
      List.map_append, List.map_cons, List.map_nil] using h
  have hn : ((headMoves p n).map Prod.fst).Nodup := by
    exact (List.nodup_append.mp (by
      simpa only [List.map_append] using hh)).1
  simpa only [List.map_map, Function.comp_def,
    Move.toPlacement_position] using hn

/-- Tail positions differ from all column positions; the true head column
is included. This is the checked sep_tail_col, not a run claim. -/
theorem tail_columns_ne (S : System 3 Label) (p : Parity) (n : ℕ)
    (x y : S.Placement)
    (hx : x ∈ (tailMoves p).map (Move.toPlacement S))
    (hy : y ∈ (resetDriver p n).passSchedule S true (resetWord n)) :
    x.position ≠ y.position := by
  obtain ⟨k, e, hke, hpos⟩ := col_placement S p n y hy
  have hk : k ≤ n := by
    rcases hke with ⟨rfl, _⟩ | ⟨hk, _⟩ <;> omega
  obtain ⟨s, hs⟩ : ∃ s : Bool, e ∈ colT p s := by
    rcases hke with ⟨_, he⟩ | ⟨_, he⟩
    · exact ⟨true, he⟩
    · exact ⟨false, he⟩
  have hbad : (decide (((k : ℤ) - n) - 0 ≤ 0)) = true := by
    simp only [decide_eq_true_eq]
    omega
  have hmiss := tail_miss S p ((colT p s).map Entry.cell)
    (fun d => decide (d ≤ 0)) (sep_tail_col p s)
    (Entry.cell e) (mem_cells_map hs) ((k : ℤ) - n) hbad x hx
  intro he
  exact hmiss (hpos.symm.trans he.symm)

/-- The tail differs from the head route, including length zero. -/
theorem tail_head_ne (S : System 3 Label) (p : Parity) (n : ℕ)
    (x y : S.Placement)
    (hx : x ∈ (tailMoves p).map (Move.toPlacement S))
    (hy : y ∈ (headMoves p n).map (Move.toPlacement S)) :
    x.position ≠ y.position := by
  obtain ⟨e, he, hpos⟩ := head_placement S p n y hy
  have hec : (Entry.cell e) ∈ headCells p := by
    exact List.mem_map_of_mem (List.mem_append_left _ he)
  have hbad : (decide ((-(n : ℤ)) - 0 ≤ 0)) = true := by
    simp only [decide_eq_true_eq]
    omega
  have hmiss := tail_miss S p (headCells p)
    (fun d => decide (d ≤ 0)) (sep_tail_head p)
    (Entry.cell e) hec (-(n : ℤ)) hbad x hx
  intro heq
  exact hmiss (hpos.symm.trans heq.symm)

/-- Every column write differs from every head-path write. -/
theorem columns_head_ne (S : System 3 Label) (p : Parity) (n : ℕ)
    (x y : S.Placement)
    (hx : x ∈ (resetDriver p n).passSchedule S true (resetWord n))
    (hy : y ∈ (headMoves p n).map (Move.toPlacement S)) :
    x.position ≠ y.position := by
  obtain ⟨e, he, hpos⟩ := head_placement S p n y hy
  have hec : (Entry.cell e) ∈ headCells p := by
    exact List.mem_map_of_mem (List.mem_append_left _ he)
  have hbad : ∀ k : ℕ, k ≤ n →
      (decide ((-(n : ℤ)) - ((k : ℤ) - n) ≤ 0)) = true := by
    intro k _
    simp only [decide_eq_true_eq]
    omega
  have hmiss := col_miss S p n (headCells p)
    (fun d => decide (d ≤ 0))
    (fun s => sep_col_head p s) (Entry.cell e) hec
    (-(n : ℤ)) hbad x hx
  intro heq
  exact hmiss (hpos.symm.trans heq.symm)

/-- No duplicate physical cell in the three-part reset schedule. -/
theorem resetSchedule_positions_nodup (S : System 3 Label)
    (hphysics : S.glue = physics labelCount) (p : Parity) (n : ℕ) :
    ((resetSchedule S p n).map (fun z => z.position)).Nodup := by
  have hc := columns_positions_nodup S hphysics p n
  have hh := head_positions_nodup S p n
  have hch := positions_nodup_append S
    ((resetDriver p n).passSchedule S true (resetWord n))
    ((headMoves p n).map (Move.toPlacement S))
    hc hh (fun x hx y hy => columns_head_ne S p n x y hx hy)
  have ht := tail_positions_nodup S p
  have hresult := positions_nodup_append S
    ((tailMoves p).map (Move.toPlacement S))
    ((resetDriver p n).passSchedule S true (resetWord n) ++
      (headMoves p n).map (Move.toPlacement S))
    ht hch (by
      intro x hx y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact tail_columns_ne S p n x y hx hy
      · exact tail_head_ne S p n x y hx hy)
  simpa only [resetSchedule, List.append_assoc] using hresult

/-- The real row-offset reset inherits uniqueness by injective translation. -/
theorem resetScheduleAt_positions_nodup (S : System 3 Label)
    (hphysics : S.glue = physics labelCount)
    (v : Position 3) (p : Parity) (n : ℕ) :
    ((Tile.Construction.Probe.RowLedger.resetScheduleAt S v p n).map
      (fun z => z.position)).Nodup := by
  have h := resetSchedule_positions_nodup S hphysics p n
  have h' := h.map (Position.translate_injective v)
  simpa only [Tile.Construction.Probe.RowLedger.resetScheduleAt, List.map_map,
    Function.comp_def] using h'

end Tile.Construction.Reset.Nodup



end

-- source: Tile.Construction.Passes.Lift.WholeSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.WholeSchedule

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Chain.ProbeCut (chainEffect)

open Tile.Construction.Prefix.Q6serGen (pInitial)

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.RowsRegionalComplete

open Tile.Construction.Probe.RowHistorySeparation

open Tile.Construction.Reset.Nodup

/-- Transport only the word argument through the fixed membership predicate. -/
theorem probe_mem_cons (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (i : ℕ) (pl : S.Placement)
    (hp : pl ∈ (rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i))) :
    pl ∈ (rowDriver C M ds i).passSchedule S pInitial
      (true :: probeTail ds i) := by
  exact Eq.mp
    (congrArg
      (fun word : List Bool =>
        pl ∈ (rowDriver C M ds i).passSchedule S pInitial word)
      (probeWord_eq_cons_tail ds i))
    hp

/-- Every reset placement is in the same row's declared vacant need. -/
theorem reset_mem_need (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (i : ℕ) (pl : S.Placement)
    (hp : pl ∈ resetScheduleAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length) :
    pl.position ∈ (resetNeedAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length).vacant := by
  exact Finset.mem_union_left _
    (List.mem_toFinset.mpr (List.mem_map_of_mem hp))

/-- In a single round, the PROBE schedule misses its reset vacancies. -/
theorem probe_same_reset_ne (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (i : ℕ) (x y : S.Placement)
    (hx : x ∈ (rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i)))
    (hy : y ∈ resetScheduleAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length) :
    x.position ≠ y.position := by
  have hmust : x.position ∈ (probeEffect S C M ds i).mustWrite :=
    Eq.mpr
      (congrArg
        (fun cells : Finset (Position 3) => x.position ∈ cells)
        (Tile.Construction.Probe.RowProducers.probeEffect_mustWrite_eq S C M ds i))
      (Tile.Construction.Probe.RowProducers.placement_mem_passCells
        (rowDriver C M ds i) S pInitial true (probeTail ds i) x
        (probe_mem_cons S C M ds i x hx))
  have hw : x.position ∈ (probeEffect S C M ds i).mayWrite :=
    (probeEffect S C M ds i).must_subset hmust
  have hv := reset_mem_need S C M ds i y hy
  have hd := probe_same_reset_disjoint S C M ds i
  intro he
  apply (Finset.disjoint_left.mp hd) hw
  rwa [he]

/-- A complete row, PROBE pass + actual translated reset, is position-Nodup
    for every payload word; only source table and coordinate certificates. -/
theorem round_positions_nodup_proof (S : System 3 Label)
    (hphysics : S.glue = Tile.Checker.TreeStock.physics labelCount)
    (C M : ℕ) (ds : List Bool) (i : ℕ) :
    ((roundSchedule S C M ds i).map (fun p => p.position)).Nodup := by
  have hprobe : (((rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i))).map (fun p => p.position)).Nodup :=
    probe_positions_nodup_offset S (rowParity i) (rowOffset C M ds i) _ _
  have hreset := resetScheduleAt_positions_nodup S hphysics
    (rowOffset C M ds i) (rowParity i) (probeTail ds i).length
  exact positions_nodup_append S _ _ hprobe hreset
    (fun x hx y hy => probe_same_reset_ne S C M ds i x y hx hy)

end Tile.Construction.Passes.Lift.WholeSchedule



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.WholeSchedule in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.Q6serGen in
open Tile.Construction.Passes.Driver in
open Tile.Construction.Chain.Chain in
open Tile.Construction.Chain.ProbeCut (chainEffect) in
open Tile.Construction.Prefix.Q6serGen (pInitial) in
open Tile.Construction.Probe.Word in
open Tile.Construction.Probe.RowFrame in
open Tile.Construction.Probe.RowLedger in
open Tile.Construction.Probe.RowsAllCuts in
open Tile.Construction.Probe.RowsRegionalComplete in
theorem solution :
    ∀ (S : System 3 Label)
    (hphysics : S.glue = Tile.Checker.TreeStock.physics labelCount)
    (C M : ℕ) (ds : List Bool) (i : ℕ),
    ((roundSchedule S C M ds i).map (fun p => p.position)).Nodup :=
  @Tile.Construction.Passes.Lift.WholeSchedule.round_positions_nodup_proof
end
