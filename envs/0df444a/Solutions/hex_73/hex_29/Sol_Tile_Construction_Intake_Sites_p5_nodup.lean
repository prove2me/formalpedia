-- Prove2me | solution 1 for Tile.Construction.Intake.Sites.p5_nodup
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:56:57.956568+00:00
-- url     : https://prove2.me/submissions/5e6a6239-9e8c-4f95-8022-990ce52671e3

import Definitions.hex_fb.hex_01.Def_Tile_Construction_Probe_LedgerChainSeparation
import Definitions.hex_ae.hex_d1.Def_Tile_Construction_Probe_RowChainData
import Definitions.hex_a9.hex_cb.Def_Tile_Construction_Probe_ResetClassBoxes
import Definitions.hex_9c.hex_1f.Def_Tile_Construction_Prefix_ReaderProbeLedgerSeparation
import Definitions.hex_28.hex_b7.Def_Tile_Construction_Probe_RowHistorySeparation
import Definitions.hex_36.hex_41.Def_Tile_Construction_Intake_Sites
import Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
import Definitions.hex_4f.hex_81.Def_Tile_Construction_Probe_RowChain
import Definitions.hex_ce.hex_26.Def_Tile_Construction_Native_ProbeTailLawU
import Theorems.hex_84.hex_64.Thm_Tile_Construction_Probe_TailSchedule_completeScheduleS_positions
import Theorems.hex_b5.hex_2a.Thm_Tile_Construction_Passes_Lift_WholeSchedule_round_positions_nodup
import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp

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

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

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

theorem covers_single (e : Pt) : Covers [e] [(e, e)] := by
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  exact ⟨(e, e), List.mem_singleton_self _, inBox_self e⟩

theorem notMem_of_covers {L : List Pt} {bs : List (Pt × Pt)} (hc : Covers L bs) {e : Pt}
    (h : PointOff e bs) : e ∉ L := by
  intro he
  obtain ⟨bx, hbx, hin⟩ := hc e he
  exact h bx hbx hin

/-- **A polyline has no repeated cell** if its segment boxes are pairwise apart and its first
corner lies in none of them. -/
theorem nodup_polyline {a : Pt} {rest : List Pt} (h : (segPairs a rest).Pairwise SegmentApart)
    (ha : PointOff a ((segPairs a rest).map (fun ab => (firstStep ab.1 ab.2, ab.2)))) :
    (polyline (a :: rest)).Nodup := by
  simp only [polyline]
  refine List.nodup_cons.mpr ⟨notMem_of_covers (covers_polyFrom a rest) ha, ?_⟩
  rw [polyFrom_eq_flatMap]
  exact pairSegments_nodup _ h

theorem inBox_joinBox_left {a b : Pt × Pt} {q : Pt} (h : InBox a.1 a.2 q) :
    InBox (joinBox a b).1 (joinBox a b).2 q := by
  unfold InBox at h ⊢
  simp only [joinBox]
  omega

theorem inBox_joinBox_right {a b : Pt × Pt} {q : Pt} (h : InBox b.1 b.2 q) :
    InBox (joinBox a b).1 (joinBox a b).2 q := by
  unfold InBox at h ⊢
  simp only [joinBox]
  omega

theorem inBox_hull : ∀ (bs : List (Pt × Pt)) (b : Pt × Pt), b ∈ bs → ∀ q : Pt,
    InBox b.1 b.2 q → InBox (hull bs).1 (hull bs).2 q
  | [], _, hb, _, _ => by simp at hb
  | [c], b, hb, q, h => by
    rw [List.mem_singleton] at hb
    rw [hb] at h
    exact h
  | c :: d :: rest, b, hb, q, h => by
    rcases List.mem_cons.mp hb with hb | hb
    · rw [hb] at h
      exact inBox_joinBox_left h
    · exact inBox_joinBox_right (inBox_hull (d :: rest) b hb q h)

theorem inBox_shift {b : Pt × Pt} {q : Pt} (vx vy vz : Int) (h : InBox b.1 b.2 q) :
    InBox (shiftBox vx vy vz b).1 (shiftBox vx vy vz b).2 (shiftPt vx vy vz q) := by
  unfold InBox at h ⊢
  simp only [shiftBox, shiftPt]
  omega

theorem false_of_apart {s t : Pt × Pt} {q : Pt} (h : BoxesApart s.1 s.2 t.1 t.2)
    (h1 : InBox s.1 s.2 q) (h2 : InBox t.1 t.2 q) : False := by
  unfold BoxesApart at h
  unfold InBox at h1 h2
  omega

/-- **No shifted hit from clipped boxes.** -/
theorem apart_of_clip {A B : List Pt} {S T : List (Pt × Pt)} (hA : Covers A S)
    (hB : Covers B T) {vx vy vz : Int} (h : ClipApart S T vx vy vz) :
    ∀ c ∈ A, ∀ c' ∈ B,
      ¬(c.1 = c'.1 + vx ∧ c.2.1 = c'.2.1 + vy ∧ c.2.2 = c'.2.2 + vz) := by
  intro c hc c' hc' heq
  obtain ⟨s, hs, h1⟩ := hA c hc
  obtain ⟨t, ht, h2⟩ := hB c' hc'
  obtain ⟨e1, e2, e3⟩ := heq
  have hcq : shiftPt vx vy vz c' = c :=
    Prod.ext (by simp only [shiftPt]; omega)
      (Prod.ext (by simp only [shiftPt]; omega) (by simp only [shiftPt]; omega))
  have h2' : InBox (shiftBox vx vy vz t).1 (shiftBox vx vy vz t).2 c :=
    hcq ▸ inBox_shift vx vy vz h2
  have hT : InBox (shiftBox vx vy vz (hull T)).1 (shiftBox vx vy vz (hull T)).2 c :=
    hcq ▸ inBox_shift vx vy vz (inBox_hull T t ht c' h2)
  have hS : InBox (hull S).1 (hull S).2 c := inBox_hull S s hs c h1
  by_cases hsa : BoxesApart s.1 s.2 (shiftBox vx vy vz (hull T)).1 (shiftBox vx vy vz (hull T)).2
  · exact false_of_apart hsa h1 hT
  by_cases hta : BoxesApart (shiftBox vx vy vz t).1 (shiftBox vx vy vz t).2 (hull S).1 (hull S).2
  · exact false_of_apart hta h2' hS
  have hs' : s ∈ meets (shiftBox vx vy vz (hull T)) S := by
    simp [meets, hs, hsa]
  have ht' : shiftBox vx vy vz t ∈ meets (hull S) (T.map (shiftBox vx vy vz)) := by
    simp only [meets, List.mem_filter, List.mem_map]
    exact ⟨⟨t, ht, rfl⟩, by simp [hta]⟩
  exact false_of_apart (h s hs' _ ht') h1 h2'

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

-- source: Tile.Construction.Probe.Word
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

theorem prun_append (s : PState) (u v : List Bool) :
    prun s (u ++ v) = ((prun s u).1 ++ (prun (prun s u).2 v).1, (prun (prun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, prun, ih]

theorem digit_step : ∀ c seen v : Bool, (c = true ∨ seen = true) →
    prun (pP c seen) (bitSym v) = (bitSym (xor v c), pP (c && !v) true) := by
  decide +kernel

theorem head_step :
    prun pInitial ([true] ++ sepSym false) = ([true] ++ sepSym false, pP true false) := by
  decide +kernel

theorem close_step : ∀ c : Bool,
    prun (pP c true) (sepSym false ++ endSym) = (sepSym false ++ endSym, pDone c) := by
  decide +kernel

theorem digits_run : ∀ (ds : List Bool) (c seen : Bool), (c = true ∨ seen = true) →
    prun (pP c seen) (ds.flatMap bitSym) =
      ((decr c ds).1.flatMap bitSym, pP (decr c ds).2 (seen || !ds.isEmpty)) := by
  intro ds
  induction ds with
  | nil => intro c seen _; simp [prun, decr]
  | cons v ds ih =>
      intro c seen h
      rw [List.flatMap_cons, prun_append, digit_step c seen v h]
      simp only
      rw [ih (c && !v) true (Or.inr rfl)]
      simp [decr]

/-- **One PROBE6 pass on the word layer.**  On the probe word with a nonempty
value field `ds`, the driver writes the probe word of the decremented field and
ends in `pDone` of the final borrow. -/
theorem probe_pass_word (ds : List Bool) (hds : ds ≠ []) :
    prun pInitial (probeWord ds) = (probeWord (decr true ds).1, pDone (decr true ds).2) := by
  have hw : probeWord ds =
      ([true] ++ sepSym false) ++ (ds.flatMap bitSym ++ (sepSym false ++ endSym)) := by
    simp [probeWord]
  have hw' : probeWord (decr true ds).1 =
      ([true] ++ sepSym false) ++ ((decr true ds).1.flatMap bitSym ++
          (sepSym false ++ endSym)) := by
    simp [probeWord]
  rw [hw, hw', prun_append, head_step]
  simp only
  rw [prun_append, digits_run ds true false (Or.inl rfl)]
  simp only
  have hne : (false || !ds.isEmpty) = true := by
    cases ds with
    | nil => exact absurd rfl hds
    | cons _ _ => rfl
  rw [hne, close_step]

theorem decr_length : ∀ (c : Bool) (ds : List Bool), (decr c ds).1.length = ds.length := by
  intro c ds
  induction ds generalizing c with
  | nil => rfl
  | cons v ds ih => simp [decr, ih]

theorem rowWord_length (ds : List Bool) : ∀ k, (rowWord ds k).length = ds.length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [rowWord, decr_length, ih]

end Tile.Construction.Probe.Word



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

theorem lastStation_cons (s : D.State) (b b' : Bool) (w : List Bool) :
    D.lastStation s b (b' :: w) = D.lastStation (D.step s b) b' w := rfl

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

-- source: Tile.Construction.Passes.Declared
section

set_option autoImplicit false

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace Tile.Construction.Passes.Declared

theorem mem_listUnion {α β : Type*} [DecidableEq β] {l : List α} {f : α → Finset β}
    {x : β} : x ∈ listUnion l f ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [listUnion]
  | cons a l ih =>
      change x ∈ f a ∪ listUnion l f ↔ _
      rw [Finset.mem_union, ih]
      simp

end Tile.Construction.Passes.Declared

open Tile.Construction.Passes.Declared

namespace Tile.Construction.Passes.Driver.Driver

variable {d : ℕ} {Label : Type*} [DecidableEq Label] (D : Driver d Label)

end Tile.Construction.Passes.Driver.Driver

namespace Tile.Construction.Passes.Choice

variable {d : ℕ} {Label : Type} [DecidableEq Label]

section DeclRunPass

variable {S : System d Label}

end DeclRunPass

end Tile.Construction.Passes.Choice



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

-- source: Tile.Construction.Chain.Data
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline covers_single InReg region_of_covers ClipApart apart_of_clip nodup_polyline)

/-- **The cells of every template are the polyline through its turning points.** -/
theorem cellsK_poly (k : CKind) : cellsK k = polyline (chainTurns k) := by
  cases k <;> decide +kernel

theorem cellsK_covers (k : CKind) : Covers (cellsK k) (pieceBoxes (chainTurns k)) := by
  rw [cellsK_poly]
  exact covers_polyline _

/-- Every template cell has `x ∈ [-35, 33]`, read off the corners. -/
theorem cellsK_x (k : CKind) : ∀ c ∈ cellsK k, -35 ≤ c.1 ∧ c.1 ≤ 33 := by
  intro c hc
  have h := region_of_covers (cellsK_covers k) (x0 := -35) (x1 := 33) (y0 := -1000)
    (y1 := 1000) (z0 := -1000) (z1 := 1000) (by cases k <;> decide +kernel) c hc
  unfold InReg at h
  omega

/-- **`sepX` from segment boxes**: if the boxes of `L1` are apart from the boxes of `L2` moved by
`32 d` for every bad near offset `d`, no cell of `L1` meets a cell of `L2` at a bad offset. -/
theorem sepX_of_clip {bad : ℤ → Bool} {L1 L2 : List Cell} {S T : List (Cell × Cell)}
    (h1 : Covers L1 S) (h2 : Covers L2 T)
    (hx1 : ∀ p ∈ L1, -35 ≤ p.1 ∧ p.1 ≤ 33) (hx2 : ∀ q ∈ L2, -35 ≤ q.1 ∧ q.1 ≤ 33)
    (hd : ∀ d ∈ nearD, bad d = true → ClipApart S T (32 * d) 0 0) :
    sepX bad L1 L2 = true := by
  unfold sepX
  refine List.all_eq_true.mpr fun p hp => List.all_eq_true.mpr fun q hq => ?_
  show (!(decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) && decide ((p.1 - q.1) % 32 = 0) &&
    bad ((p.1 - q.1) / 32))) = true
  cases h : (decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
      decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32))
  · rfl
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hy, hz⟩, hm⟩, hb⟩ := h
    obtain ⟨hp1, hp2⟩ := hx1 p hp
    obtain ⟨hq1, hq2⟩ := hx2 q hq
    have hpd : p.1 = q.1 + 32 * ((p.1 - q.1) / 32) := by omega
    have hdm : (p.1 - q.1) / 32 ∈ nearD := by
      have hlo : -2 ≤ (p.1 - q.1) / 32 := by omega
      have hhi : (p.1 - q.1) / 32 ≤ 2 := by omega
      have : (p.1 - q.1) / 32 = -2 ∨ (p.1 - q.1) / 32 = -1 ∨ (p.1 - q.1) / 32 = 0 ∨
          (p.1 - q.1) / 32 = 1 ∨ (p.1 - q.1) / 32 = 2 := by omega
      rcases this with e | e | e | e | e <;> rw [e] <;> decide
    exact apart_of_clip h1 h2 (hd _ hdm hb) p hp q hq ⟨hpd, by omega, by omega⟩

theorem chk_nodup (k : CKind) : (cellsK k).Nodup := by
  rw [cellsK_poly]
  cases k
  all_goals exact nodup_polyline (by decide +kernel) (by decide +kernel)

theorem chk_sep (k k' : CKind) : sepX (badT k k') (cellsK k) (cellsK k') = true :=
  sepX_of_clip (cellsK_covers k) (cellsK_covers k') (cellsK_x k) (cellsK_x k')
    (by cases k <;> cases k' <;> decide +kernel)

theorem chk_bsep (b : BKind) (k : CKind) :
    sepX (fun d => !(bclashB b k d)) [bCell b] (cellsK k) = true :=
  sepX_of_clip (covers_single (bCell b)) (cellsK_covers k)
    (by cases b <;> decide +kernel) (cellsK_x k)
    (by cases b <;> cases k <;> decide +kernel)

end Tile.Construction.Chain.Chain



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

/-- A check whose bad offsets are those of `bad1` or of `bad2`. -/
theorem sepX_of_split {bad bad1 bad2 : ℤ → Bool} {L1 L2 : List Cell}
    (hb : ∀ d, bad d = true → bad1 d = true ∨ bad2 d = true)
    (h1 : sepX bad1 L1 L2 = true) (h2 : sepX bad2 L1 L2 = true) : sepX bad L1 L2 = true := by
  rw [sepX_eq_all] at h1 h2 ⊢
  simp only [List.all_eq_true] at h1 h2 ⊢
  intro p hp q hq
  have e1 := h1 p hp q hq
  have e2 := h2 p hp q hq
  cases hc : colClashB bad p q
  · rfl
  · exfalso
    simp only [colClashB, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hy, hz⟩, hx⟩, hbad⟩ := hc
    rcases hb _ hbad with h | h
    · simp [colClashB, hy, hz, hx, h] at e1
    · simp [colClashB, hy, hz, hx, h] at e2

/-- A check with no bad offset. -/
theorem sepX_of_false {bad : ℤ → Bool} {L1 L2 : List Cell} (hb : ∀ d, bad d = false) :
    sepX bad L1 L2 = true := by
  rw [sepX_eq_all]
  simp only [List.all_eq_true]
  intro p _ q _
  simp [colClashB, hb]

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

theorem cp_injective (c : ℤ) : Function.Injective (cp c) :=
  fun _ _ h => addCell_injective _ (cellPos_injective h)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem route_append : ∀ a b : List (CKind × ℤ), route (a ++ b) = route a ++ route b
  | [], _ => rfl
  | x :: a, b => by
      show pm x ++ route (a ++ b) = (pm x ++ route a) ++ route b
      rw [route_append a b, List.append_assoc]

theorem route_full (n m : ℕ) : route (full n m) = walkMoves n m ++ [exitMove n m] := by
  have e : full n m = ((.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
      (mtail n ++ (qtail 2 n ++ wtail n m))) ++ [(.X, (n : ℤ) - m)] := by
    simp [full, List.append_assoc]
  rw [e, route_append]
  rfl

theorem guides_inv : ∀ (k : ℕ) (c : Cell), c ∈ guides k →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ c = addCell (col (j : ℤ)) (bCell .guide)
  | 0, _, h => by simp [guides] at h
  | k + 1, c, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨k + 1, by omega, le_rfl, rfl⟩
      · obtain ⟨j, h1, h2, rfl⟩ := guides_inv k c h
        exact ⟨j, h1, by omega, rfl⟩

theorem marks_inv (top : ℤ) : ∀ (k : ℕ) (c : Cell), c ∈ marks top k →
    ∃ j : ℕ, j < k ∧ c = addCell (col (top - j)) (bCell .mark)
  | 0, _, h => by simp [marks] at h
  | k + 1, c, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨k, by omega, rfl⟩
      · obtain ⟨j, h1, rfl⟩ := marks_inv top k c h
        exact ⟨j, by omega, rfl⟩

theorem blockers_inv {n m : ℕ} {c : Cell} (h : c ∈ blockers n m) :
    ∃ b a, RB n m b a ∧ c = addCell (col a) (bCell b) := by
  simp only [blockers, List.mem_cons, List.mem_append] at h
  rcases h with rfl | rfl | rfl | h | h
  · exact ⟨.qfork, _, rfl, rfl⟩
  · exact ⟨.drp, _, rfl, rfl⟩
  · exact ⟨.bw, _, rfl, rfl⟩
  · obtain ⟨j, h1, h2, rfl⟩ := guides_inv _ _ h
    exact ⟨.guide, _, ⟨by omega, by omega⟩, rfl⟩
  · obtain ⟨j, h1, rfl⟩ := marks_inv _ _ _ h
    exact ⟨.mark, _, ⟨by omega, by omega⟩, rfl⟩

theorem mem_mtail : ∀ (i : ℕ) (x : CKind × ℤ), x ∈ mtail i →
    (x.1 = .M ∧ 0 ≤ x.2 ∧ x.2 ≤ i) ∨ x = (.HE, 1)
  | 0, x, h => by
      simp only [mtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, le_rfl, by simp⟩
      · exact Or.inr rfl
  | i + 1, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨rfl, by dsimp only; omega, le_rfl⟩
      · rcases mem_mtail i x h with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, h2, by omega⟩
        · exact Or.inr h

theorem mem_qtail : ∀ (k : ℕ) (c : ℤ) (x : CKind × ℤ), x ∈ qtail c k →
    (x.1 = .Q ∧ c ≤ x.2 ∧ x.2 ≤ c + k) ∨ x = (.TC, c + k - 1)
  | 0, c, x, h => by
      simp only [qtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, le_rfl, by simp⟩
      · exact Or.inr (by simp)
  | k + 1, c, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨rfl, le_rfl, by dsimp only; omega⟩
      · rcases mem_qtail k (c + 1) x h with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, by omega, by omega⟩
        · exact Or.inr (by rw [h]; congr 1; omega)

theorem mem_wtail : ∀ (k : ℕ) (c : ℤ) (x : CKind × ℤ), x ∈ wtail c k →
    (x.1 = .W ∧ c - k ≤ x.2 ∧ x.2 ≤ c) ∨ x = (.HS, c - k)
  | 0, c, x, h => by
      simp only [wtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, by simp, le_rfl⟩
      · exact Or.inr (by simp)
  | k + 1, c, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨rfl, by dsimp only; omega, le_rfl⟩
      · rcases mem_wtail k (c - 1) x h with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, by omega, by omega⟩
        · exact Or.inr (by rw [h]; congr 1; omega)

theorem nodup_mtail : ∀ i : ℕ, (mtail i).Nodup
  | 0 => by decide
  | i + 1 => by
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_mtail i⟩
      rcases mem_mtail i _ h with ⟨_, _, h3⟩ | h
      · dsimp only at h3; omega
      · simp at h

theorem nodup_qtail : ∀ (k : ℕ) (c : ℤ), (qtail c k).Nodup
  | 0, c => by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      simp
  | k + 1, c => by
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_qtail k (c + 1)⟩
      rcases mem_qtail k (c + 1) _ h with ⟨_, h2, _⟩ | h
      · dsimp only at h2; omega
      · simp at h

theorem nodup_wtail : ∀ (k : ℕ) (c : ℤ), (wtail c k).Nodup
  | 0, c => by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      simp
  | k + 1, c => by
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_wtail k (c - 1)⟩
      rcases mem_wtail k (c - 1) _ h with ⟨_, _, h3⟩ | h
      · dsimp only at h3; omega
      · simp at h

theorem mem_full {n m : ℕ} {x : CKind × ℤ} (h : x ∈ full n m) : R n m x.1 x.2 := by
  simp only [full, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | h | h | h | rfl
  · exact rfl
  · exact rfl
  · rcases mem_mtail n x h with ⟨h1, h2, h3⟩ | rfl
    · obtain ⟨k, a⟩ := x
      simp only at h1 h2 h3
      subst h1
      exact And.intro h2 h3
    · exact rfl
  · rcases mem_qtail n 2 x h with ⟨h1, h2, h3⟩ | rfl
    · obtain ⟨k, a⟩ := x
      simp only at h1 h2 h3
      subst h1
      exact And.intro h2 (by omega)
    · show (2 : ℤ) + n - 1 = n + 1
      ring
  · rcases mem_wtail m n x h with ⟨h1, h2, h3⟩ | rfl
    · obtain ⟨k, a⟩ := x
      simp only at h1 h2 h3
      subst h1
      exact And.intro h2 h3
    · exact rfl
  · exact rfl

theorem nodup_full (n m : ℕ) : (full n m).Nodup := by
  unfold full
  have hM := nodup_mtail n
  have hQ := nodup_qtail n 2
  have hW := nodup_wtail m n
  have kM : ∀ x ∈ mtail n, x.1 = .M ∨ x.1 = .HE := fun x h => by
    rcases mem_mtail n x h with ⟨h1, _⟩ | rfl
    · exact Or.inl h1
    · exact Or.inr rfl
  have kQ : ∀ x ∈ qtail 2 n, x.1 = .Q ∨ x.1 = .TC := fun x h => by
    rcases mem_qtail n 2 x h with ⟨h1, _⟩ | rfl
    · exact Or.inl h1
    · exact Or.inr rfl
  have kW : ∀ x ∈ wtail n m, x.1 = .W ∨ x.1 = .HS := fun x h => by
    rcases mem_wtail m n x h with ⟨h1, _⟩ | rfl
    · exact Or.inl h1
    · exact Or.inr rfl
  have kX : ∀ x ∈ [((CKind.X, (n : ℤ) - m) : CKind × ℤ)], x.1 = .X := fun x h => by
    rw [List.mem_singleton] at h
    rw [h]
  have kR : ∀ x ∈ mtail n ++ (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)])),
      x.1 ≠ .P ∧ x.1 ≠ .F := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with h | h | h | h
    · rcases kM x h with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
    · rcases kQ x h with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
    · rcases kW x h with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
    · rw [kX x h]; exact ⟨nofun, nofun⟩
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩
  · intro h
    rcases List.mem_cons.mp h with h | h
    · simp at h
    · exact (kR _ h).1 rfl
  · intro h
    exact (kR _ h).2 rfl
  refine List.nodup_append.mpr ⟨hM, List.nodup_append.mpr ⟨hQ, List.nodup_append.mpr
    ⟨hW, List.nodup_singleton _, ?_⟩, ?_⟩, ?_⟩
  · intro a ha b hb heq
    rw [← heq] at hb
    rcases kW a ha with e | e <;> rw [kX a hb] at e <;> exact absurd e (by decide)
  · intro a ha b hb heq
    rw [← heq] at hb
    simp only [List.mem_append] at hb
    rcases hb with hb | hb
    · rcases kQ a ha with e | e <;> rcases kW a hb with e' | e' <;> rw [e] at e' <;>
        exact absurd e' (by decide)
    · rcases kQ a ha with e | e <;> rw [kX a hb] at e <;> exact absurd e (by decide)
  · intro a ha b hb heq
    rw [← heq] at hb
    simp only [List.mem_append] at hb
    rcases hb with hb | hb | hb
    · rcases kM a ha with e | e <;> rcases kQ a hb with e' | e' <;> rw [e] at e' <;>
        exact absurd e' (by decide)
    · rcases kM a ha with e | e <;> rcases kW a hb with e' | e' <;> rw [e] at e' <;>
        exact absurd e' (by decide)
    · rcases kM a ha with e | e <;> rw [kX a hb] at e <;> exact absurd e (by decide)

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

/-- **The column ranges exclude every template clash.** -/
theorem no_clash {n m : ℕ} (k k' : CKind) (a b : ℤ) (ha : R n m k a) (hb : R n m k' b) :
    clashB k k' (b - a) = false := by
  cases k <;> cases k' <;> simp only [R] at ha hb <;>
    first
    | rfl
    | (apply decide_eq_false; omega)

theorem badT_of {n m : ℕ} {x y : CKind × ℤ} (hx : R n m x.1 x.2) (hy : R n m y.1 y.2)
    (hne : x ≠ y) : badT x.1 y.1 (y.2 - x.2) = true := by
  obtain ⟨k, a⟩ := x
  obtain ⟨k', b⟩ := y
  unfold badT
  rw [no_clash k k' a b hx hy]
  by_cases hk : k = k'
  · subst hk
    have hd : b - a ≠ 0 := fun h => hne (by rw [show b = a by omega])
    rw [decide_eq_false hd]
    simp
  · rw [decide_eq_false hk]
    simp

theorem no_bclash {n m : ℕ} (bk : BKind) (k : CKind) (a b : ℤ) (ha : RB n m bk a)
    (hb : R n m k b) : bclashB bk k (b - a) = false := by
  cases bk <;> cases k <;> simp only [RB, R] at ha hb <;>
    first
    | rfl
    | (apply decide_eq_false; omega)

theorem pm_fst (x : CKind × ℤ) : (pm x).map Prod.fst = (cellsK x.1).map (cp x.2) := by
  simp only [pm, mv, atL, cellsK, List.map_map]
  rfl

theorem mem_route {p : Position 3} : ∀ {pl : List (CKind × ℤ)},
    p ∈ (route pl).map Prod.fst → ∃ x ∈ pl, p ∈ (pm x).map Prod.fst
  | [], h => by simp [route] at h
  | x :: r, h => by
      rw [show route (x :: r) = pm x ++ route r from rfl, List.map_append, List.mem_append] at h
      rcases h with h | h
      · exact ⟨x, List.mem_cons_self, h⟩
      · obtain ⟨y, hy, hp⟩ := mem_route h
        exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

theorem route_nodup : ∀ (pl : List (CKind × ℤ)), pl.Nodup →
    (∀ x ∈ pl, ∀ y ∈ pl, x ≠ y → ∀ p ∈ (pm x).map Prod.fst, p ∉ (pm y).map Prod.fst) →
    ((route pl).map Prod.fst).Nodup
  | [], _, _ => List.nodup_nil
  | x :: r, hnd, hdisj => by
      rw [show route (x :: r) = pm x ++ route r from rfl, List.map_append, List.nodup_append]
      obtain ⟨hx, hr⟩ := List.nodup_cons.mp hnd
      refine ⟨?_, route_nodup r hr (fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)), ?_⟩
      · rw [pm_fst]
        exact (chk_nodup x.1).map (cp_injective x.2)
      · intro p hp q hq hpq
        subst hpq
        obtain ⟨y, hy, hq⟩ := mem_route hq
        exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
          (by rintro rfl; exact hx hy) p hp hq

/-- **The chain and its exit are fresh for the blocker set.** -/
theorem chain_fresh (n m : ℕ) : Fresh (blockerSet n m) (route (full n m)) := by
  refine ⟨route_nodup _ (nodup_full n m) ?_, ?_⟩
  · intro x hx y hy hne p hp hq
    rw [pm_fst] at hp hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, hv, hv'⟩ := List.mem_map.mp hq
    exact sepX_sound (chk_sep x.1 y.1) hu hv (badT_of (mem_full hx) (mem_full hy) hne) hv'.symm
  · intro mvx hmv hmem
    obtain ⟨y, hy, hq⟩ := mem_route (List.mem_map_of_mem (f := Prod.fst) hmv)
    rw [pm_fst] at hq
    obtain ⟨v, hv, hv'⟩ := List.mem_map.mp hq
    rw [blockerSet, List.mem_toFinset] at hmem
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hmem
    obtain ⟨bk, a, hra, rfl⟩ := blockers_inv hc
    have hbad : (fun d => !(bclashB bk y.1 d)) (y.2 - a) = true := by
      simp [no_bclash bk y.1 a y.2 hra (mem_full hy)]
    exact sepX_sound (chk_bsep bk y.1) List.mem_cons_self hv hbad (hce.trans hv'.symm)

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.TemplateBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplateBoxes

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry Entry.cell cellsK cellsK_poly chainTurns)

open Tile.Geometry.Segments (Pt InBox InReg axisSegment axisSegment_inBox polyFrom polyline polyline_cons_cons)

/-- A property closed under betweenness holds on every cell after the first corner. -/
theorem polyFrom_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ (a : Pt) (cs : List Pt), P a → (∀ c ∈ cs, P c) → ∀ q ∈ polyFrom a cs, P q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc : P c := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hP a c q ha hc (axisSegment_inBox a c q hq)
    · exact polyFrom_closed P hP c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A property closed under betweenness holds on a polyline once it holds on its corners.** -/
theorem polyline_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ xs : List Pt, (∀ c ∈ xs, P c) → ∀ q ∈ polyline xs, P q
  | [], _, q, hq => by simp [polyline] at hq
  | a :: rest, h, q, hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with hq | hq
    · rw [hq]
      exact h a List.mem_cons_self
    · exact polyFrom_closed P hP a rest (h a List.mem_cons_self)
        (fun c hc => h c (List.mem_cons_of_mem _ hc)) q hq

theorem inChainBox_between (k : CKind) (a b q : Pt) (ha : InChainBox k a)
    (hb : InChainBox k b) (hq : InBox a b q) : InChainBox k q := by
  unfold InChainBox at ha hb ⊢
  unfold InBox at hq
  omega

/-- Every turning point of a chain template lies in its box. -/
theorem chainTurns_box (k : CKind) : ∀ c ∈ chainTurns k, InChainBox k c := by
  cases k <;> simp [chainTurns, InChainBox, chainLo, chainHi]

/-- **Every cell of a chain template lies in its box.** -/
theorem chainTmpl_box (k : CKind) : ∀ e ∈ chainTmpl k, InChainBox k (Entry.cell e) := by
  intro e he
  have hc : Entry.cell e ∈ polyline (chainTurns k) := by
    rw [← cellsK_poly]
    exact List.mem_map_of_mem he
  exact polyline_closed (InChainBox k) (inChainBox_between k) _ (chainTurns_box k) _ hc

end Tile.Construction.Chain.TemplateBoxes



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

theorem col_covers (p : Parity) (s : Bool) : Cover ((colT p s).map Entry.cell) (colBoxes s) := by
  unfold colT colBoxes
  rw [List.map_append, List.map_append]
  exact ((lower_covers p s).append (west_covers p)).append (mfork_covers p)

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

theorem mem_cells_map {L : List Entry} {e : Entry} (he : e ∈ L) : e.cell ∈ L.map Entry.cell :=
  List.mem_map.mpr ⟨e, he, rfl⟩

theorem return_origin (p : Parity) (k : ℕ) : (returnDriver p).origin k = cellPos (col k) := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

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

theorem tail_placement (S : System 3 Label) (p : Parity) (pl : S.Placement)
    (hpl : pl ∈ (tailMoves p).map (Move.toPlacement S)) :
    ∃ e ∈ resetTail p, pl.position = cp 0 (Entry.cell e) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact ⟨e, he, (cp_zero _).symm⟩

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

-- source: Tile.Construction.Native.ProbeTailLawU
section

set_option autoImplicit false

namespace Tile.Construction.Native.ProbeTailLawU

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Probe.CrossBlock Tile.Construction.Passes.Driver

open Tile.Construction.Travel.TdnJ (oneTileSystem)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

theorem refP5_glue : refP5.glue = Tile.Checker.TreeStock.physics
    Tile.Construction.Prefix.Q6serGen.labelCount := rfl

variable {L' : Type} [DecidableEq L']

end Tile.Construction.Native.ProbeTailLawU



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

-- source: Tile.Construction.Probe.RowChainData
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain Tile.Construction.Probe.Reset

open Tile.Construction.Probe.RowReset (posCell pgCells probeBoxes shapeBoxes shape_covers pgCells_covers)

open Tile.Construction.Probe.ResetBoxes (tailBoxes tail_covers colBoxes headBoxes head_covers)

open Tile.Checker.SegmentBoxes (Box Cover sepAllB shift shiftBox segBox)

theorem upCells_eq (g : ℕ) : upCells g = (pgCells g).map fun c => shift c (0, 17, 0) :=
  List.map_congr_left fun c _ => by
    change (c.1, c.2.1 + 17, c.2.2) = (c.1 + 0, c.2.1 + 17, c.2.2 + 0)
    rw [Int.add_zero, Int.add_zero]

theorem upCells_covers (g : ℕ) : Cover (upCells g) (upBoxes probeBoxes) := by
  rw [upCells_eq]
  exact (pgCells_covers g).map_shift _

theorem upShape_covers (p b w : Bool) :
    Cover (upCells (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w))
        (upBoxes (shapeBoxes p b w)) := by
  rw [upCells_eq]
  exact (shape_covers p b w).map_shift _

theorem fin8_shape (g : Fin 8) : ∃ p b w, (g : ℕ) =
    Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w := by
  fin_cases g
  exacts [⟨false, false, false, rfl⟩, ⟨false, true, true, rfl⟩, ⟨false, false, true, rfl⟩,
    ⟨false, true, false, rfl⟩, ⟨true, false, false, rfl⟩, ⟨true, true, true, rfl⟩,
    ⟨true, false, true, rfl⟩, ⟨true, true, false, rfl⟩]

/-- The source station path of flags `p b w` has the cell `(2, 17, 0)` exactly when `w`. -/
theorem positions_write : ∀ p b w : Bool,
    decide (((2, 17, 0) : Cell) ∈ (Tile.Construction.Passes.Lift.ProbeGeometry.positions p b w).map
        posCell) = w := by
  decide

/-- The station of flags `p b w` writes `w`: its geometry is the source station path of
flags `p b w` (`Tile.Construction.Passes.Lift.ProbeGeometry.source_geometry`). -/
theorem gOut_shape (p b w : Bool) : gOut (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) =
    w := by
  unfold gOut pgCells
  rw [← Tile.Construction.Passes.Lift.ProbeGeometry.source_geometry]
  exact positions_write p b w

theorem chainOK_shape (p b w p' b' w' : Bool) (d : ℤ) :
    chainOK (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w)
        (Tile.Construction.Passes.Lift.ProbeGeometry.shape p' b' w') d =
      (d != 0 || (p != p' && b' == w)) := by
  unfold chainOK
  rw [gOut_shape]
  cases p <;> cases b <;> cases w <;> cases p' <;> cases b' <;> cases w' <;> rfl

/-- At a nonzero offset no two station boxes, one a generation up, meet. -/
theorem row_off_boxes : sepAllB (fun d => d != 0) probeBoxes (upBoxes probeBoxes) = true := by
  decide +kernel

/-- At offset `0`, a station of flags `p b w` and the next station of the other parity
reading `w` (written bit `w'`) have no meeting boxes. -/
theorem row_zero_boxes (p b w w' : Bool) :
    sepAllB (fun d => d == 0) (shapeBoxes p b w) (upBoxes (shapeBoxes (!p) w w')) = true := by
  cases p <;> cases b <;> cases w <;> cases w' <;> decide +kernel

/-- Current and next row geometries are disjoint at every permitted column offset; the zero-offset
case requires matching written and read bits. -/
theorem sep_row_next (g g' : Fin 8) :
    sepX (chainOK g g') (pgCells g) (upCells g') = true := by
  obtain ⟨p, b, w, hg⟩ := fin8_shape g
  obtain ⟨p', b', w', hg'⟩ := fin8_shape g'
  rw [hg, hg']
  refine sepX_of_split (bad1 := fun d => d != 0)
    (bad2 := fun d => d == 0 && (p != p' && b' == w)) (fun d hd => ?_)
    (sepX_of_covers (pgCells_covers _) (upCells_covers _) row_off_boxes) ?_
  · change (d != 0) = true ∨ (d == 0 && (p != p' && b' == w)) = true
    rw [chainOK_shape] at hd
    have hne : (d != 0) = !(d == 0) := rfl
    rw [hne] at hd ⊢
    revert hd
    generalize (d == 0) = z
    generalize (p != p' && b' == w) = x
    cases z <;> cases x <;> decide
  · cases hx : (p != p' && b' == w)
    · exact sepX_of_false fun d => Bool.and_false _
    · have hp : p' = !p := by
        revert hx; cases p <;> cases p' <;> cases b' <;> cases w <;> decide
      have hb : b' = w := by
        revert hx; cases p <;> cases p' <;> cases b' <;> cases w <;> decide
      rw [hp, hb]
      simp only [Bool.and_true]
      exact sepX_of_covers (shape_covers _ _ _) (upShape_covers _ _ _) (row_zero_boxes _ _ _ _)

/-- The reset tail misses next-row stations at nonpositive column offsets. -/
theorem sep_tail_next (p : Parity) (g' : Fin 8) :
    sepX (fun d => decide (d ≤ 0)) ((resetTail p).map Entry.cell) (upCells g') = true :=
  sepX_of_covers (tail_covers p) (upCells_covers g') (by decide +kernel)

/-- The first reset column misses next-row stations at nonpositive column offsets. -/
theorem sep_colFirst_next (p : Parity) (g' : Fin 8) :
    sepX (fun d => decide (d ≤ 0)) ((colT p true).map Entry.cell) (upCells g') = true :=
  sepX_of_covers (col_covers p true) (upCells_covers g') (by decide +kernel)

/-- Every middle reset column misses next-row station geometries at all column offsets. -/
theorem sep_colMid_next (p : Parity) (g' : Fin 8) :
    sepX (fun _ => true) ((colT p false).map Entry.cell) (upCells g') = true :=
  sepX_of_covers (col_covers p false) (upCells_covers g') (by decide +kernel)

/-- The reset head misses next-row stations at nonnegative column offsets. -/
theorem sep_head_next (p : Parity) (g' : Fin 8) :
    sepX (fun d => decide (0 ≤ d)) ((resetHead p).map Entry.cell) (upCells g') = true :=
  sepX_of_covers (head_covers p) (upCells_covers g') (by decide +kernel)

/-- Every current-row geometry misses the next row final exit at all column offsets. -/
theorem sep_row_final (g : Fin 8) : sepX (fun _ => true) (pgCells g) [finalCell] = true :=
  sepX_of_covers (pgCells_covers g) (cover_single finalCell) (by decide +kernel)

/-- The reset tail misses the next row final exit at every column offset. -/
theorem sep_tail_final (p : Parity) :
    sepX (fun _ => true) ((resetTail p).map Entry.cell) [finalCell] = true :=
  sepX_of_covers (tail_covers p) (cover_single finalCell) (by decide +kernel)

/-- The first reset column misses the next row final exit at every column offset. -/
theorem sep_colFirst_final (p : Parity) :
    sepX (fun _ => true) ((colT p true).map Entry.cell) [finalCell] = true :=
  sepX_of_covers (col_covers p true) (cover_single finalCell) (by decide +kernel)

/-- A middle reset column misses the next row final exit whenever their columns differ. -/
theorem sep_colMid_final (p : Parity) :
    sepX (fun d => d != 0) ((colT p false).map Entry.cell) [finalCell] = true :=
  sepX_of_covers (col_covers p false) (cover_single finalCell) (by decide +kernel)

/-- The reset head misses the next row final exit at every column offset. -/
theorem sep_head_final (p : Parity) :
    sepX (fun _ => true) ((resetHead p).map Entry.cell) [finalCell] = true :=
  sepX_of_covers (head_covers p) (cover_single finalCell) (by decide +kernel)

end Tile.Construction.Probe.RowChain



end

-- source: Tile.Construction.Probe.RowChain
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowReset

open Tile.Construction.Probe.GuideProducer (pgeoOf_lt)

/-- The local move positions are exactly the indexed probe geometry; this connects station writes to finite separation certificates. -/
theorem geom_eq (p : Parity) (s : PState) (b : Bool) :
    (localMoves p s b).map Prod.fst = pgeom (pgeoOf p s b) := by
  have hlen := plen_ok p s b
  rw [localMoves_fst]
  unfold ptemplate
  rw [List.map_fst_zip (le_of_eq hlen)]

/-- The geometry index records the parity (`/ 4`) and the read bit (`% 2`). -/
theorem pgeoOf_parts (p : Parity) (s : PState) (b : Bool) :
    pgeoOf p s b / 4 = parIdx p ∧ pgeoOf p s b % 2 = (if b then 1 else 0) := by
  cases p <;> cases s <;> cases b <;> decide

/-- The bit written by a station is read off its geometry. -/
theorem gOut_pgeoOf (p : Parity) (s : PState) (b : Bool) :
    gOut (pgeoOf p s b) = (pdelta s b).1 := by
  rw [pgeoOf_shape]
  generalize (pdelta s b).1 = w
  cases p <;> cases b <;> cases w <;> rfl

/-- A probe pass writes exactly one symbol per input symbol, so corresponding stations have the same
suffix lengths. -/
theorem prun_length (s : PState) (w : List Bool) : (prun s w).1.length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => simp [prun, ih]

set_option backward.isDefEq.respectTransparency false in
/-- **Bit alignment.**  The station of the next row with suffix length `j`
reads the bit written by the station of the current row with suffix length
`j`. -/
theorem stations_align (p p' : Parity) (v : Position 3) :
    ∀ (u : List Bool) (s s' : PState) (b : Bool),
    ∀ t0 ∈ (probeDriver p).stations s (b :: u),
    ∀ t ∈ ((probeDriver p').offset v).stations s' ((prun s (b :: u)).1),
      t0.2.2.length = t.2.2.length → t.2.1 = (pdelta t0.1 t0.2.1).1 := by
  intro u
  induction u with
  | nil =>
      intro s s' b t0 ht0 t ht _
      simp only [Tile.Construction.Passes.Driver.Driver.stations_cons,
          Tile.Construction.Passes.Driver.Driver.stations_nil, List.mem_singleton] at ht0
      subst ht0
      have ht' : t ∈ ((probeDriver p').offset v).stations s' [(pdelta s b).1] := ht
      simp only [Tile.Construction.Passes.Driver.Driver.stations_cons,
          Tile.Construction.Passes.Driver.Driver.stations_nil, List.mem_singleton] at ht'
      subst ht'
      rfl
  | cons b' u ih =>
      intro s s' b t0 ht0 t ht hl
      have ht' : t ∈ ((probeDriver p').offset v).stations s'
          ((pdelta s b).1 :: (prun (pdelta s b).2 (b' :: u)).1) := ht
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht0 ht'
      have hlen := prun_length (pdelta s b).2 (b' :: u)
      rcases ht0 with rfl | ht0 <;> rcases ht' with rfl | ht'
      · rfl
      · have := ((probeDriver p').offset v).stations_length_lt _ _ t ht'
        rw [hlen] at this
        have hl' : (b' :: u).length = t.2.2.length := hl
        omega
      · have := (probeDriver p).stations_length_lt _ _ t0 ht0
        have hl' : t0.2.2.length = (prun (pdelta s b).2 (b' :: u)).1.length := hl
        rw [hlen] at hl'
        omega
      · exact ih (pdelta s b).2 _ b' t0 ht0 t ht' hl

set_option backward.isDefEq.respectTransparency false in
/-- Every placement of a row is a cell of its station's geometry at the
station's column. -/
theorem row_placement (S : System 3 Label) (p : Parity) (s0 : PState) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ (probeDriver p).passSchedule S s0 w) :
    ∃ t ∈ (probeDriver p).stations s0 w, ∃ c ∈ pgCells (pgeoOf p t.1 t.2.1),
      pl.position = cp (-(t.2.2.length : ℤ)) c := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((probeDriver p).mem_passSchedule S s0 w pl).mp hpl
  refine ⟨t, ht, posCell q.1, ?_, ?_⟩
  · have hmem : q.1 ∈ pgeom (pgeoOf p t.1 t.2.1) := by
      rw [← geom_eq]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · show Position.translate ((probeDriver p).origin t.2.2.length) q.1 = _
    conv_lhs => rw [← cellPos_posCell q.1]
    exact probe_origin_cp p _ _

end Tile.Construction.Probe.RowChain



end

-- source: Tile.Construction.Probe.ResetClassBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ResetClassBoxes

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.RowReset (probeBoxes)

open Tile.Construction.Probe.ResetBoxes (tailBoxes colBoxes headBoxes)

open Tile.Construction.Probe.RowChain (upCell upBoxes)

open Tile.Checker.SegmentBoxes (Box Cover sepAllB shift segBox inBoxB inBoxB_iff)

/-- A covered list moved one generation up is covered by the boxes moved one generation up. -/
theorem up_covers {L : List Cell} {S : List Box} (h : Cover L S) :
    Cover (L.map upCell) (upBoxes S) := by
  have e : L.map upCell = L.map fun c => shift c (0, 17, 0) :=
    List.map_congr_left fun c _ => by
      change (c.1, c.2.1 + 17, c.2.2) = (c.1 + 0, c.2.1 + 17, c.2.2 + 0)
      rw [Int.add_zero, Int.add_zero]
  rw [e]
  exact h.map_shift _

/-- A cell of a box in the height band is in the band. -/
theorem y_of_yBox {b : Box} {c : Cell} (hb : yBox b = true) (hc : inBoxB b c = true) :
    (-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  simp only [yBox, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, _⟩, _⟩ := (inBoxB_iff b c).1 hc
  exact ⟨le_trans hb.1 h3, le_trans h4 hb.2⟩

/-- Every cell of a list covered by boxes in the height band is in the band. -/
theorem all_y_of_cover {L : List Cell} {S : List Box} (h : Cover L S)
    (hS : S.all yBox = true) :
    L.all (fun c => decide ((-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25)) = true := by
  rw [List.all_eq_true] at hS ⊢
  intro c hc
  obtain ⟨b, hb, hin⟩ := h c hc
  exact decide_eq_true (y_of_yBox (hS b hb) hin)

/-- The station boxes lie in the height band. -/
theorem probeBoxes_y : probeBoxes.all yBox = true := by
  decide +kernel

/-- The reset class boxes lie in the height band. -/
theorem classBoxes_y : ∀ k : Fin 5, (classBoxes k).all yBox = true := by
  decide +kernel

/-- **Station boxes against the next generation's reset classes.** At the admitted column
offsets (the tail east of every station, the head and LU cell west of it) every station box
misses every box of reset class `k` moved one generation up. -/
theorem probe_class_boxes : ∀ k : Fin 5,
    sepAllB (fun d => if (k : ℕ) = 0 then decide (0 ≤ d)
        else if (k : ℕ) = 3 ∨ (k : ℕ) = 4 then decide (d ≤ 0) else true)
      probeBoxes (upBoxes (classBoxes k)) = true := by
  decide +kernel

/-- **Reset-write boxes against the next generation's reset classes.** A middle column never
shares the next tail's column and no column lies west of the head; at all other offsets every
box of write class `k` misses every box of class `k'` moved one generation up. -/
theorem class_class_boxes : ∀ (k : Fin 4) (k' : Fin 5),
    sepAllB (fun d => if (k : ℕ) = 2 ∧ (k' : ℕ) = 0 then decide (d ≠ 0)
        else if (k : ℕ) = 3 ∧ ((k' : ℕ) = 1 ∨ (k' : ℕ) = 2) then decide (0 ≤ d) else true)
      (classBoxes k) (upBoxes (classBoxes k')) = true := by
  decide +kernel

end Tile.Construction.Probe.ResetClassBoxes



end

-- source: Tile.Construction.Probe.RowFrame
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Chain.ProbeCut

/-- The parity changes exactly once between adjacent generations. -/
@[simp] theorem rowParity_succ (k : ℕ) : rowParity (k + 1) = (rowParity k).flip := rfl

/-- Each value digit occupies six stations in the encoded probe word. -/
theorem bitSymbols_length (ds : List Bool) :
    (ds.flatMap Tile.Construction.Prefix.ReaderWord.bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => simp
  | cons b ds ih =>
      simp [List.flatMap_cons, Tile.Construction.Prefix.ReaderWord.bitSym, ih, Nat.mul_add]

/-- The probe tail has two separators and an end symbol, each six bits long. -/
theorem probeTail_length (ds : List Bool) (k : ℕ) :
    (probeTail ds k).length = 6 * ds.length + 18 := by
  simp only [probeTail, probeWord, List.tail_cons, List.length_append]
  rw [bitSymbols_length, rowWord_length]
  simp only [Tile.Construction.Prefix.ReaderWord.sepSym, endSym, List.length_cons, List.length_nil]
  omega

/-- Decrementing the value field leaves the physical row length fixed. -/
theorem probeTail_length_succ (ds : List Bool) (k : ℕ) :
    (probeTail ds (k + 1)).length = (probeTail ds k).length := by
  rw [probeTail_length, probeTail_length]

/-- The full word starts with the fixed true launch bit. -/
theorem probeWord_eq_cons_tail (ds : List Bool) (k : ℕ) :
    probeWord (rowWord ds k) = true :: probeTail ds k := rfl

/-- All generations contain the same number of probe stations. -/
theorem probeWord_row_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 6 * ds.length + 19 := by
  rw [probeWord_eq_cons_tail, List.length_cons, probeTail_length]

/-- The machine's initial word/chain coupling propagates to every generation
because decrement preserves the number of value digits. -/
theorem row_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeWord (rowWord ds k)).length = m + 2 := by
  rw [probeWord_row_length] at hlen ⊢
  exact hlen

/-- Under the machine coupling, the tail has exactly `m + 1` stations. -/
theorem tail_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeTail ds k).length = m + 1 := by
  have h := row_length_of_coupling m ds hlen k
  rw [probeWord_eq_cons_tail, List.length_cons] at h
  omega

/-- Consecutive template offsets differ by exactly one generation. -/
theorem rowOffset_succ (n m : ℕ) (ds : List Bool) (k : ℕ) :
    rowOffset n m ds (k + 1) =
      Position.translate (rowOffset n m ds k) (pos 0 17 0) := by
  funext i
  fin_cases i <;>
    simp [rowOffset, probeTail_length_succ, Position.translate_apply, pos] <;> ring

/-- Template translation leaves the station-origin function unchanged. -/
theorem rowDriver_origin (n m : ℕ) (ds : List Bool) (k j : ℕ) :
    (rowDriver n m ds k).origin j = (probeDriver (rowParity k)).origin j :=
  Tile.Construction.Passes.Driver.Driver.offset_origin _ _

/-- On the coupled machine domain, every row's rightmost station is at
column `n + 1`, the same column as the last Q6SER station. -/
theorem rowOffset_of_coupling (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    rowOffset n m ds k = pos (32 * ((n : ℤ) + 1)) (17 * ((k : ℤ) + 1)) (-14) := by
  rw [rowOffset, tail_length_of_coupling m ds hlen k]
  funext i
  fin_cases i <;> simp [pos] <;> ring

/-- Offsetting a driver preserves the last station's automaton state and bit. -/
theorem offset_lastStation (D : Driver 3 Label) (v : Position 3)
    (w : List Bool) (s : D.State) (b : Bool) :
    (D.offset v).lastStation s b w = D.lastStation s b w := by
  induction w generalizing s b with
  | nil => rfl
  | cons b' w ih =>
      simpa only [Tile.Construction.Passes.Driver.Driver.lastStation_cons,
          Tile.Construction.Passes.Driver.Driver.offset] using ih (D.step s b) b'

end Tile.Construction.Probe.RowFrame



end

-- source: Tile.Construction.Prefix.ReaderProbeLedgerSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderProbeLedgerSeparation

open Tile.Construction.Prefix.Q6serGen

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.RowReset (pgCells pgCells_covers)

open Tile.Construction.Probe.RowChain (upCell)

open Tile.Construction.Probe.ResetBoxes (tail_covers head_covers)

open Tile.Checker.SegmentBoxes (Cover)

/-- Each reset class is covered by the corner boxes of its source path
(`Tile.Construction.Probe.ResetClassBoxes.classBoxes`). -/
theorem resetClass_covers (p : Parity) (k : Fin 5) :
    Cover (resetClassCells p k) (Tile.Construction.Probe.ResetClassBoxes.classBoxes k) := by
  fin_cases k
  · exact tail_covers p
  · exact col_covers p true
  · exact col_covers p false
  · exact head_covers p
  · exact cover_single ((-1, 18, 1) : Cell)

/-- Every probe geometry misses each required-vacant class of the following
generation's reset at all column offsets admitted by the schedule: the station
boxes miss the class boxes (`Tile.Construction.Probe.ResetClassBoxes.probe_class_boxes`). -/
theorem probe_next_reset_sep (p : Parity) (g : Fin 8) (k : Fin 5) :
    sepX (probeResetColumns k) (pgCells g)
      ((resetClassCells p k).map upCell) = true :=
  sepX_of_covers (pgCells_covers g)
    (Tile.Construction.Probe.ResetClassBoxes.up_covers (resetClass_covers p k))
    (Tile.Construction.Probe.ResetClassBoxes.probe_class_boxes k)

/-- Every actual reset-write class misses the next reset's required-vacant
classes at the permitted offsets.  The prior reset exit is excluded.  The class
boxes are apart (`Tile.Construction.Probe.ResetClassBoxes.class_class_boxes`). -/
theorem reset_next_reset_sep (p p' : Parity) (k : Fin 4) (k' : Fin 5) :
    sepX (resetResetColumns k k') (resetClassCells p k)
      ((resetClassCells p' k').map upCell) = true :=
  sepX_of_covers (resetClass_covers p k.castSucc)
    (Tile.Construction.Probe.ResetClassBoxes.up_covers (resetClass_covers p' k'))
    (Tile.Construction.Probe.ResetClassBoxes.class_class_boxes k k')

/-- All eight probe geometries have the uniform y bounds: their boxes do
(`Tile.Construction.Probe.ResetClassBoxes.probeBoxes_y`). -/
theorem probe_y_checked (g : Fin 8) : (pgCells g).all yBounds = true :=
  Tile.Construction.Probe.ResetClassBoxes.all_y_of_cover (pgCells_covers g) Tile.Construction.Probe.ResetClassBoxes.probeBoxes_y

/-- The reset pieces and their handoff have the same uniform y bounds: their
boxes do (`Tile.Construction.Probe.ResetClassBoxes.classBoxes_y`). -/
theorem reset_y_checked (p : Parity) (k : Fin 5) :
    (resetClassCells p k).all yBounds = true :=
  Tile.Construction.Probe.ResetClassBoxes.all_y_of_cover (resetClass_covers p k)
    (Tile.Construction.Probe.ResetClassBoxes.classBoxes_y k)

/-- Read back the kernel certificate as inequalities for a probe cell. -/
theorem probe_y_bounds (g : Fin 8) (c : Cell) (hc : c ∈ pgCells g) :
    (-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  have h := List.all_eq_true.mp (probe_y_checked g) c hc
  simpa only [yBounds, decide_eq_true_eq] using h

/-- Read back the kernel certificate as inequalities for a reset need cell. -/
theorem reset_y_bounds (p : Parity) (k : Fin 5) (c : Cell)
    (hc : c ∈ resetClassCells p k) : (-1 : ℤ) ≤ c.2.1 ∧ c.2.1 ≤ 25 := by
  have h := List.all_eq_true.mp (reset_y_checked p k) c hc
  simpa only [yBounds, decide_eq_true_eq] using h

end Tile.Construction.Prefix.ReaderProbeLedgerSeparation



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

/-- Template offsets preserve the automaton's indexed station list. -/
theorem offset_stations (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (w : List Bool) :
    (D.offset v).stations s w = D.stations s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
      simpa only [Tile.Construction.Passes.Driver.Driver.stations_cons,
          Tile.Construction.Passes.Driver.Driver.offset] using
        congrArg (fun tail => (s, b, w) :: tail) (ih (D.step s b))

/-- A pass handoff translates together with its templates. -/
theorem offset_finalExit (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (b : Bool) (w : List Bool) :
    (D.offset v).finalExit s b w = translateMove v (D.finalExit s b w) := by
  unfold Tile.Construction.Passes.Driver.Driver.finalExit
  rw [offset_lastStation]
  rfl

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

-- source: Tile.Construction.Probe.LedgerChainSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Probe.LedgerChainSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain Tile.Construction.Chain.ProbeCut

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.RowReset Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.ResetBoxes (tailBoxes tail_covers colBoxes headBoxes head_covers)

open Tile.Construction.Probe.RowLedger Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes shift shiftBox segBox)

theorem cover_of_polyline {L xs : List Cell} (h : L = Tile.Construction.Prefix.Guide.polyline xs) :
    Cover L (cornerBoxes xs) := by
  subst h
  exact cover_q6polyline xs

theorem chain_covers (k : CKind) : Cover (cellsK k) (chainBoxes k) :=
  cover_of_polyline ((cellsK_poly k).trans (q6_polyline_eq (chainTurns k)).symm)

/-- `frameCell 0` is the translation by `(0, 17, -14)`. -/
theorem map_frameCell0 (L : List Cell) :
    L.map (frameCell 0) = L.map fun c => shift c (0, 17, -14) :=
  List.map_congr_left fun c _ => by
    obtain ⟨x, y, z⟩ := c
    simp only [frameCell, shift, Prod.mk.injEq]
    omega

theorem frame_probe_covers (g : Fin 8) :
    Cover ((pgCells g).map (frameCell 0)) (probeBoxes.map fun s => shiftBox s (0, 17, -14)) := by
  rw [map_frameCell0]
  exact (pgCells_covers g).map_shift _

theorem resetClass_covers (p : Parity) (r : Fin 5) :
    Cover (resetClassCells p r) (resetClassBoxes r) := by
  fin_cases r
  · exact tail_covers p
  · exact col_covers p true
  · exact col_covers p false
  · exact head_covers p
  · show Cover [((-1 : ℤ), (18 : ℤ), (1 : ℤ))] [segBox (-1, 18, 1) (-1, 18, 1)]
    exact cover_single _

theorem frame_reset_covers (p : Parity) (r : Fin 5) :
    Cover ((resetClassCells p r).map (frameCell 0))
      ((resetClassBoxes r).map fun s => shiftBox s (0, 17, -14)) := by
  rw [map_frameCell0]
  exact (resetClass_covers p r).map_shift _

/-- Constant-size source geometry certificate, including both probe parities. -/
theorem chain_probe_checked (k : CKind) (g : Fin 8) :
    sepX (probeColumns k) (cellsK k) ((pgCells g).map (frameCell 0)) = true :=
  sepX_of_covers (chain_covers k) (frame_probe_covers g) (by cases k <;> decide +kernel)

/-- Constant-size certificate for all reset pieces and the unplaced exit. -/
theorem chain_reset_checked (k : CKind) (p : Parity) (r : Fin 5) :
    sepX (resetColumns k r) (cellsK k)
      ((resetClassCells p r).map (frameCell 0)) = true :=
  sepX_of_covers (chain_covers k) (frame_reset_covers p r)
    (by cases k <;> fin_cases r <;> decide +kernel)

/-- The final probe handoff has the same column restriction as the reset tail. -/
theorem chain_final_checked (k : CKind) :
    sepX (resetColumns k 0) (cellsK k) [frameCell 0 (31, 2, 0)] = true :=
  sepX_of_covers (chain_covers k) (cover_single _) (by cases k <;> decide +kernel)

/-- Every chain cell is below the next probe generation: each template lies in its corner box
(`Tile.Construction.Chain.TemplateBoxes.chainTmpl_box`), whose top is at height at most 25. -/
theorem chain_y_checked (k : CKind) :
    (cellsK k).all (fun c => decide (c.2.1 ≤ 25)) = true := by
  rw [List.all_eq_true]
  intro c hc
  unfold cellsK at hc
  obtain ⟨e, he, hce⟩ := List.mem_map.mp hc
  subst hce
  have hb := (Tile.Construction.Chain.TemplateBoxes.chainTmpl_box k e he).2.2.2.1
  have htop : (Tile.Construction.Chain.TemplateBoxes.chainHi k).2.1 ≤ 25 := by
    cases k <;> simp [Tile.Construction.Chain.TemplateBoxes.chainHi]
  exact decide_eq_true (le_trans hb htop)

/-- The finite certificate plus the coupled column range excludes every
chain/probe contact in generation zero. -/
theorem chain_cell_miss_probe0 {n m : ℕ} (k : CKind) (a b : ℤ)
    (ha : R n m k a) (hk : k ≠ .X)
    (hb0 : (n : ℤ) - m ≤ b) (hb1 : b ≤ (n : ℤ) + 1)
    (c : Cell) (hc : c ∈ cellsK k) (g : Fin 8) (d : Cell) (hd : d ∈ pgCells g) :
    cp a c ≠ cp b (frameCell 0 d) := by
  apply sepX_sound (chain_probe_checked k g) hc (List.mem_map.mpr ⟨d, hd, rfl⟩)
  cases k <;> simp_all [probeColumns, R] <;> omega

/-- Reset columns are unrestricted except that the tail must be at `n+1`,
strictly east of all W pieces. Head and exit positions need no extra premise. -/
theorem chain_cell_miss_reset0 {n m : ℕ} (k : CKind) (a b : ℤ)
    (ha : R n m k a) (hk : k ≠ .X) (p : Parity) (r : Fin 5)
    (htail : (r : ℕ) = 0 → b = (n : ℤ) + 1)
    (c : Cell) (hc : c ∈ cellsK k) (d : Cell) (hd : d ∈ resetClassCells p r) :
    cp a c ≠ cp b (frameCell 0 d) := by
  apply sepX_sound (chain_reset_checked k p r) hc (List.mem_map.mpr ⟨d, hd, rfl⟩)
  unfold resetColumns
  rw [if_neg hk]
  split_ifs with h
  · obtain ⟨rfl, hr⟩ := h
    have hb := htail hr
    simp only [R] at ha
    simp only [decide_eq_true_eq]
    omega
  · rfl

/-- The final probe exit is strictly east of every W piece. -/
theorem chain_cell_miss_final0 {n m : ℕ} (k : CKind) (a : ℤ)
    (ha : R n m k a) (hk : k ≠ .X) (c : Cell) (hc : c ∈ cellsK k) :
    cp a c ≠ cp ((n : ℤ) + 1) (frameCell 0 (31, 2, 0)) := by
  apply sepX_sound (chain_final_checked k) hc (List.mem_singleton_self _)
  unfold resetColumns
  rw [if_neg hk]
  split_ifs with h
  · obtain ⟨rfl, _⟩ := h
    simp only [R] at ha
    simp only [decide_eq_true_eq]
    omega
  · rfl

/-- Above row zero, the y bounds alone separate a chain cell from any
probe/reset route or handoff cell; no horizontal restriction is needed. -/
theorem chain_cell_miss_later (k : CKind) (a b : ℤ)
    (c : Cell) (hc : c ∈ cellsK k) (r : ℕ) (hr : 1 ≤ r)
    (d : Cell) (hd : (-1 : ℤ) ≤ d.2.1) : cp a c ≠ cp b (frameCell r d) := by
  have hyc := List.all_eq_true.mp (chain_y_checked k) c hc
  have hc' : c.2.1 ≤ 25 := by simpa using hyc
  intro heq
  have hy := congrArg (fun q : Position 3 => q 1) heq
  simp only [cp, cellPos_one, addCell, col, frameCell, zero_add] at hy
  omega

/-- Every actual piece has its source column range and is not the exit X. -/
theorem writePiece_range {n m : ℕ} {x : CKind × ℤ} (hx : x ∈ writePieces n m) :
    R n m x.1 x.2 ∧ x.1 ≠ .X := by
  have hf : x ∈ full n m := by
    have he : full n m = writePieces n m ++ [(.X, (n : ℤ) - m)] := by
      simp [full, writePieces, List.append_assoc]
    rw [he]
    exact List.mem_append_left _ hx
  refine ⟨mem_full hf, ?_⟩
  simp only [writePieces, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | h | h | h
  · change CKind.P ≠ CKind.X
    decide
  · change CKind.F ≠ CKind.X
    decide
  · rcases mem_mtail n x h with ⟨hk, _, _⟩ | he <;> simp_all
  · rcases mem_qtail n 2 x h with ⟨hk, _, _⟩ | he <;> simp_all
  · rcases mem_wtail m n x h with ⟨hk, _, _⟩ | he <;> simp_all

/-- A chain effect cell comes from an actual finite template in its allowed
column range. This connects the certificates to the public ledger effect. -/
theorem chain_write_geometry {n m : ℕ} {q : Position 3}
    (hq : q ∈ (chainEffect n m).mayWrite) :
    ∃ k a c, R n m k a ∧ k ≠ .X ∧ c ∈ cellsK k ∧ q = cp a c := by
  have hmem : q ∈ (route (writePieces n m)).map Prod.fst := by
    exact List.mem_toFinset.mp hq
  obtain ⟨x, hx, hq⟩ := mem_route hmem
  rw [pm_fst] at hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hr, hk⟩ := writePiece_range hx
  exact ⟨x.1, x.2, c, hr, hk, hc, rfl⟩

/-- Convert the absolute row frame and a local column into certificate form. -/
theorem row_translate_cp (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (k : ℕ) (a : ℤ) (c : Cell) :
    Position.translate (rowOffset n m ds k) (cp a c) =
      cp ((n : ℤ) + 1 + a) (frameCell k c) := by
  rw [rowOffset_of_coupling n m ds hlen k]
  funext i
  fin_cases i <;> simp [Position.translate_apply, cp, cellPos, col, addCell, frameCell,
                      pos] <;> ring

/-- Each placed row move has a finite probe geometry at its suffix column. -/
theorem row_placed_geometry (n m : ℕ) (ds : List Bool) (k : ℕ)
    (s : PState) (b : Bool) (j : ℕ) (move : PhysicalMove 3 Label)
    (hm : move ∈ (rowDriver n m ds k).placed s b j) :
    ∃ g : Fin 8, ∃ c ∈ pgCells g,
      move.1 = Position.translate (rowOffset n m ds k) (cp (-(j : ℤ)) c) := by
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
  refine ⟨⟨pgeoOf (rowParity k) s b, Tile.Construction.Probe.GuideProducer.pgeoOf_lt _ _ _⟩,
    posCell q.1, ?_, ?_⟩
  · have hmem : q.1 ∈ pgeom (pgeoOf (rowParity k) s b) := by
      rw [← Tile.Construction.Probe.RowChain.geom_eq]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · change Position.translate ((rowDriver n m ds k).origin j)
        (Position.translate (rowOffset n m ds k) q.1) = _
    rw [rowDriver_origin, Position.translate_commute]
    congr 1
    conv_lhs => rw [← cellPos_posCell q.1]
    exact probe_origin_cp _ _ _

/-- The final exit is in the row's rightmost column, regardless of state. -/
theorem row_final_position (n m : ℕ) (ds : List Bool) (k : ℕ)
    (s : PState) (b : Bool) (w : List Bool) :
    ((rowDriver n m ds k).finalExit s b w).1 =
      Position.translate (rowOffset n m ds k) (pos 31 2 0) := by
  rfl

/-- No chain write belongs to the first probe row's required-vacant set.
The only added domain premise is the machine's actual word-length coupling. -/
theorem chain_write_miss_probe0 (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (q : Position 3) (hq : q ∈ (chainEffect n m).mayWrite) :
    q ∉ (rowDriver n m ds 0).cutVacant pInitial true (probeTail ds 0) := by
  obtain ⟨k, a, c, ha, hk, hc, rfl⟩ := chain_write_geometry hq
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨t, ht, hpos⟩ := mem_listUnion.mp h
    obtain ⟨move, hmove, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hpos)
    obtain ⟨g, d, hd, hcoord⟩ := row_placed_geometry n m ds 0 t.1 t.2.1 t.2.2.length move hmove
    have hlt := (rowDriver n m ds 0).stations_length_lt pInitial
      (true :: probeTail ds 0) t ht
    have hlen' := tail_length_of_coupling m ds hlen 0
    have hj : t.2.2.length ≤ m + 1 := by simp only [List.length_cons] at hlt; omega
    have hb0 : (n : ℤ) - m ≤ (n : ℤ) + 1 + -(t.2.2.length : ℤ) := by omega
    have hb1 : (n : ℤ) + 1 + -(t.2.2.length : ℤ) ≤ (n : ℤ) + 1 := by omega
    apply chain_cell_miss_probe0 k a _ ha hk hb0 hb1 c hc g d hd
    rw [row_translate_cp n m ds hlen] at hcoord
    exact heq.symm.trans hcoord
  · have heq := Finset.mem_singleton.mp h
    rw [row_final_position] at heq
    have hf : Position.translate (rowOffset n m ds 0) (pos 31 2 0) =
        cp ((n : ℤ) + 1) (frameCell 0 (31, 2, 0)) := by
      simpa only [cp_zero, cellPos, add_zero] using row_translate_cp n m ds hlen 0 0 (31, 2, 0)
    exact chain_cell_miss_final0 k a ha hk c hc (heq.trans hf)

/-- Every later probe required vacancy is above the chain. -/
theorem chain_write_miss_probe_later (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (r : ℕ) (hr : 1 ≤ r)
    (q : Position 3) (hq : q ∈ (chainEffect n m).mayWrite) :
    q ∉ (rowDriver n m ds r).cutVacant pInitial true (probeTail ds r) := by
  obtain ⟨k, a, c, ha, hk, hc, rfl⟩ := chain_write_geometry hq
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨t, ht, hpos⟩ := mem_listUnion.mp h
    obtain ⟨move, hmove, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hpos)
    obtain ⟨g, d, hd, hcoord⟩ := row_placed_geometry n m ds r t.1 t.2.1 t.2.2.length move hmove
    rw [row_translate_cp n m ds hlen] at hcoord
    exact chain_cell_miss_later k a _ c hc r hr d (probe_y_bounds g d hd).1
      (heq.symm.trans hcoord)
  · have heq := Finset.mem_singleton.mp h
    rw [row_final_position] at heq
    have hf : Position.translate (rowOffset n m ds r) (pos 31 2 0) =
        cp ((n : ℤ) + 1) (frameCell r (31, 2, 0)) := by
      simpa only [cp_zero, cellPos, add_zero] using row_translate_cp n m ds hlen r 0 (31, 2, 0)
    exact chain_cell_miss_later k a _ c hc r hr (31, 2, 0) (by norm_num) (heq.trans hf)

/-- Every reset-required vacancy is a translated finite class. Only the tail
class needs its exact column for the initial-chain separation. -/
theorem reset_need_geometry (S : System 3 Label) (v : Position 3) (p : Parity) (r : ℕ)
    (q : Position 3) (hq : q ∈ (resetNeedAt S v p r).vacant) :
    ∃ cls : Fin 5, ∃ a : ℤ, ∃ c ∈ resetClassCells p cls,
      ((cls : ℕ) = 0 → a = 0) ∧ q = Position.translate v (cp a c) := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨out, hout, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hout
    simp only [resetSchedule, List.mem_append] at hpl
    rcases hpl with (htail | hcol) | hhead
    · obtain ⟨e, he, hpos⟩ := tail_placement S p pl htail
      refine ⟨0, 0, Entry.cell e, ?_, (by intro _; rfl), ?_⟩
      · exact List.mem_map.mpr ⟨e, he, rfl⟩
      · change Position.translate v pl.position = _
        rw [hpos]
    · obtain ⟨j, e, he, hpos⟩ := col_placement S p r pl hcol
      rcases he with ⟨hj, he⟩ | ⟨hj, he⟩
      · refine ⟨1, (j : ℤ) - r, Entry.cell e, ?_, (by norm_num), ?_⟩
        · exact List.mem_map.mpr ⟨e, he, rfl⟩
        · change Position.translate v pl.position = _
          rw [hpos]
      · refine ⟨2, (j : ℤ) - r, Entry.cell e, ?_, (by norm_num), ?_⟩
        · exact List.mem_map.mpr ⟨e, he, rfl⟩
        · change Position.translate v pl.position = _
          rw [hpos]
    · obtain ⟨e, he, hpos⟩ := head_placement S p r pl hhead
      refine ⟨3, -(r : ℤ), Entry.cell e, ?_, (by norm_num), ?_⟩
      · exact List.mem_map.mpr ⟨e, he, rfl⟩
      · change Position.translate v pl.position = _
        rw [hpos]
  · have heq := Finset.mem_singleton.mp hq
    refine ⟨4, -(r : ℤ), (nextLu p).cell, List.mem_singleton_self _, (by norm_num), ?_⟩
    exact heq

/-- The initial chain misses all first-reset route cells and its handoff. -/
theorem chain_write_miss_reset0 (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2)
    (q : Position 3) (hq : q ∈ (chainEffect n m).mayWrite) :
    q ∉ (resetNeedAt S (rowOffset n m ds 0) (rowParity 0) (probeTail ds 0).length).vacant := by
  obtain ⟨k, a, c, ha, hk, hc, rfl⟩ := chain_write_geometry hq
  intro h
  obtain ⟨cls, b, d, hd, hb, heq⟩ := reset_need_geometry S _ _ _ _ h
  rw [row_translate_cp n m ds hlen] at heq
  exact chain_cell_miss_reset0 k a _ ha hk _ cls
    (fun h => by rw [hb h]; ring) c hc d hd heq

/-- All later reset route/handoff cells are above the initial chain. -/
theorem chain_write_miss_reset_later (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (r : ℕ) (hr : 1 ≤ r)
    (q : Position 3) (hq : q ∈ (chainEffect n m).mayWrite) :
    q ∉ (resetNeedAt S (rowOffset n m ds r) (rowParity r) (probeTail ds r).length).vacant := by
  obtain ⟨k, a, c, ha, hk, hc, rfl⟩ := chain_write_geometry hq
  intro h
  obtain ⟨cls, b, d, hd, hb, heq⟩ := reset_need_geometry S _ _ _ _ h
  rw [row_translate_cp n m ds hlen] at heq
  exact chain_cell_miss_later k a _ c hc r hr d (reset_y_bounds _ cls d hd).1 heq

end Tile.Construction.Probe.LedgerChainSeparation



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

open Tile.Construction.Probe.RowChain

open Tile.Construction.Probe.GuideProducer (pgeoOf_lt)

/-- A materialized probe cut asks for its scheduled cells and its final
handoff.  This adapter uses the driver's actual station list. -/
theorem cutVacant_cases (D : Driver 3 Label) (S : System 3 Label)
    (s : D.State) (b : Bool) (w : List Bool) (q : Position 3)
    (hq : q ∈ D.cutVacant s b w) :
    (∃ pl ∈ D.passSchedule S s (b :: w), q = pl.position) ∨ q = (D.finalExit s b w).1 := by
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨t, ht, hq⟩ := mem_listUnion.mp hq
    obtain ⟨move, hmove, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨localMove, hlocal, rfl⟩ := List.mem_map.mp hmove
    left
    refine ⟨Move.toPlacement S (translateMove (D.origin t.2.2.length) localMove), ?_, heq.symm⟩
    exact (D.mem_passSchedule S s (b :: w) _).mpr ⟨t, ht, localMove, hlocal, rfl⟩
  · exact Or.inr (Finset.mem_singleton.mp hq)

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

/-- The station-preserving version of `probe_schedule_cell`, needed to show
that the next station reads the output of the same-column predecessor. -/
theorem probe_schedule_station (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (pl : S.Placement)
    (hpl : pl ∈ (rowDriver n m ds i).passSchedule S pInitial (true :: probeTail ds i)) :
    ∃ t ∈ (probeDriver (rowParity i)).stations pInitial (true :: probeTail ds i),
      ∃ c ∈ pgCells (pgeoOf (rowParity i) t.1 t.2.1),
        pl.position = Position.translate (rowOffset n m ds i) (cp (-(t.2.2.length : ℤ)) c) := by
  change pl ∈ ((probeDriver (rowParity i)).offset (rowOffset n m ds i)).passSchedule
    S pInitial (true :: probeTail ds i) at hpl
  set_option backward.isDefEq.respectTransparency false in
    rw [offset_passSchedule] at hpl
  obtain ⟨pl₀, hpl₀, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨t, ht, c, hc, heq⟩ :=
    row_placement S (rowParity i) pInitial (true :: probeTail ds i) pl₀ hpl₀
  refine ⟨t, ht, c, hc, ?_⟩
  simpa only [shiftPlacement, heq]

/-- The final handoff has a fixed local cell, independently of the final
automaton state.  It belongs to cut vacancy and is not a row write. -/
theorem row_final_position (n m : ℕ) (ds : List Bool) (i : ℕ) :
    ((rowDriver n m ds i).finalExit pInitial true (probeTail ds i)).1 =
      Position.translate (rowOffset n m ds i) (cp 0 (31, 2, 0)) := by
  change (((probeDriver (rowParity i)).offset (rowOffset n m ds i)).finalExit
    pInitial true (probeTail ds i)).1 = _
  set_option backward.isDefEq.respectTransparency false in
    rw [offset_finalExit, cp_zero]
  rfl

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

/-- The absolute y coordinate of a template cell in row `i`. -/
theorem row_cell_y (n m : ℕ) (ds : List Bool) (i : ℕ) (a : ℤ) (c : Cell) :
    Position.translate (rowOffset n m ds i) (cp a c) 1 =
      17 * ((i : ℤ) + 1) + c.2.1 := by
  simp [Position.translate_apply, rowOffset, cp, cellPos, addCell, col, pos]

/-- A scheduled probe cell lies in its row's translated y interval. -/
theorem probe_schedule_y (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (pl : S.Placement)
    (hpl : pl ∈ (rowDriver n m ds i).passSchedule S pInitial (true :: probeTail ds i)) :
    17 * ((i : ℤ) + 1) - 1 ≤ pl.position 1 ∧
      pl.position 1 ≤ 17 * ((i : ℤ) + 1) + 25 := by
  obtain ⟨j, _, g, c, hc, hpos⟩ := probe_schedule_cell S n m ds i pl hpl
  have h := probe_y_bounds g c hc
  rw [hpos, row_cell_y]
  omega

/-- Every possible probe write has the certified absolute y bounds. -/
theorem probe_effect_y (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (q : Position 3) (hq : q ∈ (probeEffect S n m ds i).mayWrite) :
    17 * ((i : ℤ) + 1) - 1 ≤ q 1 ∧ q 1 ≤ 17 * ((i : ℤ) + 1) + 25 := by
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact probe_schedule_y S n m ds i pl hpl

/-- The probe cut's vacancies include its final handoff, whose local y is 2. -/
theorem probe_need_y (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ)
    (q : Position 3)
    (hq : q ∈ (rowDriver n m ds i).cutVacant pInitial true (probeTail ds i)) :
    17 * ((i : ℤ) + 1) - 1 ≤ q 1 ∧ q 1 ≤ 17 * ((i : ℤ) + 1) + 25 := by
  rcases cutVacant_cases (rowDriver n m ds i) S pInitial true (probeTail ds i) q hq with
    ⟨pl, hpl, rfl⟩ | hq
  · exact probe_schedule_y S n m ds i pl hpl
  · have hfinal : ((rowDriver n m ds i).finalExit pInitial true (probeTail ds i)).1 =
        Position.translate (rowOffset n m ds i) (pos 31 2 0) := by
      change (((probeDriver (rowParity i)).offset (rowOffset n m ds i)).finalExit
        pInitial true (probeTail ds i)).1 = _
      set_option backward.isDefEq.respectTransparency false in
        rw [offset_finalExit]
      rfl
    rw [hq, hfinal]
    simp [Position.translate_apply, rowOffset, pos] <;> omega

/-- Every possible reset write has the certified absolute y bounds. -/
theorem reset_effect_y (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i r : ℕ)
    (q : Position 3)
    (hq : q ∈ (resetEffectAt S (rowOffset n m ds i) (rowParity i) r).mayWrite) :
    17 * ((i : ℤ) + 1) - 1 ≤ q 1 ∧ q 1 ≤ 17 * ((i : ℤ) + 1) + 25 := by
  obtain ⟨k, a, c, hc, _, heq⟩ := reset_effect_cell S _ _ _ q hq
  have h := reset_y_bounds (rowParity i) ⟨k.val, by omega⟩ c hc
  rw [heq, row_cell_y]
  omega

/-- Every reset vacancy, including the reset exit, has the y bounds. -/
theorem reset_need_y (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i r : ℕ)
    (q : Position 3)
    (hq : q ∈ (resetNeedAt S (rowOffset n m ds i) (rowParity i) r).vacant) :
    17 * ((i : ℤ) + 1) - 1 ≤ q 1 ∧ q 1 ≤ 17 * ((i : ℤ) + 1) + 25 := by
  obtain ⟨k, a, c, hc, _, heq⟩ := reset_need_cell S _ _ _ q hq
  have h := reset_y_bounds (rowParity i) k c hc
  rw [heq, row_cell_y]
  omega

/-- Probe writes cannot meet a probe vacancy two or more rows later. -/
theorem probe_probe_distant (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i + 2 ≤ j) :
    Disjoint (probeEffect S n m ds i).mayWrite
      ((rowDriver n m ds j).cutVacant pInitial true (probeTail ds j)) := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  have hp' := probe_effect_y S n m ds i q hp
  have hq' := probe_need_y S n m ds j q hq
  omega

/-- Probe writes cannot meet a reset vacancy two or more rows later. -/
theorem probe_reset_distant (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i + 2 ≤ j) :
    Disjoint (probeEffect S n m ds i).mayWrite
      (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  have hp' := probe_effect_y S n m ds i q hp
  have hq' := reset_need_y S n m ds j _ q hq
  omega

/-- Reset writes cannot meet a probe vacancy two or more rows later. -/
theorem reset_probe_distant (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i + 2 ≤ j) :
    Disjoint (resetEffectAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).mayWrite
      ((rowDriver n m ds j).cutVacant pInitial true (probeTail ds j)) := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  have hp' := reset_effect_y S n m ds i _ q hp
  have hq' := probe_need_y S n m ds j q hq
  omega

/-- Reset writes cannot meet a reset vacancy two or more rows later. -/
theorem reset_reset_distant (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i + 2 ≤ j) :
    Disjoint (resetEffectAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).mayWrite
      (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  have hp' := reset_effect_y S n m ds i _ q hp
  have hq' := reset_need_y S n m ds j _ q hq
  omega

/-- One absolute row translation is exactly the local `upCell` operation. -/
theorem row_cell_succ (n m : ℕ) (ds : List Bool) (i : ℕ) (a : ℤ) (c : Cell) :
    Position.translate (rowOffset n m ds (i + 1)) (cp a c) =
      Position.translate (rowOffset n m ds i) (cp a (Tile.Construction.Probe.RowChain.upCell
          c)) := by
  rw [rowOffset_succ]
  funext z
  fin_cases z <;>
    simp [Position.translate_apply, cp, cellPos, addCell, col,
        Tile.Construction.Probe.RowChain.upCell, pos] <;> ring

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

/-- The two actual reset class locations imply the finite reset/reset
certificate's restrictions; they exclude the intentional cap overlaps. -/
theorem reset_reset_columns {r k k' : ℕ} {a b : ℤ}
    (ha : resetColumn r k a) (hb : resetColumn r k' b) :
    resetResetColumns k k' (b - a) = true := by
  unfold resetResetColumns
  split_ifs with h20 h3
  · have ha' := ha.2.2.2.1 h20.1
    have hb' := hb.2.2.1 (Or.inl h20.2)
    simp only [decide_eq_true_eq]
    omega
  · have ha' := ha.2.2.2.2 (Or.inl h3.1)
    have hb' := hb.1
    simp only [decide_eq_true_eq]
    omega
  · rfl

/-- A probe's actual writes miss every required vacancy of the next reset.
Both schedules have the same width by `probeTail_length_succ`. -/
theorem probe_next_reset_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ) :
    Disjoint (probeEffect S n m ds i).mayWrite
      (resetNeedAt S (rowOffset n m ds (i + 1)) (rowParity (i + 1))
        (probeTail ds (i + 1)).length).vacant := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  obtain ⟨j, hj, g, c, hc, hp⟩ := probe_effect_cell S n m ds i q hp
  obtain ⟨k, b, d, hd, hb, hq⟩ := reset_need_cell S _ _ _ q hq
  have hb' : resetColumn (probeTail ds i).length k b := by
    simpa only [probeTail_length_succ] using hb
  have heq := hp.symm.trans hq
  rw [row_cell_succ] at heq
  have heq' := Position.translate_injective (rowOffset n m ds i) heq
  exact sepX_sound (probe_next_reset_sep (rowParity (i + 1)) g k) hc
    (List.mem_map.mpr ⟨d, hd, rfl⟩) (probe_reset_columns hj hb') heq'

/-- A reset's actual writes miss the following reset's schedule and exit.
The earlier handoff is excluded from the effect, as required by the ledger. -/
theorem reset_next_reset_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ) :
    Disjoint (resetEffectAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).mayWrite
      (resetNeedAt S (rowOffset n m ds (i + 1)) (rowParity (i + 1))
        (probeTail ds (i + 1)).length).vacant := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  obtain ⟨k, a, c, hc, ha, hp⟩ := reset_effect_cell S _ _ _ q hp
  obtain ⟨k', b, d, hd, hb, hq⟩ := reset_need_cell S _ _ _ q hq
  have hb' : resetColumn (probeTail ds i).length k' b := by
    simpa only [probeTail_length_succ] using hb
  have heq := hp.symm.trans hq
  rw [row_cell_succ] at heq
  have heq' := Position.translate_injective (rowOffset n m ds i) heq
  exact sepX_sound (reset_next_reset_sep (rowParity i) (rowParity (i + 1)) k k') hc
    (List.mem_map.mpr ⟨d, hd, rfl⟩) (reset_reset_columns ha hb') heq'

/-- Every nonempty field remains nonempty, so the word written by row `i`
is precisely the input of row `i+1`.  No artificial read-bit premise is used. -/
theorem prun_row_word (ds : List Bool) (hds : ds ≠ []) (i : ℕ) :
    (prun pInitial (true :: probeTail ds i)).1 = true :: probeTail ds (i + 1) := by
  have hne : rowWord ds i ≠ [] := by
    intro heq
    have hl := rowWord_length ds i
    rw [heq, List.length_nil] at hl
    exact hds (List.length_eq_zero_iff.mp hl.symm)
  change (prun pInitial (probeWord (rowWord ds i))).1 = probeWord (rowWord ds (i + 1))
  rw [probe_pass_word _ hne]
  rfl

/-- A reset cell misses each next-row geometry at the actual station column.
The four finite cases reuse the existing one-row chain certificates. -/
theorem reset_next_probe_cell_ne (p : Parity) (r : ℕ) (k : Fin 4) (a : ℤ)
    (c : Cell) (hc : c ∈ resetClassCells p k) (ha : resetColumn r k a)
    (g : Fin 8) (j : ℕ) (hj : j ≤ r) (d : Cell) (hd : d ∈ pgCells g) :
    cp a c ≠ cp (-(j : ℤ)) (upCell d) := by
  have hd' : upCell d ∈ upCells g := List.mem_map.mpr ⟨d, hd, rfl⟩
  fin_cases k
  · apply sepX_sound (sep_tail_next p g) hc hd'
    have ha' := ha.2.2.1 (Or.inl rfl)
    simp only [decide_eq_true_eq]
    omega
  · apply sepX_sound (sep_colFirst_next p g) hc hd'
    have ha' := ha.2.2.1 (Or.inr rfl)
    simp only [decide_eq_true_eq]
    omega
  · exact sepX_sound (sep_colMid_next p g) hc hd' rfl
  · apply sepX_sound (sep_head_next p g) hc hd'
    have ha' := ha.2.2.2.2 (Or.inl rfl)
    simp only [decide_eq_true_eq]
    omega

/-- Reset writes miss the next row's final handoff.  The middle-column
exception is excluded by the strict westward column bound. -/
theorem reset_next_final_cell_ne (p : Parity) (r : ℕ) (k : Fin 4) (a : ℤ)
    (c : Cell) (hc : c ∈ resetClassCells p k) (ha : resetColumn r k a) :
    cp a c ≠ cp 0 finalCell := by
  fin_cases k
  · exact sepX_sound (sep_tail_final p) hc (List.mem_singleton_self _) rfl
  · exact sepX_sound (sep_colFirst_final p) hc (List.mem_singleton_self _) rfl
  · apply sepX_sound (sep_colMid_final p) hc (List.mem_singleton_self _)
    apply bne_iff_ne.mpr
    have ha' := ha.2.2.2.1 rfl
    omega
  · exact sepX_sound (sep_head_final p) hc (List.mem_singleton_self _) rfl

/-- The reset's actual writes miss all successor-probe vacancies, including
the handoff.  The cap and parent produced by the reset are occupied needs. -/
theorem reset_next_probe_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool) (i : ℕ) :
    Disjoint (resetEffectAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).mayWrite
      ((rowDriver n m ds (i + 1)).cutVacant pInitial true (probeTail ds (i + 1))) := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  obtain ⟨k, a, c, hc, ha, hp⟩ := reset_effect_cell S _ _ _ q hp
  rcases cutVacant_cases (rowDriver n m ds (i + 1)) S pInitial true
    (probeTail ds (i + 1)) q hq with ⟨pl, hpl, hq⟩ | hq
  · obtain ⟨j, hj, g, d, hd, hpos⟩ := probe_schedule_cell S n m ds (i + 1) pl hpl
    have hj' : j ≤ (probeTail ds i).length := by
      simpa only [probeTail_length_succ] using hj
    have heq := hp.symm.trans (hq.trans hpos)
    rw [row_cell_succ] at heq
    exact reset_next_probe_cell_ne (rowParity i) _ k a c hc ha g j hj' d hd
      (Position.translate_injective (rowOffset n m ds i) heq)
  · rw [row_final_position, row_cell_succ] at hq
    change q = Position.translate (rowOffset n m ds i) (cp 0 finalCell) at hq
    exact reset_next_final_cell_ne (rowParity i) _ k a c hc ha
      (Position.translate_injective (rowOffset n m ds i) (hp.symm.trans hq))

/-- Probe writes miss successor-probe vacancies.  At a shared station column,
`stations_align` proves the next read equals the earlier write; at different
columns the finite geometry certificate needs no bit restriction. -/
theorem probe_next_probe_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (hds : ds ≠ []) (i : ℕ) :
    Disjoint (probeEffect S n m ds i).mayWrite
      ((rowDriver n m ds (i + 1)).cutVacant pInitial true (probeTail ds (i + 1))) := by
  apply Finset.disjoint_left.mpr
  intro q hp hq
  rcases cutVacant_cases (rowDriver n m ds (i + 1)) S pInitial true
    (probeTail ds (i + 1)) q hq with ⟨pl, hpl, hq⟩ | hq
  · obtain ⟨pl₀, hpl₀, hpos₀⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨t₀, ht₀, c, hc, hcpos⟩ := probe_schedule_station S n m ds i pl₀ hpl₀
    obtain ⟨t, ht, d, hd, hdpos⟩ := probe_schedule_station S n m ds (i + 1) pl hpl
    rw [rowParity_succ] at ht hd
    have ht' : t ∈ ((probeDriver (rowParity i).flip).offset (pos 0 17 0)).stations
        pInitial (prun pInitial (true :: probeTail ds i)).1 := by
      set_option backward.isDefEq.respectTransparency false in
        rw [offset_stations, prun_row_word ds hds i]
      exact ht
    have heq := hcpos.symm.trans (hpos₀.trans (hq.trans hdpos))
    rw [row_cell_succ] at heq
    have hd' : upCell d ∈ upCells (pgeoOf (rowParity i).flip t.1 t.2.1) :=
      List.mem_map.mpr ⟨d, hd, rfl⟩
    have hsep := sep_row_next ⟨pgeoOf (rowParity i) t₀.1 t₀.2.1,
        pgeoOf_lt (rowParity i) t₀.1 t₀.2.1⟩
      ⟨pgeoOf (rowParity i).flip t.1 t.2.1, pgeoOf_lt (rowParity i).flip t.1 t.2.1⟩
    refine sepX_sound hsep hc hd' ?_ (Position.translate_injective (rowOffset n m ds i) heq)
    show chainOK (pgeoOf (rowParity i) t₀.1 t₀.2.1)
      (pgeoOf (rowParity i).flip t.1 t.2.1) _ = true
    by_cases hl : t₀.2.2.length = t.2.2.length
    · have hbit := stations_align (rowParity i) (rowParity i).flip (pos 0 17 0)
        (probeTail ds i) pInitial pInitial true t₀ ht₀ t ht' hl
      obtain ⟨hp₀, _⟩ := pgeoOf_parts (rowParity i) t₀.1 t₀.2.1
      obtain ⟨hp₁, hb₁⟩ := pgeoOf_parts (rowParity i).flip t.1 t.2.1
      unfold chainOK
      set_option backward.isDefEq.respectTransparency false in
        rw [hl, sub_self, hp₀, hp₁, hb₁, gOut_pgeoOf, hbit]
      cases hpar : rowParity i <;> cases (pdelta t₀.1 t₀.2.1).1 <;> decide
    · unfold chainOK
      rw [Bool.or_eq_true]
      apply Or.inl
      apply bne_iff_ne.mpr
      omega
  · obtain ⟨j, _, g, c, hc, hp⟩ := probe_effect_cell S n m ds i q hp
    rw [row_final_position, row_cell_succ] at hq
    change q = Position.translate (rowOffset n m ds i) (cp 0 finalCell) at hq
    exact sepX_sound (sep_row_final g) hc (List.mem_singleton_self _) rfl
      (Position.translate_injective (rowOffset n m ds i) (hp.symm.trans hq))

/-- Every earlier probe write misses every later probe vacancy, with the
word relation derived from the nonempty value field. -/
theorem probe_later_probe_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (hds : ds ≠ []) (i j : ℕ) (hij : i < j) :
    Disjoint (probeEffect S n m ds i).mayWrite
      ((rowDriver n m ds j).cutVacant pInitial true (probeTail ds j)) := by
  by_cases hs : j = i + 1
  · subst j
    exact probe_next_probe_disjoint S n m ds hds i
  · exact probe_probe_distant S n m ds i j (by omega)

/-- Every earlier reset write misses every later probe vacancy. -/
theorem reset_later_probe_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i < j) :
    Disjoint (resetEffectAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).mayWrite
      ((rowDriver n m ds j).cutVacant pInitial true (probeTail ds j)) := by
  by_cases hs : j = i + 1
  · subst j
    exact reset_next_probe_disjoint S n m ds i
  · exact reset_probe_distant S n m ds i j (by omega)

/-- A probe write misses the required vacancies of every strictly later
reset, combining the successor certificate with the y-bound argument. -/
theorem probe_later_reset_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i < j) :
    Disjoint (probeEffect S n m ds i).mayWrite
      (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant := by
  by_cases hs : j = i + 1
  · subst j
    exact probe_next_reset_disjoint S n m ds i
  · exact probe_reset_distant S n m ds i j (by omega)

/-- A reset write misses the required vacancies of every strictly later
reset; only the concrete row indices and schedules occur in the statement. -/
theorem reset_later_reset_disjoint (S : System 3 Label) (n m : ℕ) (ds : List Bool)
    (i j : ℕ) (hij : i < j) :
    Disjoint (resetEffectAt S (rowOffset n m ds i) (rowParity i) (probeTail ds i).length).mayWrite
      (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant := by
  by_cases hs : j = i + 1
  · subst j
    exact reset_next_reset_disjoint S n m ds i
  · exact reset_reset_distant S n m ds i j (by omega)

end Tile.Construction.Probe.RowHistorySeparation



end

-- source: Tile.Construction.Probe.RowsAllCuts
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowsAllCuts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowLedger Tile.Construction.Probe.RowTransport

open Tile.Construction.Chain.ProbeCut

open Tile.Construction.Probe.RowHistorySeparation

open Tile.Construction.Probe.LedgerChainSeparation

/-- Grouping the two schedules takes the union of their write sets. -/
theorem roundEffect_mayWrite (S : System 3 Label) (n m : ℕ) (ds : List Bool) (k : ℕ) :
    (roundEffect S n m ds k).mayWrite = (probeEffect S n m ds k).mayWrite ∪
      (resetEffectAt S (rowOffset n m ds k) (rowParity k) (probeTail ds k).length).mayWrite := by
  simp only [roundEffect, roundSchedule, scheduleEffect, probeEffect,
      Tile.Construction.Passes.Driver.Driver.passCells,
    resetEffectAt, probeWord_eq_cons_tail, List.map_append, List.toFinset_append]

/-- The whole earlier round misses both kinds of later required vacancy.
The four disjointness facts are derived from the concrete geometry lemmas. -/
theorem earlier_write_disjoint_later_vacant (S : System 3 Label) (n m : ℕ)
    (ds : List Bool) (hds : ds ≠ []) (i j : ℕ) (hij : i < j) :
    Disjoint (roundEffect S n m ds i).mayWrite
      ((rowDriver n m ds j).cutVacant pInitial true (probeTail ds j) ∪
        (resetNeedAt S (rowOffset n m ds j) (rowParity j) (probeTail ds j).length).vacant) := by
  rw [roundEffect_mayWrite, Finset.disjoint_union_left,
    Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨probe_later_probe_disjoint S n m ds hds i j hij,
      probe_later_reset_disjoint S n m ds i j hij⟩,
    ⟨reset_later_probe_disjoint S n m ds i j hij,
      reset_later_reset_disjoint S n m ds i j hij⟩⟩

end Tile.Construction.Probe.RowsAllCuts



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

end Tile.Construction.Reset.Nodup



end

-- source: Tile.Construction.Prefix.ProbeTailSchedVacNeed
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSchedVacNeed

open Tile.ATAM Tile.Geometry

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.RowsRegionalComplete

open Tile.Construction.Probe.ScheduleIdx

/-- Every placement of a pass lies in the `cutVacant` of its entry cut. -/
theorem passSchedule_mem_cutVacant {d : ℕ} {L : Type*} [DecidableEq L]
    (D : Driver d L) (S : System d L) (s : D.State) (b : Bool) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ D.passSchedule S s (b :: w)) :
    pl.position ∈ D.cutVacant s b w := by
  obtain ⟨t, ht, m, hm, rfl⟩ := (D.mem_passSchedule S s (b :: w) pl).mp hpl
  refine Finset.mem_union_left _ (mem_listUnion.mpr ⟨t, ht, ?_⟩)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem hm))

end Tile.Construction.Prefix.ProbeTailSchedVacNeed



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

open Tile.Construction.Probe.LedgerChainSeparation

open Tile.Construction.Probe.RowHistorySeparation

open Tile.Construction.Reset.Nodup

/-- Prove membership with the schedule abstract, before specialization. -/
theorem schedule_mem_mayWrite
    (S : System 3 Label) (schedule : List S.Placement)
    (pl : S.Placement) (hp : pl ∈ schedule) :
    pl.position ∈ (scheduleEffect S schedule).mayWrite := by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨pl, hp, rfl⟩)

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

/-- The exact chain effect contains every chain placement. -/
theorem chain_mem_effect (S : System 3 Label) (C M : ℕ)
    (pl : S.Placement)
    (hp : pl ∈ (walkMoves C M).map (Move.toPlacement S)) :
    pl.position ∈ (chainEffect C M).mayWrite := by
  obtain ⟨mv, hm, rfl⟩ := List.mem_map.mp hp
  change mv.1 ∈ ((walkMoves C M).map Prod.fst).toFinset
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hm)

/-- An exact round's write effect contains all its actual placements. -/
theorem round_mem_effect (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (i : ℕ) (pl : S.Placement)
    (hp : pl ∈ roundSchedule S C M ds i) :
    pl.position ∈ (roundEffect S C M ds i).mayWrite := by
  exact schedule_mem_mayWrite S (roundSchedule S C M ds i) pl hp

/-- Every PROBE pass is part of its initial vacant need. -/
theorem probe_mem_cut (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (i : ℕ) (pl : S.Placement)
    (hp : pl ∈ (rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i))) :
    pl.position ∈ (rowDriver C M ds i).cutVacant pInitial true
      (probeTail ds i) := by
  exact Tile.Construction.Prefix.ProbeTailSchedVacNeed.passSchedule_mem_cutVacant
    (d := 3) (L := Label)
    (rowDriver C M ds i) S pInitial true (probeTail ds i) pl
    (probe_mem_cons S C M ds i pl hp)

/-- Every reset placement is in the same row's declared vacant need. -/
theorem reset_mem_need (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (i : ℕ) (pl : S.Placement)
    (hp : pl ∈ resetScheduleAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length) :
    pl.position ∈ (resetNeedAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length).vacant := by
  exact Finset.mem_union_left _
    (List.mem_toFinset.mpr (List.mem_map_of_mem hp))

/-- Chain cells cannot occur in any later row's PROBE schedule. The
    first row uses the actual native word-length coupling; higher rows
    use the committed vertical separation. -/
theorem chain_probe_ne (S : System 3 Label) (C M : ℕ)
    (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (x y : S.Placement)
    (hx : x ∈ (walkMoves C M).map (Move.toPlacement S))
    (hy : y ∈ (rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i))) :
    x.position ≠ y.position := by
  have hw := chain_mem_effect S C M x hx
  have hv := probe_mem_cut S C M ds i y hy
  intro he
  rw [← he] at hv
  by_cases hi : i = 0
  · subst i
    exact chain_write_miss_probe0 C M ds hlen _ hw hv
  · exact chain_write_miss_probe_later C M ds hlen i
      (by omega) _ hw hv

/-- Chain cells cannot occur in any reset schedule, including row zero. -/
theorem chain_reset_ne (S : System 3 Label) (C M : ℕ)
    (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (x y : S.Placement)
    (hx : x ∈ (walkMoves C M).map (Move.toPlacement S))
    (hy : y ∈ resetScheduleAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length) :
    x.position ≠ y.position := by
  have hw := chain_mem_effect S C M x hx
  have hv := reset_mem_need S C M ds i y hy
  intro he
  rw [← he] at hv
  by_cases hi : i = 0
  · subst i
    exact chain_write_miss_reset0 S C M ds hlen _ hw hv
  · exact chain_write_miss_reset_later S C M ds hlen i
      (by omega) _ hw hv

/-- The chain never intersects one whole PROBE+reset round. -/
theorem chain_round_ne (S : System 3 Label) (C M : ℕ)
    (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (x y : S.Placement)
    (hx : x ∈ (walkMoves C M).map (Move.toPlacement S))
    (hy : y ∈ roundSchedule S C M ds i) :
    x.position ≠ y.position := by
  rcases List.mem_append.mp hy with hy | hy
  · exact chain_probe_ne S C M ds hlen i x y hx hy
  · exact chain_reset_ne S C M ds hlen i x y hx hy

/-- Earlier round writes miss every later round write, since the latter is
    contained in the later probe/reset cut's vacant need. -/
theorem earlier_round_ne (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (hds : ds ≠ [])
    (i j : ℕ) (hij : i < j)
    (x y : S.Placement)
    (hx : x ∈ roundSchedule S C M ds i)
    (hy : y ∈ roundSchedule S C M ds j) :
    x.position ≠ y.position := by
  have hw := round_mem_effect S C M ds i x hx
  have hv : y.position ∈
      (rowDriver C M ds j).cutVacant pInitial true (probeTail ds j) ∪
      (resetNeedAt S (rowOffset C M ds j)
        (rowParity j) (probeTail ds j).length).vacant := by
    rcases List.mem_append.mp hy with hprobe | hreset
    · exact Finset.mem_union_left _ (probe_mem_cut S C M ds j y hprobe)
    · exact Finset.mem_union_right _ (reset_mem_need S C M ds j y hreset)
  have hd := earlier_write_disjoint_later_vacant S C M ds hds i j hij
  intro he
  apply (Finset.disjoint_left.mp hd) hw
  rwa [he]

/-- Earlier round writes miss the final PROBE pass by the same certified
    geometry, including the immediately preceding reset. -/
theorem earlier_round_probe_ne (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (hds : ds ≠ [])
    (i j : ℕ) (hij : i < j) (x y : S.Placement)
    (hx : x ∈ roundSchedule S C M ds i)
    (hy : y ∈ (rowDriver C M ds j).passSchedule S pInitial
      (probeWord (rowWord ds j))) :
    x.position ≠ y.position := by
  have hw := round_mem_effect S C M ds i x hx
  have hv := probe_mem_cut S C M ds j y hy
  have hd := earlier_write_disjoint_later_vacant S C M ds hds i j hij
  intro he
  apply (Finset.disjoint_left.mp hd) hw
  rw [he]
  exact Finset.mem_union_left _ hv

/-- The initial chain has distinct positions, by the exact committed
    chain_fresh result (the unplaced exit is excluded). -/
theorem chain_positions_nodup (S : System 3 Label) (C M : ℕ) :
    ((((walkMoves C M).map (Move.toPlacement S)).map
      (fun p => p.position))).Nodup := by
  have hfull := (chain_fresh C M).1
  rw [route_full, List.map_append] at hfull
  have hchain := (List.nodup_append.mp hfull).1
  simpa only [List.map_map, Function.comp_def,
    Move.toPlacement_position] using hchain

/-- Every entry prefix member belongs to the chain or one earlier
    continuing round. This is independent of any run witness. -/
theorem entrySchedule_cases (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) :
    ∀ k (pl : S.Placement), pl ∈ entrySchedule S C M ds k →
      pl ∈ (walkMoves C M).map (Move.toPlacement S) ∨
        ∃ i, i < k ∧ pl ∈ roundSchedule S C M ds i := by
  intro k
  induction k with
  | zero =>
      intro pl hp
      exact Or.inl hp
  | succ k ih =>
      intro pl hp
      change pl ∈ entrySchedule S C M ds k ++
        roundSchedule S C M ds k at hp
      rcases List.mem_append.mp hp with hp | hp
      · rcases ih pl hp with hc | ⟨j,hj,hr⟩
        · exact Or.inl hc
        · exact Or.inr ⟨j, by omega, hr⟩
      · exact Or.inr ⟨k, by omega, hp⟩

/-- No duplicate position anywhere in an entry prefix. Every pair
    of chronological stages is handled by a source separation result. -/
theorem entrySchedule_positions_nodup (S : System 3 Label)
    (hphysics : S.glue = Tile.Checker.TreeStock.physics labelCount)
    (C M : ℕ) (ds : List Bool) (hds : ds ≠ [])
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    ∀ k, k ≤ val ds →
      ((entrySchedule S C M ds k).map (fun pl => pl.position)).Nodup := by
  intro k
  induction k with
  | zero =>
      intro _
      exact chain_positions_nodup S C M
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hround := round_positions_nodup S hphysics C M ds k
      change ((entrySchedule S C M ds k ++
        roundSchedule S C M ds k).map (fun pl => pl.position)).Nodup
      exact positions_nodup_append S _ _ hprev hround (by
        intro x hx y hy
        rcases entrySchedule_cases S C M ds k x hx with hc | ⟨i,hi,hr⟩
        · exact chain_round_ne S C M ds hlen k x y hc hy
        · exact earlier_round_ne S C M ds hds i k hi x y hr hy)

/-- Whole P5 chronology: chain + every continuing PROBE/reset round
    + the final PROBE pass, with NO repeated physical position. -/
theorem completeSchedule_positions_nodup (S : System 3 Label)
    (hphysics : S.glue = Tile.Checker.TreeStock.physics labelCount)
    (C M : ℕ) (ds : List Bool)
    (hds : ds ≠ [])
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    ((completeSchedule S C M ds).map
      (fun pl => pl.position)).Nodup := by
  have hprefix := entrySchedule_positions_nodup S hphysics C M ds
    hds hlen (val ds) le_rfl
  have hfinal : (((rowDriver C M ds (val ds)).passSchedule S pInitial
      (probeWord (rowWord ds (val ds)))).map
        (fun pl => pl.position)).Nodup :=
    probe_positions_nodup_offset S (rowParity (val ds))
      (rowOffset C M ds (val ds)) _ _
  exact positions_nodup_append S _ _ hprefix hfinal (by
    intro x hx y hy
    rcases entrySchedule_cases S C M ds (val ds) x hx with hc | ⟨i,hi,hr⟩
    · exact chain_probe_ne S C M ds hlen (val ds) x y hc hy
    · exact earlier_round_probe_ne S C M ds hds i (val ds) hi x y hr hy)

end Tile.Construction.Passes.Lift.WholeSchedule



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Model.ServiceModel
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceModel

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (place)

variable {SL : Type} [DecidableEq SL] {TT : Type}

theorem centred_at (n : ℕ) (q : Position 3) (w : Pt) :
    centred n q (Tile.Construction.Chain.RetentionCommit.at_ n q w) = w := by
  obtain ⟨w1, w2, w3⟩ := w
  simp [centred, Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Chain.RetentionHome.vec]

end Tile.Construction.Model.ServiceModel



end

-- source: Tile.Construction.Intake.TailRuns
section

open Tile.Construction.Return.RetNativeJ (rotD rotP claimPos)

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Intake.TailRuns

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

section Coupling

open Tile.Construction.Probe.Word (val)

open Tile.Construction.Model.Params (paddedBitsLE)

/-- The value of padded little-endian digits. -/
theorem val_paddedBitsLE : ∀ (w v : ℕ), val (paddedBitsLE w v) = v % 2 ^ w
  | 0, v => by simp [paddedBitsLE, val, Nat.mod_one]
  | w + 1, v => by
      simp only [paddedBitsLE, val]
      rw [val_paddedBitsLE w (v / 2), pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

/-- **The height fits its width** (the width fixed point). -/
theorem heightR5_lt (n : ℕ) : Tile.Construction.Model.Scale.heightR5 n < 2 ^
    (Tile.Construction.Model.Scale.widths n).2 := by
  have hf := congrArg Prod.snd (Tile.Construction.Model.Scale.widths_fixed n)
  simp only [Tile.Construction.Model.Scale.widthStep] at hf
  have hs := Nat.lt_size_self (Tile.Construction.Model.Scale.heightR5 n)
  have hle : Nat.size (Tile.Construction.Model.Scale.heightR5 n) ≤
      (Tile.Construction.Model.Scale.widths n).2 := by
    rw [← hf]; exact le_max_right _ _
  exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hle)

/-- **The delivered probe digits encode the block height.** -/
theorem val_seedProbe (n : ℕ) :
    val (Tile.Construction.Seed.MacroSeedWord.seedProbe n) =
        Tile.Construction.Model.Scale.heightR5 n := by
  rw [Tile.Construction.Seed.MacroSeedWord.seedProbe, val_paddedBitsLE]
  exact Nat.mod_eq_of_lt (heightR5_lt n)

end Coupling

section Bridge

open Tile.Construction.Race.Race55Source (aIn aOut nativeTile)

open Tile.Construction.Intake.TailConcrete (apexOff apexTile)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

open Tile.Construction.Passes.Choice (Entry)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Bridge

end Tile.Construction.Intake.TailRuns



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem at_inj (n : ℕ) (D : Position 3) {w w' : Tile.Construction.Model.Scale.Pt}
    (h : at_ n D w = at_ n D w') :
    w = w' := by
  rw [← Tile.Construction.Model.ServiceModel.centred_at n D w, h,
      Tile.Construction.Model.ServiceModel.centred_at]

/-- A lane point of the context is the centred point of the turned lane offset. -/
theorem place_eq_at (context : ReceiverContext code) (q : Position 3) :
    context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
        context.receiver)
      (rotSide (opp context.side) (gX code.tiles.length + q 0 + 1,
        gY code.tiles.length + q 1 - 1, q 2)) := by
  unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
      Tile.Construction.Intake.Lane.lanePt
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  rfl

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at at_inj)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem rotSide_inj (k : Fin 4) {u v : Tile.Construction.Model.Scale.Pt}
    (h : rotSide k u = rotSide k v) : u = v := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  fin_cases k <;> simp [rotSide] at h ⊢ <;> omega

/-- The context's lane placement is injective. -/
theorem place_inj (context : ReceiverContext code) {q q' : Position 3}
    (h : context.place q = context.place q') : q = q' := by
  rw [place_eq_at, place_eq_at] at h
  have h' := rotSide_inj _ (at_inj _ _ h)
  simp only [Prod.mk.injEq] at h'
  funext i
  fin_cases i
  · show q 0 = q' 0; omega
  · show q 1 = q' 1; omega
  · show q 2 = q' 2; omega

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Intake.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.OwnIntakeRet (place_inj)

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.ProbeTailLawU (refP5 refP5_glue)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem map_get_comp {α β : Type} (l : List α) (f : Fin l.length → β) (g : β → α)
    (hf : ∀ i, g (f i) = l.get i) : ((List.finRange l.length).map f).map g = l := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    rw [hf]
    rfl

theorem finRange_flatMap {α : Type} :
    ∀ (L : ℕ) (F : ℕ → List α),
      (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

theorem row_move (c : ReceiverContext code) (row : Fin (c.height+1)) :
    ((List.finRange (c.probeMoves hcode hseed row).length).map
        (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ++
      resetRolesAt hcode hseed c row).map ReceiverRole.move =
      rowMoves hcode hseed c row.val := by
  rw [List.map_append, map_get_comp (c.probeMoves hcode hseed row)
    (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ReceiverRole.move
    (fun _ => rfl)]
  unfold resetRolesAt rowMoves
  by_cases h : row.val < c.height
  · rw [dif_pos h, if_pos h, map_get_comp (c.resetMoves hcode hseed ⟨row.val,h⟩)
      (fun i => (ReceiverRole.reset ⟨row.val,h⟩ i : ReceiverRole hcode hseed c))
      ReceiverRole.move (fun _ => rfl)]
    unfold ReceiverContext.probeMoves ReceiverContext.resetMoves
    rfl
  · rw [dif_neg h, if_neg h, List.map_nil]
    unfold ReceiverContext.probeMoves
    rfl

theorem rows_move (c : ReceiverContext code) :
    ((List.finRange (c.height+1)).flatMap fun row =>
        (List.finRange (c.probeMoves hcode hseed row).length).map
          (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ++
          resetRolesAt hcode hseed c row).map ReceiverRole.move =
      (List.range (c.height+1)).flatMap (rowMoves hcode hseed c) := by
  rw [List.map_flatMap, ← finRange_flatMap]
  congr 1
  funext row
  exact row_move c row

theorem rows_range (c : ReceiverContext code) :
    ∀ k, k ≤ c.height →
      (List.range k).flatMap (rowMoves hcode hseed c) =
        ((List.range k).flatMap (Tile.Construction.Probe.TailSchedule.roundScheduleS
            (simulator code hcode hseed)
          c.side c.C c.M c.fields.ds)).map (laneMove hcode hseed c)
  | 0, _ => by simp
  | k+1, hk => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, rows_range c k (by omega),
      List.map_append]
    refine congrArg₂ (· ++ ·) rfl ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold rowMoves Tile.Construction.Probe.TailSchedule.roundScheduleS ReceiverContext.probeWord
    rw [if_pos (by omega : k < c.height), List.map_append]

theorem entry_eq (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    ∀ k, Tile.Construction.Probe.TailSchedule.entryScheduleS S s n m ds k =
      Tile.Construction.Probe.TailSchedule.entryScheduleS S s n m ds 0 ++
        (List.range k).flatMap (Tile.Construction.Probe.TailSchedule.roundScheduleS S s n m ds)
  | 0 => by simp
  | k+1 => by
    show Tile.Construction.Probe.TailSchedule.entryScheduleS S s n m ds k ++
      Tile.Construction.Probe.TailSchedule.roundScheduleS S s n m ds k = _
    rw [entry_eq S s n m ds k, List.range_succ, List.flatMap_append, List.append_assoc]
    simp

theorem chain_eq (c : ReceiverContext code) :
    c.chainMoves = (Tile.Construction.Probe.TailSchedule.entryScheduleS (simulator code hcode hseed)
        c.side c.C c.M
      c.fields.ds 0).map (laneMove hcode hseed c) := by
  unfold ReceiverContext.chainMoves
  simp only [Tile.Construction.Probe.TailSchedule.entryScheduleS, List.map_map]
  rfl

theorem height_val (c : ReceiverContext code) : Tile.Construction.Probe.Word.val c.fields.ds =
    c.height := by
  rw [c.probe_eq, receiverProbe_eq, Tile.Construction.Intake.TailRuns.val_seedProbe]
  show _ = receiverHeight _
  rw [receiverHeight_eq]

/-- **The P5 part of `I(c)` is the structural complete chronology in the lane.** -/
theorem p5_move (c : ReceiverContext code) :
    (p5Roles hcode hseed c).map ReceiverRole.move =
      (Tile.Construction.Probe.TailSchedule.completeScheduleS (simulator code hcode hseed) c.side
          c.C c.M
        c.fields.ds).map (laneMove hcode hseed c) := by
  unfold p5Roles
  rw [List.map_append, map_get_comp c.chainMoves
    (fun i => (ReceiverRole.chain i : ReceiverRole hcode hseed c)) ReceiverRole.move
    (fun _ => rfl), rows_move, List.range_succ,
    List.flatMap_append, rows_range c c.height le_rfl]
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  rw [height_val c, entry_eq, List.map_append, List.map_append, ← chain_eq c]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rowMoves,
    lt_self_iff_false, if_false, List.append_assoc, ReceiverContext.probeWord]

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Apex

theorem p5_nodup_proof (c : ReceiverContext code) :
    ((p5Roles hcode hseed c).map (fun r => r.move.1)).Nodup := by
  have h1 : (p5Roles hcode hseed c).map (fun r => r.move.1) =
      ((p5Roles hcode hseed c).map ReceiverRole.move).map Prod.fst := by
    rw [List.map_map]
    rfl
  rw [h1, p5_move, List.map_map]
  have h2 : (Prod.fst ∘ laneMove hcode hseed c) = c.place ∘ System.Placement.position := rfl
  rw [h2, ← List.map_map, Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _ refP5]
  refine List.Nodup.map (fun _ _ h => place_inj c h) ?_
  exact Tile.Construction.Passes.Lift.WholeSchedule.completeSchedule_positions_nodup refP5
      refP5_glue c.C c.M c.fields.ds
    c.fields.digits_nonempty c.fields.probe_length

end

end Tile.Construction.Intake.Sites



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.Sites in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Progress.CaseHeadNoClaim in
open Tile.Construction.Model.ServiceInstallLayout (opp) in
open Tile.Construction.Chain.RetentionHome (Lz hz) in
open Tile.Construction.Native.ProbeTailLawU (refP5) in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Return.RetNativeJ in
open Tile.Construction.Return.Generated in
open Tile.Construction.Return.WinnerReturnForced in
open Tile.Construction.Prefix.ReaderRetFrame (retBase) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (c : ReceiverContext code),
    ((p5Roles hcode hseed c).map (fun r => r.move.1)).Nodup :=
  @Tile.Construction.Intake.Sites.p5_nodup_proof
end
