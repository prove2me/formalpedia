-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.PiecesConsistent.repairedNew_placed_positions_nodup
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:26:19.585098+00:00
-- url     : https://prove2.me/submissions/15cf122e-2978-44a7-8fba-238ad0737b85

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Delay.StageGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

/-- Scheduled output phases place the deposit offset between 1 and 17.
This arithmetic fact is checked on the source 32-phase controller only. -/
theorem depositOffset_bounds : ∀ ph : Fin 32, outputPhase ph = true →
    1 ≤ depositOffset ph.val ∧ depositOffset ph.val ≤ 17 := by decide

/-- The actual controller supplies both the coordinate offset bounds and
the exceptional first/final conditions needed by stage geometry. -/
theorem keyOf_deposit_conditions (s : DState) (ph : Nat) (bit first final : Bool)
    (hkey : keyOf s = .deposit ph bit first final) :
    1 ≤ depositOffset ph ∧ depositOffset ph ≤ 17 ∧
    (first = true → depositOffset ph = 17) ∧
    (final = true → bit = true ∧ first = false) := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hkey
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hkey
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hkey
      have hh : n.val = ph ∧ held = bit ∧ f = first ∧ (!seen) = final := by
        simpa only [DKey.deposit.injEq] using heq
      rcases hh with ⟨hph,hbit,hfirst,hfinal⟩
      subst ph; subst bit; subst first; subst final
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      have hb := depositOffset_bounds n hv.1
      refine ⟨hb.1,hb.2,?_,?_⟩
      · intro hf
        have hn : n.val = 0 := by simpa [hf] using hv.2
        simp [depositOffset,hn]
      · intro hfinal
        cases f <;> cases held <;> cases seen <;> simp_all

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.PrefixGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (cleanAfter cleanCorners)

/-- An interpolated axis segment never repeats a point: its varying
coordinate is an injective affine function of the range index. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  simp only [axisSegment]
  split_ifs <;> apply List.Nodup.map _ List.nodup_range <;>
    intro i j h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem natAbs_nonpos (z : Int) (hz : z ≤ 0) :
    (z.natAbs : Int) = -z := by
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]

/-- A signed unit-step index lies in its source-open integer interval. -/
theorem step_mem (a b : Int) (i : Nat) (hi : i < (b-a).natAbs) :
    InSegment a b (a + (if 0 < b-a then 1 else -1) * ((i+1 : Nat) : Int)) := by
  have hiZ : (i : Int) < ((b-a).natAbs : Int) := by omega
  by_cases hp : 0 < b-a
  · rw [Int.natAbs_of_nonneg (show 0 ≤ b-a by omega)] at hiZ
    simp only [if_pos hp, one_mul, Nat.cast_add, Nat.cast_one, InSegment]
    exact Or.inl ⟨by omega, by omega⟩
  · rw [natAbs_nonpos (b-a) (by omega)] at hiZ
    simp only [if_neg hp, neg_one_mul, Nat.cast_add, Nat.cast_one, InSegment]
    exact Or.inr ⟨by omega, by omega⟩

/-- Membership is bounded on the varying coordinate, with the other two
coordinates fixed. The source endpoint is excluded even on descending runs. -/
theorem axisSegment_mem (a b q : Pt) (hq : q ∈ axisSegment a b) :
    if a.1 ≠ b.1 then q.2 = a.2 ∧ InSegment a.1 b.1 q.1
    else if a.2.1 ≠ b.2.1 then
      q.1 = a.1 ∧ q.2.2 = a.2.2 ∧ InSegment a.2.1 b.2.1 q.2.1
    else q.1 = a.1 ∧ q.2.1 = a.2.1 ∧ InSegment a.2.2 b.2.2 q.2.2 := by
  by_cases hx : a.1 = b.1
  · by_cases hy : a.2.1 = b.2.1
    · simp only [axisSegment, ← hx, ← hy, sub_self, ne_eq, not_true_eq_false,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [hx, hy] using step_mem a.2.2 b.2.2 i (List.mem_range.mp hi)
    · have hy' : b.2.1 - a.2.1 ≠ 0 := by omega
      simp only [axisSegment, ← hx, sub_self, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hq
      rw [if_pos hy'] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      simpa [hx, hy] using step_mem a.2.1 b.2.1 i (List.mem_range.mp hi)
  · have hx' : b.1 - a.1 ≠ 0 := by omega
    simp only [axisSegment, bne_iff_ne] at hq
    rw [if_pos hx'] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    simpa [hx] using step_mem a.1 b.1 i (List.mem_range.mp hi)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (prefixPoints tailPoints excursionPoints depositOffset)

end Tile.Construction.Passes.Delay.PrefixGeometry



end

-- source: Tile.Construction.Passes.Delay.DepositRepairGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners cleanCorners)

open Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Delay.PrefixAdjacency

theorem producer_ne_first : producer ≠ (31,2,0) := by
  intro he
  have hy := congrArg (fun q : Pt => q.2.1) he
  norm_num [producer] at hy

/-- Interpolation keeps the first corner at the head of a polyline. -/
theorem polyline_cons_drop (m : Pt) (ys : List Pt) :
    polyline (m :: ys) = m :: (polyline (m :: ys)).drop 1 := by
  cases ys <;> rfl

/-- A polyline splits at any interior corner: the second part repeats that
corner, so it is dropped once. -/
theorem polyline_append_corner (xs : List Pt) (m : Pt) (ys : List Pt) :
    polyline (xs ++ m :: ys) = polyline (xs ++ [m]) ++ (polyline (m :: ys)).drop 1 := by
  induction xs with
  | nil => exact polyline_cons_drop m ys
  | cons a t ih =>
    cases t with
    | nil => simp [polyline]
    | cons c t =>
      have hP := polyline_cons_drop c (t ++ [m])
      simp only [List.cons_append] at ih ⊢
      rw [polyline, polyline, ih, List.drop_append_of_le_length (by rw [hP]; simp)]
      simp only [List.cons_append, List.append_assoc]

/-- An interpolated point lies in the closed coordinate box of its segment
and differs from the source corner. -/
theorem axisSegment_box (a b q : Pt) (hq : q ∈ axisSegment a b) :
    ((a.1 ≤ q.1 ∧ q.1 ≤ b.1) ∨ (b.1 ≤ q.1 ∧ q.1 ≤ a.1)) ∧
    ((a.2.1 ≤ q.2.1 ∧ q.2.1 ≤ b.2.1) ∨ (b.2.1 ≤ q.2.1 ∧ q.2.1 ≤ a.2.1)) ∧
    ((a.2.2 ≤ q.2.2 ∧ q.2.2 ≤ b.2.2) ∨ (b.2.2 ≤ q.2.2 ∧ q.2.2 ≤ a.2.2)) ∧
    (q.1 ≠ a.1 ∨ q.2.1 ≠ a.2.1 ∨ q.2.2 ≠ a.2.2) := by
  have h := axisSegment_mem a b q hq
  split_ifs at h <;> simp only [InSegment, Prod.ext_iff] at h <;> omega

/-- A region contains the interpolated points after a first corner when it
contains every segment; each segment includes its destination corner. -/
theorem forall_mem_polyline_drop (R : Pt → Prop) (m c : Pt) (rest : List Pt)
    (hs : ∀ q ∈ axisSegment m c, R q) (hr : ∀ q ∈ (polyline (c :: rest)).drop 1, R q) :
    ∀ q ∈ (polyline (m :: c :: rest)).drop 1, R q := by
  intro q hq
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero,
    List.mem_append] at hq
  rcases hq with hq | hq
  · exact hs q hq
  · exact hr q hq

theorem forall_mem_polyline_drop_singleton (R : Pt → Prop) (c : Pt) :
    ∀ q ∈ (polyline [c]).drop 1, R q := by
  intro q hq
  simp [polyline] at hq

/-- Adding the first corner back. -/
theorem forall_mem_polyline_of_drop (R : Pt → Prop) (a : Pt) (rest : List Pt) (ha : R a)
    (hr : ∀ q ∈ (polyline (a :: rest)).drop 1, R q) : ∀ q ∈ polyline (a :: rest), R q := by
  rw [polyline_cons_drop]
  exact List.forall_mem_cons.mpr ⟨ha, hr⟩

theorem forall_mem_cons_of (R : Pt → Prop) (a : Pt) (l : List Pt) (ha : R a)
    (hl : ∀ q ∈ l, R q) : ∀ q ∈ a :: l, R q :=
  List.forall_mem_cons.mpr ⟨ha, hl⟩

/-- Point sets on opposite sides of a predicate are disjoint. -/
theorem disjoint_of_separated (R : Pt → Prop) (l₁ l₂ : List Pt)
    (h₁ : ∀ q ∈ l₁, R q) (h₂ : ∀ q ∈ l₂, ¬R q) : l₁.Disjoint l₂ :=
  fun q hq₁ hq₂ => h₂ q hq₂ (h₁ q hq₁)

/-- A simple walk is assembled from three simple pieces joined at two
corners, when the first piece is separated from the rest by `R` and the
middle piece from the last by `Q`. -/
theorem nodup_three_pieces (p : Pt) (xs : List Pt) (m : Pt) (ys : List Pt) (n : Pt) (zs : List Pt)
    (R Q : Pt → Prop)
    (hA : (p :: polyline (xs ++ [m])).Nodup) (hB : (polyline (m :: (ys ++ [n]))).Nodup)
    (hC : (polyline (n :: zs)).Nodup)
    (rA : ∀ q ∈ p :: polyline (xs ++ [m]), R q)
    (rB : ∀ q ∈ (polyline (m :: (ys ++ [n]))).drop 1, ¬R q ∧ Q q)
    (rC : ∀ q ∈ (polyline (n :: zs)).drop 1, ¬R q ∧ ¬Q q) :
    (p :: polyline (xs ++ m :: (ys ++ n :: zs))).Nodup := by
  have hsplit : polyline (m :: (ys ++ n :: zs)) =
      polyline (m :: (ys ++ [n])) ++ (polyline (n :: zs)).drop 1 := by
    simpa only [List.cons_append] using polyline_append_corner (m :: ys) n zs
  have hne : 1 ≤ (polyline (m :: (ys ++ [n]))).length := by
    rw [polyline_cons_drop]; simp
  rw [polyline_append_corner, hsplit, List.drop_append_of_le_length hne, ← List.cons_append]
  refine List.nodup_append'.mpr ⟨hA, List.nodup_append'.mpr ⟨hB.sublist (List.drop_sublist _ _),
    hC.sublist (List.drop_sublist _ _), ?_⟩, ?_⟩
  · exact disjoint_of_separated Q _ _ (fun q hq => (rB q hq).2) (fun q hq => (rC q hq).2)
  · refine disjoint_of_separated R _ _ rA ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact (rB q hq).1
    · exact (rC q hq).1

theorem final_nodup (v : Int) (hv : 1 ≤ v ∧ v ≤ 17) :
    (producer :: polyline (corners v true false true)).Nodup := by
  dsimp [producer, corners, repairedExcursionCorners, excursionCorners, translate]
  simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  simp only [translate]
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, List.mem_cons, not_or, List.disjoint_append_right, true_and]
  repeat' constructor
  all_goals first
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hc := axisSegment_box _ _ _ hq
     have hd := axisSegment_box _ _ _ hr
     dsimp only at hc hd
     omega)
  | (intro hm
     have hc := axisSegment_box _ _ _ hm
     dsimp only at hc
     omega)
  | exact producer_ne_first

/-- Entry piece of the continuing non-first replacement, through the deposit turn. -/
theorem plain_entry_nodup (v : Int) (b : Int) (hv : 1 ≤ v ∧ v ≤ 17) (hb : 0 ≤ b ∧ b ≤ 1) :
    (producer :: polyline [(31,2,0), (32,2,0), (32,5,0), (35,5,0), (35,5,-2), (35,v+1,-2), (44+2*b,v+1,-2)]).Nodup := by
  dsimp only [producer]
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, List.mem_cons, not_or, List.disjoint_append_right, true_and]
  repeat' constructor
  all_goals first
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hc := axisSegment_box _ _ _ hq
     have hd := axisSegment_box _ _ _ hr
     dsimp only at hc hd
     omega)
  | (intro hm
     have hc := axisSegment_box _ _ _ hm
     dsimp only at hc
     omega)
  | exact producer_ne_first

/-- Detour loop piece of the continuing non-first replacement. -/
theorem plain_loop_nodup (v : Int) (b : Int) (hb : 0 ≤ b ∧ b ≤ 1) :
    (polyline [(44+2*b,v+1,-2), (44+2*b,v+1,3), (44+2*b,v+4,3), (46,v+4,3), (46,v+5,3), (46,v+5,1), (46,v+4,1), (46,v+4,-3), (42,v+4,-3), (42,v+4,2), (37,v+4,2)]).Nodup := by
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, not_or, List.disjoint_append_right, true_and]
  repeat' constructor
  all_goals first
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hc := axisSegment_box _ _ _ hq
     have hd := axisSegment_box _ _ _ hr
     dsimp only at hc hd
     omega)
  | (intro hm
     have hc := axisSegment_box _ _ _ hm
     dsimp only at hc
     omega)

/-- Return piece of the continuing non-first replacement, to the reset tail. -/
theorem plain_exit_nodup (v : Int) (hv : 1 ≤ v ∧ v ≤ 17) :
    (polyline [(37,v+4,2), (37,5,2), (37,5,1), (32,5,1), (31,5,1), (31,2,1), (31,2,5), (32,2,5), (32,8,5)]).Nodup := by
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, not_or, List.disjoint_append_right, true_and]
  repeat' constructor
  all_goals first
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hc := axisSegment_box _ _ _ hq
     have hd := axisSegment_box _ _ _ hr
     dsimp only at hc hd
     omega)
  | (intro hm
     have hc := axisSegment_box _ _ _ hm
     dsimp only at hc
     omega)

/-- The entry piece stays in the low entry region. -/
theorem plain_entry_region (v : Int) (b : Int) (hv : 1 ≤ v ∧ v ≤ 17) :
    ∀ q ∈ producer :: polyline [(31,2,0), (32,2,0), (32,5,0), (35,5,0), (35,5,-2), (35,v+1,-2), (44+2*b,v+1,-2)],
      (fun q : Pt => q.2.2 ≤ 0 ∧ (q.1 ≤ 35 ∨ (q.2.1 = v+1 ∧ q.2.2 = -2))) q := by
  refine forall_mem_cons_of _ _ _ (by dsimp only [producer]; omega) ?_
  refine forall_mem_polyline_of_drop _ _ _ (by dsimp only; omega) ?_
  repeat' first
    | apply forall_mem_polyline_drop
    | apply forall_mem_polyline_drop_singleton
  all_goals
    intro q hq
    have hc := axisSegment_box _ _ _ hq
    dsimp only at hc
    omega

/-- The loop piece avoids the entry region and stays east of the exit. -/
theorem plain_loop_region (v : Int) (b : Int) (hb : 0 ≤ b ∧ b ≤ 1) :
    ∀ q ∈ (polyline [(44+2*b,v+1,-2), (44+2*b,v+1,3), (44+2*b,v+4,3), (46,v+4,3), (46,v+5,3), (46,v+5,1), (46,v+4,1), (46,v+4,-3), (42,v+4,-3), (42,v+4,2), (37,v+4,2)]).drop 1,
      ¬(fun q : Pt => q.2.2 ≤ 0 ∧ (q.1 ≤ 35 ∨ (q.2.1 = v+1 ∧ q.2.2 = -2))) q ∧ (fun q : Pt => 37 ≤ q.1 ∧ (38 ≤ q.1 ∨ (q.2.1 = v+4 ∧ q.2.2 = 2))) q := by
  repeat' first
    | apply forall_mem_polyline_drop
    | apply forall_mem_polyline_drop_singleton
  all_goals
    intro q hq
    have hc := axisSegment_box _ _ _ hq
    dsimp only at hc
    omega

/-- The exit piece avoids both earlier regions. -/
theorem plain_exit_region (v : Int) (hv : 1 ≤ v ∧ v ≤ 17) :
    ∀ q ∈ (polyline [(37,v+4,2), (37,5,2), (37,5,1), (32,5,1), (31,5,1), (31,2,1), (31,2,5), (32,2,5), (32,8,5)]).drop 1,
      ¬(fun q : Pt => q.2.2 ≤ 0 ∧ (q.1 ≤ 35 ∨ (q.2.1 = v+1 ∧ q.2.2 = -2))) q ∧ ¬(fun q : Pt => 37 ≤ q.1 ∧ (38 ≤ q.1 ∨ (q.2.1 = v+4 ∧ q.2.2 = 2))) q := by
  repeat' first
    | apply forall_mem_polyline_drop
    | apply forall_mem_polyline_drop_singleton
  all_goals
    intro q hq
    have hc := axisSegment_box _ _ _ hq
    dsimp only at hc
    omega

/-- Entry piece of the first continuing replacement, through the deposit turn. -/
theorem first_entry_nodup :
    (producer :: polyline [(31,2,0), (32,2,0), (32,5,0), (35,5,0), (35,5,-2), (35,-12,-2), (45,-12,-2), (45,-12,1), (45,-11,1), (45,-11,2), (42,-11,2), (42,-11,-2), (40,-11,-2)]).Nodup := by
  dsimp only [producer]
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, List.mem_cons, not_or, List.disjoint_append_right, true_and]
  repeat' constructor
  all_goals first
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hc := axisSegment_box _ _ _ hq
     have hd := axisSegment_box _ _ _ hr
     dsimp only at hc hd
     omega)
  | (intro hm
     have hc := axisSegment_box _ _ _ hm
     dsimp only at hc
     omega)
  | exact producer_ne_first

/-- Detour loop piece of the first continuing replacement. -/
theorem first_loop_nodup (b : Int) (hb : 0 ≤ b ∧ b ≤ 1) :
    (polyline [(40,-11,-2), (40,18,-2), (44+2*b,18,-2), (44+2*b,18,3), (44+2*b,21,3), (46,21,3), (46,22,3), (46,22,1), (46,21,1), (46,21,-3), (42,21,-3), (42,21,2), (37,21,2)]).Nodup := by
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, not_or, List.disjoint_append_right, true_and]
  repeat' constructor
  all_goals first
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hc := axisSegment_box _ _ _ hq
     have hd := axisSegment_box _ _ _ hr
     dsimp only at hc hd
     omega)
  | (intro hm
     have hc := axisSegment_box _ _ _ hm
     dsimp only at hc
     omega)

/-- Return piece of the first continuing replacement, to the reset tail. -/
theorem first_exit_nodup :
    (polyline [(37,21,2), (37,5,2), (37,5,1), (32,5,1), (31,5,1), (31,2,1), (31,2,5), (32,2,5), (32,8,5)]).Nodup := by
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, not_or, List.disjoint_append_right, true_and]
  repeat' constructor
  all_goals first
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hc := axisSegment_box _ _ _ hq
     have hd := axisSegment_box _ _ _ hr
     dsimp only at hc hd
     omega)
  | (intro hm
     have hc := axisSegment_box _ _ _ hm
     dsimp only at hc
     omega)

/-- The entry piece stays in the low entry region. -/
theorem first_entry_region :
    ∀ q ∈ producer :: polyline [(31,2,0), (32,2,0), (32,5,0), (35,5,0), (35,5,-2), (35,-12,-2), (45,-12,-2), (45,-12,1), (45,-11,1), (45,-11,2), (42,-11,2), (42,-11,-2), (40,-11,-2)],
      (fun q : Pt => q.2.1 ≤ -11 ∨ (q.1 ≤ 35 ∧ q.2.1 ≤ 5 ∧ q.2.2 ≤ 0)) q := by
  refine forall_mem_cons_of _ _ _ (by dsimp only [producer]; omega) ?_
  refine forall_mem_polyline_of_drop _ _ _ (by dsimp only; omega) ?_
  repeat' first
    | apply forall_mem_polyline_drop
    | apply forall_mem_polyline_drop_singleton
  all_goals
    intro q hq
    have hc := axisSegment_box _ _ _ hq
    dsimp only at hc
    omega

/-- The loop piece avoids the entry region and stays east of the exit. -/
theorem first_loop_region (b : Int) (hb : 0 ≤ b ∧ b ≤ 1) :
    ∀ q ∈ (polyline [(40,-11,-2), (40,18,-2), (44+2*b,18,-2), (44+2*b,18,3), (44+2*b,21,3), (46,21,3), (46,22,3), (46,22,1), (46,21,1), (46,21,-3), (42,21,-3), (42,21,2), (37,21,2)]).drop 1,
      ¬(fun q : Pt => q.2.1 ≤ -11 ∨ (q.1 ≤ 35 ∧ q.2.1 ≤ 5 ∧ q.2.2 ≤ 0)) q ∧ (fun q : Pt => 37 ≤ q.1 ∧ (38 ≤ q.1 ∨ (q.2.1 = 21 ∧ q.2.2 = 2))) q := by
  repeat' first
    | apply forall_mem_polyline_drop
    | apply forall_mem_polyline_drop_singleton
  all_goals
    intro q hq
    have hc := axisSegment_box _ _ _ hq
    dsimp only at hc
    omega

/-- The exit piece avoids both earlier regions. -/
theorem first_exit_region :
    ∀ q ∈ (polyline [(37,21,2), (37,5,2), (37,5,1), (32,5,1), (31,5,1), (31,2,1), (31,2,5), (32,2,5), (32,8,5)]).drop 1,
      ¬(fun q : Pt => q.2.1 ≤ -11 ∨ (q.1 ≤ 35 ∧ q.2.1 ≤ 5 ∧ q.2.2 ≤ 0)) q ∧ ¬(fun q : Pt => 37 ≤ q.1 ∧ (38 ≤ q.1 ∨ (q.2.1 = 21 ∧ q.2.2 = 2))) q := by
  repeat' first
    | apply forall_mem_polyline_drop
    | apply forall_mem_polyline_drop_singleton
  all_goals
    intro q hq
    have hc := axisSegment_box _ _ _ hq
    dsimp only at hc
    omega

theorem continuing_plain_nodup (v : Int) (bit : Bool) (hv : 1 ≤ v ∧ v ≤ 17) :
    (producer :: polyline (corners v bit false false)).Nodup := by
  have hc : corners v bit false false =
        [(31,2,0), (32,2,0), (32,5,0), (35,5,0), (35,5,-2), (35,v+1,-2)] ++ (44+2*(if bit then (0 : Int) else 1),v+1,-2) ::
          ([(44+2*(if bit then (0 : Int) else 1),v+1,3), (44+2*(if bit then (0 : Int) else 1),v+4,3), (46,v+4,3), (46,v+5,3), (46,v+5,1), (46,v+4,1), (46,v+4,-3), (42,v+4,-3), (42,v+4,2)] ++ (37,v+4,2) ::
            [(37,5,2), (37,5,1), (32,5,1), (31,5,1), (31,2,1), (31,2,5), (32,2,5), (32,8,5)]) := by
    dsimp [corners, repairedExcursionCorners, excursionCorners, translate]
    simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, List.cons.injEq,
      Prod.mk.injEq, translate]
    repeat' constructor
    all_goals omega
  have hb : 0 ≤ (if bit then (0 : Int) else 1) ∧ (if bit then (0 : Int) else 1) ≤ 1 := by split_ifs <;> norm_num
  rw [hc]
  generalize (if bit then (0 : Int) else 1) = b at hb ⊢
  exact nodup_three_pieces _ _ _ _ _ _ _ _ (plain_entry_nodup v b hv hb) (plain_loop_nodup v b hb)
    (plain_exit_nodup v hv) (plain_entry_region v b hv)
    (plain_loop_region v b hb) (plain_exit_region v hv)

theorem continuing_first_nodup (bit : Bool) :
    (producer :: polyline (corners 17 bit true false)).Nodup := by
  have hc : corners 17 bit true false =
        [(31,2,0), (32,2,0), (32,5,0), (35,5,0), (35,5,-2), (35,-12,-2), (45,-12,-2), (45,-12,1), (45,-11,1), (45,-11,2), (42,-11,2), (42,-11,-2)] ++ (40,-11,-2) ::
          ([(40,18,-2), (44+2*(if bit then (0 : Int) else 1),18,-2), (44+2*(if bit then (0 : Int) else 1),18,3), (44+2*(if bit then (0 : Int) else 1),21,3), (46,21,3), (46,22,3), (46,22,1), (46,21,1), (46,21,-3), (42,21,-3), (42,21,2)] ++ (37,21,2) ::
            [(37,5,2), (37,5,1), (32,5,1), (31,5,1), (31,2,1), (31,2,5), (32,2,5), (32,8,5)]) := by
    dsimp [corners, repairedExcursionCorners, excursionCorners, translate]
    simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, List.cons.injEq,
      Prod.mk.injEq, translate]
    repeat' constructor
    all_goals omega
  have hb : 0 ≤ (if bit then (0 : Int) else 1) ∧ (if bit then (0 : Int) else 1) ≤ 1 := by split_ifs <;> norm_num
  rw [hc]
  generalize (if bit then (0 : Int) else 1) = b at hb ⊢
  exact nodup_three_pieces _ _ _ _ _ _ _ _ first_entry_nodup (first_loop_nodup b hb)
    first_exit_nodup first_entry_region
    (first_loop_region b hb) first_exit_region

theorem producer_points_nodup (s : DState) (ph : Nat) (bit first final : Bool)
    (hk : keyOf s = .deposit ph bit first final) : (producer ::
        points ph bit first final).Nodup := by
  have hc := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions s ph bit first
      final hk
  rw [points, polyline_cleanCorners]
  cases final with
  | true => obtain ⟨rfl,rfl⟩ := hc.2.2.2 rfl
            exact final_nodup _ ⟨hc.1,hc.2.1⟩
  | false => cases first with
    | false => exact continuing_plain_nodup _ _ ⟨hc.1,hc.2.1⟩
    | true => rw [hc.2.2.1 rfl]; exact continuing_first_nodup bit

end Tile.Construction.Passes.Delay.DepositRepairGeometry



end

-- source: Tile.Construction.Passes.Delay.PrefixIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.IndexedRoute

theorem pointPosition_injective : Function.Injective pointPosition := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,byy,bz⟩
  simp [pointPosition,pos] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

end Tile.Construction.Passes.Delay.PrefixIndexed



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

theorem producer_newPoints_nodup (a : Params) :
    (Tile.Construction.Passes.Delay.DepositRepairGeometry.producer :: newPoints a).Nodup := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [newPoints,hk]
  exact Tile.Construction.Passes.Delay.DepositRepairGeometry.producer_points_nodup a.2.2.val ph bit
      first final hk

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Lift.CopyConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent ents P3 parentC)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx stations liftSt liftPass)

open Tile.Construction.Passes.Lift.PaintLiftGeom (tabOdd cellOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

noncomputable section

/-- Native placement preserves distinct source positions. -/
theorem placed_positions_nodup (f : NativeFrame) (ms :
    List Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (h : (ms.map Prod.fst).Nodup) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f ms).map Prod.fst).Nodup := by
  have hf : Function.Injective f.place := by
    intro u v h
    apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
    exact add_left_cancel h
  simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,Function.comp_def] using
      h.map hf

end

end Tile.Construction.Passes.Lift.CopyConsistent



end

-- source: Tile.Construction.Passes.Delay.PiecesConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PiecesConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.DepositRepairStock

noncomputable section

/-- The repaired new path has distinct source points for its actual
produced deposit Params; its full fresh tiles, including F1, are untouched. -/
theorem repairedNew_positions_nodup (run : DelayRun)
    (h : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (j : Fin 4) :
    (((SourcePiece.delayNew run h).moves j).map Prod.fst).Nodup := by
  let a : Params := depositParams run h
  have hpoints : (newPoints a).Nodup :=
    (Tile.Construction.Passes.Delay.DepositRepairInternal.producer_newPoints_nodup a).of_cons
  have hpositions :
      ((List.finRange (newPoints a).length).map
        (fun i => Position.translate
          (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
            (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a)
                i)))).Nodup := by
    apply List.Nodup.map _ (List.nodup_finRange _)
    intro i k he
    apply Fin.ext
    have he' :
        Tile.Construction.Passes.Delay.StageGeometry.pointPosition
          (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i) =
        Tile.Construction.Passes.Delay.StageGeometry.pointPosition
          (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) k) :=
      Position.translate_injective _ he
    have hp := Tile.Construction.Passes.Delay.PrefixIndexed.pointPosition_injective he'
    exact (hpoints.getElem_inj_iff).mp hp
  simp only [SourcePiece.moves,List.map_map,Function.comp_def]
  change ((List.finRange (newPoints a).length).map
    (fun i => Position.translate
      (columnOrigin run.word.bits.length (run.word.bits.length-1))
      (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i)))).Nodup
  exact hpositions

/-- Native placement changes no source multiplicity and no tile value. -/
theorem repairedNew_placed_positions_nodup_proof (run : DelayRun)
    (h : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (f : NativeFrame) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.delayNew run h).moves f.turn)).map Prod.fst).Nodup :=
  Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup f _
    (repairedNew_positions_nodup run h f.turn)

end

end Tile.Construction.Passes.Delay.PiecesConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.PiecesConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Delay.DepositRepairStock in
theorem solution :
    ∀ (run : DelayRun)
    (h : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (f : NativeFrame),
    ((Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.delayNew run h).moves f.turn)).map Prod.fst).Nodup :=
  @Tile.Construction.Passes.Delay.PiecesConsistent.repairedNew_placed_positions_nodup_proof
end
