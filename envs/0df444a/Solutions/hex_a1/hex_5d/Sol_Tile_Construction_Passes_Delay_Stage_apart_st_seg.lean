-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.Stage.apart_st_seg
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:46:38.808822+00:00
-- url     : https://prove2.me/submissions/16bd2356-ad9d-4e40-8c2c-5b4f2dd816cf

import Definitions.hex_7d.hex_f4.Def_Tile_Construction_Passes_Delay_Stage
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Core
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Prelude
import Mathlib.Tactic.IntervalCases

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

theorem reader_bound (b : Bool) : Bounded (-1) (readerPositions b) := by
  unfold Bounded
  cases b <;> decide

theorem store_bound (p : Parity) (b w : Bool) :
    Bounded (-1) (nativeStorePositions p b w) := by
  unfold Bounded
  cases p <;> cases b <;> cases w <;> decide

theorem return_bound (p : Parity) (w : Bool) :
    Bounded (-1) (nativeReturnPositions p w) := by
  unfold Bounded
  cases p <;> cases w <;> decide

theorem guide_bound : Bounded (-1) guidePositions := by
  unfold Bounded
  decide

/-- The station rectangle follows componentwise from its source paths.
Parity and bit cases are confined to each small coordinate component. -/
theorem station_bound (p : Parity) (b w : Bool) :
    Bounded (-1) (stationPositions p b w) := by
  intro q hq
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hr | hs | ht | hg | hf
  · exact reader_bound b q hr
  · exact store_bound p b w q hs
  · exact return_bound p w q ht
  · exact guide_bound q hg
  · subst q; decide

theorem segment_bound (first : Bool) : Bounded (-1) (segmentPositions first) := by
  unfold Bounded
  cases first <;> decide

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.StageBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StageBoxes

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Positions

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StageNear

/-- A collision belongs to both clipped lists. -/
theorem apart_of_clip (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B)
    (h : NearApart (clip RB m n A) (clip RA (-m) (-n) B) m n) :
    NearApart A B m n := by
  intro q hq r hr heq
  apply h q (List.mem_filter.mpr ⟨hq,?_⟩) r (List.mem_filter.mpr ⟨hr,?_⟩) heq
  · simp only [decide_eq_true_eq]
    rw [heq]
    exact hB r hr
  · simp only [decide_eq_true_eq]
    have hback : Position.translate (pos (32 * -m) (17 * -n) 0) r = q := by
      rw [← heq]
      funext i
      fin_cases i <;> simp [Position.translate_apply,pos] <;> ring
    rw [hback]
    exact hA q hq

theorem reader_rect (b : Bool) : Encloses stationRect (readerPositions b) := by
  unfold Encloses
  cases b <;> decide

theorem store_rect (p : Parity) (b w : Bool) :
    Encloses stationRect (nativeStorePositions p b w) := by
  unfold Encloses
  cases p <;> cases b <;> cases w <;> decide

theorem return_rect (p : Parity) (w : Bool) :
    Encloses stationRect (nativeReturnPositions p w) := by
  unfold Encloses
  cases p <;> cases w <;> decide

theorem guide_rect : Encloses stationRect guidePositions := by
  unfold Encloses
  decide

/-- The station occupies y≤20; the reset segment and head begin at y=8.
This rules out their forward-generation contact without a pair census. -/
theorem station_rect (p : Parity) (b w : Bool) :
    Encloses stationRect (stationPositions p b w) := by
  intro q hq
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hr | hs | ht | hg | hf
  · exact reader_rect b q hr
  · exact store_rect p b w q hs
  · exact return_rect p w q ht
  · exact guide_rect q hg
  · subst q; decide

theorem segment_rect (first : Bool) : Encloses segmentRect (segmentPositions first) := by
  unfold Encloses
  cases first <;> decide

/-- Disjoint y intervals suffice for any horizontal offset. -/
theorem apart_of_y (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B) (hy : RA.yhi + 17*n < RB.ylo) :
    NearApart A B m n := by
  intro q hq r hr heq
  have ha := hA q hq
  have hb := hB r hr
  have he := congrFun heq 1
  simp only [InRect] at ha hb
  simp [Position.translate_apply,pos] at he
  omega

theorem station_next_segment_apart (p : Parity) (b w first : Bool) (m : Int) :
    NearApart (stationPositions p b w) (segmentPositions first) m (-1) :=
  apart_of_y _ _ _ _ _ _ (station_rect p b w) (segment_rect first) (by decide)

theorem reader_same_segment (b : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (readerPositions b) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ (reader_rect b) (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases b <;> cases first <;> decide

theorem store_same_segment (p : Parity) (b w : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (nativeStorePositions p b w) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ (store_rect p b w) (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases p <;> cases b <;> cases w <;> cases first <;> decide

theorem return_same_segment (p : Parity) (w : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (nativeReturnPositions p w) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ (return_rect p w) (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases p <;> cases w <;> cases first <;> decide

theorem guide_same_segment  (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (guidePositions) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ (guide_rect) (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> skip <;> cases first <;> decide

theorem fork_same_segment  (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart ([pos 31 1 0]) (segmentPositions first) m 0 := by
  apply apart_of_clip _ _ stationRect segmentRect _ _ ((by unfold Encloses; decide))
      (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> skip <;> cases first <;> decide

/-- Same-generation source pieces are separated within one pitch. -/
theorem station_same_segment_apart (p : Parity) (b w first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    NearApart (stationPositions p b w) (segmentPositions first) m 0 := by
  intro q hq r hr
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with h | h | h | h | h
  · exact reader_same_segment b first m hm q h r hr
  · exact store_same_segment p b w first m hm q h r hr
  · exact return_same_segment p w first m hm q h r hr
  · exact guide_same_segment first m hm q h r hr
  · subst q; exact fork_same_segment first m hm _ (by simp) r hr

end Tile.Construction.Passes.Delay.StageBoxes



end

-- source: Tile.Construction.Passes.Delay.Stage
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Construction.Passes.Delay.StageBoxes

open Tile.Construction.Passes.Delay.StageNear

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey isOutPhase)

/-- The cells of a pattern placed at `x`-index `k` in generation `g`. -/
theorem translate_eq_iff (a b c d : ℤ) (q q' : Position 3) :
    Position.translate (ofs a b) q = Position.translate (ofs c d) q' ↔
      Position.translate (ofs (a - c) (b - d)) q = q' := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    fin_cases i <;> simp [Position.translate_apply, pos] at this ⊢ <;> linarith
  · intro h
    subst h
    funext i
    fin_cases i <;> simp [Position.translate_apply, pos] <;> ring

/-- A source-relative separation certificate gives separation after placement. -/
theorem inst_apart {CA CB : List (Position 3)} (kA gA kB gB : ℕ)
    (h : NearApart CA CB ((kB : ℤ) - kA) ((gA : ℤ) - gB)) :
    ∀ qA ∈ CA, ∀ qB ∈ CB, Position.translate (ofs (-32 * kA) (17 * gA)) qA ≠
      Position.translate (ofs (-32 * kB) (17 * gB)) qB := by
  intro qA hqA qB hqB heq
  apply h qA hqA qB hqB
  rw [translate_eq_iff] at heq
  convert heq using 1 <;> congr 1 <;> funext i
  all_goals fin_cases i <;> simp [pos] <;> ring

/-- **Far patterns are disjoint**: two or more pitches apart along `x`, or two
or more generations apart when the upper pattern starts at `y ≥ -1`. -/
theorem inst_far {CA CB : List (Position 3)} {yA yB : ℤ}
    (hA : Bounded yA CA) (hB : Bounded yB CB) (kA gA kB gB : ℕ)
    (hfar : kA + 2 ≤ kB ∨ kB + 2 ≤ kA ∨ (gA + 2 ≤ gB ∧ -1 ≤ yB) ∨ (gB + 2 ≤ gA ∧ -1 ≤ yA)) :
    ∀ qA ∈ CA, ∀ qB ∈ CB, Position.translate (ofs (-32 * kA) (17 * gA)) qA ≠
      Position.translate (ofs (-32 * kB) (17 * gB)) qB := by
  intro qA hqA qB hqB heq
  obtain ⟨ax1, ax2, ay1, ay2⟩ := hA qA hqA
  obtain ⟨bx1, bx2, by1, by2⟩ := hB qB hqB
  have hx := congrFun heq 0
  have hy := congrFun heq 1
  simp [Position.translate_apply, pos] at hx hy
  rcases hfar with h | h | ⟨h, hy'⟩ | ⟨h, hy'⟩
  · have : ((kA : ℤ) + 2 ≤ kB) := by exact_mod_cast h
    linarith
  · have : ((kB : ℤ) + 2 ≤ kA) := by exact_mod_cast h
    linarith
  · have : ((gA : ℤ) + 2 ≤ gB) := by exact_mod_cast h
    linarith
  · have : ((gB : ℤ) + 2 ≤ gA) := by exact_mod_cast h
    linarith

/-- Near offsets use source-family exclusions; far offsets use rectangles. -/
theorem pattern_apart {CA CB : List (Position 3)} {yA yB : ℤ}
    (bA : Bounded yA CA) (bB : Bounded yB CB) (kA gA kB gB : ℕ)
    (hyA : gB + 2 ≤ gA → -1 ≤ yA) (hyB : gA + 2 ≤ gB → -1 ≤ yB)
    (hnearSource : ∀ m n : ℤ, -1 ≤ m → m ≤ 1 → -1 ≤ n → n ≤ 1 → m = (kB : ℤ) - kA →
      n = (gA : ℤ) - gB → NearApart CA CB m n) :
    ∀ qA ∈ CA, ∀ qB ∈ CB, Position.translate (ofs (-32 * kA) (17 * gA)) qA ≠
      Position.translate (ofs (-32 * kB) (17 * gB)) qB := by
  by_cases hnear : kB ≤ kA + 1 ∧ kA ≤ kB + 1 ∧ gB ≤ gA + 1 ∧ gA ≤ gB + 1
  · exact inst_apart kA gA kB gB
      (hnearSource _ _ (by omega) (by omega) (by omega) (by omega) rfl rfl)
  · apply inst_far bA bB kA gA kB gB
    by_cases h1 : kA + 2 ≤ kB
    · exact Or.inl h1
    by_cases h2 : kB + 2 ≤ kA
    · exact Or.inr (Or.inl h2)
    by_cases h3 : gA + 2 ≤ gB
    · exact Or.inr (Or.inr (Or.inl ⟨h3, hyB h3⟩))
    have h4 : gB + 2 ≤ gA := by omega
    exact Or.inr (Or.inr (Or.inr ⟨h4, hyA h4⟩))

section Keys

variable {w : List Bool}

end Keys

section Cells

variable (p0 : Parity) (w : List Bool)

end Cells

theorem st_bound (p : Parity) (b bp : Bool) : Bounded (-1) (geom p b bp) :=
  station_bound p b bp

theorem segment_geom_at (i : Nat) :
    (if i = 0 then segGeomF else segGeomM) = segmentPositions (decide (i = 0)) := by
  by_cases h : i = 0 <;> simp [h]

section Apart

variable {p0 : Parity} {w : List Bool} {c : Position 3} {g g' : ℕ}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

omit hw hL in
theorem apart_st_seg_proof (hle : g ≤ g') (hA : StCell p0 w g c)
    (hB : SegCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  rw [segment_geom_at] at hr
  refine pattern_apart (st_bound (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA))
      (segment_bound (decide (kB = 0)))
    kA g kB g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 ∨ n = 0 := by omega
  rcases hn0 with rfl | rfl
  · exact station_next_segment_apart _ _ _ _ _
  · exact station_same_segment_apart _ _ _ _ m (by omega)

end Apart

end Tile.Construction.Passes.Delay.Stage



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.Stage in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Driver in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.StageGeometry in
open Tile.Construction.Passes.Delay.StagePrefixBoundary in
open Tile.Construction.Passes.Delay.StageBoxes in
open Tile.Construction.Passes.Delay.StageNear in
open Tile.Construction.Passes.Delay.SegmentGeometry in
open Tile.Construction.Passes.Delay.Delay in
open Tile.Construction.Passes.Delay.RouteForcing in
open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey isOutPhase) in
theorem solution :
    ∀ {p0 : Parity} {w : List Bool} {c : Position 3} {g g' : ℕ} (hle : g ≤ g') (hA : StCell p0 w g c)
    (hB : SegCell w g' c),
    False :=
  @Tile.Construction.Passes.Delay.Stage.apart_st_seg_proof
end
