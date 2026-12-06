-- Prove2me | solution 1 for Tile.Construction.Arm.Parents.delayNew_serial
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:25:48.629643+00:00
-- url     : https://prove2.me/submissions/861ef553-52c0-4d00-9458-a7650a43f9f9

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp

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

-- source: Tile.Construction.Passes.Delay.PrefixAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry

/-- Successive values of an indexed unit walk form a chain, including its
zeroth point. This is independent of how long the interpolation runs. -/
theorem indexed_chain (f : Nat → Pt) (n : Nat)
    (hstep : ∀ i, i < n → Adjacent (f i) (f (i+1))) :
    List.IsChain Adjacent (f 0 :: (List.range n).map (fun i => f (i+1))) := by
  have h : List.IsChain Adjacent ((List.range (n+1)).map f) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact hstep i (by omega)
  simpa only [List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, Nat.succ_eq_add_one] using h

theorem x_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1+e*((i+1 : Nat):Int),a.2.1,a.2.2))) := by
  have h := indexed_chain (fun i => (a.1+e*(i:Int),a.2.1,a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem y_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1+e*((i+1 : Nat):Int),a.2.2))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1+e*(i:Int),a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem z_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1,a.2.2+e*((i+1 : Nat):Int)))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1,a.2.2+e*(i:Int))) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

/-- Every source axis interpolation is a unit walk from its source. -/
theorem axisSegment_chain (a b : Pt) : List.IsChain Adjacent (a :: axisSegment a b) := by
  simp only [axisSegment]
  split
  · exact x_chain a _ (by split_ifs <;> simp) _
  · split
    · exact y_chain a _ (by split_ifs <;> simp) _
    · exact z_chain a _ (by split_ifs <;> simp) _

/-- A finite indexed line ends at its final index. -/
theorem indexed_last (f : Nat → Pt) (n : Nat) :
    (f 0 :: (List.range n).map (fun i => f (i+1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i+1)) =
      (List.range (n+1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

/-- Signed interpolation traverses the entire endpoint difference. -/
theorem step_endpoint (a b : Int) :
    a + (if 0 < b-a then 1 else -1) * ((b-a).natAbs : Int) = b := by
  by_cases hp : 0 < b-a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg,
      Int.natAbs_of_nonneg (by omega)]
    omega

/-- Unlike arbitrary corner pairs, aligned corners interpolate to their
stated destination; this is the seam condition for polyline composition. -/
theorem axisSegment_last (a b : Pt) (ha : Aligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold Aligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
    have h := indexed_last
      (fun i => (a.1+(if 0 < b.1-a.1 then 1 else -1)*(i:Int),a.2.1,a.2.2))
      (b.1-a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
      have h := indexed_last
        (fun i => (a.1,a.2.1+(if 0 < b.2.1-a.2.1 then 1 else -1)*(i:Int),a.2.2))
        (b.2.1-a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := indexed_last
        (fun i => (a.1,a.2.1,a.2.2+(if 0 < b.2.2-a.2.2 then 1 else -1)*(i:Int)))
        (b.2.2-a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

theorem polyline_cons_head (a : Pt) (xs : List Pt) :
    polyline (a :: xs) = a :: (polyline (a :: xs)).tail := by
  cases xs <;> simp [polyline, List.cons_append]

/-- Alignment at source corners makes the concatenation of their axis
interpolations a unit walk. Shared segment endpoints are included only once. -/
theorem polyline_chain (xs : List Pt) (h : List.IsChain Aligned xs) :
    List.IsChain Adjacent (polyline xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => exact .singleton a
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp (axisSegment_last a b hab)
      change List.IsChain Adjacent ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1)
      rw [hp, List.append_assoc, List.singleton_append, List.drop_one]
      apply List.isChain_split.mpr
      constructor
      · rw [← hp]
        exact axisSegment_chain a b
      · rw [← polyline_cons_head]
        exact ih hr

/-- A unit coordinate edge has the expected physical neighbor and the
opposite receiving face. This connects symbolic walks to route checking. -/
theorem adjacent_geometry (a b : Pt) (h : Adjacent a b) :
    Tile.ATAM.nbr (Tile.Construction.Passes.Delay.StageGeometry.pointPosition a) (toward a b) =
      Tile.Construction.Passes.Delay.StageGeometry.pointPosition b ∧
    toward b a = (toward a b).opposite := by
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,byy,bz⟩
  simp only [Adjacent, Prod.mk.injEq] at h
  rcases h with ⟨⟨hy,hz⟩,hx | hx⟩ | ⟨hx,hz,hy | hy⟩ | ⟨hx,hy,hz | hz⟩
  all_goals subst_vars
  all_goals simp only [toward]
  all_goals split_ifs <;> try omega
  all_goals constructor
  all_goals first
  | (ext i
     fin_cases i <;>
       simp (disch := omega) [toward, Tile.Construction.Passes.Delay.StageGeometry.pointPosition,
         Tile.Checker.TreeStock.pos, Tile.ATAM.nbr,
         Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
         Tile.Checker.TreeStock.xp, Tile.Checker.TreeStock.xm,
         Tile.Checker.TreeStock.yp, Tile.Checker.TreeStock.ym,
         Tile.Checker.TreeStock.zp, Tile.Checker.TreeStock.zm,
         Tile.Geometry.AxisSign.coefficient] <;> omega)
  | (simp (disch := omega) [toward, Tile.Geometry.Direction.opposite,
       Tile.Checker.TreeStock.xp, Tile.Checker.TreeStock.xm,
       Tile.Checker.TreeStock.yp, Tile.Checker.TreeStock.ym,
       Tile.Checker.TreeStock.zp, Tile.Checker.TreeStock.zm,
       Tile.Geometry.AxisSign.opposite])

end Tile.Construction.Passes.Delay.PrefixAdjacency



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

theorem corners_aligned (v : Int) (bit first final : Bool)
    (hf : final = true → bit = true ∧ first = false) :
    List.IsChain Aligned (corners v bit first final) := by
  cases final with
  | false => cases first <;>
      simp [corners, repairedExcursionCorners, excursionCorners, translate,
        List.isChain_cons_cons, Aligned] <;> omega
  | true => obtain ⟨rfl,rfl⟩ := hf rfl
            simp [corners, repairedExcursionCorners, excursionCorners, translate,
              List.isChain_cons_cons, Aligned]
            omega

theorem points_chain (ph : Nat) (bit first final : Bool)
    (hf : final = true → bit = true ∧ first = false) :
    List.IsChain Adjacent (points ph bit first final) := by
  rw [points, polyline_cleanCorners]
  exact polyline_chain _ (corners_aligned _ _ _ _ hf)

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

theorem points_head (ph : Nat) (bit first final : Bool) :
    (points ph bit first final).head? = some (31,2,0) := by
  rw [points, polyline_cleanCorners]
  simp [corners, polyline, List.cons_append]

theorem producer_adjacent : Adjacent producer (31,2,0) := by
  norm_num [producer, Adjacent]

/-- The actual producer participates in the same unit walk. -/
theorem producer_points_chain (ph : Nat) (bit first final : Bool)
    (hf : final = true → bit = true ∧ first = false) :
    List.IsChain Adjacent (producer :: points ph bit first final) := by
  have hh := points_head ph bit first final
  have hc := points_chain ph bit first final hf
  cases he : points ph bit first final with
  | nil => simp [he] at hh
  | cons a rest =>
    have ha : a = (31,2,0) := by simpa [he] using hh
    apply List.isChain_cons_cons.mpr
    exact ⟨by simpa [ha] using producer_adjacent, by simpa [he] using hc⟩

theorem pointPosition_injective :
    Function.Injective Tile.Construction.Passes.Delay.StageGeometry.pointPosition := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,byy,bz⟩
  simp [Tile.Construction.Passes.Delay.StageGeometry.pointPosition,Tile.Checker.TreeStock.pos]
      at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

/-- A simple unit walk never uses its incoming face as its outgoing face. -/
theorem three_faces_distinct (a b c : Pt) (hab : Adjacent a b)
    (hbc : Adjacent b c) (hne : a ≠ c) : toward b a ≠ toward b c := by
  have hba : Adjacent b a := by
    simp only [Adjacent,Prod.ext_iff] at hab ⊢
    omega
  intro he
  apply hne
  apply pointPosition_injective
  calc
    Tile.Construction.Passes.Delay.StageGeometry.pointPosition a =
        Tile.ATAM.nbr (Tile.Construction.Passes.Delay.StageGeometry.pointPosition b) (toward b a) :=
      (adjacent_geometry b a hba).1.symm
    _ = Tile.ATAM.nbr (Tile.Construction.Passes.Delay.StageGeometry.pointPosition b)
        (toward b c) := by rw [he]
    _ = Tile.Construction.Passes.Delay.StageGeometry.pointPosition c :=
        (adjacent_geometry b c hbc).1

/-- Indexed serial-face distinction, usable on the producer-extended walk.
The last tile's external boundary face is handled by the suffix equations. -/
theorem indexed_faces_distinct (xs : List Pt) (hn : xs.Nodup)
    (hc : List.IsChain Adjacent xs) (i : Nat) (hi : i+2 < xs.length) :
    toward (xs[i+1]'(by omega)) (xs[i]'(by omega)) ≠
      toward (xs[i+1]'(by omega)) (xs[i+2]'hi) := by
  apply three_faces_distinct
  · exact List.isChain_iff_getElem.mp hc i (by omega)
  · exact List.isChain_iff_getElem.mp hc (i+1) (by omega)
  · intro he
    have hh := hn.getElem_inj_iff.mp he
    omega

end Tile.Construction.Passes.Delay.DepositRepairGeometry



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

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

end Tile.Construction.Intake.DeliveryLinks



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

end Tile.Construction.Passes.Lift.PaintChain.MoveMap

namespace Tile.Construction.Passes.Lift.PaintChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

end Good

end Tile.Construction.Passes.Lift.PaintChain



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

theorem producer_newPoints_nodup (a : Params) :
    (Tile.Construction.Passes.Delay.DepositRepairGeometry.producer :: newPoints a).Nodup := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [newPoints,hk]
  exact Tile.Construction.Passes.Delay.DepositRepairGeometry.producer_points_nodup a.2.2.val ph bit
      first final hk

theorem producer_newPoints_chain (a : Params) :
    List.IsChain Tile.Construction.Passes.Delay.PrefixAdjacency.Adjacent
      (Tile.Construction.Passes.Delay.DepositRepairGeometry.producer :: newPoints a) := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [newPoints,hk]
  apply Tile.Construction.Passes.Delay.DepositRepairGeometry.producer_points_chain
  exact (Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions a.2.2.val ph bit
      first final hk).2.2.2

theorem newPoints_chain (a : Params) :
    List.IsChain Tile.Construction.Passes.Delay.PrefixAdjacency.Adjacent (newPoints a) := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [newPoints,hk]
  apply Tile.Construction.Passes.Delay.DepositRepairGeometry.points_chain
  exact (Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions a.2.2.val ph bit
      first final hk).2.2.2

/-- The source prior is exactly the preceding point in the producer-extended
list, including the zero-index incoming edge. -/
theorem prior_eq_extended (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (i : Fin xs.length) : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior xs producer i =
      (producer :: xs)[i.val]'(by simp only [List.length_cons]; omega) := by
  rcases i with ⟨n,hn⟩
  cases n with
  | zero => simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,Fin.val_mk,
      ite_true,List.getElem_cons_zero]
  | succ n => simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,Fin.val_mk,
      Nat.succ_ne_zero,if_false,
      Nat.succ_sub_one,Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,
          List.getElem_cons_succ]

theorem newInputFace_ne_internal (a : Params) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) : newInputFace a i ≠ internalOut a i hi := by
  have h := Tile.Construction.Passes.Delay.DepositRepairGeometry.indexed_faces_distinct
    (Tile.Construction.Passes.Delay.DepositRepairGeometry.producer :: newPoints a)
        (producer_newPoints_nodup a)
    (producer_newPoints_chain a) i.val (by simp only [List.length_cons]; omega)
  have hin : newInputFace a i = Tile.Construction.Passes.Fan.StructuralGuide.toward
      ((Tile.Construction.Passes.Delay.DepositRepairGeometry.producer ::
          newPoints a)[i.val+1]'(by simp only [List.length_cons]; omega))
      ((Tile.Construction.Passes.Delay.DepositRepairGeometry.producer ::
          newPoints a)[i.val]'(by simp only [List.length_cons]; omega)) := by
    unfold newInputFace
    rw [prior_eq_extended]
    rfl
  have hout : internalOut a i hi = Tile.Construction.Passes.Fan.StructuralGuide.toward
      ((Tile.Construction.Passes.Delay.DepositRepairGeometry.producer ::
          newPoints a)[i.val+1]'(by simp only [List.length_cons]; omega))
      ((Tile.Construction.Passes.Delay.DepositRepairGeometry.producer ::
          newPoints a)[i.val+2]'(by simp only [List.length_cons]; omega)) := by
    rfl
  rw [hin,hout]
  exact h

/-- Adjacent source sites use opposite faces at the exact successor index. -/
theorem successor_input (a : Params) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    newInputFace a ⟨i.val+1,hi⟩ = (internalOut a i hi).opposite := by
  have hadj := List.isChain_iff_getElem.mp (newPoints_chain a) i.val hi
  have h := (Tile.Construction.Passes.Delay.PrefixAdjacency.adjacent_geometry _ _ hadj).2
  simpa only [newInputFace,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,Fin.val_mk,
    show ¬ i.val+1 = 0 from by omega,if_false,Nat.add_sub_cancel,
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,internalOut] using h

/-- The same symbolic unit edge is a physical neighbor step. -/
theorem internal_neighbor (a : Params) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    nbr (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i))
      (internalOut a i hi) =
      Tile.Construction.Passes.Delay.StageGeometry.pointPosition
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) ⟨i.val+1,hi⟩) :=
  (Tile.Construction.Passes.Delay.PrefixAdjacency.adjacent_geometry _ _
    (List.isChain_iff_getElem.mp (newPoints_chain a) i.val hi)).1

theorem frame_opposite (j : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.FrameAction.standard String).rotDir j e.opposite =
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem newTile_internal_out (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    newTile a j i ((Tile.Construction.Family.FrameAction.standard String).rotDir j
        (internalOut a i hi)) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val)
          j) := by
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply]
  have hn := (newInputFace_ne_internal a i hi).symm
  unfold internalOut at hn
  have hraw : newTaggedTile a i (internalOut a i hi) = some (freshTag a i.val) := by
    simp only [newTaggedTile,serialPort,newOutput,dif_pos hi,internalOut,if_neg hn,ite_true]
  rw [hraw,Option.map_some,render_freshTag]

theorem newTile_fresh_input (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (hi : 0 < i.val) :
    newTile a j i ((Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i)) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1))
          j) := by
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply,newTaggedTile,serialPort,ite_true,newInput,
    show ¬ i.val = 0 from by omega,if_false,Option.map_some,render_freshTag]

theorem newTile_successor_input (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    newTile a j ⟨i.val+1,hi⟩
      (((Tile.Construction.Family.FrameAction.standard String).rotDir j
          (internalOut a i hi)).opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val)
          j) := by
  have h := newTile_fresh_input a j ⟨i.val+1,hi⟩ (by dsimp; omega)
  rw [successor_input,frame_opposite] at h
  simpa only [Fin.val_mk,Nat.add_sub_cancel] using h

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.DepositRepairContacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairContacts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Delay.StructuralRoutePrefix (point prior)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam E N
    starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Equal nonblank faces form a unit bond under the installed R5 physics. -/
theorem unit_bond_of_faces (u v : PhysicalTile 3 String) (e : Direction 3) (g : String)
    (hu : u e = some g) (hv : v e.opposite = some g) :
    bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e = 1 := by
  change Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) = 1
  rw [hu,hv,GluePhysics.bond_same]
  rfl

theorem newTile_mem_star (a : Params) (j : Fin 4) (i : Fin (newPoints a).length) :
    newTile a j i ∈ starInventory.stock :=
  (mem_star_iff _).mpr (Or.inr ((mem_N_iff _).mpr ⟨a,j,i,rfl⟩))

/-- Every actual internal adjacent pair has both installed physical types
and a unit bond along its exact rotated outgoing face. -/
theorem internal_contact (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (hi : i.val+1 < (newPoints a).length) :
    newTile a j i ∈ starInventory.stock ∧
    newTile a j ⟨i.val+1,hi⟩ ∈ starInventory.stock ∧
    bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (newTile a j i)
      (newTile a j ⟨i.val+1,hi⟩)
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi)) =
          1 := by
  refine ⟨newTile_mem_star a j i,newTile_mem_star a j ⟨i.val+1,hi⟩,?_⟩
  exact unit_bond_of_faces _ _ _ _
    (newTile_internal_out a j i hi) (newTile_successor_input a j i hi)

end Tile.Construction.Passes.Delay.DepositRepairContacts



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

end Travel

/-- A positive bond of the installed physical platform has the parent-link
orientation used by the delivery lists. -/
theorem physical_bond_sLink (a b : Move) (e : Direction 3)
    (hp : nbr a.1 e=b.1)
    (hb : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw a.2 b.2 e) :
        SLink a b := by
  exact Tile.Construction.Passes.Delay.StationParents.bondChain_serial [a,b] ⟨⟨e,hp,hb⟩,trivial⟩ 0
      (by simp)

/-- Original native placement preserves a neighbour edge after a source
offset, in exactly the source frame's rotated direction. -/
theorem placed_neighbor (f : NativeFrame) (v p q : Position 3) (e : Direction 3)
    (hp : nbr p e=q) :
    nbr (f.place (Position.translate v p)) ((Tile.Construction.Family.FrameAction.standard
        String).rotDir f.turn e)=
      f.place (Position.translate v q) := by
  change Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step
    (f.place (Position.translate v p))=f.place (Position.translate v q)
  rw [←Tile.Construction.Intake.DeliveryLinks.place_step]
  apply congrArg f.place
  change e.step+(v+p)=v+q
  change e.step+p=q at hp
  rw [←hp]
  abel

/-- The repaired deposit's original fresh-site sequence is a positive
serial list, with its actual full installed tiles and source-column offset. -/
theorem delayNew_serial_proof (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (h : ∃ ph bit first final, run.key=Tile.Construction.Passes.Delay.Control.DKey.deposit ph bit
        first final)
    (f : NativeFrame) :
    Serial (placed f ((SourcePiece.delayNew run h).moves f.turn)) := by
  let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run h
  simp only [placed,SourcePiece.moves,List.map_map]
  intro i hi
  simp only [List.length_map,List.length_finRange] at hi
  change i+1 < (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length at hi
  have hi0 : i < (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length := by omega
  simp only [List.getElem_map,List.getElem_finRange]
  change SLink
    (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
        run.word.bits.length
      (run.word.bits.length-1)) (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a) ⟨i,hi0⟩))),
      Tile.Construction.Passes.Delay.DepositRepairStock.newTile a f.turn ⟨i,hi0⟩)
    (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
        run.word.bits.length
      (run.word.bits.length-1)) (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a) ⟨i+1,hi⟩))),
      Tile.Construction.Passes.Delay.DepositRepairStock.newTile a f.turn ⟨i+1,hi⟩)
  apply physical_bond_sLink _ _ ((Tile.Construction.Family.FrameAction.standard String).rotDir
      f.turn
    (Tile.Construction.Passes.Delay.DepositRepairInternal.internalOut a ⟨i,hi0⟩ hi))
  · exact placed_neighbor f _ _ _ _
      (Tile.Construction.Passes.Delay.DepositRepairInternal.internal_neighbor a ⟨i,hi0⟩ hi)
  · rw [(Tile.Construction.Passes.Delay.DepositRepairContacts.internal_contact a f.turn ⟨i,hi0⟩
      hi).2.2]
    exact Nat.zero_lt_one

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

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
theorem solution :
    ∀ (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (h : ∃ ph bit first final, run.key=Tile.Construction.Passes.Delay.Control.DKey.deposit ph bit
        first final)
    (f : NativeFrame),
    Serial (placed f ((SourcePiece.delayNew run h).moves f.turn)) :=
  @Tile.Construction.Arm.Parents.delayNew_serial_proof
end
