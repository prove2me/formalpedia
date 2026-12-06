-- Prove2me | solution 1 for MRW20.claim_3_13
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-14T01:37:00.166101+00:00
-- url     : https://prove2.me/submissions/c68a33ce-b4c4-4f96-b33d-c079e2bb88ce

import Definitions.hex_69.hex_ea.Def_Tile_Geometry_Grid
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Definitions.hex_d8.hex_8c.Def_Tile_Geometry_Planar_Turn
import Definitions.hex_34.hex_7a.Def_Tile_Geometry_Planar_Lattice
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Definitions.hex_cd.hex_a9.Def_Tile_Geometry_Planar_CycleParity
import Definitions.hex_38.hex_3f.Def_Tile_Geometry_LatticePath
import Definitions.hex_5f.hex_e8.Def_Tile_Geometry_Planar_Visibility
import Definitions.hex_ef.hex_4a.Def_Tile_Geometry_Planar_Polygon
import Mathlib.Algebra.BigOperators.Intervals
import Definitions.hex_e4.hex_1a.Def_Tile_Geometry_Planar_TwoEndedCut
import Definitions.hex_55.hex_a7.Def_Tile_Geometry_Planar_TwoEndedCutSides
import Definitions.hex_ae.hex_60.Def_Tile_Geometry_Planar_TwoEndedCutContact
import Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield
import Definitions.hex_5a.hex_36.Def_Tile_MRW20_Route_Selector
import Definitions.hex_a4.hex_38.Def_Tile_MRW20_Route_Candidate
import Definitions.hex_3b.hex_43.Def_Tile_MRW20_Route_ContactCut
import Definitions.hex_1a.hex_6c.Def_Tile_MRW20_Dominant
import Definitions.hex_55.hex_02.Def_Tile_MRW20_RegionD
import Definitions.hex_3f.hex_c5.Def_Tile_MRW20_Route_Contacts
import Definitions.hex_0c.hex_5d.Def_Tile_MRW20_RouteRegionCut
import Definitions.hex_c3.hex_fc.Def_Tile_MRW20_RouteRegion
import Definitions.hex_5d.hex_5e.Def_Tile_MRW20_RouteRegionExchange
import Definitions.hex_ed.hex_a5.Def_Tile_MRW20_RouteRegionReturn
import Definitions.hex_c5.hex_76.Def_Tile_MRW20_Workspace
import Definitions.hex_79.hex_c0.Def_Tile_MRW20_RouteRegionDeparture
import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_b5.hex_db.Def_Tile_ATAM_Glue
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Planar.Turn
section

namespace Tile

namespace Geometry

namespace Planar

theorem turnRight_east : turnRight east = south := by decide

theorem turnRight_north : turnRight north = east := by decide

theorem turnRight_west : turnRight west = north := by decide

theorem turnRight_south : turnRight south = west := by decide

end Planar

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.CycleParity
section

namespace Tile

namespace Geometry

namespace Planar

open Finset

namespace UnitEdge

/-- Every unit step runs along some unit edge. -/
theorem exists_traverses {p q : Point} (h : UnitStep p q) : ∃ e : UnitEdge, e.Traverses p q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨horizontal (x, y), Or.inl ⟨rfl, by simp [tip, h1, h2]⟩⟩
  · exact ⟨horizontal (x', y'), Or.inr ⟨by simp [tip, h1, h2], rfl⟩⟩
  · exact ⟨vertical (x, y), Or.inl ⟨rfl, by simp [tip, h1, h2]⟩⟩
  · exact ⟨vertical (x', y'), Or.inr ⟨by simp [tip, h1, h2], rfl⟩⟩

end UnitEdge

namespace ClosedWalk

variable (w : ClosedWalk)

end ClosedWalk

section CellValues

variable (a b : ℤ)

end CellValues

namespace ClosedWalk

variable (w : ClosedWalk)

end ClosedWalk

end Planar

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.Visibility
section

namespace Tile

namespace Geometry

namespace Planar

theorem stepVector_east : stepVector east = (1, 0) := by
  simp [stepVector, east, Point.ofPosition, Direction.step, AxisSign.coefficient]

theorem stepVector_west : stepVector west = (-1, 0) := by
  simp [stepVector, west, Point.ofPosition, Direction.step, AxisSign.coefficient]

theorem stepVector_north : stepVector north = (0, 1) := by
  simp [stepVector, north, Point.ofPosition, Direction.step, AxisSign.coefficient]

theorem stepVector_south : stepVector south = (0, -1) := by
  simp [stepVector, south, Point.ofPosition, Direction.step, AxisSign.coefficient]

end Planar

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.TwoEndedCut
section

namespace Tile

namespace Geometry

namespace Planar

namespace MicroPath

variable (P : MicroPath)

end MicroPath

namespace ClosedWalk

end ClosedWalk

namespace TwoEndedCut

variable (κ : TwoEndedCut)

end TwoEndedCut

section Closing

variable {B : Box} {c0 c1 X0 X1 t0 t1 Xe : ℤ}

end Closing

namespace TwoEndedCut

variable (κ : TwoEndedCut) (B : Box)

variable {κ B}

theorem leftCell_swap {p q : Point} (h : UnitStep p q) : leftCell q p = rightCell p q := by
  unfold leftCell rightCell
  simp only [UnitStep] at h
  split_ifs <;> first | omega | (simp only [Prod.mk.injEq]; omega)

theorem reverse_m : κ.reverse.m = κ.m := MicroPath.len_reverse _

theorem reverse_X0 : κ.reverse.X0 = κ.X1 := by
  show (κ.core.reverse.pt 0).1 = (κ.core.pt κ.core.len).1
  rw [MicroPath.pt_reverse _ (Nat.zero_le _), Nat.sub_zero]

theorem reverse_y0 : κ.reverse.y0 = κ.y1 := by
  show (κ.core.reverse.pt 0).2 = (κ.core.pt κ.core.len).2
  rw [MicroPath.pt_reverse _ (Nat.zero_le _), Nat.sub_zero]

theorem reverse_X1 : κ.reverse.X1 = κ.X0 := by
  show (κ.core.reverse.pt κ.core.reverse.len).1 = (κ.core.pt 0).1
  rw [MicroPath.len_reverse, MicroPath.pt_reverse _ le_rfl, Nat.sub_self]

theorem reverse_y1 : κ.reverse.y1 = κ.y0 := by
  show (κ.core.reverse.pt κ.core.reverse.len).2 = (κ.core.pt 0).2
  rw [MicroPath.len_reverse, MicroPath.pt_reverse _ le_rfl, Nat.sub_self]

theorem cutPt_reverse (k : ℤ) : κ.reverse.cutPt k = κ.cutPt ((κ.m : ℤ) - k) := by
  have hm := κ.reverse_m
  by_cases hk : k ≤ 0
  · rw [κ.reverse.cutPt_ray0 hk, κ.cutPt_ray1 (by omega), reverse_X0, reverse_y0]
    refine Prod.ext rfl ?_
    show κ.y1 + κ.d1.coefficient * (-k) = κ.y1 + κ.d1.coefficient * (κ.m - k - κ.m)
    ring
  · by_cases hk2 : k ≤ κ.m
    · rw [κ.reverse.cutPt_core (by omega) (by omega), κ.cutPt_core (by omega) (by omega)]
      show κ.core.reverse.pt k.toNat = _
      rw [MicroPath.pt_reverse _ (by have := κ.m_eq; omega)]
      congr 1
      have := κ.m_eq
      omega
    · rw [κ.reverse.cutPt_ray1 (by omega), κ.cutPt_ray0 (by omega), reverse_X1, reverse_y1]
      refine Prod.ext rfl ?_
      show κ.y0 + κ.d0.coefficient * (k - κ.reverse.m) = κ.y0 + κ.d0.coefficient * (-(κ.m - k))
      rw [hm]
      ring

theorem reverse_isCutEdge (e : UnitEdge) : κ.reverse.isCutEdge e ↔ κ.isCutEdge e := by
  constructor
  · rintro ⟨k, h⟩
    refine ⟨κ.m - (k + 1), ?_⟩
    rw [κ.cutPt_reverse, κ.cutPt_reverse] at h
    rw [show (κ.m : ℤ) - (k + 1) + 1 = κ.m - k by ring]
    exact (UnitEdge.traverses_comm _ _ _).mp h
  · rintro ⟨k, h⟩
    refine ⟨κ.m - (k + 1), ?_⟩
    rw [κ.cutPt_reverse, κ.cutPt_reverse,
      show (κ.m : ℤ) - (κ.m - (k + 1)) = k + 1 by ring,
      show (κ.m : ℤ) - (κ.m - (k + 1) + 1) = k by ring]
    exact (UnitEdge.traverses_comm _ _ _).mp h

theorem sideParity_reverse (c : Cell) : κ.reverse.sideParity c = κ.sideParity c := by
  rw [sideParity_eq, sideParity_eq, reverse_m]
  have hcore : ∑ i ∈ Finset.range κ.m,
      ind (LeftCross c (κ.reverse.core.pt i) (κ.reverse.core.pt (i + 1))) =
      ∑ i ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt i) (κ.core.pt (i + 1))) := by
    rw [← Finset.sum_range_reflect (fun j => ind (LeftCross c (κ.core.pt j) (κ.core.pt (j + 1))))]
    apply Finset.sum_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    have hm := κ.m_eq
    show ind (LeftCross c (κ.core.reverse.pt i) (κ.core.reverse.pt (i + 1))) = _
    rw [MicroPath.pt_reverse _ (by omega), MicroPath.pt_reverse _ (by omega)]
    apply ind_congr
    rw [leftCross_comm]
    have e1 : κ.core.len - (i + 1) = κ.m - 1 - i := by omega
    have e2 : κ.core.len - i = κ.m - 1 - i + 1 := by omega
    rw [e1, e2]
  rw [hcore]
  show _ + ind (RayRow κ.d1 κ.reverse.y0 c.2 ∧ κ.reverse.X0 ≤ c.1) +
    ind (RayRow κ.d0 κ.reverse.y1 c.2 ∧ κ.reverse.X1 ≤ c.1) = _
  rw [reverse_X0, reverse_y0, reverse_X1, reverse_y1]
  ring

theorem shift_traverses (e : UnitEdge) (τ p q : Point) :
    (e.shift τ).Traverses (p + τ) (q + τ) ↔ e.Traverses p q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨u, v⟩ := τ
  rcases e with b | b <;> obtain ⟨b1, b2⟩ := b <;>
  simp only [UnitEdge.shift, UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip,
    Prod.mk_add_mk, Prod.mk.injEq] <;> omega

theorem leftCell_add (p q τ : Point) : leftCell (p + τ) (q + τ) = leftCell p q + τ := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨u, v⟩ := τ
  unfold leftCell
  simp only [Prod.mk_add_mk]
  split_ifs <;> first | (exfalso; omega) |
    (simp only [Prod.mk_add_mk, Prod.mk.injEq, and_true, true_and]; try omega)

theorem rayRow_add (d : AxisSign) (y b X a u v : ℤ) :
    (RayRow d (y + v) (b + v) ∧ X + u ≤ a + u) ↔ (RayRow d y b ∧ X ≤ a) := by
  unfold RayRow
  have h1 : b + v + 1 ≤ y + v ↔ b + 1 ≤ y := by omega
  have h2 : y + v ≤ b + v ↔ y ≤ b := by omega
  have h3 : X + u ≤ a + u ↔ X ≤ a := by omega
  rw [h1, h2, h3]

theorem leftCross_add (c : Cell) (p q τ : Point) :
    LeftCross (c + τ) (p + τ) (q + τ) ↔ LeftCross c p q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d, e⟩ := q
  obtain ⟨u, v⟩ := τ
  simp only [LeftCross, Prod.mk_add_mk]
  omega

section Translate

variable (t : Position 2)

theorem translate_m : (κ.translate t).m = κ.m := MicroPath.len_translate _ _

theorem translate_X0 : (κ.translate t).X0 = κ.X0 + t 0 := by
  show ((κ.core.translate t).pt 0).1 = (κ.core.pt 0).1 + t 0
  rw [MicroPath.pt_translate _ _ (Nat.zero_le _)]; rfl

theorem translate_y0 : (κ.translate t).y0 = κ.y0 + t 1 := by
  show ((κ.core.translate t).pt 0).2 = (κ.core.pt 0).2 + t 1
  rw [MicroPath.pt_translate _ _ (Nat.zero_le _)]; rfl

theorem translate_X1 : (κ.translate t).X1 = κ.X1 + t 0 := by
  show ((κ.core.translate t).pt (κ.core.translate t).len).1 = (κ.core.pt κ.core.len).1 + t 0
  rw [MicroPath.len_translate, MicroPath.pt_translate _ _ le_rfl]; rfl

theorem translate_y1 : (κ.translate t).y1 = κ.y1 + t 1 := by
  show ((κ.core.translate t).pt (κ.core.translate t).len).2 = (κ.core.pt κ.core.len).2 + t 1
  rw [MicroPath.len_translate, MicroPath.pt_translate _ _ le_rfl]; rfl

theorem cutPt_translate (k : ℤ) :
    (κ.translate t).cutPt k = κ.cutPt k + MicroPath.tau t := by
  have hm := κ.translate_m t
  by_cases hk : k ≤ 0
  · rw [(κ.translate t).cutPt_ray0 hk, κ.cutPt_ray0 hk, translate_X0, translate_y0]
    refine Prod.ext rfl ?_
    show κ.y0 + t 1 + κ.d0.coefficient * (-k) = κ.y0 + κ.d0.coefficient * (-k) + t 1
    ring
  · by_cases hk2 : k ≤ κ.m
    · rw [(κ.translate t).cutPt_core (by omega) (by omega), κ.cutPt_core (by omega) (by omega)]
      show (κ.core.translate t).pt k.toNat = _
      rw [MicroPath.pt_translate _ _ (by have := κ.m_eq; omega)]
    · rw [(κ.translate t).cutPt_ray1 (by omega), κ.cutPt_ray1 (by omega), translate_X1, translate_y1,
        hm]
      refine Prod.ext rfl ?_
      show κ.y1 + t 1 + κ.d1.coefficient * (k - κ.m) = κ.y1 + κ.d1.coefficient * (k - κ.m) + t 1
      ring

theorem translate_onCut (p : Point) :
    (κ.translate t).OnCut (p + MicroPath.tau t) ↔ κ.OnCut p := by
  constructor
  · rintro ⟨k, hk⟩
    rw [κ.cutPt_translate] at hk
    exact ⟨k, add_right_cancel hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [κ.cutPt_translate, hk]⟩

theorem translate_isCutStep (p q : Point) :
    (κ.translate t).IsCutStep (p + MicroPath.tau t) (q + MicroPath.tau t) ↔ κ.IsCutStep p q := by
  constructor
  · rintro ⟨k, hp, hq⟩
    rw [κ.cutPt_translate] at hp hq
    exact ⟨k, add_right_cancel hp, add_right_cancel hq⟩
  · rintro ⟨k, hp, hq⟩
    exact ⟨k, by rw [κ.cutPt_translate, hp], by rw [κ.cutPt_translate, hq]⟩

theorem translate_isCutEdge (e : UnitEdge) :
    (κ.translate t).isCutEdge (e.shift (MicroPath.tau t)) ↔ κ.isCutEdge e := by
  constructor
  · rintro ⟨k, hk⟩
    rw [κ.cutPt_translate, κ.cutPt_translate, shift_traverses] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [κ.cutPt_translate, κ.cutPt_translate, shift_traverses]; exact hk⟩

theorem translate_sideParity (c : Cell) :
    (κ.translate t).sideParity (c + MicroPath.tau t) = κ.sideParity c := by
  rw [sideParity_eq, sideParity_eq, translate_m]
  have hcore : ∑ i ∈ Finset.range κ.m, ind (LeftCross (c + MicroPath.tau t)
      ((κ.translate t).core.pt i) ((κ.translate t).core.pt (i + 1))) =
      ∑ i ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt i) (κ.core.pt (i + 1))) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    have hm := κ.m_eq
    show ind (LeftCross _ ((κ.core.translate t).pt i) ((κ.core.translate t).pt (i + 1))) = _
    rw [MicroPath.pt_translate _ _ (by omega), MicroPath.pt_translate _ _ (by omega)]
    exact ind_congr (leftCross_add _ _ _ _)
  rw [hcore]
  have r0 : ind (RayRow (κ.translate t).d0 (κ.translate t).y0 (c + MicroPath.tau t).2 ∧
      (κ.translate t).X0 ≤ (c + MicroPath.tau t).1) = ind (RayRow κ.d0 κ.y0 c.2 ∧ κ.X0 ≤ c.1) := by
    apply ind_congr
    have hd0 : (κ.translate t).d0 = κ.d0 := rfl
    rw [hd0, translate_y0, translate_X0]
    simp only [MicroPath.tau, Prod.fst_add, Prod.snd_add]
    exact rayRow_add _ _ _ _ _ _ _
  have r1 : ind (RayRow (κ.translate t).d1 (κ.translate t).y1 (c + MicroPath.tau t).2 ∧
      (κ.translate t).X1 ≤ (c + MicroPath.tau t).1) = ind (RayRow κ.d1 κ.y1 c.2 ∧ κ.X1 ≤ c.1) := by
    apply ind_congr
    have hd1 : (κ.translate t).d1 = κ.d1 := rfl
    rw [hd1, translate_y1, translate_X1]
    simp only [MicroPath.tau, Prod.fst_add, Prod.snd_add]
    exact rayRow_add _ _ _ _ _ _ _
  rw [r0, r1]

theorem translate_leftValue : (κ.translate t).leftValue = κ.leftValue := by
  unfold leftValue
  have h := leftCell_add (κ.X0, κ.y0 + κ.d0.coefficient) (κ.X0, κ.y0) (MicroPath.tau t)
  rw [translate_X0, translate_y0]
  show (κ.translate t).sideParity (leftCell (κ.X0 + t 0, κ.y0 + t 1 + κ.d0.coefficient)
    (κ.X0 + t 0, κ.y0 + t 1)) = _
  have e1 : ((κ.X0 + t 0, κ.y0 + t 1 + κ.d0.coefficient) : Point) =
      (κ.X0, κ.y0 + κ.d0.coefficient) + MicroPath.tau t :=
    Prod.ext (by simp [MicroPath.tau]) (by simp [MicroPath.tau]; ring)
  have e2 : ((κ.X0 + t 0, κ.y0 + t 1) : Point) = (κ.X0, κ.y0) + MicroPath.tau t := by
    simp [MicroPath.tau]
  rw [e1, e2, h, translate_sideParity]

end Translate

theorem zmod2_add_one_add_one (a : ZMod 2) : a + 1 + 1 = a := by revert a; decide

/-- **G1.15 (translation).** Translation by `t` transports cut points, oriented cut steps, cut
edges, side parity, point parity, the calibration `leftValue` and all five point predicates. -/
theorem g1_15_translate (t : Position 2) :
    (∀ p, (κ.translate t).OnCut (p + MicroPath.tau t) ↔ κ.OnCut p) ∧
    (∀ p q, (κ.translate t).IsCutStep (p + MicroPath.tau t) (q + MicroPath.tau t) ↔
      κ.IsCutStep p q) ∧
    (∀ e : UnitEdge, (κ.translate t).isCutEdge (e.shift (MicroPath.tau t)) ↔ κ.isCutEdge e) ∧
    (∀ c, (κ.translate t).sideParity (c + MicroPath.tau t) = κ.sideParity c) ∧
    (∀ p, (κ.translate t).pointParity (p + MicroPath.tau t) = κ.pointParity p) ∧
    (κ.translate t).leftValue = κ.leftValue ∧
    (∀ p, (κ.translate t).StrictLeft (p + MicroPath.tau t) ↔ κ.StrictLeft p) ∧
    (∀ p, (κ.translate t).StrictRight (p + MicroPath.tau t) ↔ κ.StrictRight p) ∧
    (∀ p, (κ.translate t).ClosedLeft (p + MicroPath.tau t) ↔ κ.ClosedLeft p) ∧
    (∀ p, (κ.translate t).ClosedRight (p + MicroPath.tau t) ↔ κ.ClosedRight p) := by
  have hs := κ.translate_sideParity t
  have hv := κ.translate_leftValue t
  have ho := κ.translate_onCut t
  have hp : ∀ p, (κ.translate t).pointParity (p + MicroPath.tau t) = κ.pointParity p :=
    fun p => hs p
  refine ⟨ho, κ.translate_isCutStep t, κ.translate_isCutEdge t, hs, hp, hv, ?_, ?_, ?_, ?_⟩
  · intro p; unfold StrictLeft; rw [ho, hp, hv]
  · intro p; unfold StrictRight; rw [ho, hp, hv]
  · intro p; unfold ClosedLeft StrictLeft; rw [ho, hp, hv]
  · intro p; unfold ClosedRight StrictRight; rw [ho, hp, hv]

end TwoEndedCut

end Planar

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.TwoEndedCutSides
section

namespace Tile

namespace Geometry

namespace Planar

namespace TwoEndedCut

variable (κ : TwoEndedCut)

theorem DualAdj.symm {κ : TwoEndedCut} {c c' : Cell} (h : κ.DualAdj c c') : κ.DualAdj c' c := by
  unfold DualAdj at *
  tauto

theorem DualReach.symm {κ : TwoEndedCut} {c c' : Cell} (h : κ.DualReach c c') :
    κ.DualReach c' c := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

theorem DualReach.trans {κ : TwoEndedCut} {c c' c'' : Cell} (h : κ.DualReach c c')
    (h' : κ.DualReach c' c'') : κ.DualReach c c'' := Relation.ReflTransGen.trans h h'

theorem DualAdj.parity {κ : TwoEndedCut} {c c' : Cell} (h : κ.DualAdj c c') :
    κ.sideParity c = κ.sideParity c' := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [κ.sideParity_east, ind_false _ h, add_zero]
  · rw [κ.sideParity_east, ind_false _ h, add_zero]
  · rw [κ.sideParity_north, ind_false _ h, add_zero]
  · rw [κ.sideParity_north, ind_false _ h, add_zero]

/-- **G1.6 (dual walks).** A finite dual-cell walk across non-cut edges has constant
side parity. -/
theorem DualReach.parity {κ : TwoEndedCut} {c c' : Cell} (h : κ.DualReach c c') :
    κ.sideParity c = κ.sideParity c' := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => rw [ih, hbc.parity]

end TwoEndedCut

theorem sectorCell_east (a b : ℤ) : sectorCell (a, b) east = (a, b) := by
  rw [sectorCell, stepVector_east]; simpa using leftCell_east a b

theorem sectorCell_west (a b : ℤ) : sectorCell (a, b) west = (a - 1, b - 1) := by
  rw [sectorCell, stepVector_west]; simpa [sub_eq_add_neg] using leftCell_west a b

theorem sectorCell_north (a b : ℤ) : sectorCell (a, b) north = (a - 1, b) := by
  rw [sectorCell, stepVector_north]; simpa using leftCell_north a b

theorem sectorCell_south (a b : ℤ) : sectorCell (a, b) south = (a, b - 1) := by
  rw [sectorCell, stepVector_south]; simpa [sub_eq_add_neg] using leftCell_south a b

theorem traverses_other {e : UnitEdge} {p a b : Point} (h1 : e.Traverses p a)
    (h2 : e.Traverses p b) : a = b := by
  cases e <;>
    (simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.ext_iff] at h1 h2 ⊢; omega)

theorem exists_dir {p q : Point} (h : UnitStep p q) : ∃ d : Direction 2, q = p + stepVector d := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [UnitStep] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨east, by rw [stepVector_east]; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
  · exact ⟨west, by rw [stepVector_west]; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
  · exact ⟨north, by rw [stepVector_north]; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
  · exact ⟨south, by rw [stepVector_south]; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩

theorem rightCell_sector (p : Point) (d : Direction 2) :
    rightCell p (p + stepVector d) = sectorCell p (turnRight d) := by
  obtain ⟨a, b⟩ := p
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · rw [turnRight_east, sectorCell_south, stepVector_east]; simpa using rightCell_east a b
  · rw [turnRight_west, sectorCell_north, stepVector_west]
    simpa [sub_eq_add_neg] using rightCell_west a b
  · rw [turnRight_north, sectorCell_east, stepVector_north]; simpa using rightCell_north a b
  · rw [turnRight_south, sectorCell_west, stepVector_south]
    simpa [sub_eq_add_neg] using rightCell_south a b

theorem turnRight_turnLeft (h : Direction 2) : turnRight (turnLeft h) = h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnRight_opposite (h : Direction 2) : turnRight h.opposite = turnLeft h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnRight_turnRight (h : Direction 2) : turnRight (turnRight h) = h.opposite := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem stepVector_injective : Function.Injective stepVector := fun _ _ hab =>
  Direction.step_injective (Point.ofPosition_injective hab)

theorem stepVector_opposite (d : Direction 2) : stepVector d.opposite = -stepVector d := by
  apply Prod.ext <;> simp [stepVector, Point.ofPosition, Direction.step_opposite]

theorem dr_left {A : Cell → Cell → Prop} (S : Direction 2 → Cell) (h o : Direction 2)
    (ho : o ≠ h.opposite)
    (hadj : ∀ d, ¬(d = h.opposite ∨ d = o) → A (S d) (S (turnRight d))) :
    Relation.ReflTransGen A (S (turnLeft h)) (S o) := by
  rcases (nonbacktracking_iff h o).mp ho with h1 | h1 | h1
  · rw [h1]
  · rw [h1] at hadj ⊢
    have := hadj (turnLeft h) (by
      rintro (e | e)
      · exact turnLeft_ne_opposite h e
      · exact turnLeft_ne_self h e)
    rw [turnRight_turnLeft] at this
    exact Relation.ReflTransGen.single this
  · rw [h1] at hadj ⊢
    have h1' := hadj (turnLeft h) (by
      rintro (e | e)
      · exact turnLeft_ne_opposite h e
      · exact turnLeft_ne_turnRight h e)
    rw [turnRight_turnLeft] at h1'
    have h2' := hadj h (by
      rintro (e | e)
      · exact Direction.opposite_ne_self h e.symm
      · exact turnRight_ne_self h e.symm)
    exact Relation.ReflTransGen.head h1' (Relation.ReflTransGen.single h2')

theorem dr_right {A : Cell → Cell → Prop} (S : Direction 2 → Cell) (hsymm : ∀ a b, A a b → A b a)
    (h o : Direction 2) (ho : o ≠ h.opposite)
    (hadj : ∀ d, ¬(d = h.opposite ∨ d = o) → A (S d) (S (turnRight d))) :
    Relation.ReflTransGen A (S h.opposite) (S (turnRight o)) := by
  rcases (nonbacktracking_iff h o).mp ho with h1 | h1 | h1
  · rw [h1] at hadj ⊢
    rw [turnRight_turnLeft]
    have a1 := hadj (turnRight h) (by
      rintro (e | e)
      · exact turnRight_ne_opposite h e
      · exact turnLeft_ne_turnRight h e.symm)
    rw [turnRight_turnRight] at a1
    have a2 := hadj h (by
      rintro (e | e)
      · exact Direction.opposite_ne_self h e.symm
      · exact turnLeft_ne_self h e.symm)
    exact Relation.ReflTransGen.head (hsymm _ _ a1)
      (Relation.ReflTransGen.single (hsymm _ _ a2))
  · rw [h1] at hadj ⊢
    have a1 := hadj (turnRight h) (by
      rintro (e | e)
      · exact turnRight_ne_opposite h e
      · exact turnRight_ne_self h e)
    rw [turnRight_turnRight] at a1
    exact Relation.ReflTransGen.single (hsymm _ _ a1)
  · rw [h1, turnRight_turnRight]

namespace TwoEndedCut

variable (κ : TwoEndedCut)

/-- Cut-ness of an edge at the cut point `cutPt k`: exactly when the other endpoint is the
predecessor or the successor. -/
theorem isCutEdge_at_iff {e : UnitEdge} {p q : Point} {k : ℤ} (hk : κ.cutPt k = p)
    (he : e.Traverses p q) :
    κ.isCutEdge e ↔ (q = κ.cutPt (k - 1) ∨ q = κ.cutPt (k + 1)) := by
  subst hk
  constructor
  · intro hc
    have hb : e.base = κ.cutPt k ∨ e.tip = κ.cutPt k := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
    rcases κ.cutEdge_at hb hc with h | h
    · left
      exact (traverses_other ((UnitEdge.traverses_comm _ _ _).mp h) he).symm
    · right
      exact (traverses_other h he).symm
  · rintro (rfl | rfl)
    · refine ⟨k - 1, ?_⟩
      rw [sub_add_cancel]
      exact (UnitEdge.traverses_comm _ _ _).mp he
    · exact ⟨k, he⟩

theorem star_of_steps {u p v : Point} (h1 : κ.IsCutStep u p) (h2 : κ.IsCutStep p v) :
    ∃ k : ℤ, κ.cutPt (k - 1) = u ∧ κ.cutPt k = p ∧ κ.cutPt (k + 1) = v := by
  obtain ⟨i, hi1, hi2⟩ := h1
  obtain ⟨j, hj1, hj2⟩ := h2
  have : j = i + 1 := κ.cutPt_injective (hj1.trans hi2.symm)
  subst this
  exact ⟨i + 1, by rw [add_sub_cancel_right]; exact hi1, hj1, hj2⟩

/-- The edge leaving `p` in direction `d` has the sector of `d` and the next sector clockwise as
its two flanks. -/
theorem sector_edge (p : Point) (d : Direction 2) :
    ∃ e : UnitEdge, e.Traverses p (p + stepVector d) ∧
      ((sectorCell p d = e.flankHi ∧ sectorCell p (turnRight d) = e.flankLo) ∨
        (sectorCell p d = e.flankLo ∧ sectorCell p (turnRight d) = e.flankHi)) := by
  obtain ⟨a, b⟩ := p
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · refine ⟨.horizontal (a, b), ?_, ?_⟩
    · rw [stepVector_east]
      left
      simp [UnitEdge.base, UnitEdge.tip]
    · rw [turnRight_east, sectorCell_east, sectorCell_south]
      left; simp [UnitEdge.flankHi, UnitEdge.flankLo]
  · refine ⟨.horizontal (a - 1, b), ?_, ?_⟩
    · rw [stepVector_west]
      right
      simp [UnitEdge.base, UnitEdge.tip, sub_eq_add_neg]
    · rw [turnRight_west, sectorCell_west, sectorCell_north]
      right; simp [UnitEdge.flankHi, UnitEdge.flankLo]
  · refine ⟨.vertical (a, b), ?_, ?_⟩
    · rw [stepVector_north]
      left
      simp [UnitEdge.base, UnitEdge.tip]
    · rw [turnRight_north, sectorCell_north, sectorCell_east]
      right; simp [UnitEdge.flankHi, UnitEdge.flankLo]
  · refine ⟨.vertical (a, b - 1), ?_, ?_⟩
    · rw [stepVector_south]
      right
      simp [UnitEdge.base, UnitEdge.tip, sub_eq_add_neg]
    · rw [turnRight_south, sectorCell_south, sectorCell_west]
      left; simp [UnitEdge.flankHi, UnitEdge.flankLo]

/-- The flanks of a non-cut edge are dual-adjacent. -/
theorem dualAdj_of_flanks (e : UnitEdge) (hnc : ¬κ.isCutEdge e) :
    κ.DualAdj e.flankLo e.flankHi := by
  cases e with
  | horizontal b =>
    obtain ⟨a, c⟩ := b
    refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
    · simp [UnitEdge.flankLo, UnitEdge.flankHi, Cell.north]
    · simpa [UnitEdge.flankLo, Cell.northEdge] using hnc
  | vertical b =>
    obtain ⟨a, c⟩ := b
    refine Or.inl ⟨?_, ?_⟩
    · simp [UnitEdge.flankLo, UnitEdge.flankHi, Cell.east]
    · simpa [UnitEdge.flankLo, Cell.eastEdge] using hnc

theorem sideParity_LF (i : ℤ) : κ.sideParity (κ.LF i) = κ.leftValue := (κ.step_cells i).1

theorem sideParity_RF (i : ℤ) : κ.sideParity (κ.RF i) = κ.leftValue + 1 := (κ.step_cells i).2

/-- Local data at the cut point `cutPt j`: the headings `h` (in) and `o` (out), the flank cells
as sectors, and dual adjacency of consecutive sectors across the non-cut edges. -/
theorem star_data (j : ℤ) :
    ∃ h o : Direction 2, o ≠ h.opposite ∧
      leftCell (κ.cutPt (j - 1)) (κ.cutPt j) = sectorCell (κ.cutPt j) (turnLeft h) ∧
      leftCell (κ.cutPt j) (κ.cutPt (j + 1)) = sectorCell (κ.cutPt j) o ∧
      rightCell (κ.cutPt (j - 1)) (κ.cutPt j) = sectorCell (κ.cutPt j) h.opposite ∧
      rightCell (κ.cutPt j) (κ.cutPt (j + 1)) = sectorCell (κ.cutPt j) (turnRight o) ∧
      ∀ d, ¬(d = h.opposite ∨ d = o) →
        κ.DualAdj (sectorCell (κ.cutPt j) d) (sectorCell (κ.cutPt j) (turnRight d)) := by
  have hu : UnitStep (κ.cutPt (j - 1)) (κ.cutPt j) := by
    simpa using κ.cutPt_unitStep (j - 1)
  obtain ⟨h, hh⟩ := exists_dir hu
  obtain ⟨o, ho⟩ := exists_dir (κ.cutPt_unitStep j)
  obtain ⟨p, hp⟩ : ∃ p, κ.cutPt j = p := ⟨_, rfl⟩
  rw [hp] at hh ho hu ⊢
  have hpu : κ.cutPt (j - 1) = p + stepVector h.opposite := by
    rw [stepVector_opposite, hh]; exact (add_neg_cancel_right _ _).symm
  have hoh : o ≠ h.opposite := by
    intro hoo
    have : κ.cutPt (j + 1) = κ.cutPt (j - 1) := by rw [ho, hpu, hoo]
    have := κ.cutPt_injective this
    omega
  refine ⟨h, o, hoh, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leftCell_swap hu.symm, hpu, rightCell_sector, turnRight_opposite]
  · rw [ho]; rfl
  · rw [← leftCell_swap hu, hpu]; rfl
  · rw [ho, rightCell_sector]
  · intro d hd
    obtain ⟨e, he, hfl⟩ := sector_edge p d
    have hnc : ¬κ.isCutEdge e := by
      rw [κ.isCutEdge_at_iff hp he]
      rintro (hc | hc)
      · apply hd; left
        rw [hpu] at hc
        exact stepVector_injective (add_left_cancel hc)
      · apply hd; right
        rw [ho] at hc
        exact stepVector_injective (add_left_cancel hc)
    rcases hfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact (κ.dualAdj_of_flanks e hnc).symm
    · rw [h1, h2]; exact κ.dualAdj_of_flanks e hnc

theorem LF_step (i : ℤ) : κ.DualReach (κ.LF i) (κ.LF (i + 1)) := by
  obtain ⟨h, o, ho, e1, e2, -, -, hadj⟩ := κ.star_data (i + 1)
  have := dr_left (A := κ.DualAdj) (sectorCell (κ.cutPt (i + 1))) h o ho hadj
  rw [← e1, ← e2, add_sub_cancel_right] at this
  exact this

theorem RF_step (i : ℤ) : κ.DualReach (κ.RF i) (κ.RF (i + 1)) := by
  obtain ⟨h, o, ho, -, -, e3, e4, hadj⟩ := κ.star_data (i + 1)
  have := dr_right (A := κ.DualAdj) (sectorCell (κ.cutPt (i + 1))) (fun _ _ h => h.symm) h o ho hadj
  rw [← e3, ← e4, add_sub_cancel_right] at this
  exact this

theorem DualReach.single {c c' : Cell} (h : κ.DualAdj c c') : κ.DualReach c c' :=
  Relation.ReflTransGen.single h

theorem LF_reach_nat (i : ℤ) (n : ℕ) : κ.DualReach (κ.LF i) (κ.LF (i + n)) := by
  induction n with
  | zero => simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
  | succ n ih =>
    have := κ.LF_step (i + n)
    rw [show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
    exact ih.trans this

theorem LF_conn (j k : ℤ) : κ.DualReach (κ.LF j) (κ.LF k) := by
  rcases le_total j k with h | h
  · have := κ.LF_reach_nat j (k - j).toNat
    rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  · have := κ.LF_reach_nat k (j - k).toNat
    rw [show k + ((j - k).toNat : ℤ) = j by omega] at this
    exact this.symm

theorem RF_reach_nat (i : ℤ) (n : ℕ) : κ.DualReach (κ.RF i) (κ.RF (i + n)) := by
  induction n with
  | zero => simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
  | succ n ih =>
    have := κ.RF_step (i + n)
    rw [show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
    exact ih.trans this

theorem RF_conn (j k : ℤ) : κ.DualReach (κ.RF j) (κ.RF k) := by
  rcases le_total j k with h | h
  · have := κ.RF_reach_nat j (k - j).toNat
    rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  · have := κ.RF_reach_nat k (j - k).toNat
    rw [show k + ((j - k).toNat : ℤ) = j by omega] at this
    exact this.symm

end TwoEndedCut

theorem flank_pair {e : UnitEdge} {p q : Point} (h : e.Traverses p q) :
    (leftCell p q = e.flankHi ∧ leftCell q p = e.flankLo) ∨
      (leftCell p q = e.flankLo ∧ leftCell q p = e.flankHi) := by
  cases e with
  | horizontal b =>
    obtain ⟨a, c⟩ := b
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      simp only [UnitEdge.base, UnitEdge.tip, UnitEdge.flankHi, UnitEdge.flankLo]
      exact ⟨leftCell_east a c, leftCell_from_east a c⟩
    · right
      simp only [UnitEdge.base, UnitEdge.tip, UnitEdge.flankHi, UnitEdge.flankLo]
      exact ⟨leftCell_from_east a c, leftCell_east a c⟩
  | vertical b =>
    obtain ⟨a, c⟩ := b
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right
      simp only [UnitEdge.base, UnitEdge.tip, UnitEdge.flankHi, UnitEdge.flankLo]
      exact ⟨leftCell_north a c, leftCell_from_north a c⟩
    · left
      simp only [UnitEdge.base, UnitEdge.tip, UnitEdge.flankHi, UnitEdge.flankLo]
      exact ⟨leftCell_from_north a c, leftCell_north a c⟩

namespace TwoEndedCut

variable (κ : TwoEndedCut)

theorem cutEdge_flanks {e : UnitEdge} (hc : κ.isCutEdge e) :
    ∃ k, (e.flankHi = κ.LF k ∧ e.flankLo = κ.RF k) ∨
      (e.flankLo = κ.LF k ∧ e.flankHi = κ.RF k) := by
  obtain ⟨k, hk⟩ := hc
  refine ⟨k, ?_⟩
  have hr : leftCell (κ.cutPt (k + 1)) (κ.cutPt k) = κ.RF k := leftCell_swap (κ.cutPt_unitStep k)
  rcases flank_pair hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm.trans hr⟩
  · exact Or.inr ⟨h1.symm, h2.symm.trans hr⟩

theorem good_of_reach {c c' : Cell} (h : κ.DualReach c c') (hg : κ.Good c') : κ.Good c := by
  rcases hg with hg | hg
  · exact Or.inl (h.trans hg)
  · exact Or.inr (h.trans hg)

theorem good_LF (k : ℤ) : κ.Good (κ.LF k) := Or.inl (κ.LF_conn k 0)

theorem good_RF (k : ℤ) : κ.Good (κ.RF k) := Or.inr (κ.RF_conn k 0)

theorem good_flanks {e : UnitEdge} (hc : κ.isCutEdge e) :
    κ.Good e.flankHi ∧ κ.Good e.flankLo := by
  obtain ⟨k, h | h⟩ := κ.cutEdge_flanks hc
  · rw [h.1, h.2]; exact ⟨κ.good_LF k, κ.good_RF k⟩
  · rw [h.1, h.2]; exact ⟨κ.good_RF k, κ.good_LF k⟩

/-- Reaching a flank: if a column `X` of vertical cut edges runs down to a row `Y` and no other
vertical edge at or below row `Y` is a cut edge, every cell is dual-connected to a flank. -/
theorem good_all (X Y : ℤ) (hcol : ∀ y ≤ Y, κ.isCutEdge (.vertical (X, y)))
    (hoth : ∀ x y, y ≤ Y → x ≠ X → ¬κ.isCutEdge (.vertical (x, y))) : ∀ c : Cell, κ.Good c := by
  have hadjE : ∀ x y, y ≤ Y → x + 1 ≠ X → κ.DualAdj (x, y) (x + 1, y) := by
    intro x y hy hx
    exact Or.inl ⟨rfl, hoth _ _ hy hx⟩
  have row : ∀ y ≤ Y, ∀ x, κ.Good (x, y) := by
    intro y hy x
    have hE : κ.Good (X, y) := (κ.good_flanks (hcol y hy)).1
    have hW : κ.Good (X - 1, y) := (κ.good_flanks (hcol y hy)).2
    have east : ∀ n : ℕ, κ.Good (X + n, y) := by
      intro n
      induction n with
      | zero => simpa using hE
      | succ n ih =>
        have hA : κ.DualAdj (X + n, y) (X + n + 1, y) := hadjE (X + n) y hy (by omega)
        have : κ.DualReach (X + ((n + 1 : ℕ) : ℤ), y) (X + n, y) := by
          rw [show X + ((n + 1 : ℕ) : ℤ) = X + n + 1 by push_cast; ring]
          exact (DualReach.single (κ := κ) hA).symm
        exact κ.good_of_reach this ih
    have west : ∀ n : ℕ, κ.Good (X - 1 - n, y) := by
      intro n
      induction n with
      | zero => simpa using hW
      | succ n ih =>
        have hA : κ.DualAdj (X - 1 - n - 1, y) (X - 1 - n - 1 + 1, y) :=
          hadjE (X - 1 - n - 1) y hy (by omega)
        rw [show X - 1 - (n : ℤ) - 1 + 1 = X - 1 - n by ring] at hA
        have : κ.DualReach (X - 1 - ((n + 1 : ℕ) : ℤ), y) (X - 1 - n, y) := by
          rw [show X - 1 - ((n + 1 : ℕ) : ℤ) = X - 1 - n - 1 by push_cast; ring]
          exact DualReach.single (κ := κ) hA
        exact κ.good_of_reach this ih
    by_cases hx : X ≤ x
    · have := east (x - X).toNat
      rwa [show X + ((x - X).toNat : ℤ) = x by omega] at this
    · have := west (X - 1 - x).toNat
      rwa [show X - 1 - ((X - 1 - x).toNat : ℤ) = x by omega] at this
  have up : ∀ n : ℕ, ∀ x, κ.Good (x, Y + n) := by
    intro n
    induction n with
    | zero => intro x; simpa using row Y le_rfl x
    | succ n ih =>
      intro x
      rw [show Y + ((n + 1 : ℕ) : ℤ) = Y + n + 1 by push_cast; ring]
      by_cases hc : κ.isCutEdge (.horizontal (x, Y + n + 1))
      · exact (κ.good_flanks hc).1
      · have hA : κ.DualAdj (x, Y + n) (x, Y + n + 1) := Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩))
        exact κ.good_of_reach (DualReach.single (κ := κ) hA).symm (ih x)
  rintro ⟨x, y⟩
  by_cases hy : y ≤ Y
  · exact row y hy x
  · have := up (y - Y).toNat x
    rwa [show Y + ((y - Y).toNat : ℤ) = y by omega] at this

/-- For a (south, north) cut every cell is dual-connected to a flank. -/
theorem good_all_negpos (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive) :
    ∀ c : Cell, κ.Good c := by
  obtain ⟨B, hB, -⟩ := κ.exists_covers []
  have hc0 : κ.d0.coefficient = -1 := (negative_iff _).mp hd0
  have hc1 : κ.d1.coefficient = 1 := (positive_iff _).mp hd1
  have low : ∀ j : ℤ, (κ.cutPt j).2 < B.ymin → j ≤ 0 ∧ κ.cutPt j = (κ.X0, κ.y0 + j) := by
    intro j hj
    rcases κ.cls j with ⟨hj0, e⟩ | ⟨n, rfl, hn, e⟩ | ⟨hjm, e⟩
    · refine ⟨hj0, ?_⟩
      rw [e, hc0]
      exact Prod.ext rfl (by simp only []; ring)
    · exfalso
      have h1 := hB n hn
      simp only [Box.Contains] at h1
      have e2 : (κ.cutPt (n : ℤ)).2 = (κ.core.pt n).2 := congrArg Prod.snd e
      omega
    · exfalso
      have h1 := hB κ.m le_rfl
      simp only [Box.Contains] at h1
      have e2 : (κ.cutPt j).2 = κ.y1 + κ.d1.coefficient * (j - κ.m) := congrArg Prod.snd e
      have h' : κ.y1 = (κ.core.pt κ.m).2 := rfl
      rw [hc1] at e2
      omega
  have hy0 : B.ymin ≤ κ.y0 := (hB 0 (Nat.zero_le _)).2.2.1
  apply κ.good_all κ.X0 (B.ymin - 2)
  · intro y hy
    refine ⟨y - κ.y0, Or.inl ⟨?_, ?_⟩⟩
    · rw [κ.cutPt_ray0 (by omega), hc0]
      exact Prod.ext rfl (by show _ = y; ring)
    · rw [κ.cutPt_ray0 (by omega), hc0]
      exact Prod.ext rfl (by show _ = y + 1; ring)
  · intro x y hy hx hc
    obtain ⟨k, hk⟩ := hc
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hl := low k (by rw [h1]; show y < B.ymin; omega)
      exact hx (congrArg Prod.fst (h1.symm.trans hl.2))
    · have hl := low (k + 1) (by rw [h2]; show y < B.ymin; omega)
      exact hx (congrArg Prod.fst (h2.symm.trans hl.2))

theorem dualAdj_reverse {c c' : Cell} (h : κ.reverse.DualAdj c c') : κ.DualAdj c c' := by
  unfold DualAdj at *
  simpa only [reverse_isCutEdge] using h

theorem dualReach_reverse {c c' : Cell} (h : κ.reverse.DualReach c c') : κ.DualReach c c' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (κ.dualAdj_reverse hbc)

theorem g1_10_negpos (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive) (c c' : Cell)
    (h : κ.sideParity c = κ.sideParity c') : κ.DualReach c c' := by
  have g := κ.good_all_negpos hd0 hd1
  have p1 := κ.sideParity_LF 0
  have p2 := κ.sideParity_RF 0
  have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  rcases g c with a | a <;> rcases g c' with b | b
  · exact a.trans b.symm
  · exfalso
    have e1 := a.parity
    have e2 := b.parity
    rw [p1] at e1
    rw [p2] at e2
    exact hz _ (e1.symm.trans (h.trans e2))
  · exfalso
    have e1 := a.parity
    have e2 := b.parity
    rw [p2] at e1
    rw [p1] at e2
    exact hz _ (e2.symm.trans (h.symm.trans e1))
  · exact a.trans b.symm

/-- **G1.10 (two dual components, mixed tails).**  For a cut with one south and one north tail,
two cells have equal side parity iff they are joined by a finite dual walk across non-cut edges;
both labels occur, so these are exactly the two non-empty dual components. -/
theorem g1_10 (hmix : κ.d0 ≠ κ.d1) :
    (∀ c c' : Cell, κ.sideParity c = κ.sideParity c' ↔ κ.DualReach c c') ∧
      (∃ c, κ.LeftCell c) ∧ (∃ c, κ.RightCell c) := by
  refine ⟨fun c c' => ⟨?_, fun h => h.parity⟩, ?_, ?_⟩
  · intro h
    cases hd0 : κ.d0 <;> cases hd1 : κ.d1
    · exact absurd (hd0.trans hd1.symm) hmix
    · exact κ.g1_10_negpos hd0 hd1 c c' h
    · have := κ.reverse.g1_10_negpos (by simpa [reverse] using hd1)
        (by simpa [reverse] using hd0) c c' (by rw [κ.sideParity_reverse, κ.sideParity_reverse]; exact h)
      exact κ.dualReach_reverse this
    · exact absurd (hd0.trans hd1.symm) hmix
  · obtain ⟨c, -, hc⟩ := (κ.g1_8.2 (κ.cutPt 0) ⟨0, rfl⟩).1
    exact ⟨c, hc⟩
  · obtain ⟨c, -, hc⟩ := (κ.g1_8.2 (κ.cutPt 0) ⟨0, rfl⟩).2
    exact ⟨c, hc⟩

/-- Both flank cells of an edge are incident to both of its endpoints. -/
theorem flank_incident {e : UnitEdge} {p q : Point} (h : e.Traverses p q) :
    (CellIncident p e.flankLo ∧ CellIncident p e.flankHi) ∧
      (CellIncident q e.flankLo ∧ CellIncident q e.flankHi) := by
  cases e with
  | horizontal b =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp [CellIncident, UnitEdge.flankLo, UnitEdge.flankHi, UnitEdge.base, UnitEdge.tip]) <;>
      omega
  | vertical b =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp [CellIncident, UnitEdge.flankLo, UnitEdge.flankHi, UnitEdge.base, UnitEdge.tip]) <;>
      omega

/-- A cut edge only joins cut points. -/
theorem onCut_of_cutEdge {e : UnitEdge} {p q : Point} (h : e.Traverses p q)
    (hc : κ.isCutEdge e) : κ.OnCut p ∧ κ.OnCut q := by
  have := κ.cutEdge_endpoints hc
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · exact ⟨this.2, this.1⟩

/-- Off-cut endpoint: the flank cells of a non-cut-edge step carry that endpoint's parity. -/
theorem flank_parity_of_offcut {e : UnitEdge} {p q : Point} (h : e.Traverses p q)
    (hq : ¬κ.OnCut q) :
    κ.sideParity e.flankLo = κ.pointParity q ∧ κ.sideParity e.flankHi = κ.pointParity q ∧
      ¬κ.isCutEdge e := by
  have hi := (flank_incident h).2
  exact ⟨κ.cells_at_offcut hq hi.1, κ.cells_at_offcut hq hi.2,
    fun hc => hq (κ.onCut_of_cutEdge h hc).2⟩

theorem dualAdj_edge {a b : Cell} (h : κ.DualAdj a b) :
    ∃ e : UnitEdge, ¬κ.isCutEdge e ∧
      ((a = e.flankLo ∧ b = e.flankHi) ∨ (a = e.flankHi ∧ b = e.flankLo)) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  rcases h with ⟨hb, hn⟩ | ⟨ha, hn⟩ | ⟨hb, hn⟩ | ⟨ha, hn⟩
  · refine ⟨Cell.eastEdge (x, y), hn, Or.inl ⟨?_, ?_⟩⟩
    · simp [Cell.eastEdge, UnitEdge.flankLo]
    · simpa [Cell.eastEdge, UnitEdge.flankHi, Cell.east] using hb
  · refine ⟨Cell.eastEdge (x', y'), hn, Or.inr ⟨?_, ?_⟩⟩
    · simpa [Cell.eastEdge, UnitEdge.flankHi, Cell.east] using ha
    · simp [Cell.eastEdge, UnitEdge.flankLo]
  · refine ⟨Cell.northEdge (x, y), hn, Or.inl ⟨?_, ?_⟩⟩
    · simp [Cell.northEdge, UnitEdge.flankLo]
    · simpa [Cell.northEdge, UnitEdge.flankHi, Cell.north] using hb
  · refine ⟨Cell.northEdge (x', y'), hn, Or.inr ⟨?_, ?_⟩⟩
    · simpa [Cell.northEdge, UnitEdge.flankHi, Cell.north] using ha
    · simp [Cell.northEdge, UnitEdge.flankLo]

theorem zmod2_eq_of_ne_add_one (a b : ZMod 2) (h : a ≠ b + 1) : a = b := by revert a b; decide

theorem nest_step (σ : TwoEndedCut) (hc : κ.CurveInClosedRight σ) {a b : Cell}
    (hab : κ.DualAdj a b) (ha : κ.LeftCell a) : σ.sideParity a = σ.sideParity b := by
  obtain ⟨e, hne, hfl⟩ := κ.dualAdj_edge hab
  have hpar := κ.flank_parity_eq_of_not e hne
  have hs : ¬σ.isCutEdge e := by
    intro hs
    rcases hc e hs with hk | ⟨hr1, hr2⟩
    · exact hne hk
    · rcases hfl with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1] at ha
        exact zmod2_not_self_add_one _ (ha.symm.trans hr1)
      · rw [h1] at ha
        exact zmod2_not_self_add_one _ (ha.symm.trans hr2)
  have := σ.flank_parity_eq_of_not e hs
  rcases hfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact this.symm
  · rw [h1, h2]; exact this

theorem nest_cell (σ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1) (hc : κ.CurveInClosedRight σ)
    (w : Cell) (hwk : κ.LeftCell w) (hws : σ.LeftCell w) (c : Cell) (hck : κ.LeftCell c) :
    σ.LeftCell c := by
  have hreach : κ.DualReach c w := ((κ.g1_10 hmix).1 c w).mp (hck.trans hwk.symm)
  have key : ∀ b, κ.DualReach c b → σ.sideParity c = σ.sideParity b := by
    intro b hb
    induction hb with
    | refl => rfl
    | @tail b' b hcb' hbb ih =>
      have hp : κ.LeftCell b' := by
        unfold LeftCell; rw [← DualReach.parity (κ := κ) hcb']; exact hck
      rw [ih]; exact κ.nest_step σ hc hbb hp
  unfold LeftCell
  rw [key w hreach]
  exact hws

theorem sigma_closedRight (σ : TwoEndedCut) (hc : κ.CurveInClosedRight σ) {p : Point}
    (hp : σ.OnCut p) : κ.ClosedRight p := by
  obtain ⟨j, rfl⟩ := hp
  obtain ⟨e, he⟩ := UnitEdge.exists_traverses (σ.cutPt_unitStep j)
  rcases hc e ⟨j, he⟩ with hk | ⟨hr1, hr2⟩
  · exact Or.inl (κ.onCut_of_cutEdge he hk).1
  · by_cases hon : κ.OnCut (σ.cutPt j)
    · exact Or.inl hon
    · right
      refine ⟨hon, ?_⟩
      have hi := (flank_incident he).1
      rw [← κ.cells_at_offcut hon hi.1]
      exact hr1

theorem strictLeft_not_sigma (σ : TwoEndedCut) (hc : κ.CurveInClosedRight σ) {p : Point}
    (hp : κ.StrictLeft p) : ¬σ.OnCut p := by
  intro hs
  rcases κ.sigma_closedRight σ hc hs with h | h
  · exact hp.1 h
  · exact zmod2_not_self_add_one _ (hp.2.symm.trans h.2)

/-- **G1.11 (nesting, mixed tails).** If `σ` lies in the closed right side of `κ` and `w` is a
cell that is left for both cuts, then `κ`-left cells are `σ`-left, and consequently
`StrictLeft κ ⊆ StrictLeft σ`, `ClosedRight σ ⊆ ClosedRight κ`, `StrictRight σ ⊆
StrictRight κ`, and a `κ`-cut point that is not on the `σ`-cut is strictly left of `σ`. -/
theorem g1_11 (σ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1) (_hmixσ : σ.d0 ≠ σ.d1)
    (hc : κ.CurveInClosedRight σ) (w : Cell) (hwk : κ.LeftCell w) (hws : σ.LeftCell w) :
    (∀ c, κ.LeftCell c → σ.LeftCell c) ∧
    (∀ p, κ.StrictLeft p → σ.StrictLeft p) ∧
    (∀ p, σ.ClosedRight p → κ.ClosedRight p) ∧
    (∀ p, σ.StrictRight p → κ.StrictRight p) ∧
    (∀ p, κ.OnCut p → ¬σ.OnCut p → σ.StrictLeft p) := by
  have hcell := κ.nest_cell σ hmix hc w hwk hws
  have hsl : ∀ p, κ.StrictLeft p → σ.StrictLeft p := fun p hp =>
    ⟨κ.strictLeft_not_sigma σ hc hp, hcell p hp.2⟩
  have hon : ∀ p, κ.OnCut p → ¬σ.OnCut p → σ.StrictLeft p := by
    intro p hp hnp
    obtain ⟨c, hinc, hcl⟩ := (κ.g1_8.2 p hp).1
    refine ⟨hnp, ?_⟩
    rw [← σ.cells_at_offcut hnp hinc]
    exact hcell c hcl
  have hcr : ∀ p, σ.ClosedRight p → κ.ClosedRight p := by
    intro p hp
    rcases hp with hp | hp
    · exact κ.sigma_closedRight σ hc hp
    · by_contra hno
      have hnk : ¬κ.OnCut p := fun h => hno (Or.inl h)
      have hpp : κ.pointParity p = κ.leftValue := by
        apply zmod2_eq_of_ne_add_one
        intro h
        exact hno (Or.inr ⟨hnk, h⟩)
      have := hsl p ⟨hnk, hpp⟩
      exact zmod2_not_self_add_one _ (this.2.symm.trans hp.2)
  refine ⟨hcell, hsl, hcr, ?_, hon⟩
  intro p hp
  have h1 := hcr p (Or.inr hp)
  rcases h1 with h1 | h1
  · exfalso
    have := hon p h1 hp.1
    exact zmod2_not_self_add_one _ (this.2.symm.trans hp.2)
  · exact h1

end TwoEndedCut

end Planar

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.TwoEndedCutContact
section

namespace Tile

namespace Geometry

namespace Planar

namespace TwoEndedCut

variable (κ : TwoEndedCut)

theorem zmod2_ne_iff (a ℓ : ZMod 2) : a ≠ ℓ ↔ a = ℓ + 1 := by revert a ℓ; decide

/-- **G1.9 (germ adapter).** Let `p` be a cut point and `q` an off-cut neighbour.  Either flank
`c` (the left or the right cell of `p → q`) decides the strict side of `q`: `q` is strictly left
iff `πκ c = λκ`, and strictly right iff `πκ c = λκ + 1`. -/
theorem g1_9 {p q : Point} (_hp : κ.OnCut p) (hpq : UnitStep p q) (hq : ¬κ.OnCut q)
    (c : Cell) (hc : c = leftCell p q ∨ c = rightCell p q) :
    (κ.StrictLeft q ↔ κ.sideParity c = κ.leftValue) ∧
      (κ.StrictRight q ↔ κ.sideParity c = κ.leftValue + 1) := by
  have hinc : CellIncident q c := by
    have h1 := leftCell_incident hpq.symm
    have e1 : leftCell p q = rightCell q p := (leftCell_swap hpq.symm)
    have e2 : rightCell p q = leftCell q p := (leftCell_swap hpq).symm
    rcases hc with rfl | rfl
    · rw [e1]; exact h1.2
    · rw [e2]; exact h1.1
  have := κ.cells_at_offcut hq hinc
  rw [this]
  exact ⟨⟨fun h => h.2, fun h => ⟨hq, h⟩⟩, ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩⟩

/-- **G1.13 (first contact).** A finite unit-step walk `β₀,…,βₙ` (`n ≥ 1`) with `βₙ` not strictly
right and `β₁` strictly right meets the cut at a least `t ≥ 1`, and `β₁,…,β_{t-1}` are strictly
right.  (The hypotheses `OnCut β₀` and "first edge non-cut" are the setting of the row; the proof
does not need them.) -/
theorem g1_13 (β : ℕ → Point) (n : ℕ) (hn : 1 ≤ n) (hstep : ∀ i < n, UnitStep (β i) (β (i + 1)))
    (_h0 : κ.OnCut (β 0))
    (_hfirst : ∀ e : UnitEdge, e.Traverses (β 0) (β 1) → ¬κ.isCutEdge e)
    (h1 : κ.StrictRight (β 1)) (hn' : ¬κ.StrictRight (β n)) :
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ κ.OnCut (β t) ∧ (∀ i, 1 ≤ i → i < t → ¬κ.OnCut (β i)) ∧
      (∀ i, 1 ≤ i → i < t → κ.StrictRight (β i)) := by
  classical
  have hex : ∃ t, 1 ≤ t ∧ t ≤ n ∧ κ.OnCut (β t) := by
    by_contra hno
    have hoff : ∀ i, i ≤ n - 1 → ¬κ.OnCut (β (1 + i)) := fun i hi hc => hno ⟨1 + i, by omega, by omega, hc⟩
    have hw := κ.pointParity_walk (fun i => β (1 + i)) (n - 1) (fun i hi => by
      have := hstep (1 + i) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm] using this) hoff (n - 1) le_rfl
    simp only [show 1 + (n - 1) = n by omega, Nat.add_zero] at hw
    apply hn'
    exact ⟨hoff (n - 1) le_rfl |> fun h => by simpa [show 1 + (n - 1) = n by omega] using h,
      by rw [hw]; exact h1.2⟩
  let t := Nat.find hex
  obtain ⟨ht1, htn, htc⟩ := Nat.find_spec hex
  have hmin : ∀ i, 1 ≤ i → i < t → ¬κ.OnCut (β i) := by
    intro i hi1 hit hc
    exact Nat.find_min hex hit ⟨hi1, by omega, hc⟩
  refine ⟨t, ht1, htn, htc, hmin, ?_⟩
  intro i hi1 hit
  have hw := κ.pointParity_walk (fun j => β (1 + j)) (i - 1) (fun j hj => by
      have := hstep (1 + j) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm] using this)
    (fun j hj => hmin (1 + j) (by omega) (by omega)) (i - 1) le_rfl
  simp only [show 1 + (i - 1) = i by omega, Nat.add_zero] at hw
  exact ⟨hmin i hi1 hit, by rw [hw]; exact h1.2⟩

theorem first_departure (ℓ : ZMod 2) (β : ℕ → Point) (n : ℕ)
    (hstep : ∀ i < n, UnitStep (β i) (β (i + 1))) (h0 : κ.OnCut (β 0))
    (hbad : ∃ i, i < n ∧ ¬κ.LabStep ℓ (β i) (β (i + 1))) :
    ∃ s, s < n ∧ ¬κ.LabStep ℓ (β s) (β (s + 1)) ∧
      (∀ i, i < s → κ.LabStep ℓ (β i) (β (i + 1))) ∧ κ.OnCut (β s) ∧
      (∀ e : UnitEdge, e.Traverses (β s) (β (s + 1)) → ¬κ.isCutEdge e ∧
        κ.sideParity e.flankLo = ℓ + 1 ∧ κ.sideParity e.flankHi = ℓ + 1) ∧
      (∀ i, i ≤ s → κ.OnCut (β i) ∨ (¬κ.OnCut (β i) ∧ κ.pointParity (β i) = ℓ)) ∧
      (¬κ.OnCut (β (s + 1)) → κ.pointParity (β (s + 1)) = ℓ + 1) := by
  classical
  obtain ⟨hsn, hsbad⟩ := Nat.find_spec hbad
  set s := Nat.find hbad with hs
  have hearly : ∀ i, i < s → κ.LabStep ℓ (β i) (β (i + 1)) := by
    intro i hi
    by_contra hc
    exact Nat.find_min hbad hi ⟨by omega, hc⟩
  have hclosed : ∀ i, i ≤ s →
      κ.OnCut (β i) ∨ (¬κ.OnCut (β i) ∧ κ.pointParity (β i) = ℓ) := by
    intro i hi
    cases i with
    | zero => exact Or.inl h0
    | succ j =>
      by_cases hc : κ.OnCut (β (j + 1))
      · exact Or.inl hc
      · right
        refine ⟨hc, ?_⟩
        obtain ⟨e, he, hl⟩ := hearly j (by omega)
        obtain ⟨f1, f2, f3⟩ := κ.flank_parity_of_offcut he hc
        rcases hl with hl | ⟨hl1, hl2⟩
        · exact absurd hl f3
        · rw [← f1]; exact hl1
  have hson : κ.OnCut (β s) := by
    by_contra hc
    have hpp : κ.pointParity (β s) = ℓ := by
      rcases hclosed s le_rfl with h | h
      · exact absurd h hc
      · exact h.2
    apply hsbad
    obtain ⟨e, he⟩ := UnitEdge.exists_traverses (hstep s hsn)
    obtain ⟨f1, f2, f3⟩ := κ.flank_parity_of_offcut ((UnitEdge.traverses_comm _ _ _).mp he) hc
    exact ⟨e, he, Or.inr ⟨f1.trans hpp, f2.trans hpp⟩⟩
  have hbadprops : ∀ e : UnitEdge, e.Traverses (β s) (β (s + 1)) → ¬κ.isCutEdge e ∧
      κ.sideParity e.flankLo = ℓ + 1 ∧ κ.sideParity e.flankHi = ℓ + 1 := by
    intro e he
    have hnb : ¬(κ.isCutEdge e ∨ (κ.sideParity e.flankLo = ℓ ∧ κ.sideParity e.flankHi = ℓ)) :=
      fun h => hsbad ⟨e, he, h⟩
    have hnc : ¬κ.isCutEdge e := fun hc => hnb (Or.inl hc)
    have heq := κ.flank_parity_eq_of_not e hnc
    have hne : κ.sideParity e.flankLo ≠ ℓ := fun h => hnb (Or.inr ⟨h, heq.trans h⟩)
    have := (zmod2_ne_iff _ _).mp hne
    exact ⟨hnc, this, heq.trans this⟩
  refine ⟨s, hsn, hsbad, hearly, hson, hbadprops, hclosed, ?_⟩
  intro hq
  obtain ⟨e, he⟩ := UnitEdge.exists_traverses (hstep s hsn)
  obtain ⟨f1, f2, f3⟩ := κ.flank_parity_of_offcut he hq
  obtain ⟨-, g2, -⟩ := hbadprops e he
  rw [← f1]; exact g2

/-- **G1.16′ (first departure).** A finite unit-step walk that starts on the cut and has a step
which is not `κ`-right has a least such step `s`; `βₛ` is on the cut, that step is a non-cut
step with both flanks `κ`-left, every earlier step is `κ`-right, every `βᵢ` with `i ≤ s` is
`ClosedRight`, and an off-cut endpoint `β_{s+1}` is `StrictLeft`. -/
theorem g1_16' (β : ℕ → Point) (n : ℕ) (hstep : ∀ i < n, UnitStep (β i) (β (i + 1)))
    (h0 : κ.OnCut (β 0)) (hbad : ∃ i, i < n ∧ ¬κ.RightStep (β i) (β (i + 1))) :
    ∃ s, s < n ∧ ¬κ.RightStep (β s) (β (s + 1)) ∧
      (∀ i, i < s → κ.RightStep (β i) (β (i + 1))) ∧ κ.OnCut (β s) ∧
      (∀ e : UnitEdge, e.Traverses (β s) (β (s + 1)) → ¬κ.isCutEdge e ∧
        κ.LeftCell e.flankLo ∧ κ.LeftCell e.flankHi) ∧
      (∀ i, i ≤ s → κ.ClosedRight (β i)) ∧
      (¬κ.OnCut (β (s + 1)) → κ.StrictLeft (β (s + 1))) := by
  obtain ⟨s, hsn, hsb, hearly, hon, hprops, hcl, hend⟩ :=
    κ.first_departure (κ.leftValue + 1) β n hstep h0 hbad
  refine ⟨s, hsn, hsb, hearly, hon, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, b, c⟩ := hprops e he
    refine ⟨a, ?_, ?_⟩ <;> unfold LeftCell
    · rw [b, zmod2_add_one_add_one]
    · rw [c, zmod2_add_one_add_one]
  · intro i hi
    rcases hcl i hi with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro hq
    exact ⟨hq, by rw [hend hq, zmod2_add_one_add_one]⟩

end TwoEndedCut

theorem zmod2_sum_ne (a b : ZMod 2) (h : a ≠ b) : a + b = 1 := by revert a b; decide

theorem zmod2_sum_eq (a b : ZMod 2) (h : a = b) : a + b = 0 := by revert a b; decide

namespace TwoEndedCut

variable (κ : TwoEndedCut)

theorem flank_sum (e : UnitEdge) :
    κ.sideParity e.flankHi + κ.sideParity e.flankLo = ind (κ.isCutEdge e) := by
  by_cases hc : κ.isCutEdge e
  · have h1 : ind (κ.isCutEdge e) = 1 := by unfold ind; rw [if_pos hc]
    rw [h1]
    exact zmod2_sum_ne _ _ ((κ.flank_parity_ne_iff e).mpr hc)
  · have h1 : ind (κ.isCutEdge e) = 0 := ind_false _ hc
    rw [h1]
    exact zmod2_sum_eq _ _ (κ.flank_parity_eq_of_not e hc)

/-- Across the edge leaving `p` in direction `d`, the sector of `d` and the next sector clockwise
are the two flanks. -/
theorem sector_sum (p : Point) (d : Direction 2) :
    ∃ e : UnitEdge, e.Traverses p (p + stepVector d) ∧
      κ.sideParity (sectorCell p d) + κ.sideParity (sectorCell p (turnRight d)) =
        ind (κ.isCutEdge e) := by
  obtain ⟨a, b⟩ := p
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · refine ⟨.horizontal (a, b), ?_, ?_⟩
    · rw [stepVector_east]
      left
      simp [UnitEdge.base, UnitEdge.tip]
    · rw [turnRight_east, sectorCell_east, sectorCell_south]
      have := κ.flank_sum (.horizontal (a, b))
      simpa only [UnitEdge.flankHi, UnitEdge.flankLo] using this
  · refine ⟨.horizontal (a - 1, b), ?_, ?_⟩
    · rw [stepVector_west]
      right
      simp [UnitEdge.base, UnitEdge.tip, sub_eq_add_neg]
    · rw [turnRight_west, sectorCell_west, sectorCell_north]
      have := κ.flank_sum (.horizontal (a - 1, b))
      simp only [UnitEdge.flankHi, UnitEdge.flankLo] at this
      rw [add_comm]; exact this
  · refine ⟨.vertical (a, b), ?_, ?_⟩
    · rw [stepVector_north]
      left
      simp [UnitEdge.base, UnitEdge.tip]
    · rw [turnRight_north, sectorCell_north, sectorCell_east]
      have := κ.flank_sum (.vertical (a, b))
      simp only [UnitEdge.flankHi, UnitEdge.flankLo] at this
      rw [add_comm]; exact this
  · refine ⟨.vertical (a, b - 1), ?_, ?_⟩
    · rw [stepVector_south]
      right
      simp [UnitEdge.base, UnitEdge.tip, sub_eq_add_neg]
    · rw [turnRight_south, sectorCell_south, sectorCell_west]
      have := κ.flank_sum (.vertical (a, b - 1))
      simp only [UnitEdge.flankHi, UnitEdge.flankLo] at this
      exact this

/-- The sector parities around a cut point `cutPt k`: adjacent sectors differ exactly across the
incoming and outgoing cut edges. -/
theorem star_sectors {k : ℤ} {p : Point} (hk : κ.cutPt k = p) (d : Direction 2) :
    κ.sideParity (sectorCell p d) + κ.sideParity (sectorCell p (turnRight d)) =
      ind (p + stepVector d = κ.cutPt (k - 1) ∨ p + stepVector d = κ.cutPt (k + 1)) := by
  obtain ⟨e, he, h⟩ := κ.sector_sum p d
  rw [h]
  exact ind_congr (κ.isCutEdge_at_iff hk he)

end TwoEndedCut

namespace TwoEndedCut

variable (κ : TwoEndedCut)

theorem onCut_of_step_right {u p : Point} (h : κ.IsCutStep u p) : κ.OnCut p := by
  obtain ⟨k, -, h⟩ := h
  exact ⟨k + 1, h⟩

end TwoEndedCut

/-- The pure combinatorics of G1.17: sector parities around a point with one incoming and one
outgoing cut edge. -/
theorem comb17 (s : Direction 2 → ZMod 2) (h o e : Direction 2)
    (hs : ∀ d, s d + s (turnRight d) = ind (d = h.opposite ∨ d = o))
    (hoh : o ≠ h.opposite) (heh : e ≠ h.opposite) (heo : e ≠ o) :
    (s e = s o + 1 ↔ signedOutgoingOrder .positive h o e) ∧
      (s e = s o ↔ signedOutgoingOrder .positive h e o) := by
  have e1 := hs east
  have e2 := hs west
  have e3 := hs north
  have e4 := hs south
  rw [turnRight_east] at e1
  rw [turnRight_west] at e2
  rw [turnRight_north] at e3
  rw [turnRight_south] at e4
  clear hs
  rcases direction_cases h with rfl | rfl | rfl | rfl <;>
    rcases direction_cases o with rfl | rfl | rfl | rfl <;>
    rcases direction_cases e with rfl | rfl | rfl | rfl <;>
    (revert e1 e2 e3 e4 hoh heh heo
     generalize s east = x1
     generalize s west = x2
     generalize s north = x3
     generalize s south = x4
     revert x1 x2 x3 x4
     decide)

namespace TwoEndedCut

variable (κ : TwoEndedCut)

/-- **G1.17 (geometric turn order).** At a cut point `p` entered with heading `h` (`p = u + v(h)`)
and left with heading `o` (`v = p + v(o)`), an off-cut neighbour `q = p + v(e)` is strictly right
iff `o` precedes `e` in the clockwise signed outgoing order, and strictly left iff `e` precedes
`o`. -/
theorem g1_17 {u p v q : Point} {h o e : Direction 2} (h1 : κ.IsCutStep u p)
    (h2 : κ.IsCutStep p v) (hu : p = u + stepVector h) (hv : v = p + stepVector o)
    (hq : q = p + stepVector e) (hoff : ¬κ.OnCut q) :
    (κ.StrictRight q ↔ signedOutgoingOrder .positive h o e) ∧
      (κ.StrictLeft q ↔ signedOutgoingOrder .positive h e o) := by
  obtain ⟨k, a1, a2, a3⟩ := κ.star_of_steps h1 h2
  have hpu : u = p + stepVector h.opposite := by
    rw [stepVector_opposite, hu]; exact (add_neg_cancel_right _ _).symm
  have hiff : ∀ d, (p + stepVector d = u ∨ p + stepVector d = v) ↔ (d = h.opposite ∨ d = o) := by
    intro d
    constructor
    · rintro (h' | h')
      · left
        have : p + stepVector d = p + stepVector h.opposite := h'.trans hpu
        exact stepVector_injective (add_left_cancel this)
      · right
        have : p + stepVector d = p + stepVector o := h'.trans hv
        exact stepVector_injective (add_left_cancel this)
    · rintro (rfl | rfl)
      · left; exact hpu.symm
      · right; exact hv.symm
  have hs : ∀ d, κ.sideParity (sectorCell p d) + κ.sideParity (sectorCell p (turnRight d)) =
      ind (d = h.opposite ∨ d = o) := by
    intro d
    have := κ.star_sectors a2 d
    rw [a1, a3] at this
    rw [this]
    exact ind_congr (hiff d)
  have hoh : o ≠ h.opposite := by
    intro ho
    have : κ.cutPt (k + 1) = κ.cutPt (k - 1) := by rw [a3, a1, hv, hpu, ho]
    have := κ.cutPt_injective this
    omega
  have heh : e ≠ h.opposite := by
    intro he'
    apply hoff
    refine ⟨k - 1, ?_⟩
    rw [a1, hq, he']
    exact hpu
  have heo : e ≠ o := by
    intro he'
    apply hoff
    refine ⟨k + 1, ?_⟩
    rw [a3, hq, he', hv]
  have hc := comb17 (fun d => κ.sideParity (sectorCell p d)) h o e hs hoh heh heo
  have hlo : κ.sideParity (sectorCell p o) = κ.leftValue := by
    show κ.sideParity (leftCell p (p + stepVector o)) = _
    rw [← hv]
    exact (κ.g1_8.1 p v h2).1
  have hpq : UnitStep p q := by rw [hq]; exact unitStep_add_stepVector p e
  have g9 := κ.g1_9 (κ.onCut_of_step_right h1) hpq hoff (sectorCell p e)
    (Or.inl (by rw [sectorCell, hq]))
  simp only [hlo] at hc
  exact ⟨g9.2.trans hc.1, g9.1.trans hc.2⟩

end TwoEndedCut

end Planar

end Geometry

end Tile



end

-- source: Tile.MRW20.Route.Candidate
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Graph

variable {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) (i j k : ℕ)

variable {P i j k}

end Graph

section Words

end Words

section Admissible

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem height_eq_lastPos (q : List (Position 2)) : height q = lastPos q 1 := by
  unfold height lastPos
  cases q.getLast? <;> rfl

theorem qStar_eq_cons (h : IsShield S P i j k) : qStar h = pathPos P i :: route h := by
  obtain ⟨rest, hr⟩ := eq_cons_cons_of_take (qStar_admissible h).firstTwo
  unfold route; rw [hr]; rfl

/-- `r_0 = pos(P_{i+1})`. -/
theorem route_head (h : IsShield S P i j k) : ∃ rest, route h = pathPos P (i + 1) :: rest := by
  obtain ⟨rest, hr⟩ := eq_cons_cons_of_take (qStar_admissible h).firstTwo
  exact ⟨rest, by unfold route; rw [hr]; rfl⟩

theorem route_ne_nil (h : IsShield S P i j k) : route h ≠ [] := by
  obtain ⟨rest, hr⟩ := route_head h
  rw [hr]; exact List.cons_ne_nil _ _

/-- The height of `r` is the height of `q*`. -/
theorem height_route (h : IsShield S P i j k) : height (route h) = height (qStar h) := by
  rw [qStar_eq_cons h, height_eq_lastPos, height_eq_lastPos]
  unfold lastPos
  rw [List.getLast?_cons, Option.getD_some]
  cases hr : (route h).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hr) (route_ne_nil h)
  | some x => rfl

end Admissible

section Deg

variable {law : Model.InteractionLaw (GluePort Label)}

variable {P : TypedPath 2 law} {i j k : ℕ} {r : List (Position 2)}

/-- Under DEG the removed edge is horizontal when glue `k` is, so `r̂` keeps the height of `r`. -/
theorem height_normalize (hk : pathPos P (k + 1) 1 = pathPos P k 1) :
    height (normalize P i j k r) = height r := by
  by_cases hd : FinalEdgeDeg P i j k r
  · obtain ⟨pre, a, b, hr, hn, hab⟩ := normalize_deg_data hd
    rw [hn, hr, height_eq_lastPos, height_eq_lastPos]
    unfold lastPos
    rw [show pre ++ [a, b] = (pre ++ [a]) ++ [b] by simp, List.getLast?_concat,
      List.getLast?_concat]
    simp only [Option.getD_some]
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hk.symm
    · exact hk
  · rw [normalize_of_not hd]

end Deg

section Cut

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem cutRoute_prefix (h : IsShield S P i j k) : cutRoute h <+: route h := normalize_prefix

theorem cutRoute_ne_nil (h : IsShield S P i j k) : cutRoute h ≠ [] :=
  normalize_ne_nil (route_ne_nil h)

/-- `r̂_0 = pos(P_{i+1})`. -/
theorem cutRoute_head (h : IsShield S P i j k) : ∃ rest, cutRoute h = pathPos P (i + 1) :: rest := by
  obtain ⟨rest, hr⟩ := route_head h
  obtain ⟨t, ht⟩ := cutRoute_prefix h
  rw [hr] at ht
  match hc : cutRoute h, ht with
  | [], _ => exact absurd hc (cutRoute_ne_nil h)
  | x :: rest', ht => simp at ht; exact ⟨rest', by rw [ht.1]⟩

/-- `r̂` has the height of `q*`. -/
theorem height_cutRoute (h : IsShield S P i j k) : height (cutRoute h) = height (qStar h) :=
  (height_normalize h.glue_k_horizontal).trans (height_route h)

end Cut

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.Route.ContactCut
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Micro

variable (L : LatticePath 2)

/-- A micro step `t → t + 1` of the micro walk is micro step `t % 4` of bond `t / 4`. -/
theorem mw_step_seg {t : ℕ} (ht : t < 4 * (L.vertices.length - 1)) :
    MicroPath.pt (microWalk L) t = segPt (L.vertexAt (t / 4)) (L.vertexAt (t / 4 + 1)) (t % 4) ∧
      MicroPath.pt (microWalk L) (t + 1) =
        segPt (L.vertexAt (t / 4)) (L.vertexAt (t / 4 + 1)) (t % 4 + 1) := by
  have e1 := microWalk_glue L (c := t / 4) (by omega) (k := t % 4) (by omega)
  have e2 := microWalk_glue L (c := t / 4) (by omega) (k := t % 4 + 1) (by omega)
  rw [show 4 * (t / 4) + t % 4 = t by omega] at e1
  rw [show 4 * (t / 4) + (t % 4 + 1) = t + 1 by omega] at e2
  exact ⟨e1, e2⟩

end Micro

section Bonds

end Bonds

section CutFacts

variable {law : Model.InteractionLaw (GluePort Label)}

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem cut_cutPt_nat (h : IsShield S P i j k) {u : ℕ} (hu : u ≤ 4 * (k - i)) :
    h.cut.cutPt (u : ℤ) = Ppt P (4 * i + 2 + u) := by
  rw [TwoEndedCut.cutPt_nat (κ := h.cut) (x := u) (by rw [cut_m h]; exact hu), cut_core_pt h hu]

theorem cut_y0 (h : IsShield S P i j k) : h.cut.y0 = 4 * pathPos P i 1 := by
  show (h.cut.core.pt 0).2 = _; rw [cut_pt0 h]

end CutFacts

section Walk

variable {law : Model.InteractionLaw (GluePort Label)}

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

variable {h : IsShield S P i j k} {W : LatticePath 2}

end Walk

section Aux

variable {law : Model.InteractionLaw (GluePort Label)}

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
  {h : IsShield S P i j k} {W : LatticePath 2} {a b d e : ℕ}

section Basic

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)

include hW hI

end Basic

section Cross

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)

include hW hI

end Cross

section Build

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)

include hW hI

end Build

section Final

/-- Some column lies strictly west of the first `n + 1` values of `F`. -/
theorem exists_west (F : ℕ → Point) : ∀ n : ℕ, ∃ x : ℤ, ∀ t ≤ n, x < (F t).1
  | 0 => ⟨(F 0).1 - 1, fun t ht => by rw [Nat.le_zero.mp ht]; omega⟩
  | n + 1 => by
    obtain ⟨x, hx⟩ := exists_west F n
    refine ⟨min x ((F (n + 1)).1 - 1), fun t ht => ?_⟩
    rcases Nat.lt_or_ge t (n + 1) with h | h
    · have := hx t (by omega); omega
    · obtain rfl : t = n + 1 := by omega
      omega

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)

include hW hI

end Final

end Aux

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.RegionD
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section RegionD

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem IsShield.cutD_m (h : IsShield S P i j k) : h.cutD.m = 4 * (k - j) := glueCut_m

/-- The core of `d` is the slice of the core of `c` after glue `j`. -/
theorem IsShield.cutD_core (h : IsShield S P i j k) {t : ℕ} (ht : t ≤ 4 * (k - j)) :
    h.cutD.core.pt t = h.cut.core.pt (t + 4 * (j - i)) := by
  have hij := h.lt_ij
  have hjk := h.le_jk
  show (glueCore (positionPath P) h.le_jk h.len_pos).pt t =
    (glueCore (positionPath P) h.lt_ik.le h.len_pos).pt (t + 4 * (j - i))
  rw [glueCore_pt _ _ _ ht, glueCore_pt _ _ _ (by omega)]
  congr 1
  omega

/-- From its core on, the chain of `d` is the chain of `c` shifted by `4(j − i)`. -/
theorem IsShield.cutD_cutPt (h : IsShield S P i j k) {t : ℤ} (ht : 0 ≤ t) :
    h.cutD.cutPt t = h.cut.cutPt (t + 4 * ((j : ℤ) - i)) := by
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hmc := h.cut_m
  have hmd := h.cutD_m
  by_cases htm : t ≤ h.cutD.m
  · rw [h.cutD.cutPt_core ht htm, h.cut.cutPt_core (by omega) (by rw [hmc]; rw [hmd] at htm; omega),
      h.cutD_core (by rw [hmd] at htm; omega)]
    congr 1
    omega
  · rw [h.cutD.cutPt_ray1 (by omega), h.cut.cutPt_ray1 (by rw [hmc]; rw [hmd] at htm; omega)]
    have e1 : h.cutD.core.pt h.cutD.m =
        scale4Midpoint ((positionPath P).vertexAt k) ((positionPath P).vertexAt (k + 1)) :=
      glueCut_end
    have e2 : h.cut.core.pt h.cut.m =
        scale4Midpoint ((positionPath P).vertexAt k) ((positionPath P).vertexAt (k + 1)) :=
      glueCut_end
    unfold TwoEndedCut.X1 TwoEndedCut.y1
    rw [e1, e2]
    have hc1 : h.cutD.d1.coefficient = 1 := rfl
    have hc2 : h.cut.d1.coefficient = 1 := rfl
    rw [hc1, hc2, hmc, hmd]
    refine Prod.ext rfl ?_
    show _ + 1 * (t - ((4 * (k - j) : ℕ) : ℤ)) = _ + 1 * (t + 4 * ((j : ℤ) - i) - ((4 * (k - i) : ℕ) : ℤ))
    push_cast [Nat.cast_sub hjk, Nat.cast_sub h.lt_ik.le]
    ring

end RegionD

end MRW20

end Tile



end

-- source: Tile.MRW20.RouteRegionCut
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section RouteCut

variable {law : Model.InteractionLaw (GluePort Label)}

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
  {h : IsShield S P i j k} {W : LatticePath 2}

section Basic

variable (hW : ContactWalk h W)

include hW

end Basic

section Cross

variable (hW : ContactWalk h W)

include hW

end Cross

section Build

variable (hW : ContactWalk h W)

include hW

theorem rcCut_m : (rcCut hW).m = rcM W + 2 :=
  ofPoints_len (rcF P i k W) (rcM W + 2) (fun _ hu => rcF_step hW hu)
    (fun _ _ hu hu' hc => rcF_inj hW hu hu' hc)

theorem rcCut_pt {u : ℕ} (hu : u ≤ rcM W + 2) : (rcCut hW).core.pt u = rcF P i k W u :=
  ofPoints_pt (rcF P i k W) (rcM W + 2) (fun _ hu => rcF_step hW hu)
    (fun _ _ hu hu' hc => rcF_inj hW hu hu' hc) hu

theorem rcCut_cutPt_nat {u : ℕ} (hu : u ≤ rcM W + 2) :
    (rcCut hW).cutPt (u : ℤ) = rcF P i k W u := by
  rw [TwoEndedCut.cutPt_nat (κ := rcCut hW) (x := u) (by rw [rcCut_m]; exact hu),
    rcCut_pt hW hu]

/-- On the common arc (`l^i` and the entry half bond) `ρ` and `c` have the same points. -/
theorem rcCut_low {K : ℤ} (hK : K ≤ 2) : (rcCut hW).cutPt K = h.cut.cutPt K := by
  have hik := h.lt_ik
  have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
  by_cases h0 : K ≤ 0
  · rw [TwoEndedCut.cutPt_ray0 (rcCut hW) h0, TwoEndedCut.cutPt_ray0 h.cut h0]
    have e0 : (rcCut hW).core.pt 0 = h.cut.core.pt 0 := by
      rw [rcCut_pt hW (Nat.zero_le _), rcF_zero hW]
    simp only [TwoEndedCut.X0, TwoEndedCut.y0, e0, cut_d0_coeff h, rcCut_d0_coeff hW]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
    rw [rcCut_cutPt_nat hW (u := n) (by omega), rcF_A hW (u := n) (by omega),
      cut_cutPt_nat h (u := n) (by omega)]

theorem rcCut_X1 : (rcCut hW).X1 = (glueMid P k).1 := by
  show ((rcCut hW).core.pt (rcCut hW).m).1 = _
  rw [rcCut_m, rcCut_pt hW le_rfl, rcF_T hW (u := rcM W + 2) (by omega),
    show rcM W + 2 - rcM W = 2 by omega, segPt_tstar_two hW]

theorem rcCut_y1 : (rcCut hW).y1 = 4 * lastV W 1 := by
  show ((rcCut hW).core.pt (rcCut hW).m).2 = _
  rw [rcCut_m, rcCut_pt hW le_rfl, rcF_T hW (u := rcM W + 2) (by omega),
    show rcM W + 2 - rcM W = 2 by omega, segPt_tstar_two hW]

theorem rcCut_X0 : (rcCut hW).X0 = h.cut.X0 := by
  show ((rcCut hW).core.pt 0).1 = (h.cut.core.pt 0).1
  rw [rcCut_pt hW (Nat.zero_le _), rcF_zero hW]

/-- The north tail of `ρ` runs along the north tail of `c`. -/
theorem rcCut_high {K : ℤ} (hK : ((rcM W + 2 : ℕ) : ℤ) ≤ K) :
    (rcCut hW).cutPt K = h.cut.cutPt
      (h.cut.m + (4 * lastV W 1 - (glueMid P k).2) + (K - (rcM W + 2 : ℕ))) := by
  have hY := hW.term_y
  rw [TwoEndedCut.cutPt_ray1 (rcCut hW) (k := K) (by rw [rcCut_m]; exact hK),
    cut_high h (by omega), rcCut_X1 hW, rcCut_y1 hW, cut_X1 h, cut_y1 h, rcCut_m,
    rcCut_d1_coeff hW]
  exact pt_eq rfl (by ring)

/-- `4·W_g` is the core point `2 + 4g` of `ρ`. -/
theorem rcCut_vertex {g : ℕ} (hg : g < W.vertices.length) :
    (rcCut hW).cutPt ((2 + 4 * g : ℕ) : ℤ) = scale4Position (W.vertexAt g) := by
  have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
  rw [rcCut_cutPt_nat hW (by omega), rcF_B hW (by omega) (by omega),
    show 2 + 4 * g - 2 = 4 * g by omega]
  unfold Wpt
  exact mw_vertex W hg

/-- Micro point `σ ≤ 4` of the bond `W_g W_{g+1}` is the core point `2 + 4g + σ` of `ρ`. -/
theorem rcCut_bond {g σ : ℕ} (hg : g + 1 < W.vertices.length) (hσ : σ ≤ 4) :
    (rcCut hW).cutPt ((2 + 4 * g + σ : ℕ) : ℤ) =
      segPt (W.vertexAt g) (W.vertexAt (g + 1)) σ := by
  have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
  rw [rcCut_cutPt_nat hW (by omega), rcF_B hW (by omega) (by omega),
    show 2 + 4 * g + σ - 2 = 4 * g + σ by omega]
  unfold Wpt
  exact microWalk_glue W hg hσ

theorem rcCut_onCut_vertex {g : ℕ} (hg : g < W.vertices.length) :
    (rcCut hW).OnCut (scale4Position (W.vertexAt g)) := ⟨_, rcCut_vertex hW hg⟩

theorem rcCut_onCut_bond {g σ : ℕ} (hg : g + 1 < W.vertices.length) (hσ : σ ≤ 4) :
    (rcCut hW).OnCut (segPt (W.vertexAt g) (W.vertexAt (g + 1)) σ) := ⟨_, rcCut_bond hW hg hσ⟩

theorem rcCut_inClosedRight : h.cut.CurveInClosedRight (rcCut hW) := by
  have hik := h.lt_ik
  have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
  rintro E ⟨K, hK⟩
  by_cases r1 : K + 1 ≤ 2
  · rw [rcCut_low hW (K := K) (by omega), rcCut_low hW (K := K + 1) r1] at hK
    exact Or.inl ⟨K, hK⟩
  by_cases r2 : K + 1 ≤ rcM W
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      rcCut_cutPt_nat hW (u := n) (by omega), rcCut_cutPt_nat hW (u := n + 1) (by omega),
      rcF_B hW (u := n) (by omega) (by omega), rcF_B hW (u := n + 1) (by omega) (by omega),
      show n + 1 - 2 = n - 2 + 1 by omega] at hK
    obtain ⟨e1, e2⟩ := mw_step_seg W (t := n - 2) (by omega)
    unfold Wpt at hK
    rw [e1, e2] at hK
    exact hW.bond_right _ (by omega) _ (Nat.mod_lt _ (by norm_num)) E hK
  by_cases r3 : K + 1 ≤ rcM W + 2
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      rcCut_cutPt_nat hW (u := n) (by omega), rcCut_cutPt_nat hW (u := n + 1) (by omega),
      rcF_T hW (u := n) (by omega), rcF_T hW (u := n + 1) (by omega),
      show n + 1 - rcM W = n - rcM W + 1 by omega] at hK
    exact hW.term_right _ (by omega) E hK
  · rw [rcCut_high hW (K := K) (by omega), rcCut_high hW (K := K + 1) (by omega),
      show h.cut.m + (4 * lastV W 1 - (glueMid P k).2) + (K + 1 - (rcM W + 2 : ℕ)) =
        h.cut.m + (4 * lastV W 1 - (glueMid P k).2) + (K - (rcM W + 2 : ℕ)) + 1 by
        ring] at hK
    exact Or.inl ⟨_, hK⟩

/-- **G1.11 for `(c, ρ)`.** `c`-left cells are `ρ`-left; strict left of `c` is strict left of
`ρ`; closed right of `ρ` is closed right of `c`; strict right of `ρ` is strict right of `c`;
`c`-points off `ρ` are strictly left of `ρ`. -/
theorem rcCut_nest :
    (∀ c, h.cut.LeftCell c → (rcCut hW).LeftCell c) ∧
    (∀ p, h.cut.StrictLeft p → (rcCut hW).StrictLeft p) ∧
    (∀ p, (rcCut hW).ClosedRight p → h.cut.ClosedRight p) ∧
    (∀ p, (rcCut hW).StrictRight p → h.cut.StrictRight p) ∧
    (∀ p, h.cut.OnCut p → ¬(rcCut hW).OnCut p → (rcCut hW).StrictLeft p) := by
  obtain ⟨x1, hx1⟩ := exists_west (MicroPath.pt h.cut.core) h.cut.m
  obtain ⟨x2, hx2⟩ := exists_west (MicroPath.pt (rcCut hW).core) (rcCut hW).m
  have hwk : h.cut.LeftCell (min x1 x2, 0) :=
    ((h.cut.g1_7).2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ fun t ht =>
      lt_of_le_of_lt (min_le_left _ _) (hx1 t ht)
  have hws : (rcCut hW).LeftCell (min x1 x2, 0) :=
    (((rcCut hW).g1_7).2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ fun t ht =>
      lt_of_le_of_lt (min_le_right _ _) (hx2 t ht)
  exact h.cut.g1_11 (rcCut hW)
    (fun hc => by rw [cut_d0 h, cut_d1 h] at hc; cases hc)
    (fun hc => by change AxisSign.negative = AxisSign.positive at hc; cases hc)
    (rcCut_inClosedRight hW) _ hwk hws

/-- A `ρ`-right cell is `c`-right. -/
theorem rcCut_rightCell {c : Cell} (hc : (rcCut hW).RightCell c) : h.cut.RightCell c := by
  unfold TwoEndedCut.RightCell at hc ⊢
  by_contra hne
  have hl : h.cut.LeftCell c := TwoEndedCut.zmod2_eq_of_ne_add_one _ _ hne
  have := (rcCut_nest hW).1 c hl
  exact TwoEndedCut.zmod2_not_self_add_one _ (this.symm.trans hc)

/-- **Inserted edges.**  A unit edge traversed from or to a point strictly right of `ρ` is a
`RightEdge` of `c` (both flanks are `ρ`-right, hence `c`-right). -/
theorem rightEdge_of_rcStrictRight {E : UnitEdge} {p q : Point} (hE : E.Traverses p q)
    (hq : (rcCut hW).StrictRight q) : h.cut.RightEdge E := by
  obtain ⟨f1, f2, -⟩ := (rcCut hW).flank_parity_of_offcut hE hq.1
  right
  constructor
  · exact rcCut_rightCell hW (by unfold TwoEndedCut.RightCell; rw [f1]; exact hq.2)
  · exact rcCut_rightCell hW (by unfold TwoEndedCut.RightCell; rw [f2]; exact hq.2)

theorem rightEdge_of_rcStrictRight' {E : UnitEdge} {p q : Point} (hE : E.Traverses p q)
    (hp : (rcCut hW).StrictRight p) : h.cut.RightEdge E :=
  rightEdge_of_rcStrictRight hW ((UnitEdge.traverses_comm _ _ _).mp hE) hp

/-- Points of `ρ` are in the workspace `C`. -/
theorem closedRight_of_rcOnCut {p : Point} (hp : (rcCut hW).OnCut p) : h.cut.ClosedRight p :=
  (rcCut_nest hW).2.2.1 p (Or.inl hp)

end Build

end RouteCut

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.RouteRegion
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Vectors

variable {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) (i j : ℕ)

variable {P i j}

theorem fwd_back (x : Position 2) :
    Position.translate (fwdShift P i j) (Position.translate (backShift P i j) x) = x := by
  unfold Position.translate fwdShift backShift
  funext c; simp only [Pi.add_apply, Pi.sub_apply]; omega

theorem back_fwd (x : Position 2) :
    Position.translate (backShift P i j) (Position.translate (fwdShift P i j) x) = x := by
  unfold Position.translate fwdShift backShift
  funext c; simp only [Pi.add_apply, Pi.sub_apply]; omega

theorem translate_back_eq_iff {x y : Position 2} :
    Position.translate (backShift P i j) x = y ↔ x = Position.translate (fwdShift P i j) y := by
  constructor
  · rintro rfl; rw [fwd_back]
  · rintro rfl; rw [back_fwd]

end Vectors

section Embedded

end Embedded

section Claim313

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- `pos(P_{i+1}) + P_iP_j = pos(P_{j+1})`: glues `i` and `j` both point east. -/
theorem _root_.Tile.MRW20.IsShield.fwd_succ (h : IsShield S P i j k) :
    Position.translate (fwdShift P i j) (pathPos P (i + 1)) = pathPos P (j + 1) := by
  have hi := h.east_i.2
  have hj := h.east_j.2
  unfold fwdShift
  rw [hi, hj]
  unfold Position.translate
  funext c; simp only [Pi.add_apply, Pi.sub_apply]; omega

end Claim313

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.RouteRegionExchange
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Turn

theorem segPt_one_heading {A B : Position 2} (hAB : Adjacent A B) :
    segPt A B 1 = scale4Position A + stepVector (incomingHeading hAB) := by
  have hB := incomingHeading_spec hAB
  have h0 : B 0 = (incomingHeading hAB).step 0 + A 0 := (congrFun hB 0).trans rfl
  have h1 : B 1 = (incomingHeading hAB).step 1 + A 1 := (congrFun hB 1).trans rfl
  simp only [segPt, scale4Position, stepVector, Point.ofPosition, Prod.mk_add_mk, h0, h1,
    Nat.cast_one, one_mul]
  exact pt_eq (by ring) (by ring)

theorem segPt_three_heading {A B : Position 2} (hAB : Adjacent A B) :
    scale4Position B = segPt A B 3 + stepVector (incomingHeading hAB) := by
  have hB := incomingHeading_spec hAB
  have h0 : B 0 = (incomingHeading hAB).step 0 + A 0 := (congrFun hB 0).trans rfl
  have h1 : B 1 = (incomingHeading hAB).step 1 + A 1 := (congrFun hB 1).trans rfl
  simp only [segPt, scale4Position, stepVector, Point.ofPosition, Prod.mk_add_mk, h0, h1]
  exact pt_eq (by push_cast; ring) (by push_cast; ring)

/-- **G1.17 at a tile vertex, scale four.**  If a cut runs `segPt u x 3 → 4·x → segPt x y 1`
and the first micro point of the bond `x z` is strictly right of it, then `z` beats `y` after
the edge `u x` in the `.positive` turn order. -/
theorem turnBeats_of_strictRight (κ : TwoEndedCut) {u x y z : Position 2} (hux : Adjacent u x)
    (hxy : Adjacent x y) (hxz : Adjacent x z)
    (h1 : κ.IsCutStep (segPt u x 3) (scale4Position x))
    (h2 : κ.IsCutStep (scale4Position x) (segPt x y 1))
    (hz : κ.StrictRight (segPt x z 1)) : TurnBeats .positive u x y z := by
  have g := κ.g1_17 (h := incomingHeading hux) (o := incomingHeading hxy)
    (e := incomingHeading hxz) h1 h2 (segPt_three_heading hux) (segPt_one_heading hxy)
    (segPt_one_heading hxz) hz.1
  exact ⟨hux, hxy, hxz, g.1.mp hz⟩

end Turn

section Rho

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem rW_vertexAt (h : IsShield S P i j k) {g : ℕ} (hg : g < (cutRoute h).length) :
    (rW h).vertexAt g = (cutRoute h)[g] :=
  routePath_vertexAt (qStar_admissible h) hg

theorem rPred_adj (h : IsShield S P i j k) {g : ℕ} (hg : g < (rW h).vertices.length) :
    Adjacent (rPred h g) ((rW h).vertexAt g) := by
  unfold rPred
  split_ifs with h0
  · subst h0
    rw [(qStar_contact h).head]
    exact pathPos_adjacent P (by have := h.lt_len; have := h.lt_ik; omega)
  · have := (rW h).adjacent_vertexAt (s := g - 1) (by omega)
    rwa [show g - 1 + 1 = g by omega] at this

/-- `ρ` enters `4·r̂_g` from the predecessor's bond. -/
theorem rho_step_in (h : IsShield S P i j k) {g : ℕ} (hg : g < (rW h).vertices.length) :
    (rho h).IsCutStep (segPt (rPred h g) ((rW h).vertexAt g) 3)
      (scale4Position ((rW h).vertexAt g)) := by
  have hW := qStar_contact h
  simp only [rW] at *
  refine ⟨((1 + 4 * g : ℕ) : ℤ), ?_, ?_⟩
  · unfold rPred
    split_ifs with h0
    · subst h0
      show (rcCut hW).cutPt _ = _
      rw [rcCut_cutPt_nat hW (by unfold rcM; omega), rcF_A hW (by omega),
        rc_Ppt_entry hW (u := 1) (by omega), hW.head]
    · have e := rcCut_bond hW (g := g - 1) (σ := 3) (by omega) (by norm_num)
      rw [show g - 1 + 1 = g by omega, show 2 + 4 * (g - 1) + 3 = 1 + 4 * g by omega] at e
      exact e
  · have e := rcCut_vertex hW hg
    rw [show ((2 + 4 * g : ℕ) : ℤ) = ((1 + 4 * g : ℕ) : ℤ) + 1 by push_cast; ring] at e
    exact e

/-- `ρ` leaves `4·r̂_g` along the bond to `r̂_{g+1}`. -/
theorem rho_step_out (h : IsShield S P i j k) {g : ℕ} (hg : g + 1 < (rW h).vertices.length) :
    (rho h).IsCutStep (scale4Position ((rW h).vertexAt g))
      (segPt ((rW h).vertexAt g) ((rW h).vertexAt (g + 1)) 1) := by
  have hW := qStar_contact h
  simp only [rW] at *
  refine ⟨((2 + 4 * g : ℕ) : ℤ), rcCut_vertex hW (by omega), ?_⟩
  have e := rcCut_bond hW hg (σ := 1) (by norm_num)
  rw [show ((2 + 4 * g + 1 : ℕ) : ℤ) = ((2 + 4 * g : ℕ) : ℤ) + 1 by push_cast; ring] at e
  exact e

/-- `ρ` leaves `4·r̂_last` along the terminal half segment. -/
theorem rho_step_last (h : IsShield S P i j k) :
    (rho h).IsCutStep (scale4Position (lastV (rW h))) (segPt (lastV (rW h)) (tstar P k (rW h)) 1) := by
  have hW := qStar_contact h
  simp only [rW] at *
  refine ⟨((rcM (routePath (qStar_admissible h)) : ℕ) : ℤ), ?_, ?_⟩
  · show (rcCut hW).cutPt _ = _
    rw [rcCut_cutPt_nat hW (by omega), rcF_T hW le_rfl, Nat.sub_self, segPt_zero]
  · show (rcCut hW).cutPt _ = _
    rw [show ((rcM (routePath (qStar_admissible h)) : ℕ) : ℤ) + 1 = ((rcM (routePath (qStar_admissible h)) + 1 : ℕ) : ℤ) by push_cast; ring,
      rcCut_cutPt_nat hW (by omega), rcF_T hW (by omega), show rcM (routePath (qStar_admissible h)) + 1 - rcM (routePath (qStar_admissible h)) = 1 by omega]

end Rho

section Adm

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem graphEdge_of_pair {q : List (Position 2)} (hq : q.IsChain (GraphEdge P i j k))
    {e : Position 2 × Position 2} (he : e ∈ q.zip q.tail) : GraphEdge P i j k e.1 e.2 := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  exact List.isChain_iff_getElem.mp hq m hm

theorem isChain_of_pairs {R : Position 2 → Position 2 → Prop} {q : List (Position 2)}
    (h : ∀ e ∈ q.zip q.tail, R e.1 e.2) : q.IsChain R := by
  rw [List.isChain_iff_getElem]
  intro m hm
  exact h _ (Geometry.mem_zip_tail_iff.mpr ⟨m, hm, rfl⟩)

theorem terminal_congr {q q' : List (Position 2)} (hl : lastPos q' = lastPos q) :
    (Terminal P k q' ↔ Terminal P k q) ∧ (∀ x, TerminalPt P k q' x ↔ TerminalPt P k q x) := by
  unfold Terminal TerminalPt; rw [hl]; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩

/-- **Admissibility of an exchanged word.**  A word starting `P_i, P_{i+1}`, without repetition,
whose later vertices are vertices of `q` or checked vertices of `G'`, whose bonds after the
entry are bonds of `q` or inserted bonds, and whose last position is that of `q` or a checked
terminal, is admissible. -/
theorem admissible_of_pairs (h : IsShield S P i j k) {q q' : List (Position 2)}
    (hq : Admissible h q) (hfirst : q'.take 2 = [pathPos P i, pathPos P (i + 1)])
    (hnd : q'.Nodup)
    (hvert : ∀ x ∈ q'.tail, x ∈ q.tail ∨ (GraphVertex P i j k x ∧
      h.cut.ClosedRight (scale4Position x)))
    (hpair : ∀ e ∈ q'.tail.zip q'.tail.tail, e ∈ q.tail.zip q.tail.tail ∨ InsBond h e.1 e.2)
    (hterm : lastPos q' = lastPos q ∨ TermOK h q') : Admissible h q' := by
  obtain ⟨rest, hr⟩ := eq_cons_cons_of_take hfirst
  have htail : ∀ e ∈ q.tail.zip q.tail.tail, e ∈ q.zip q.tail := by
    intro e he
    obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    refine Geometry.mem_zip_tail_iff.mpr ⟨m + 1, by simp at hm; omega, ?_⟩
    simp [List.getElem_tail]
  have hqt : ∀ x ∈ q.tail, x ∈ q := fun x hx => List.mem_of_mem_tail hx
  -- the curve of `q`
  have hqcurve := hq.curve
  have hqedge := hq.curve_edges
  refine ⟨hfirst, hnd, ?_, ?_, ?_, ?_, ?_⟩
  · -- edges
    apply isChain_of_pairs
    intro e he
    obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    rcases m with _ | m
    · subst hr; exact Or.inl rfl
    · have he' : (q'[m + 1], q'[m + 1 + 1]) ∈ q'.tail.zip q'.tail.tail :=
        Geometry.mem_zip_tail_iff.mpr ⟨m, by simp; omega, by simp [List.getElem_tail]⟩
      rcases hpair _ he' with hp | hp
      · exact graphEdge_of_pair hq.edges (htail _ hp)
      · exact hp.1
  · -- vertices
    intro x hx
    subst hr
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    · rcases hvert x hx with hx | hx
      · exact hq.vertices x (hqt x hx)
      · exact hx.1
  · -- terminal
    rcases hterm with hl | ht
    · exact (terminal_congr hl).1.mpr hq.terminal
    · exact ht.1
  · -- curve
    intro x hx
    rcases hx with hx | ⟨y, hy, rfl⟩ | ⟨e, he, t, ht, rfl⟩ | hx
    · exact hqcurve x (Or.inl hx)
    · rcases hvert y hy with hy | hy
      · exact hqcurve _ (Or.inr (Or.inl ⟨y, hy, rfl⟩))
      · exact hy.2
    · rcases hpair e he with hp | hp
      · exact hqcurve _ (Or.inr (Or.inr (Or.inl ⟨e, hp, t, ht, rfl⟩)))
      · exact hp.2.1 t ht
    · rcases hterm with hl | ht
      · exact hqcurve x (Or.inr (Or.inr (Or.inr (((terminal_congr hl).2 x).mp hx))))
      · exact ht.2.1 x hx
  · -- curve edges
    intro x y hxy E hE
    rcases hxy with hxy | ⟨e, he, t, ht, rfl, rfl⟩ | ⟨hst, hx, hy⟩
    · exact hqedge x y (Or.inl hxy) E hE
    · rcases hpair e he with hp | hp
      · exact hqedge _ _ (Or.inr (Or.inl ⟨e, hp, t, ht, rfl, rfl⟩)) E hE
      · exact hp.2.2 t ht E hE
    · rcases hterm with hl | ht
      · exact hqedge x y (Or.inr (Or.inr ⟨hst, ((terminal_congr hl).2 x).mp hx,
          ((terminal_congr hl).2 y).mp hy⟩)) E hE
      · exact ht.2.2 x y hst hx hy E hE

/-- **The selected route is not beaten.**  No admissible word other than `q*` is
`succH`-above `q*`. -/
theorem not_better_than_qStar (h : IsShield S P i j k) {q : List (Position 2)}
    (hq : Admissible h q) (hne : q ≠ qStar h) (hb : succH (qStar h) q) : False :=
  succH_irrefl _ (succH_trans hb ((qStar_spec h).2 q hq hne))

/-- A position priority win is a `succH` win at equal height. -/
theorem succH_of_turn {a b : List (Position 2)} (hh : height a = height b)
    {n : ℕ} (hn : 2 ≤ n) (htake : a.take n = b.take n) {u x p z : Position 2}
    (hu : a[n - 2]? = some u) (hx : a[n - 1]? = some x) (hp : a[n]? = some p)
    (hz : b[n]? = some z) (ht : TurnBeats .positive u x p z) : succH a b :=
  Or.inr ⟨hh, Or.inl ((positionPriority_iff .positive a b).mpr
    ⟨n, hn, htake, u, x, p, z, hu, hx, hp, hz, ht⟩)⟩

end Adm

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.RouteRegionSplice
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Pairs

variable {α : Type*}

theorem pairs_take {l : List α} {n : ℕ} {e : α × α} (he : e ∈ (l.take n).zip (l.take n).tail) :
    e ∈ l.zip l.tail := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  simp only [List.length_take] at hm
  exact Geometry.mem_zip_tail_iff.mpr ⟨m, by omega, by simp [List.getElem_take]⟩

theorem pairs_drop {l : List α} {n : ℕ} {e : α × α} (he : e ∈ (l.drop n).zip (l.drop n).tail) :
    e ∈ l.zip l.tail := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  simp only [List.length_drop] at hm
  refine Geometry.mem_zip_tail_iff.mpr ⟨n + m, by omega, ?_⟩
  simp only [List.getElem_drop]
  rfl

theorem pairs_append {l₁ l₂ : List α} {e : α × α}
    (he : e ∈ (l₁ ++ l₂).zip (l₁ ++ l₂).tail) :
    e ∈ l₁.zip l₁.tail ∨ e ∈ l₂.zip l₂.tail ∨
      ∃ (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length), e = (l₁[l₁.length - 1], l₂[0]) := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  simp only [List.length_append] at hm
  by_cases h1 : m + 1 < l₁.length
  · left
    refine Geometry.mem_zip_tail_iff.mpr ⟨m, h1, ?_⟩
    rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
  · by_cases h2 : l₁.length ≤ m
    · right; left
      refine Geometry.mem_zip_tail_iff.mpr ⟨m - l₁.length, by omega, ?_⟩
      rw [List.getElem_append_right h2, List.getElem_append_right (by omega)]
      congr 2; omega
    · right; right
      refine ⟨by omega, by omega, ?_⟩
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      congr 2 <;> omega

theorem pairs_mem_cons {l : List α} {x : α} {e : α × α} (he : e ∈ l.zip l.tail) :
    e ∈ (x :: l).zip (x :: l).tail := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  exact Geometry.mem_zip_tail_iff.mpr ⟨m + 1, by simp; omega, by simp⟩

theorem pairs_mem_append_left {l m : List α} {e : α × α} (he : e ∈ l.zip l.tail) :
    e ∈ (l ++ m).zip (l ++ m).tail := by
  obtain ⟨n, hn, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  refine Geometry.mem_zip_tail_iff.mpr ⟨n, by simp; omega, ?_⟩
  rw [List.getElem_append_left (by omega), List.getElem_append_left hn]

end Pairs

section Splice

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem lastPos_append_ne {X Y : List (Position 2)} (hY : Y ≠ []) :
    lastPos (X ++ Y) = lastPos Y := by
  obtain ⟨y, hy⟩ : ∃ y, Y.getLast? = some y :=
    Option.ne_none_iff_exists'.mp (by rwa [ne_eq, List.getLast?_eq_none_iff])
  unfold lastPos
  rw [List.getLast?_append, hy]
  rfl

theorem lastPos_drop {r : List (Position 2)} {n : ℕ} (hn : n < r.length) :
    lastPos (r.drop n) = lastPos r := by
  unfold lastPos
  rw [List.getLast?_drop, if_neg (by omega)]

theorem lastPos_cons' {x : Position 2} {r : List (Position 2)} (hr : r ≠ []) :
    lastPos (x :: r) = lastPos r := by
  rw [lastPos_cons hr, lastPos_eq hr]

section SpliceList

variable {α : Type*} {r E : List α} {a a' : ℕ}

theorem splice_pairs (haa : a < a') (ha' : a' < r.length) {e : α × α}
    (he : e ∈ (r.take (a + 1) ++ (E ++ r.drop a')).zip (r.take (a + 1) ++ (E ++ r.drop a')).tail) :
    e ∈ r.zip r.tail ∨ e ∈ (r[a] :: (E ++ [r[a']])).zip (r[a] :: (E ++ [r[a']])).tail := by
  rcases pairs_append he with he | he | ⟨h1, h2, rfl⟩
  · exact Or.inl (pairs_take he)
  · rcases pairs_append he with he | he | ⟨h1', h2', rfl⟩
    · exact Or.inr (pairs_mem_cons (pairs_mem_append_left he))
    · exact Or.inl (pairs_drop he)
    · right
      refine pairs_mem_cons (Geometry.mem_zip_tail_iff.mpr ⟨E.length - 1, by simp; omega, ?_⟩)
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [List.getElem_drop, List.getElem_singleton]
      congr 2
  · right
    refine Geometry.mem_zip_tail_iff.mpr ⟨0, by simp, ?_⟩
    simp only [List.length_take, List.getElem_take, List.getElem_cons_zero,
      List.getElem_cons_succ]
    congr 1
    · congr 1; omega
    · rcases E with _ | ⟨x, E⟩
      · simp [List.getElem_drop]
      · rfl

theorem splice_nodup (haa : a < a') (hnd : r.Nodup) (hEnd : E.Nodup) (hEr : ∀ x ∈ E, x ∉ r) :
    (r.take (a + 1) ++ (E ++ r.drop a')).Nodup := by
  have hsplit : (r.take (a + 1)).Disjoint (r.drop a') := by
    have hnd' : (r.take (a + 1) ++ r.drop (a + 1)).Nodup := by
      rw [List.take_append_drop]; exact hnd
    have hd := List.disjoint_of_nodup_append hnd'
    intro x hx1 hx2
    apply hd hx1
    have : r.drop a' = (r.drop (a + 1)).drop (a' - (a + 1)) := by
      rw [List.drop_drop]; congr 1; omega
    rw [this] at hx2
    exact List.mem_of_mem_drop hx2
  rw [List.nodup_append, List.nodup_append]
  refine ⟨(List.take_sublist _ _).nodup hnd, ⟨hEnd, (List.drop_sublist _ _).nodup hnd, ?_⟩, ?_⟩
  · intro x hx y hy hxy; subst hxy; exact hEr x hx (List.mem_of_mem_drop hy)
  · intro x hx y hy hxy
    subst hxy
    rcases List.mem_append.mp hy with hy | hy
    · exact hEr x hy (List.mem_of_mem_take hx)
    · exact hsplit hx hy

theorem splice_take (haa : a < a') (ha' : a' < r.length) :
    (r.take (a + 1) ++ (E ++ r.drop a')).take (a + 1) = r.take (a + 1) := by
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]

theorem splice_get (haa : a < a') (ha' : a' < r.length) :
    (r.take (a + 1) ++ (E ++ r.drop a'))[a + 1]? = some ((E ++ [r[a']])[0]'(by simp)) := by
  rw [List.getElem?_append_right (by simp <;> omega)]
  simp only [List.length_take, show min (a + 1) r.length = a + 1 by omega, Nat.sub_self]
  rcases E with _ | ⟨x, E⟩
  · simp [List.getElem?_drop, ha']
  · rfl

end SpliceList

theorem cutRoute_getElem (h : IsShield S P i j k) {g : ℕ} (hg : g < (cutRoute h).length) :
    (route h)[g]'(lt_of_lt_of_le hg (cutRoute_prefix h).length_le) = (cutRoute h)[g] :=
  prefix_getElem (cutRoute_prefix h) hg

theorem rW_vertexAt_route (h : IsShield S P i j k) {g : ℕ} (hg : g < (cutRoute h).length) :
    (rW h).vertexAt g = (route h)[g]'(lt_of_lt_of_le hg (cutRoute_prefix h).length_le) :=
  (rW_vertexAt h hg).trans (cutRoute_getElem h hg).symm

theorem qStar_getElem_succ (h : IsShield S P i j k) {g : ℕ} (hg : g < (route h).length) :
    (qStar h)[g + 1]? = some ((route h)[g]) := by
  rw [qStar_eq_cons h]; simp [hg]

theorem qStar_getElem_pred (h : IsShield S P i j k) {g : ℕ} (hg : g < (cutRoute h).length) :
    (qStar h)[g]? = some (rPred h g) := by
  rw [qStar_eq_cons h]
  unfold rPred
  split_ifs with h0
  · subst h0; simp
  · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hl := (cutRoute_prefix h).length_le
    simp only [List.getElem?_cons_succ, Nat.add_sub_cancel]
    rw [rW_vertexAt_route h (by omega)]
    simp [show g' < (route h).length by omega]

theorem route_i_not_mem (h : IsShield S P i j k) : pathPos P i ∉ route h :=
  adm_i_not_mem (qStar_admissible h)

theorem route_nodup (h : IsShield S P i j k) : (route h).Nodup :=
  adm_tail_nodup (qStar_admissible h)

theorem take_route_first (h : IsShield S P i j k) (a : ℕ) {L : List (Position 2)}
    (hL : L.take (a + 1) = (route h).take (a + 1)) :
    (pathPos P i :: L).take 2 = [pathPos P i, pathPos P (i + 1)] := by
  obtain ⟨rest, hrest⟩ := route_head h
  have h1 : L.take 1 = [pathPos P (i + 1)] := by
    have := congrArg (List.take 1) hL
    rw [List.take_take, List.take_take, show min 1 (a + 1) = 1 by omega, hrest] at this
    simpa using this
  cases L with
  | nil => simp at h1
  | cons y L => simp at h1 ⊢; exact h1

/-- **The splice beats `q*`** (mrw. 1452–1530): keep `q*` through `r_a`, insert the fresh block
`E`, rejoin at `r_{a'}`.  With edge-aware inserted bonds and a `.positive` win of the first
inserted step at `r_a`, the spliced word is admissible and `succH`-above `q*`. -/
theorem splice_false (h : IsShield S P i j k) {a a' : ℕ} (haa : a < a')
    (ha : a < (cutRoute h).length) (ha' : a' < (route h).length) (E : List (Position 2))
    (hEnd : E.Nodup) (hEfresh : ∀ x ∈ E, x ∉ qStar h)
    (hEv : ∀ x ∈ E, GraphVertex P i j k x ∧ h.cut.ClosedRight (scale4Position x))
    (hins : ∀ e ∈ ((route h)[a]'(by omega) :: (E ++ [(route h)[a']])).zip
      ((route h)[a]'(by omega) :: (E ++ [(route h)[a']])).tail, InsBond h e.1 e.2)
    (hturn : TurnBeats .positive (rPred h a) ((route h)[a]'(by omega))
      ((route h)[a + 1]'(by omega)) ((E ++ [(route h)[a']])[0]'(by simp))) : False := by
  have hq := qStar_admissible h
  have hqe := qStar_eq_cons h
  have hnd := route_nodup h
  have hPi := route_i_not_mem h
  have hrl : a < (route h).length := by omega
  have hEr : ∀ x ∈ E, x ∉ route h := fun x hx hxr =>
    hEfresh x hx (by rw [hqe]; exact List.mem_cons_of_mem _ hxr)
  have hEi : ∀ x ∈ E, x ≠ pathPos P i := fun x hx hxi =>
    hEfresh x hx (by rw [hqe, hxi]; exact List.mem_cons_self)
  have hLnd := splice_nodup (r := route h) haa hnd hEnd hEr
  have hq'nd : (pathPos P i :: ((route h).take (a + 1) ++ (E ++ (route h).drop a'))).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, hLnd⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact hPi (List.mem_of_mem_take hm)
    · rcases List.mem_append.mp hm with hm | hm
      · exact hEi _ hm rfl
      · exact hPi (List.mem_of_mem_drop hm)
  have hfirst := take_route_first h a (splice_take (E := E) haa ha')
  have hpair : ∀ e ∈ ((route h).take (a + 1) ++ (E ++ (route h).drop a')).zip
      ((route h).take (a + 1) ++ (E ++ (route h).drop a')).tail,
      e ∈ (qStar h).tail.zip (qStar h).tail.tail ∨ InsBond h e.1 e.2 := by
    intro e he
    rw [hqe, List.tail_cons]
    rcases splice_pairs haa ha' he with he | he
    · exact Or.inl he
    · exact Or.inr (hins e he)
  have hvert : ∀ x ∈ (route h).take (a + 1) ++ (E ++ (route h).drop a'),
      x ∈ (qStar h).tail ∨ (GraphVertex P i j k x ∧ h.cut.ClosedRight (scale4Position x)) := by
    intro x hx
    rw [hqe, List.tail_cons]
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (List.mem_of_mem_take hx)
    · rcases List.mem_append.mp hx with hx | hx
      · exact Or.inr (hEv x hx)
      · exact Or.inl (List.mem_of_mem_drop hx)
  have hlast : lastPos (pathPos P i :: ((route h).take (a + 1) ++ (E ++ (route h).drop a'))) =
      lastPos (qStar h) := by
    have hd : (route h).drop a' ≠ [] := by simp; omega
    have hne : route h ≠ [] := route_ne_nil h
    rw [hqe, lastPos_cons' (by simp; omega), lastPos_cons' hne, ← List.append_assoc,
      lastPos_append_ne hd, lastPos_drop ha']
  have hadm := admissible_of_pairs h hq hfirst hq'nd hvert hpair (Or.inl hlast)
  have hh : height (qStar h) =
      height (pathPos P i :: ((route h).take (a + 1) ++ (E ++ (route h).drop a'))) := by
    rw [height_eq_lastPos, height_eq_lastPos, hlast]
  have htake : (qStar h).take (a + 2) =
      (pathPos P i :: ((route h).take (a + 1) ++ (E ++ (route h).drop a'))).take (a + 2) := by
    rw [hqe, List.take_succ_cons, List.take_succ_cons, splice_take haa ha']
  have hbet := succH_of_turn hh (n := a + 2) (by omega) htake
    (by rw [show a + 2 - 2 = a by omega]; exact qStar_getElem_pred h ha)
    (by rw [show a + 2 - 1 = a + 1 by omega]; exact qStar_getElem_succ h hrl)
    (qStar_getElem_succ h (by omega))
    (by rw [List.getElem?_cons_succ]; exact splice_get haa ha') hturn
  exact not_better_than_qStar h hadm (fun e => succH_irrefl _ (e ▸ hbet)) hbet

/-- **A strictly higher stop beats `q*`**: keep `q*` through `r_a`, insert the fresh block `E`,
stop at a checked terminal strictly above the terminal height of `q*`. -/
theorem stop_false (h : IsShield S P i j k) {a : ℕ} (ha : a < (route h).length)
    (E : List (Position 2)) (hEnd : E.Nodup) (hEfresh : ∀ x ∈ E, x ∉ qStar h)
    (hEv : ∀ x ∈ E, GraphVertex P i j k x ∧ h.cut.ClosedRight (scale4Position x))
    (hins : ∀ e ∈ ((route h)[a] :: E).zip ((route h)[a] :: E).tail, InsBond h e.1 e.2)
    (hterm : TermOK h (pathPos P i :: ((route h).take (a + 1) ++ E)))
    (hhigh : height (qStar h) < height (pathPos P i :: ((route h).take (a + 1) ++ E))) :
    False := by
  have hq := qStar_admissible h
  have hqe := qStar_eq_cons h
  have hnd := route_nodup h
  have hPi := route_i_not_mem h
  have hEr : ∀ x ∈ E, x ∉ route h := fun x hx hxr =>
    hEfresh x hx (by rw [hqe]; exact List.mem_cons_of_mem _ hxr)
  have hEi : ∀ x ∈ E, x ≠ pathPos P i := fun x hx hxi =>
    hEfresh x hx (by rw [hqe, hxi]; exact List.mem_cons_self)
  have hq'nd : (pathPos P i :: ((route h).take (a + 1) ++ E)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun hm => ?_, (List.take_sublist _ _).nodup hnd, hEnd, ?_⟩
    · rcases List.mem_append.mp hm with hm | hm
      · exact hPi (List.mem_of_mem_take hm)
      · exact hEi _ hm rfl
    · intro x hx y hy hxy; subst hxy; exact hEr x hy (List.mem_of_mem_take hx)
  have hfirst := take_route_first h a (L := (route h).take (a + 1) ++ E)
    (by rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self])
  have hpair : ∀ e ∈ ((route h).take (a + 1) ++ E).zip ((route h).take (a + 1) ++ E).tail,
      e ∈ (qStar h).tail.zip (qStar h).tail.tail ∨ InsBond h e.1 e.2 := by
    intro e he
    rw [hqe, List.tail_cons]
    rcases pairs_append he with he | he | ⟨h1, h2, rfl⟩
    · exact Or.inl (pairs_take he)
    · exact Or.inr (hins _ (pairs_mem_cons he))
    · right
      apply hins
      refine Geometry.mem_zip_tail_iff.mpr ⟨0, by simp; omega, ?_⟩
      simp only [List.length_take, List.getElem_take, List.getElem_cons_zero,
        List.getElem_cons_succ]
      congr 2; omega
  have hvert : ∀ x ∈ (route h).take (a + 1) ++ E, x ∈ (qStar h).tail ∨
      (GraphVertex P i j k x ∧ h.cut.ClosedRight (scale4Position x)) := by
    intro x hx
    rw [hqe, List.tail_cons]
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (List.mem_of_mem_take hx)
    · exact Or.inr (hEv x hx)
  have hadm := admissible_of_pairs h hq hfirst hq'nd hvert hpair (Or.inr hterm)
  have hbet : succH (qStar h) (pathPos P i :: ((route h).take (a + 1) ++ E)) := Or.inl hhigh
  exact not_better_than_qStar h hadm (fun e => succH_irrefl _ (e ▸ hbet)) hbet

end Splice

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.RouteRegionReturn
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Moved

variable {law : Model.InteractionLaw (GluePort Label)}

variable {P : TypedPath 2 law} {i j : ℕ}

theorem segPt_translate (v A B : Position 2) (σ : ℕ) :
    segPt (Position.translate v A) (Position.translate v B) σ = segPt A B σ + scale4Position v := by
  simp only [segPt, Position.translate, scale4Position, Pi.add_apply, Prod.mk_add_mk]
  exact pt_eq (by ring) (by ring)

theorem scale4_translate (v A : Position 2) :
    scale4Position (Position.translate v A) = scale4Position A + scale4Position v := by
  simp only [Position.translate, scale4Position, Pi.add_apply, Prod.mk_add_mk]
  exact pt_eq (by ring) (by ring)

theorem Bpt_seg {n σ : ℕ} (hn : n + 1 < P.nodes.length) (hσ : σ ≤ 4) :
    Bpt P i j (4 * n + σ) = segPt (bv P i j n) (bv P i j (n + 1)) σ := by
  unfold Bpt bv bsh; rw [Ppt_seg P hn hσ, segPt_translate]

theorem Bpt_vertex {n : ℕ} (hn : n < P.nodes.length) :
    Bpt P i j (4 * n) = scale4Position (bv P i j n) := by
  unfold Bpt bv bsh; rw [Ppt_vertex P hn, scale4_translate]

theorem Bpt_inj {s t : ℕ} (hs : s ≤ 4 * (P.nodes.length - 1)) (ht : t ≤ 4 * (P.nodes.length - 1))
    (e : Bpt P i j s = Bpt P i j t) : s = t :=
  Ppt_inj P hs ht (add_right_cancel e)

theorem bv_inj {n m : ℕ} (hn : n < P.nodes.length) (hm : m < P.nodes.length)
    (e : bv P i j n = bv P i j m) : n = m := by
  unfold bv Position.translate at e
  exact pathPos_inj P hn hm (add_left_cancel e)

theorem bv_adj {n : ℕ} (hn : n + 1 < P.nodes.length) : Adjacent (bv P i j n) (bv P i j (n + 1)) :=
  (pathPos_adjacent P hn).translate _

theorem unitStep_add {p q : Point} (w : Point) (h : UnitStep p q) : UnitStep (p + w) (q + w) := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q; obtain ⟨w1, w2⟩ := w
  simp only [UnitStep, Prod.mk_add_mk] at h ⊢; omega

theorem Bpt_step {s : ℕ} (hs : s < 4 * (P.nodes.length - 1)) :
    UnitStep (Bpt P i j s) (Bpt P i j (s + 1)) :=
  unitStep_add _ (show UnitStep (Ppt P s) (Ppt P (s + 1)) from
    mw_step (positionPath P) (t := s) (by rw [positionPath_length]; exact hs))

end Moved

section Ins

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem graphEdge_bv {n : ℕ} (h1 : j + 1 ≤ n) (h2 : n < k) :
    GraphEdge P i j k (bv P i j n) (bv P i j (n + 1)) :=
  Or.inr (Or.inr ⟨n, h1, h2, rfl⟩)

theorem graphVertex_bv {n : ℕ} (h1 : j + 1 ≤ n) (h2 : n ≤ k) : GraphVertex P i j k (bv P i j n) :=
  Or.inr (Or.inr ⟨n, h1, h2, rfl⟩)

theorem graphEdge_symm {x y : Position 2} (h : GraphEdge P i j k x y) : GraphEdge P i j k y x := by
  unfold GraphEdge at *
  rw [Sym2.eq_swap]; exact h

theorem segPt_symm (A B : Position 2) {σ : ℕ} (hσ : σ ≤ 4) : segPt A B σ = segPt B A (4 - σ) := by
  simp only [segPt]
  exact pt_eq (by push_cast [Nat.cast_sub hσ]; ring) (by push_cast [Nat.cast_sub hσ]; ring)

theorem insBond_symm {h : IsShield S P i j k} {A B : Position 2} (hb : InsBond h A B) :
    InsBond h B A := by
  obtain ⟨hg, hp, he⟩ := hb
  refine ⟨graphEdge_symm hg, fun σ hσ => ?_, fun σ hσ E hE => ?_⟩
  · rw [segPt_symm B A hσ]; exact hp _ (by omega)
  · rw [segPt_symm B A (by omega : σ ≤ 4), segPt_symm B A (by omega : σ + 1 ≤ 4)] at hE
    have := he (3 - σ) (by omega) E
    rw [show 4 - (σ + 1) = 3 - σ by omega] at hE
    rw [show 3 - σ + 1 = 4 - σ by omega] at this
    exact this ((UnitEdge.traverses_comm _ _ _).mp hE)

/-- A moved-back source bond `bv_n bv_{n+1}` (`j+1 ≤ n < k`) whose micro points are each
strictly right of `ρ` or a point of `ρ`, every micro step having an endpoint strictly right of
`ρ` or being a cut edge of `ρ`, is an inserted bond. -/
theorem insBond_of {h : IsShield S P i j k} {W : LatticePath 2} (hW : ContactWalk h W) {n : ℕ}
    (h1 : j + 1 ≤ n) (h2 : n < k)
    (hpt : ∀ σ ≤ 4, (rcCut hW).StrictRight (Bpt P i j (4 * n + σ)) ∨
      (rcCut hW).OnCut (Bpt P i j (4 * n + σ)))
    (hstep : ∀ σ < 4, (rcCut hW).StrictRight (Bpt P i j (4 * n + σ)) ∨
      (rcCut hW).StrictRight (Bpt P i j (4 * n + σ + 1)) ∨
      ∀ E : UnitEdge, E.Traverses (Bpt P i j (4 * n + σ)) (Bpt P i j (4 * n + σ + 1)) →
        (rcCut hW).isCutEdge E) :
    InsBond h (bv P i j n) (bv P i j (n + 1)) := by
  have hlen := h.lt_len
  refine ⟨graphEdge_bv h1 h2, fun σ hσ => ?_, fun σ hσ E hE => ?_⟩
  · rw [← Bpt_seg (by omega) hσ]
    rcases hpt σ hσ with hp | hp
    · exact Or.inr ((rcCut_nest hW).2.2.2.1 _ hp)
    · exact closedRight_of_rcOnCut hW hp
  · rw [← Bpt_seg (by omega) (by omega), ← Bpt_seg (by omega) (by omega),
      show 4 * n + (σ + 1) = 4 * n + σ + 1 by ring] at hE
    rcases hstep σ hσ with hp | hp | hp
    · exact rightEdge_of_rcStrictRight' hW hE hp
    · exact rightEdge_of_rcStrictRight hW hE hp
    · exact rcCut_inClosedRight hW E (hp E hE)

/-- An inserted moved-back bond with all three interior micro points strictly right of `ρ`. -/
theorem insBond_bv {h : IsShield S P i j k} {W : LatticePath 2} (hW : ContactWalk h W) {n : ℕ}
    (h1 : j + 1 ≤ n) (h2 : n < k)
    (h0 : (rcCut hW).StrictRight (Bpt P i j (4 * n)) ∨ (rcCut hW).OnCut (Bpt P i j (4 * n)))
    (h4 : (rcCut hW).StrictRight (Bpt P i j (4 * n + 4)) ∨
      (rcCut hW).OnCut (Bpt P i j (4 * n + 4)))
    (hmid : ∀ σ, 1 ≤ σ → σ ≤ 3 → (rcCut hW).StrictRight (Bpt P i j (4 * n + σ))) :
    InsBond h (bv P i j n) (bv P i j (n + 1)) := by
  refine insBond_of hW h1 h2 (fun σ hσ => ?_) (fun σ hσ => ?_)
  · rcases Nat.lt_or_ge σ 1 with hs | hs
    · obtain rfl : σ = 0 := by omega
      exact h0
    · rcases Nat.lt_or_ge σ 4 with hs' | hs'
      · exact Or.inl (hmid σ hs (by omega))
      · obtain rfl : σ = 4 := by omega
        exact h4
  · rcases Nat.lt_or_ge σ 1 with hs | hs
    · obtain rfl : σ = 0 := by omega
      exact Or.inr (Or.inl (hmid 1 le_rfl (by norm_num)))
    · exact Or.inl (hmid σ hs (by omega))

end Ins

section Deg

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- Under DEG, `r = r̂ ++ [tstar]`: the dropped vertex is the terminal neighbour of `r̂_last`. -/
theorem deg_tail (h : IsShield S P i j k) (hlt : (cutRoute h).length < (route h).length) :
    (route h).length = (cutRoute h).length + 1 ∧
      (route h)[(cutRoute h).length] = tstar P k (rW h) := by
  by_cases hd : FinalEdgeDeg P i j k (route h)
  · obtain ⟨pre, a, b, hr, hn, hab⟩ := normalize_deg_data hd
    have hc : cutRoute h = pre ++ [a] := hn
    have hk := glueMid_k h
    have hab' : (a = pathPos P k ∧ b = pathPos P (k + 1)) ∨
        (a = pathPos P (k + 1) ∧ b = pathPos P k) := Sym2.eq_iff.mp hab
    have hlast : lastV (rW h) = a := by
      rw [lastV_routePath (qStar_admissible h)]
      show lastPos (cutRoute h) = a
      rw [hc, lastPos_concat]
    have hts : tstar P k (rW h) = b := by
      obtain ⟨t0, t1⟩ := tstar_coords (P := P) (k := k) (W := rW h)
      unfold tδ at t0
      rw [hlast] at t0 t1
      apply position2_ext
      · rw [t0]; rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · rw [t1]; rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hl1 : (route h).length = pre.length + 2 := by rw [hr]; simp
    have hl2 : (cutRoute h).length = pre.length + 1 := by rw [hc]; simp
    refine ⟨by omega, ?_⟩
    rw [hts]
    simp only [List.getElem_of_eq hr, hl2]
    rw [List.getElem_append_right (by omega)]
    simp
  · have : cutRoute h = route h := normalize_of_not hd
    rw [this] at hlt
    exact absurd hlt (lt_irrefl _)

end Deg

end Route

end MRW20

end Tile

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Returns

variable {law : Model.InteractionLaw (GluePort Label)}

variable {P : TypedPath 2 law} {i j : ℕ}

theorem blk_length (c c' : ℕ) : (blk P i j c c').length = c' - c - 1 := by simp [blk]

theorem mem_blk {c c' : ℕ} {x : Position 2} (hx : x ∈ blk P i j c c') :
    ∃ n, c < n ∧ n < c' ∧ x = bv P i j n := by
  simp only [blk, List.mem_map, List.mem_range] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨c + 1 + t, by omega, by omega, rfl⟩

theorem blk_nodup {c c' : ℕ} (hc' : c' ≤ P.nodes.length) : (blk P i j c c').Nodup := by
  unfold blk
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb e
  simp only [List.mem_range] at ha hb
  have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) e
  omega

theorem chain_getElem {c c' : ℕ} (hcc : c < c') {t : ℕ}
    (ht : t < (bv P i j c :: (blk P i j c c' ++ [bv P i j c'])).length) :
    (bv P i j c :: (blk P i j c c' ++ [bv P i j c']))[t] = bv P i j (c + t) := by
  have hl : (bv P i j c :: (blk P i j c c' ++ [bv P i j c'])).length = c' - c + 1 := by
    simp [blk_length]; omega
  rcases t with _ | t
  · simp
  · simp only [List.getElem_cons_succ]
    by_cases ht' : t < c' - c - 1
    · rw [List.getElem_append_left (by rw [blk_length]; exact ht')]
      simp only [blk, List.getElem_map, List.getElem_range]
      congr 1; omega
    · rw [List.getElem_append_right (by rw [blk_length]; omega)]
      simp only [List.getElem_singleton]
      congr 1; omega

theorem chain_pairs {c c' : ℕ} (hcc : c < c') {e : Position 2 × Position 2}
    (he : e ∈ (bv P i j c :: (blk P i j c c' ++ [bv P i j c'])).zip
      (bv P i j c :: (blk P i j c c' ++ [bv P i j c'])).tail) :
    ∃ n, c ≤ n ∧ n < c' ∧ e = (bv P i j n, bv P i j (n + 1)) := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  have hl : (bv P i j c :: (blk P i j c c' ++ [bv P i j c'])).length = c' - c + 1 := by
    simp [blk_length]; omega
  refine ⟨c + m, by omega, by omega, ?_⟩
  rw [chain_getElem hcc, chain_getElem hcc]
  rfl

theorem chain_head {c c' : ℕ} (hcc : c < c') :
    (blk P i j c c' ++ [bv P i j c'])[0]'(by simp) = bv P i j (c + 1) := by
  have := chain_getElem (P := P) (i := i) (j := j) hcc (t := 1) (by simp)
  simpa using this

theorem pairs_reverse {α : Type*} {l : List α} {e : α × α}
    (he : e ∈ l.reverse.zip l.reverse.tail) : (e.2, e.1) ∈ l.zip l.tail := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  simp only [List.length_reverse] at hm
  refine Geometry.mem_zip_tail_iff.mpr ⟨l.length - 2 - m, by omega, ?_⟩
  simp only [List.getElem_reverse]
  congr 2 <;> omega

end Returns

section ReturnsShield

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem route_adj (h : IsShield S P i j k) {g : ℕ} (hg : g + 1 < (route h).length) :
    Adjacent ((route h)[g]) ((route h)[g + 1]) :=
  GraphEdge.adjacent h.lt_len (List.isChain_iff_getElem.mp (adm_tail_chain (qStar_admissible h)) g hg)
    h.lt_ik

/-- **The turn at a route vertex** against the route cut `ρ` of `q*`. -/
theorem turn_at (h : IsShield S P i j k) {b : ℕ} (hb : b < (cutRoute h).length)
    (hb1 : b + 1 < (route h).length) {z : Position 2} (hxz : Adjacent ((route h)[b]) z)
    (hz : (rho h).StrictRight (segPt ((route h)[b]) z 1)) :
    TurnBeats .positive (rPred h b) ((route h)[b]) ((route h)[b + 1]) z := by
  have hb' : b < (rW h).vertices.length := hb
  have hx : (rW h).vertexAt b = (route h)[b] := rW_vertexAt_route h hb
  have h1 := rho_step_in h hb'
  have hux := rPred_adj h hb'
  rw [hx] at h1 hux
  have h2 : (rho h).IsCutStep (scale4Position ((route h)[b])) (segPt ((route h)[b]) ((route h)[b + 1]) 1) := by
    by_cases hb2 : b + 1 < (cutRoute h).length
    · have := rho_step_out h (g := b) hb2
      rwa [hx, rW_vertexAt_route h hb2] at this
    · have hlt : (cutRoute h).length < (route h).length := by omega
      obtain ⟨-, ht⟩ := deg_tail h hlt
      have := rho_step_last h
      have hl : lastV (rW h) = (route h)[b] := by
        rw [← hx]; unfold lastV; congr 1; show (cutRoute h).length - 1 = b; omega
      rw [hl] at this
      have e : ∀ m (hm1 : m = (cutRoute h).length) (hm : m < (route h).length),
          (route h)[m] = tstar P k (rW h) := by
        intro m hm1 hm; subst hm1; exact ht
      rwa [e (b + 1) (by omega)]
  exact turnBeats_of_strictRight (rho h) hux (route_adj h hb1) hxz h1 h2 hz

/-- **Return to a later route point** (mrw. 1494–1504): the block `bv_{c+1..c'−1}` leaves the
route at `r_b = bv_c` strictly right of `ρ` and rejoins it at `r_{a'} = bv_{c'}`, `b < a'`. -/
theorem fwd_return_false (h : IsShield S P i j k) {b a' c c' : ℕ} (hba : b < a')
    (hb : b < (cutRoute h).length) (ha' : a' < (route h).length) (hc1 : j + 1 ≤ c)
    (hcc : c < c') (hck : c' ≤ k) (hrb : (route h)[b]'(by omega) = bv P i j c)
    (hra : (route h)[a'] = bv P i j c')
    (hfresh : ∀ n, c < n → n < c' → bv P i j n ∉ qStar h ∧
      (rho h).StrictRight (scale4Position (bv P i j n)))
    (hins : ∀ n, c ≤ n → n < c' → InsBond h (bv P i j n) (bv P i j (n + 1)))
    (hz : (rho h).StrictRight (Bpt P i j (4 * c + 1))) : False := by
  have hlen := h.lt_len
  apply splice_false h hba hb ha' (blk P i j c c') (blk_nodup (by omega))
  · intro x hx
    obtain ⟨n, h1, h2, rfl⟩ := mem_blk hx
    exact (hfresh n h1 h2).1
  · intro x hx
    obtain ⟨n, h1, h2, rfl⟩ := mem_blk hx
    exact ⟨graphVertex_bv (by omega) (by omega),
      Or.inr ((rcCut_nest (qStar_contact h)).2.2.2.1 _ (hfresh n h1 h2).2)⟩
  · intro e he
    rw [hrb, hra] at he
    obtain ⟨n, h1, h2, rfl⟩ := chain_pairs hcc he
    exact hins n h1 h2
  · rw [hra, chain_head hcc]
    have hadj : Adjacent ((route h)[b]) (bv P i j (c + 1)) := by
      rw [hrb]; exact bv_adj (by omega)
    refine turn_at h hb (by omega) hadj ?_
    rw [hrb, ← Bpt_seg (by omega) (by norm_num)]
    exact hz

/-- **Return to an earlier route point** (mrw. 1505–1530): the block leaves the route at
`r_b = bv_c` and rejoins it at `r_{a'} = bv_{c'}`, `a' < b`; read backwards it leaves at `r_{a'}`
strictly right of `ρ`. -/
theorem bwd_return_false (h : IsShield S P i j k) {b a' c c' : ℕ} (hab : a' < b)
    (hb : b < (cutRoute h).length) (hc1 : j + 1 ≤ c)
    (hcc : c < c') (hck : c' ≤ k)
    (hrb : (route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le) = bv P i j c)
    (hra : (route h)[a']'(by have := (cutRoute_prefix h).length_le; omega) = bv P i j c')
    (hfresh : ∀ n, c < n → n < c' → bv P i j n ∉ qStar h ∧
      (rho h).StrictRight (scale4Position (bv P i j n)))
    (hins : ∀ n, c ≤ n → n < c' → InsBond h (bv P i j n) (bv P i j (n + 1)))
    (hz : (rho h).StrictRight (Bpt P i j (4 * (c' - 1) + 3))) : False := by
  have hlen := h.lt_len
  have hl := (cutRoute_prefix h).length_le
  apply splice_false h hab (by omega) (by omega) (blk P i j c c').reverse
    (List.nodup_reverse.mpr (blk_nodup (by omega)))
  · intro x hx
    obtain ⟨n, h1, h2, rfl⟩ := mem_blk (List.mem_reverse.mp hx)
    exact (hfresh n h1 h2).1
  · intro x hx
    obtain ⟨n, h1, h2, rfl⟩ := mem_blk (List.mem_reverse.mp hx)
    exact ⟨graphVertex_bv (by omega) (by omega),
      Or.inr ((rcCut_nest (qStar_contact h)).2.2.2.1 _ (hfresh n h1 h2).2)⟩
  · intro e he
    rw [hrb, hra] at he
    have hrev : bv P i j c' :: ((blk P i j c c').reverse ++ [bv P i j c]) =
        (bv P i j c :: (blk P i j c c' ++ [bv P i j c'])).reverse := by simp
    rw [hrev] at he
    obtain ⟨n, h1, h2, he'⟩ := chain_pairs hcc (pairs_reverse he)
    have : e = (bv P i j (n + 1), bv P i j n) := by
      obtain ⟨e1, e2⟩ := e; simp only [Prod.mk.injEq] at he'; rw [he'.1, he'.2]
    rw [this]
    exact insBond_symm (hins n h1 h2)
  · have hz0 : ((blk P i j c c').reverse ++ [(route h)[b]])[0]'(by simp) = bv P i j (c' - 1) := by
      by_cases hc : c + 1 < c'
      · rw [List.getElem_append_left (by simp [blk_length]; omega), List.getElem_reverse]
        simp only [blk, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
        congr 1; omega
      · rw [List.getElem_append_right (by simp [blk_length]; omega)]
        simp only [List.getElem_singleton, hrb]
        congr 1; omega
    rw [hz0]
    have hadj : Adjacent ((route h)[a']) (bv P i j (c' - 1)) := by
      rw [hra]
      have := bv_adj (P := P) (i := i) (j := j) (n := c' - 1) (by omega)
      rw [show c' - 1 + 1 = c' by omega] at this
      exact this.symm
    refine turn_at h (by omega) (by omega) hadj ?_
    rw [hra, segPt_symm _ _ (by norm_num : 1 ≤ 4)]
    have := Bpt_seg (P := P) (i := i) (j := j) (n := c' - 1) (σ := 3) (by omega) (by norm_num)
    rw [show c' - 1 + 1 = c' by omega] at this
    rw [← this]
    exact hz

end ReturnsShield

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.RouteRegionExcursion
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Excursion

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem bv_j (h : IsShield S P i j k) : bv P i j j = pathPos P i := by
  funext c; simp only [bv, Position.translate, backShift, Pi.add_apply, Pi.sub_apply]; ring

theorem Bpt_shieldBase (h : IsShield S P i j k) : Bpt P i j (4 * k + 2) = shieldBase P i j k := by
  unfold Bpt bsh shieldBase
  rw [Ppt_seg P h.lt_len (by norm_num), segPt_two]
  simp only [glueMid, scale4Position, backShift, Pi.sub_apply, Prod.mk_add_mk]

/-- `l^k(0) + P_jP_i` is not strictly right of the route cut (Claim 3.4, G1.11). -/
theorem not_rcStrictRight_shieldBase (h : IsShield S P i j k) :
    ¬(rho h).StrictRight (Bpt P i j (4 * k + 2)) := by
  intro hr
  have hc := (rcCut_nest (qStar_contact h)).2.2.2.1 _ hr
  rw [Bpt_shieldBase h] at hc
  have h34 := (h.claim34 0).1
  have e : shieldRayPt P i j k 0 = shieldBase P i j k := by
    unfold shieldRayPt; simp
  rw [e] at h34
  exact hc.1 (h34.mp (Or.inr hc))

/-- No micro point of `E[P] + P_jP_i` is on the open south tail of `ρ` (visibility of glue
`j`). -/
theorem not_rcOnRay0_Bpt (h : IsShield S P i j k) {s : ℕ} (hs : s ≤ 4 * (P.nodes.length - 1)) :
    ¬(rho h).OnRay0 (Bpt P i j s) := by
  rintro ⟨n, hn, he⟩
  have hW := qStar_contact h
  have hX : (rho h).X0 = 4 * pathPos P i 0 + 2 := by
    show (rcCut hW).X0 = _; rw [rcCut_X0 hW, cut_X0 h]
  have hY : (rho h).y0 = 4 * pathPos P i 1 := by
    show ((rcCut hW).core.pt 0).2 = _
    rw [rcCut_pt hW (Nat.zero_le _), rcF_zero hW]; exact cut_y0 h
  have hd : (rho h).d0.coefficient = -1 := rfl
  simp only [TwoEndedCut.ray0Pt, hX, hY, hd] at he
  have hlen := h.lt_len
  have hjk := h.le_jk
  obtain ⟨-, hxj, hyj⟩ := (gluePoints_east_iff P j).mp h.east_j
  obtain ⟨sb, hsb, hhit⟩ := microWalk_hits (positionPath P) (by rw [positionPath_length]; omega)
    (t := s) (by rw [positionPath_length]; exact hs)
  have e2 : MicroPath.pt (microWalk (positionPath P)) s = Bpt P i j s - bsh P i j := by
    unfold Bpt; rw [add_sub_cancel_right]; rfl
  rw [e2, ← he] at hhit
  refine h.vis_j.2 sb (pathObstacles_subset S P hsb) _ ((onOpenRay_south_iff _ _).mpr ⟨?_, ?_⟩) hhit
  · simp only [bsh, scale4Position, backShift, Pi.sub_apply, Prod.fst_sub, scale4Midpoint,
      positionPath_vertexAt P (n := j) (by omega), positionPath_vertexAt P (n := j + 1) (by omega)]
    omega
  · simp only [bsh, scale4Position, backShift, Pi.sub_apply, Prod.snd_sub, scale4Midpoint,
      positionPath_vertexAt P (n := j) (by omega), positionPath_vertexAt P (n := j + 1) (by omega)]
    omega

/-- A lattice micro point `Bpt s` has `s ≡ 0 (mod 4)`. -/
theorem Bpt_lattice (h : IsShield S P i j k) {s : ℕ} (hs : s ≤ 4 * (P.nodes.length - 1))
    {X : Position 2} (e : Bpt P i j s = scale4Position X) : s % 4 = 0 := by
  by_contra hne
  obtain ⟨eP, hP⟩ := Ppt_pt P hs
  have e' : segPt (bv P i j (s / 4)) (bv P i j (s / 4 + 1)) (s % 4) = scale4Position X := by
    unfold Bpt at e; rw [eP] at e
    unfold bv; rw [segPt_translate]; exact e
  exact hne (segPt_tile (bv_adj (hP hne)) (Nat.mod_lt _ (by norm_num))
    (c := X 0) (r := X 1) e').1

/-- **Interior contact.**  If the interior micro point `Bpt s` is a relative-interior point of a
unit bond `X Y`, the previous micro point `Bpt (s − 1)` is a micro point of the same bond. -/
theorem Bpt_interior (h : IsShield S P i j k) {s : ℕ} (hs : s ≤ 4 * (P.nodes.length - 1))
    (hs4 : s % 4 ≠ 0) {X Y : Position 2} (hXY : Adjacent X Y) {w : ℕ} (hw0 : 0 < w) (hw : w < 4)
    (e : Bpt P i j s = segPt X Y w) :
    Bpt P i j (s - 1) = segPt X Y (w - 1) ∨ Bpt P i j (s - 1) = segPt X Y (w + 1) := by
  obtain ⟨eP, hP⟩ := Ppt_pt P hs
  have hn := hP hs4
  have hB : ∀ t, t ≤ 4 → Bpt P i j (4 * (s / 4) + t) =
      segPt (bv P i j (s / 4)) (bv P i j (s / 4 + 1)) t := fun t ht => Bpt_seg hn ht
  have es : Bpt P i j s = segPt (bv P i j (s / 4)) (bv P i j (s / 4 + 1)) (s % 4) := by
    rw [← hB _ (by omega)]; congr 1; omega
  have es1 : Bpt P i j (s - 1) = segPt (bv P i j (s / 4)) (bv P i j (s / 4 + 1)) (s % 4 - 1) := by
    rw [← hB _ (by omega)]; congr 1; omega
  rw [es] at e
  have hsym := sym2_of_segPt (bv_adj hn) hXY (Nat.pos_of_ne_zero hs4) (Nat.mod_lt _ (by norm_num))
    hw.le e
  rw [es1]
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [h1, h2] at e ⊢
    rw [segPt_index_inj hXY e]
  · right
    rw [h1, h2] at e ⊢
    rw [segPt_symm Y X (by omega : s % 4 ≤ 4)] at e
    have := segPt_index_inj hXY e
    rw [segPt_symm Y X (by omega : s % 4 - 1 ≤ 4)]
    congr 1; omega

/-- A moved-back vertex `bv_m` (`m ≠ j`) strictly right of `ρ` that lies on `q*` is the DEG
vertex `tstar = r_{|r̂|}`. -/
theorem fresh_or_deg (h : IsShield S P i j k) {m : ℕ} (hm : m < P.nodes.length) (hmj : m ≠ j)
    (hr : (rho h).StrictRight (scale4Position (bv P i j m))) (hq : bv P i j m ∈ qStar h) :
    ∃ hlt : (cutRoute h).length < (route h).length, bv P i j m = (route h)[(cutRoute h).length] := by
  have hlen := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  rw [qStar_eq_cons h] at hq
  rcases List.mem_cons.mp hq with hq | hq
  · rw [← bv_j h] at hq
    exact absurd (bv_inj hm (by omega) hq) hmj
  · obtain ⟨g, hg, hgx⟩ := List.getElem_of_mem hq
    rw [← hgx] at hr ⊢
    by_cases hgc : g < (cutRoute h).length
    · exfalso
      apply hr.1
      have := rcCut_onCut_vertex (qStar_contact h) (g := g) hgc
      rwa [show (rW h).vertexAt g = (route h)[g] from rW_vertexAt_route h hgc] at this
    · have hlt : (cutRoute h).length < (route h).length := by omega
      obtain ⟨hl, -⟩ := deg_tail h hlt
      refine ⟨hlt, ?_⟩
      have e : ∀ g' (hg' : g' < (route h).length), g' = (cutRoute h).length →
          (route h)[g'] = (route h)[(cutRoute h).length] := by
        intro g' hg' e; subst e; rfl
      exact e g hg (by omega)

/-- The bonds `bv_n bv_{n+1}`, `c ≤ n < c'`, of a block whose interior micro points are strictly
right of `ρ` and whose ends are on or strictly right of `ρ`, are inserted bonds. -/
theorem insBond_range (h : IsShield S P i j k) {c c' : ℕ} (hc1 : j + 1 ≤ c) (hck : c' ≤ k)
    (hR : ∀ t, 4 * c < t → t < 4 * c' → (rho h).StrictRight (Bpt P i j t))
    (hstart : (rho h).OnCut (Bpt P i j (4 * c)))
    (hend : (rho h).StrictRight (Bpt P i j (4 * c')) ∨ (rho h).OnCut (Bpt P i j (4 * c'))) :
    ∀ n, c ≤ n → n < c' → InsBond h (bv P i j n) (bv P i j (n + 1)) := by
  intro n h1 h2
  refine insBond_bv (qStar_contact h) (by omega) (by omega) ?_ ?_ ?_
  · rcases Nat.lt_or_ge c n with hlt | hge
    · exact Or.inl (hR _ (by omega) (by omega))
    · obtain rfl : n = c := by omega
      exact Or.inr hstart
  · rcases Nat.lt_or_ge (n + 1) c' with hlt | hge
    · exact Or.inl (hR _ (by omega) (by omega))
    · obtain rfl : c' = n + 1 := by omega
      rw [show 4 * n + 4 = 4 * (n + 1) by ring]; exact hend
  · intro σ hσ1 hσ3
    exact hR _ (by omega) (by omega)

theorem Bpt_route (h : IsShield S P i j k) {b c : ℕ} (hb : b < (cutRoute h).length)
    (hrb : (route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le) = bv P i j c)
    (hc : c < P.nodes.length) : (rho h).OnCut (Bpt P i j (4 * c)) := by
  rw [Bpt_vertex hc, ← hrb, ← rW_vertexAt_route h hb]
  exact rcCut_onCut_vertex (qStar_contact h) hb

/-- **A return of the block** at a route vertex `r_{a'} = bv_{c'}` (or at the DEG vertex). -/
theorem ret_false (h : IsShield S P i j k) {b a' c c' : ℕ} (hb : b < (cutRoute h).length)
    (ha' : a' < (route h).length) (hab : a' ≠ b) (ha'c : a' < (cutRoute h).length ∨ b < a')
    (hc1 : j + 1 ≤ c) (hcc : c < c') (hck : c' ≤ k)
    (hrb : (route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le) = bv P i j c)
    (hra : (route h)[a'] = bv P i j c')
    (hR : ∀ t, 4 * c < t → t < 4 * c' → (rho h).StrictRight (Bpt P i j t))
    (hend : (rho h).StrictRight (Bpt P i j (4 * c')) ∨ (rho h).OnCut (Bpt P i j (4 * c'))) :
    False := by
  have hlen := h.lt_len
  have hl := (cutRoute_prefix h).length_le
  have hstart := Bpt_route h hb hrb (by omega)
  have hvR : ∀ n, c < n → n < c' → (rho h).StrictRight (scale4Position (bv P i j n)) :=
    fun n h1 h2 => by rw [← Bpt_vertex (by omega)]; exact hR _ (by omega) (by omega)
  have hz : (rho h).StrictRight (Bpt P i j (4 * c + 1)) := hR _ (by omega) (by omega)
  by_cases hall : ∀ n, c < n → n < c' → bv P i j n ∉ qStar h
  · have hins := insBond_range h hc1 hck hR hstart hend
    have hfr : ∀ n, c < n → n < c' → bv P i j n ∉ qStar h ∧
        (rho h).StrictRight (scale4Position (bv P i j n)) := fun n h1 h2 => ⟨hall n h1 h2, hvR n h1 h2⟩
    rcases Nat.lt_or_ge b a' with hba | hba
    · exact fwd_return_false h hba hb ha' hc1 hcc hck hrb hra hfr hins hz
    · have ha'r : a' < (cutRoute h).length := by
        rcases ha'c with h' | h'
        · exact h'
        · omega
      exact bwd_return_false h (by omega) hb hc1 hcc hck hrb hra hfr hins
        (hR _ (by omega) (by omega))
  · push Not at hall
    obtain ⟨m, hm1, hm2, hmq⟩ := hall
    obtain ⟨hlt, hmt⟩ := fresh_or_deg h (by omega) (by omega) (hvR m hm1 hm2) hmq
    have hfr : ∀ n, c < n → n < m → bv P i j n ∉ qStar h ∧
        (rho h).StrictRight (scale4Position (bv P i j n)) := by
      intro n h1 h2
      refine ⟨fun hq => ?_, hvR n h1 (by omega)⟩
      obtain ⟨hlt', hnt⟩ := fresh_or_deg h (by omega) (by omega) (hvR n h1 (by omega)) hq
      have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) (hnt.trans hmt.symm)
      omega
    have hins := insBond_range h hc1 (c' := m) (by omega)
      (fun t h1 h2 => hR t h1 (by omega)) hstart (Or.inl (hR _ (by omega) (by omega)))
    exact fwd_return_false h hb hb hlt hc1 hm1 (by omega) hrb hmt.symm hfr hins hz

theorem rc_cutPt_T {h : IsShield S P i j k} {W : LatticePath 2} (hW : ContactWalk h W) {v : ℕ}
    (hv : v ≤ 2) : (rcCut hW).cutPt ((rcM W + v : ℕ) : ℤ) = segPt (lastV W) (tstar P k W) v := by
  rw [rcCut_cutPt_nat hW (Nat.add_le_add_left hv _), rcF_T hW (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem rho_cutPt_T (h : IsShield S P i j k) {v : ℕ} (hv : v ≤ 2) :
    (rho h).cutPt ((rcM (rW h) + v : ℕ) : ℤ) = segPt (lastV (rW h)) (tstar P k (rW h)) v :=
  rc_cutPt_T (qStar_contact h) hv

theorem rho_onCut_T (h : IsShield S P i j k) {v : ℕ} (hv : v ≤ 2) :
    (rho h).OnCut (segPt (lastV (rW h)) (tstar P k (rW h)) v) := ⟨_, rho_cutPt_T h hv⟩

theorem rc_point_cases {h : IsShield S P i j k} {W : LatticePath 2} (hW : ContactWalk h W)
    {Z : Point} (hZ : (rcCut hW).OnCut Z) :
    (rcCut hW).OnRay0 Z ∨ (rcCut hW).OnRay1 Z ∨
    (∃ w, 2 ≤ w ∧ w ≤ 3 ∧ Z = segPt (pathPos P i) (pathPos P (i + 1)) w) ∨
    (∃ g, g < W.vertices.length ∧ Z = scale4Position (W.vertexAt g)) ∨
    (∃ g σ, g + 1 < W.vertices.length ∧ 0 < σ ∧ σ < 4 ∧
      Z = segPt (W.vertexAt g) (W.vertexAt (g + 1)) σ) ∨
    (∃ v, 0 < v ∧ v ≤ 2 ∧ Z = segPt (lastV W) (tstar P k W) v) := by
  rcases ((rcCut hW).onCut_iff Z).mp hZ with ⟨u, hu, rfl⟩ | h0 | h1
  · rw [rcCut_m hW] at hu
    rw [rcCut_pt hW hu]
    have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
    have hpos := rc_len_pos hW
    rcases (show u ≤ 1 ∨ (2 ≤ u ∧ u ≤ rcM W) ∨ rcM W < u by omega) with r | r | r
    · right; right; left
      refine ⟨2 + u, by omega, by omega, ?_⟩
      rw [rcF_A hW (by omega), rc_Ppt_entry hW (by omega)]
    · rw [rcF_B hW r.1 r.2]
      rcases rc_W_point hW (u := u - 2) (by omega) with ⟨g, σ, hg, hσ, e⟩ | ⟨h1, e⟩
      · rw [e]
        rcases (show σ = 0 ∨ σ = 4 ∨ (0 < σ ∧ σ < 4) by omega) with rfl | rfl | hσ'
        · right; right; right; left; exact ⟨g, by omega, segPt_zero _ _⟩
        · right; right; right; left; exact ⟨g + 1, by omega, segPt_four _ _⟩
        · right; right; right; right; left; exact ⟨g, σ, by omega, hσ'.1, hσ'.2, rfl⟩
      · rw [e]; right; right; right; left
        exact ⟨0, by omega, by rw [hW.head]⟩
    · rw [rcF_T hW r.le]
      right; right; right; right; right
      exact ⟨u - rcM W, by omega, by omega, rfl⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)

/-- **The points of `ρ`**: the south ray, the north ray, the entry half bond, a vertex of `r̂`,
a relative-interior point of a bond of `r̂`, or a point of the terminal half segment. -/
theorem rho_point_cases (h : IsShield S P i j k) {Z : Point} (hZ : (rho h).OnCut Z) :
    (rho h).OnRay0 Z ∨ (rho h).OnRay1 Z ∨
    (∃ w, 2 ≤ w ∧ w ≤ 3 ∧ Z = segPt (pathPos P i) (pathPos P (i + 1)) w) ∨
    (∃ g, g < (cutRoute h).length ∧ Z = scale4Position ((rW h).vertexAt g)) ∨
    (∃ g σ, g + 1 < (cutRoute h).length ∧ 0 < σ ∧ σ < 4 ∧
      Z = segPt ((rW h).vertexAt g) ((rW h).vertexAt (g + 1)) σ) ∨
    (∃ v, 0 < v ∧ v ≤ 2 ∧ Z = segPt (lastV (rW h)) (tstar P k (rW h)) v) :=
  rc_point_cases (qStar_contact h) hZ

theorem rc_ray1 {h : IsShield S P i j k} {W : LatticePath 2} (hW : ContactWalk h W) {Z : Point}
    (hZ : (rcCut hW).OnRay1 Z) : Z.1 = (glueMid P k).1 ∧ 4 * lastV W 1 < Z.2 := by
  obtain ⟨n, hn, rfl⟩ := hZ
  have hX := rcCut_X1 hW
  have hY := rcCut_y1 hW
  have hd := rcCut_d1_coeff hW
  simp only [TwoEndedCut.ray1Pt]
  refine ⟨hX, ?_⟩
  rw [hY, hd]; omega

/-- A point of the north ray of `ρ` lies on the column of `l^k`, strictly above `r̂_last`. -/
theorem rho_ray1 (h : IsShield S P i j k) {Z : Point} (hZ : (rho h).OnRay1 Z) :
    Z.1 = (glueMid P k).1 ∧ 4 * lastV (rW h) 1 < Z.2 :=
  rc_ray1 (qStar_contact h) hZ

/-- `l^k(0) + P_jP_i` is not on the column of `l^k` (`x(P_iP_j) > 0`). -/
theorem Bpt_shieldBase_x (h : IsShield S P i j k) : (Bpt P i j (4 * k + 2)).1 ≠ (glueMid P k).1 := by
  rw [Bpt_shieldBase h]
  have hv := h.vector_east
  simp only [shieldBase, Prod.fst_add]
  omega

/-- The glue `k` column has abscissa `2 mod 4`. -/
theorem glueMid_k_mod (h : IsShield S P i j k) : (glueMid P k).1 % 4 = 2 := by
  rcases (glueMid_k h).1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega

theorem Bpt_mod (h : IsShield S P i j k) {s : ℕ} (hs : s ≤ 4 * k + 2) :
    Bpt P i j s = segPt (bv P i j (s / 4)) (bv P i j (s / 4 + 1)) (s % 4) := by
  have hlen := h.lt_len
  rw [← Bpt_seg (by omega) (by omega)]; congr 1; omega

/-- **T-special.**  The moved-back curve first meets `ρ` at the end `l^k_z(0)` of the terminal
half segment, coming from its far side: the moved-back bond is `tstar → r̂_last`.  Under DEG this
is a return to `r_{|r̂|} = tstar`; otherwise a return to `r̂_last` whose last bond runs along the
terminal half segment. -/
theorem tspecial_false (h : IsShield S P i j k) {b c s : ℕ} (hb : b < (cutRoute h).length)
    (hc1 : j + 1 ≤ c)
    (hrb : (route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le) = bv P i j c)
    (hcs : 4 * c + 2 ≤ s) (hsk : s ≤ 4 * k + 2)
    (hSR : ∀ t, 4 * c < t → t < s → (rho h).StrictRight (Bpt P i j t)) (hs4 : s % 4 ≠ 0)
    (hZ : Bpt P i j s = segPt (lastV (rW h)) (tstar P k (rW h)) 2)
    (hprev : Bpt P i j (s - 1) = segPt (lastV (rW h)) (tstar P k (rW h)) 3) : False := by
  have hW := qStar_contact h
  have hlen := h.lt_len
  have hl := (cutRoute_prefix h).length_le
  have hadj := adj_tstar hW
  obtain ⟨n, hn⟩ : ∃ n, n = s / 4 := ⟨_, rfl⟩
  have es := Bpt_mod h hsk
  have es1 := Bpt_mod h (s := s - 1) (by omega)
  rw [← hn] at es
  rw [show (s - 1) / 4 = n by omega, show (s - 1) % 4 = s % 4 - 1 by omega] at es1
  have hsym := sym2_of_segPt (bv_adj (P := P) (i := i) (j := j) (n := n) (by omega)) hadj
    (Nat.pos_of_ne_zero hs4) (Nat.mod_lt _ (by norm_num)) (by norm_num : 2 ≤ 4) (es.symm.trans hZ)
  rcases Sym2.eq_iff.mp hsym with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2] at es es1
    have h2 := segPt_index_inj hadj (es.symm.trans hZ)
    have h3 := segPt_index_inj hadj (es1.symm.trans hprev)
    omega
  · rw [e1, e2] at es
    have h2 : s % 4 = 2 := by
      have := es.symm.trans hZ
      rw [segPt_symm (lastV (rW h)) _ (by norm_num : 2 ≤ 4)] at this
      exact segPt_index_inj hadj.symm this
    have hs : s = 4 * n + 2 := by omega
    have hnk : n < k := by
      by_contra hnk
      have hsk' : s = 4 * k + 2 := by omega
      apply Bpt_shieldBase_x h
      rw [← hsk', hZ, segPt_tstar_two hW]
    have hpt : ∀ σ ≤ 4, Bpt P i j (4 * n + σ) =
        segPt (lastV (rW h)) (tstar P k (rW h)) (4 - σ) := by
      intro σ hσ
      rw [Bpt_seg (by omega) hσ, e1, e2, segPt_symm _ _ hσ]
    have hstart := Bpt_route h hb hrb (by omega)
    by_cases hlt : (cutRoute h).length < (route h).length
    · obtain ⟨-, ht⟩ := deg_tail h hlt
      have hnc : c < n := by
        by_contra hnc
        obtain rfl : n = c := by omega
        have e : (route h)[b]'(by omega) = (route h)[(cutRoute h).length] := by
          rw [hrb, ht, e1]
        have := (List.Nodup.getElem_inj_iff (route_nodup h)).mp e
        omega
      exact ret_false h hb hlt (by omega) (Or.inr hb) hc1 hnc hnk.le hrb (by rw [ht, e1])
        (fun t h1 h2 => hSR t h1 (by omega)) (Or.inl (hSR _ (by omega) (by omega)))
    · have heq : (cutRoute h).length = (route h).length := le_antisymm hl (not_lt.mp hlt)
      have hpos : 0 < (cutRoute h).length := rc_len_pos hW
      have hlt1 : (cutRoute h).length - 1 < (cutRoute h).length := Nat.sub_lt hpos Nat.one_pos
      have hlv : lastV (rW h) = (route h)[(cutRoute h).length - 1]'(lt_of_lt_of_le hlt1 hl) :=
        rW_vertexAt_route h hlt1
      have hra : (route h)[(cutRoute h).length - 1]'(by omega) = bv P i j (n + 1) := by
        rw [← hlv, e2]
      have hba : b < (cutRoute h).length - 1 := by
        by_contra hba
        obtain rfl : b = (cutRoute h).length - 1 := by omega
        have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) (hrb.symm.trans hra)
        omega
      have hSRv : ∀ m, c < m → m ≤ n → (rho h).StrictRight (scale4Position (bv P i j m)) := by
        intro m h1 h2
        rw [← Bpt_vertex (by omega)]; exact hSR _ (by omega) (by omega)
      refine fwd_return_false h hba hb (by omega) hc1 (Nat.lt_succ_of_le (by omega)) hnk hrb hra
        (fun m h1 h2 => ⟨fun hq => hlt (fresh_or_deg h (by omega) (by omega)
          (hSRv m h1 (by omega)) hq).1, hSRv m h1 (by omega)⟩) ?_ (hSR _ (by omega) (by omega))
      intro m h1 h2
      rcases Nat.lt_or_ge m n with hmn | hmn
      · exact insBond_range h hc1 (c' := n) hnk.le (fun t t1 t2 => hSR t t1 (by omega)) hstart
          (Or.inl (hSR _ (by omega) (by omega))) m h1 hmn
      obtain rfl : m = n := by omega
      refine insBond_of hW (by omega) hnk (fun σ hσ => ?_) (fun σ hσ => ?_)
      · rcases (show σ = 0 ∨ σ = 1 ∨ 2 ≤ σ by omega) with rfl | rfl | h2
        · rcases Nat.lt_or_ge c m with hcm | hcm
          · exact Or.inl (hSR _ (by omega) (by omega))
          · obtain rfl : m = c := by omega
            exact Or.inr hstart
        · exact Or.inl (hSR _ (by omega) (by omega))
        · right; rw [hpt σ hσ]; exact rho_onCut_T h (by omega)
      · rcases (show σ ≤ 1 ∨ 2 ≤ σ by omega) with h1 | h2
        · rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl
          · exact Or.inr (Or.inl (hSR _ (by omega) (by omega)))
          · exact Or.inl (hSR _ (by omega) (by omega))
        · right; right
          intro E hE
          rw [show 4 * m + σ + 1 = 4 * m + (σ + 1) by ring, hpt σ hσ.le, hpt (σ + 1) hσ] at hE
          refine ⟨((rcM (rW h) + (4 - (σ + 1)) : ℕ) : ℤ), ?_⟩
          have e3 : ((rcM (rW h) + (4 - (σ + 1)) : ℕ) : ℤ) + 1 = ((rcM (rW h) + (4 - σ) : ℕ) : ℤ) := by
            omega
          rw [e3]
          show E.Traverses ((rho h).cutPt _) ((rho h).cutPt _)
          rw [rho_cutPt_T h (by omega), rho_cutPt_T h (by omega)]
          exact (UnitEdge.traverses_comm _ _ _).mp hE

theorem blk_snoc {c c' : ℕ} (hcc : c < c') :
    blk P i j c (c' + 1) = blk P i j c c' ++ [bv P i j c'] := by
  unfold blk
  rw [show c' + 1 - c - 1 = (c' - c - 1) + 1 by omega, List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil]
  congr 3; omega

theorem chainS_pairs {c c' : ℕ} {e : Position 2 × Position 2}
    (he : e ∈ (bv P i j c :: blk P i j c c').zip (bv P i j c :: blk P i j c c').tail) :
    ∃ m, c ≤ m ∧ m + 1 < c' ∧ e = (bv P i j m, bv P i j (m + 1)) := by
  by_cases hcc : c + 1 < c'
  · have eb : blk P i j c c' = blk P i j c (c' - 1) ++ [bv P i j (c' - 1)] := by
      rw [← blk_snoc (by omega)]; congr 1; omega
    rw [eb] at he
    obtain ⟨m, h1, h2, rfl⟩ := chain_pairs (by omega) he
    exact ⟨m, h1, by omega, rfl⟩
  · have e0 : blk P i j c c' = [] := List.eq_nil_of_length_eq_zero (by rw [blk_length]; omega)
    rw [e0] at he
    simp at he

theorem take_succ_eq {α : Type*} {l : List α} {b : ℕ} (hb : b < l.length) :
    l.take (b + 1) = l.take b ++ [l[b]] := by
  rw [List.take_succ, List.getElem?_eq_getElem hb]; rfl

/-- **The north tail.**  The moved-back curve first meets `ρ` on its north ray, above the
terminal height: the moved-back bond crosses the column of `l^k` there, and `q*` followed by the
moved-back block up to that bond is a strictly higher stop. -/
theorem ray1_false (h : IsShield S P i j k) {b c s : ℕ} (hb : b < (cutRoute h).length)
    (hc1 : j + 1 ≤ c)
    (hrb : (route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le) = bv P i j c)
    (hcs : 4 * c + 2 ≤ s) (hsk : s ≤ 4 * k + 2)
    (hSR : ∀ t, 4 * c < t → t < s → (rho h).StrictRight (Bpt P i j t))
    (hZ : (rho h).OnRay1 (Bpt P i j s)) : False := by
  have hW := qStar_contact h
  have hlen := h.lt_len
  have hl := (cutRoute_prefix h).length_le
  obtain ⟨hx, hy⟩ := rho_ray1 h hZ
  have hG := glueMid_k_mod h
  have hTy : (glueMid P k).2 ≤ 4 * lastV (rW h) 1 := hW.term_y
  obtain ⟨n, hn⟩ : ∃ n, n = s / 4 := ⟨_, rfl⟩
  have es := Bpt_mod h hsk
  rw [← hn] at es
  have hadj := bv_adj (P := P) (i := i) (j := j) (n := n) (by omega)
  obtain ⟨d, hd, hcoord, hGd⟩ : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      (∀ w : ℕ, w ≤ 4 → Bpt P i j (4 * n + w) = (4 * bv P i j n 0 + d * w, 4 * bv P i j n 1)) ∧
      (glueMid P k).1 = 4 * bv P i j n 0 + 2 * d := by
    have hx' : (segPt (bv P i j n) (bv P i j (n + 1)) (s % 4)).1 = (glueMid P k).1 := es ▸ hx
    rcases segPt_cases hadj with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ <;>
      rw [e'] at hx' <;> simp only at hx'
    · refine ⟨1, Or.inl rfl, fun w hw => ?_, by omega⟩
      rw [Bpt_seg (by omega) hw, e']; exact pt_eq (by ring) rfl
    · refine ⟨-1, Or.inr rfl, fun w hw => ?_, by omega⟩
      rw [Bpt_seg (by omega) hw, e']; exact pt_eq (by ring) rfl
    · omega
    · omega
  have hs2 : s % 4 = 2 := by
    have := hcoord (s % 4) (by omega)
    rw [show 4 * n + s % 4 = s by omega] at this
    rw [this] at hx
    simp only at hx
    rcases hd with rfl | rfl <;> omega
  have hs : s = 4 * n + 2 := by omega
  have hY : 4 * lastV (rW h) 1 < 4 * bv P i j n 1 := by
    have := hcoord 2 (by norm_num)
    rw [← hs] at this
    rw [this] at hy
    exact hy
  have hnk : n < k := by
    by_contra hnk
    exact Bpt_shieldBase_x h (by rw [show 4 * k + 2 = s by omega]; exact hx)
  have hstart := Bpt_route h hb hrb (by omega)
  have hSRv : ∀ m, c < m → m ≤ n → (rho h).StrictRight (scale4Position (bv P i j m)) := by
    intro m h1 h2
    rw [← Bpt_vertex (by omega)]; exact hSR _ (by omega) (by omega)
  have hend : (rho h).StrictRight (Bpt P i j (4 * n)) ∨ (rho h).OnCut (Bpt P i j (4 * n)) := by
    rcases Nat.lt_or_ge c n with hcn | hcn
    · exact Or.inl (hSR _ (by omega) (by omega))
    · obtain rfl : n = c := by omega
      exact Or.inr hstart
  by_cases hall : ∀ m, c < m → m ≤ n → bv P i j m ∉ qStar h
  swap
  · push Not at hall
    obtain ⟨m, hm1, hm2, hmq⟩ := hall
    obtain ⟨hlt, hmt⟩ := fresh_or_deg h (by omega) (by omega) (hSRv m hm1 hm2) hmq
    exact ret_false h hb hlt (by omega) (Or.inr hb) hc1 hm1 (by omega) hrb hmt.symm
      (fun t h1 h2 => hSR t h1 (by omega)) (Or.inl (hSR _ (by omega) (by omega)))
  have hlast : lastPos (pathPos P i :: ((route h).take (b + 1) ++ blk P i j c (n + 1))) =
      bv P i j n := by
    rcases Nat.lt_or_ge c n with hcn | hcn
    · rw [blk_snoc hcn, show pathPos P i :: ((route h).take (b + 1) ++ (blk P i j c n ++
        [bv P i j n])) = (pathPos P i :: ((route h).take (b + 1) ++ blk P i j c n)) ++
        [bv P i j n] by simp, lastPos_concat]
    · obtain rfl : n = c := by omega
      have e0 : blk P i j n (n + 1) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [blk_length]; omega)
      rw [e0, List.append_nil, take_succ_eq (by omega),
        show pathPos P i :: ((route h).take b ++ [(route h)[b]]) =
          (pathPos P i :: (route h).take b) ++ [(route h)[b]] by simp, lastPos_concat]
      exact hrb
  have hqh : height (qStar h) = lastV (rW h) 1 := by
    have e := lastV_routePath (qStar_admissible h)
    rw [← height_cutRoute h, height_eq_lastPos]
    exact (congrFun e 1).symm
  -- the three micro points of the terminal half segment of the stop
  have hthree : ∀ x : Point, x.2 = 4 * bv P i j n 1 →
      min (4 * bv P i j n 0) (glueMid P k).1 ≤ x.1 → x.1 ≤ max (4 * bv P i j n 0) (glueMid P k).1 →
      x = Bpt P i j (4 * n) ∨ x = Bpt P i j (4 * n + 1) ∨ x = Bpt P i j (4 * n + 2) := by
    intro x hx2 hxa hxb
    rw [show 4 * n = 4 * n + 0 by rfl, hcoord 0 (by norm_num), hcoord 1 (by norm_num),
      hcoord 2 (by norm_num)]
    obtain ⟨x1, x2⟩ := x
    simp only [Prod.mk.injEq] at hx2 hxa hxb ⊢
    rw [hGd] at hxa hxb
    simp only [min_def, max_def] at hxa hxb
    push_cast
    rcases hd with rfl | rfl <;> split_ifs at hxa hxb <;> omega
  have hcl : ∀ x : Point, (x = Bpt P i j (4 * n) ∨ x = Bpt P i j (4 * n + 1) ∨
      x = Bpt P i j (4 * n + 2)) → h.cut.ClosedRight x := by
    rintro x (rfl | rfl | rfl)
    · rcases hend with hp | hp
      · exact Or.inr ((rcCut_nest hW).2.2.2.1 _ hp)
      · exact closedRight_of_rcOnCut hW hp
    · exact Or.inr ((rcCut_nest hW).2.2.2.1 _ (hSR _ (by omega) (by omega)))
    · rw [← hs]
      exact closedRight_of_rcOnCut hW (((rho h).onCut_iff _).mpr (Or.inr (Or.inr hZ)))
  apply stop_false h (a := b) (by omega) (blk P i j c (n + 1)) (blk_nodup (by omega))
  · intro x hx
    obtain ⟨m, h1, h2, rfl⟩ := mem_blk hx
    exact hall m h1 (by omega)
  · intro x hx
    obtain ⟨m, h1, h2, rfl⟩ := mem_blk hx
    exact ⟨graphVertex_bv (by omega) (by omega),
      Or.inr ((rcCut_nest hW).2.2.2.1 _ (hSRv m h1 (by omega)))⟩
  · intro e he
    rw [hrb] at he
    obtain ⟨m, h1, h2, rfl⟩ := chainS_pairs he
    exact insBond_range h hc1 (c' := n) hnk.le (fun t t1 t2 => hSR t t1 (by omega)) hstart hend
      m h1 (by omega)
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hlast]; rcases hd with rfl | rfl <;> omega
    · rw [hlast]; omega
    · rintro x ⟨hx2, hxa, hxb⟩
      rw [hlast] at hx2 hxa hxb
      exact hcl x (hthree x hx2 hxa hxb)
    · rintro x y hxy ⟨hx2, hxa, hxb⟩ ⟨hy2, hya, hyb⟩ E hE
      rw [hlast] at hx2 hxa hxb hy2 hya hyb
      have h1 := (rcCut_nest hW).2.2.2.1 _ (hSR (4 * n + 1) (by omega) (by omega))
      rcases hthree x hx2 hxa hxb with rfl | rfl | rfl
      · rcases hthree y hy2 hya hyb with rfl | rfl | rfl
        · exfalso; unfold UnitStep at hxy; omega
        · exact rightEdge_of_rcStrictRight hW hE (hSR _ (by omega) (by omega))
        · exfalso; unfold UnitStep at hxy
          rw [show 4 * n = 4 * n + 0 by rfl, hcoord 0 (by norm_num), hcoord 2 (by norm_num)] at hxy
          simp only at hxy; push_cast at hxy
          rcases hd with rfl | rfl <;> omega
      · exact rightEdge_of_rcStrictRight' hW hE (hSR _ (by omega) (by omega))
      · rcases hthree y hy2 hya hyb with rfl | rfl | rfl
        · exfalso; unfold UnitStep at hxy
          rw [show 4 * n = 4 * n + 0 by rfl, hcoord 0 (by norm_num), hcoord 2 (by norm_num)] at hxy
          simp only at hxy; push_cast at hxy
          rcases hd with rfl | rfl <;> omega
        · exact rightEdge_of_rcStrictRight hW hE (hSR _ (by omega) (by omega))
        · exfalso; unfold UnitStep at hxy; omega
  · rw [hqh, height_eq_lastPos, hlast]; omega

/-- **An excursion right of `ρ` is impossible.**  If the moved-back curve leaves the route vertex
`r_b = bv_c` (`b < |r̂|`, `j+1 ≤ c ≤ k`) to the strict right of the route cut `ρ`, then `q*` is not
`≻_H`-maximal. -/
theorem excursion_false (h : IsShield S P i j k) {b c : ℕ} (hb : b < (cutRoute h).length)
    (hc1 : j + 1 ≤ c) (hck : c ≤ k)
    (hrb : (route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le) = bv P i j c)
    (h1 : (rho h).StrictRight (Bpt P i j (4 * c + 1))) : False := by
  have hW := qStar_contact h
  have hlen := h.lt_len
  have hl := (cutRoute_prefix h).length_le
  have hstart := Bpt_route h hb hrb (by omega)
  obtain ⟨t, ht1, htn, htc, -, hR⟩ := TwoEndedCut.g1_13 (rho h)
    (fun t => Bpt P i j (4 * c + t)) (4 * k + 2 - 4 * c) (by omega)
    (fun t ht => by
      show UnitStep (Bpt P i j (4 * c + t)) (Bpt P i j (4 * c + (t + 1)))
      rw [show 4 * c + (t + 1) = (4 * c + t) + 1 by ring]; exact Bpt_step (by omega))
    hstart
    (by
      intro e he hc
      obtain ⟨K, hK⟩ := hc
      apply h1.1
      rcases he with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rcases hK with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · exact ⟨K + 1, f2.trans e2.symm⟩
      · exact ⟨K, f1.trans e2.symm⟩
      · exact ⟨K, f1.trans e2.symm⟩
      · exact ⟨K + 1, f2.trans e2.symm⟩)
    h1
    (by
      show ¬(rho h).StrictRight (Bpt P i j (4 * c + (4 * k + 2 - 4 * c)))
      rw [show 4 * c + (4 * k + 2 - 4 * c) = 4 * k + 2 by omega]
      exact not_rcStrictRight_shieldBase h)
  have ht2 : 2 ≤ t := by
    by_contra ht2
    obtain rfl : t = 1 := by omega
    exact h1.1 htc
  obtain ⟨s, hs⟩ : ∃ s, s = 4 * c + t := ⟨_, rfl⟩
  have hZ : (rho h).OnCut (Bpt P i j s) := by rw [hs]; exact htc
  have hSR : ∀ t', 4 * c < t' → t' < s → (rho h).StrictRight (Bpt P i j t') := by
    intro t' a1 a2
    have := hR (t' - 4 * c) (by omega) (by omega)
    rwa [show 4 * c + (t' - 4 * c) = t' by omega] at this
  have hsk : s ≤ 4 * k + 2 := by omega
  have hsP : s ≤ 4 * (P.nodes.length - 1) := by omega
  have hprev := hSR (s - 1) (by omega) (by omega)
  have hlat : s % 4 = 0 → ∃ X : Position 2, Bpt P i j s = scale4Position X := fun h0 =>
    ⟨bv P i j (s / 4), by rw [← Bpt_vertex (by omega)]; congr 1; omega⟩
  rcases rho_point_cases h hZ with h0 | h1' | ⟨w, w1, w2, ew⟩ | ⟨g, hg, eg⟩ |
      ⟨g, σ, hg, σ0, σ4, eg⟩ | ⟨v, v0, v2, ev⟩
  · exact not_rcOnRay0_Bpt h hsP h0
  · exact ray1_false h hb hc1 hrb (by omega) hsk hSR h1'
  · -- the entry half bond: the moved-back bond would be the glue `i` bond
    have hadj := pathPos_adjacent P (a := i) (by have := h.lt_ik; omega)
    by_cases hs4 : s % 4 = 0
    · obtain ⟨X, eX⟩ := hlat hs4
      have := segPt_tile hadj (k := w) (by omega) (c := X 0) (r := X 1) (ew.symm.trans eX)
      omega
    have es := Bpt_mod h hsk
    have hsym := sym2_of_segPt (bv_adj (P := P) (i := i) (j := j) (n := s / 4) (by omega)) hadj
      (Nat.pos_of_ne_zero hs4) (Nat.mod_lt _ (by norm_num)) (by omega : w ≤ 4) (es.symm.trans ew)
    rw [← bv_j h] at hsym
    rcases Sym2.eq_iff.mp hsym with ⟨e1, -⟩ | ⟨-, e2⟩
    · have := bv_inj (by omega) (by omega) e1; omega
    · have := bv_inj (by omega) (by omega) e2; omega
  · -- a vertex of `r̂`: a return
    have h4 := Bpt_lattice h hsP eg
    have eB : Bpt P i j s = scale4Position (bv P i j (s / 4)) := by
      rw [← Bpt_vertex (by omega)]; congr 1; omega
    have hv : bv P i j (s / 4) = (route h)[g]'(by omega) := by
      rw [← rW_vertexAt_route h hg]; exact scale4_inj (eB.symm.trans eg)
    have hgb : g ≠ b := by
      intro hgb; subst hgb
      have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) (hv.trans hrb)
      omega
    exact ret_false h hb (by omega) hgb (Or.inl hg) hc1 (c' := s / 4) (by omega) (by omega) hrb
      hv.symm (fun t' a1 a2 => hSR t' a1 (by omega))
      (Or.inr (by rw [show 4 * (s / 4) = s by omega]; exact hZ))
  · -- a relative-interior point of a bond of `r̂`: the previous point is on `ρ`
    have hadj := (rW h).adjacent_vertexAt hg
    by_cases hs4 : s % 4 = 0
    · obtain ⟨X, eX⟩ := hlat hs4
      have := segPt_tile hadj (k := σ) σ4 (c := X 0) (r := X 1) (eg.symm.trans eX)
      omega
    rcases Bpt_interior h hsP hs4 hadj σ0 σ4 eg with e | e
    · exact hprev.1 (by rw [e]; exact rcCut_onCut_bond hW hg (by omega))
    · exact hprev.1 (by rw [e]; exact rcCut_onCut_bond hW hg (by omega))
  · -- the terminal half segment
    have hadj := adj_tstar hW
    by_cases hs4 : s % 4 = 0
    · obtain ⟨X, eX⟩ := hlat hs4
      have := segPt_tile hadj (k := v) (by omega) (c := X 0) (r := X 1) (ev.symm.trans eX)
      omega
    rcases Bpt_interior h hsP hs4 hadj v0 (by omega) ev with e | e
    · exact hprev.1 (by rw [e]; exact rho_onCut_T h (by omega))
    · by_cases hv1 : v = 1
      · subst hv1; exact hprev.1 (by rw [e]; exact rho_onCut_T h (by omega))
      obtain rfl : v = 2 := by omega
      exact tspecial_false h hb hc1 hrb (by omega) hsk hSR hs4 ev e

end Excursion

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.RouteRegionDeparture
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Delta

variable {law : Model.InteractionLaw (GluePort Label)}

theorem flankLo_shift (E : UnitEdge) (τ : Point) : (E.shift τ).flankLo = E.flankLo + τ := by
  obtain ⟨u, v⟩ := τ
  rcases E with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    simp only [UnitEdge.shift, UnitEdge.flankLo, Prod.mk_add_mk] <;> exact pt_eq (by ring) (by ring)

theorem flankHi_shift (E : UnitEdge) (τ : Point) : (E.shift τ).flankHi = E.flankHi + τ := by
  rcases E with b | b <;> rfl

/-- A unit step runs along exactly one unit edge. -/
theorem traverses_eq {E F : UnitEdge} {p q : Point} (hE : E.Traverses p q) (hF : F.Traverses p q) :
    E = F := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  rcases E with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases F with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
    simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq,
      UnitEdge.horizontal.injEq, UnitEdge.vertical.injEq, reduceCtorEq] at hE hF ⊢ <;> omega

/-- The endpoints of a right step are closed right. -/
theorem rightStep_closedRight (κ : TwoEndedCut) {p q : Point} (hs : κ.RightStep p q) :
    κ.ClosedRight q := by
  obtain ⟨e, he, hr⟩ := hs
  by_cases hq : κ.OnCut q
  · exact Or.inl hq
  rcases hr with hc | ⟨h1, -⟩
  · exact Or.inl (κ.onCut_of_cutEdge he hc).2
  · obtain ⟨f1, -, -⟩ := κ.flank_parity_of_offcut he hq
    unfold TwoEndedCut.RightCell at h1
    exact Or.inr ⟨hq, by rw [← f1]; exact h1⟩

end Delta

section Dlt

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem dlt_cutPt (h : IsShield S P i j k) (t : ℤ) :
    (dlt h).cutPt t = h.cutD.cutPt t + bsh P i j :=
  h.cutD.cutPt_translate (bshPos P i j) t

theorem dlt_m (h : IsShield S P i j k) : (dlt h).m = 4 * (k - j) :=
  (h.cutD.translate_m (bshPos P i j)).trans h.cutD_m

theorem bv_j_succ (h : IsShield S P i j k) : bv P i j (j + 1) = pathPos P (i + 1) :=
  translate_back_eq_iff.mpr h.fwd_succ.symm

theorem Bpt_entry (h : IsShield S P i j k) {v : ℕ} (hv : v ≤ 2) :
    Bpt P i j (4 * j + 2 + v) = Ppt P (4 * i + 2 + v) := by
  have hlen := h.lt_len
  have hjk := h.le_jk
  rw [show 4 * j + 2 + v = 4 * j + (2 + v) by omega, Bpt_seg (by omega) (by omega), bv_j h,
    bv_j_succ h, show 4 * i + 2 + v = 4 * i + (2 + v) by omega,
    Ppt_seg P h.east_i.1 (by omega)]

/-- The core of `δ` is the moved-back curve from glue `i` to `shieldBase`. -/
theorem dlt_cutPt_core (h : IsShield S P i j k) {t : ℕ} (ht : t ≤ 4 * (k - j)) :
    (dlt h).cutPt (t : ℤ) = Bpt P i j (4 * j + 2 + t) := by
  have hij := h.lt_ij
  have hjk := h.le_jk
  rw [dlt_cutPt, h.cutD_cutPt (by omega)]
  have e : (t : ℤ) + 4 * ((j : ℤ) - i) = ((t + 4 * (j - i) : ℕ) : ℤ) := by push_cast; omega
  rw [e, h.cut.cutPt_nat (by rw [h.cut_m]; omega), cut_core_pt h (by omega)]
  unfold Bpt; congr 2; omega

theorem rho_cutPt_entry (h : IsShield S P i j k) {v : ℕ} (hv : v ≤ 2) :
    (rho h).cutPt (v : ℤ) = Bpt P i j (4 * j + 2 + v) := by
  have hW := qStar_contact h
  show (rcCut hW).cutPt _ = _
  rw [rcCut_cutPt_nat hW (by omega), rcF_A hW hv, Bpt_entry h hv]

theorem dlt_core_zero (h : IsShield S P i j k) : (dlt h).core.pt 0 = (rho h).core.pt 0 := by
  have a := (dlt h).cutPt_nat (x := 0) (Nat.zero_le _)
  have b := (rho h).cutPt_nat (x := 0) (Nat.zero_le _)
  have c := dlt_cutPt_core h (t := 0) (Nat.zero_le _)
  have d := rho_cutPt_entry h (v := 0) (Nat.zero_le _)
  exact a.symm.trans (c.trans (d.symm.trans b))

/-- The south ray of `δ` is the south ray `l^i` of `ρ`. -/
theorem dlt_ray0 (h : IsShield S P i j k) {p : Point} (hp : (dlt h).OnRay0 p) :
    (rho h).OnRay0 p := by
  obtain ⟨n, hn, rfl⟩ := hp
  refine ⟨n, hn, ?_⟩
  have hd : (dlt h).d0 = (rho h).d0 := rfl
  unfold TwoEndedCut.ray0Pt TwoEndedCut.X0 TwoEndedCut.y0
  rw [hd, dlt_core_zero h]

/-- The north ray of `δ` is the translated ray `l^k + P_jP_i` above `shieldBase`. -/
theorem dlt_ray1 (h : IsShield S P i j k) {p : Point} (hp : (dlt h).OnRay1 p) :
    ∃ n, 1 ≤ n ∧ p = shieldRayPt P i j k n := by
  have hjk := h.le_jk
  obtain ⟨n, hn, rfl⟩ := hp
  refine ⟨n, hn, ?_⟩
  have em : (dlt h).core.pt (dlt h).m = shieldBase P i j k := by
    rw [← (dlt h).cutPt_nat le_rfl, dlt_m h, dlt_cutPt_core h le_rfl,
      show 4 * j + 2 + 4 * (k - j) = 4 * k + 2 by omega, Bpt_shieldBase h]
  have hd : (dlt h).d1.coefficient = 1 := rfl
  unfold TwoEndedCut.ray1Pt TwoEndedCut.X1 TwoEndedCut.y1 shieldRayPt
  rw [em, hd, one_mul]

/-- A point of `ρ` is not on the north ray of `δ` (Claim 3.4 and nesting). -/
theorem rho_not_dlt_ray1 (h : IsShield S P i j k) {p : Point} (hp : (rho h).OnCut p) :
    ¬(dlt h).OnRay1 p := by
  intro hr
  obtain ⟨n, hn, rfl⟩ := dlt_ray1 h hr
  exact not_closedRight_of_strictLeft h.cut ((h.claim34 n).2.2 hn)
    (closedRight_of_rcOnCut (qStar_contact h) hp)

theorem dlt_transfer_pt (h : IsShield S P i j k) {x : Point}
    (hx : (dlt h).ClosedRight (x + bsh P i j)) : h.cutD.ClosedRight x :=
  ((h.cutD.g1_15_translate (bshPos P i j)).2.2.2.2.2.2.2.2.2 x).mp hx

theorem dlt_transfer_edge (h : IsShield S P i j k) {E : UnitEdge}
    (hE : (dlt h).RightEdge (E.shift (bsh P i j))) : h.cutD.RightEdge E := by
  have g := h.cutD.g1_15_translate (bshPos P i j)
  rcases hE with hc | ⟨h1, h2⟩
  · exact Or.inl ((g.2.2.1 E).mp hc)
  · right
    unfold TwoEndedCut.RightCell at h1 h2 ⊢
    rw [flankLo_shift] at h1
    rw [flankHi_shift] at h2
    have s1 := g.2.2.2.1 E.flankLo
    have s2 := g.2.2.2.1 E.flankHi
    have hv := g.2.2.2.2.2.1
    exact ⟨by rw [← s1, ← hv]; exact h1, by rw [← s2, ← hv]; exact h2⟩

theorem shift_back_pt (A : Position 2) :
    scale4Position (Position.translate (fwdShift P i j) A) + bsh P i j = scale4Position A := by
  unfold bsh
  rw [← scale4_translate, back_fwd]

theorem shift_back_seg (A B : Position 2) (σ : ℕ) :
    segPt (Position.translate (fwdShift P i j) A) (Position.translate (fwdShift P i j) B) σ +
      bsh P i j = segPt A B σ := by
  unfold bsh
  rw [← segPt_translate, back_fwd, back_fwd]

/-- **Assembly.**  If every micro step of the walk `ρ.cutPt 0, …, ρ.cutPt (rcM)` is a right step
of `δ`, then `E[r̂ + P_iP_j]` is in `D`, edge-aware. -/
theorem translatedRouteInD_of_steps (h : IsShield S P i j k)
    (hst : ∀ u < rcM (rW h), (dlt h).RightStep ((rho h).cutPt (u : ℤ)) ((rho h).cutPt ((u + 1 : ℕ) : ℤ))) :
    TranslatedRouteInD h := by
  have hW := qStar_contact h
  have h0 : (dlt h).OnCut ((rho h).cutPt ((0 : ℕ) : ℤ)) :=
    ⟨0, by rw [rho_cutPt_entry h (Nat.zero_le _), ← dlt_cutPt_core h (Nat.zero_le _)]; rfl⟩
  have hpt : ∀ u ≤ rcM (rW h), (dlt h).ClosedRight ((rho h).cutPt (u : ℤ)) := by
    intro u hu
    rcases u with _ | u
    · exact Or.inl h0
    · exact rightStep_closedRight _ (hst u (by omega))
  have hstep : ∀ u < rcM (rW h), ∀ E : UnitEdge,
      E.Traverses ((rho h).cutPt (u : ℤ)) ((rho h).cutPt ((u + 1 : ℕ) : ℤ)) → (dlt h).RightEdge E := by
    intro u hu E hE
    obtain ⟨e0, he0, hr⟩ := hst u hu
    rw [traverses_eq hE he0]; exact hr
  have hM : rcM (rW h) = 2 + 4 * ((cutRoute h).length - 1) := rfl
  have hvx : ∀ g (hg : g < (cutRoute h).length),
      (rho h).cutPt ((2 + 4 * g : ℕ) : ℤ) = scale4Position ((cutRoute h)[g]) := by
    intro g hg
    rw [← rW_vertexAt h hg]; exact rcCut_vertex hW hg
  have hbd : ∀ g σ (hg : g + 1 < (cutRoute h).length), σ ≤ 4 →
      (rho h).cutPt ((2 + 4 * g + σ : ℕ) : ℤ) =
        segPt ((cutRoute h)[g]) ((cutRoute h)[g + 1]) σ := by
    intro g σ hg hσ
    rw [← rW_vertexAt h (by omega), ← rW_vertexAt h hg]; exact rcCut_bond hW hg hσ
  refine ⟨fun x hx => ?_, fun x y hxy E hE => ?_⟩
  · apply dlt_transfer_pt h
    rcases hx with ⟨y, hy, rfl⟩ | ⟨e, he, t, ht, rfl⟩
    · obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hy
      have hg' : g < (cutRoute h).length := by simpa [translatedRoute] using hg
      simp only [translatedRoute, List.getElem_map]
      rw [shift_back_pt, ← hvx g hg']
      exact hpt _ (by omega)
    · obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
      have hm' : m + 1 < (cutRoute h).length := by simpa [translatedRoute] using hm
      simp only [translatedRoute, List.getElem_map]
      rw [shift_back_seg, ← hbd m t hm' ht]
      exact hpt _ (by omega)
  · obtain ⟨e, he, t, ht, rfl, rfl⟩ := hxy
    obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    have hm' : m + 1 < (cutRoute h).length := by simpa [translatedRoute] using hm
    apply dlt_transfer_edge h
    have hE' := (TwoEndedCut.shift_traverses E (bsh P i j) _ _).mpr hE
    simp only [translatedRoute, List.getElem_map] at hE'
    rw [shift_back_seg, shift_back_seg, ← hbd m t hm' ht.le, ← hbd m (t + 1) hm' ht,
      show 2 + 4 * m + (t + 1) = (2 + 4 * m + t) + 1 by ring] at hE'
    exact hstep _ (by omega) _ hE'

end Dlt

section Turns

/-- **S3 corner.**  `δ` enters with heading `h` and leaves with `o`; the outgoing direction `e` of
`ρ` is `δ`-left of `o` and the incoming side `p` of `ρ` is `δ`-right of `o`.  Then `o` is right of
`e` for `ρ` (entered with heading `p.opposite`). -/
theorem order_s3 {h o e p : Direction 2} (h1 : signedOutgoingOrder .positive h e o)
    (h2 : signedOutgoingOrder .positive h o p) : signedOutgoingOrder .positive p.opposite e o := by
  revert h1 h2
  rcases direction_cases h with rfl | rfl | rfl | rfl <;>
    rcases direction_cases o with rfl | rfl | rfl | rfl <;>
    rcases direction_cases e with rfl | rfl | rfl | rfl <;>
    rcases direction_cases p with rfl | rfl | rfl | rfl <;> decide

/-- **S4 corner.**  `δ` enters with heading `h` and leaves with `o`; `ρ` comes from the `δ`-right
side `p` and leaves backwards along `δ` (direction `h.opposite`).  Then `o` is right of that exit
for `ρ`. -/
theorem order_s4 {h o p : Direction 2} (h2 : signedOutgoingOrder .positive h o p) :
    signedOutgoingOrder .positive p.opposite h.opposite o := by
  revert h2
  rcases direction_cases h with rfl | rfl | rfl | rfl <;>
    rcases direction_cases o with rfl | rfl | rfl | rfl <;>
    rcases direction_cases p with rfl | rfl | rfl | rfl <;> decide

theorem order_WWN : signedOutgoingOrder .positive west west north := by decide

theorem order_ENE : signedOutgoingOrder .positive east north east := by decide

theorem not_order_WNW : ¬signedOutgoingOrder .positive west north west := by decide

theorem seg1_x_mod {A Z : Position 2} (hAZ : Adjacent A Z) : (segPt A Z 1).1 % 4 ≠ 2 := by
  rcases segPt_cases hAZ with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;>
    simp only [Nat.cast_one] <;> omega

end Turns

section Nbrs

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem rho_X0 (h : IsShield S P i j k) : (rho h).X0 = 4 * pathPos P i 0 + 2 := by
  show (rcCut (qStar_contact h)).X0 = _
  rw [rcCut_X0, cut_X0 h]

theorem shieldBase_x_mod (h : IsShield S P i j k) : (shieldBase P i j k).1 % 4 = 2 := by
  have := glueMid_k_mod h
  simp only [shieldBase, Prod.fst_add]
  omega

/-- **Micro neighbours on `δ`.**  A first micro point of a bond at `bv c` (`j+1 ≤ c ≤ k`) lies on
`δ` only along the bonds of `δ`. -/
theorem dlt_nbr (h : IsShield S P i j k) {c : ℕ} (hc1 : j + 1 ≤ c) (hck : c ≤ k) {Z : Position 2}
    (hZ : Adjacent (bv P i j c) Z) (hon : (dlt h).OnCut (segPt (bv P i j c) Z 1)) :
    Z = bv P i j (c - 1) ∨ Z = bv P i j (c + 1) := by
  have hlen := h.lt_len
  have hjk := h.le_jk
  rcases ((dlt h).onCut_iff _).mp hon with ⟨u, hu, e⟩ | h0 | h1
  · rw [dlt_m h] at hu
    rw [← (dlt h).cutPt_nat (by rw [dlt_m h]; exact hu), dlt_cutPt_core h hu] at e
    obtain ⟨t, ht⟩ : ∃ t, t = 4 * j + 2 + u := ⟨_, rfl⟩
    rw [← ht] at e
    by_cases h4 : t % 4 = 0
    · rw [show t = 4 * (t / 4) by omega, Bpt_vertex (by omega)] at e
      have := segPt_tile hZ (k := 1) (by norm_num) (c := bv P i j (t / 4) 0)
        (r := bv P i j (t / 4) 1) e.symm
      omega
    · rw [Bpt_mod h (by omega)] at e
      have hs := sym2_of_segPt (bv_adj (P := P) (i := i) (j := j) (n := t / 4) (by omega)) hZ
        (Nat.pos_of_ne_zero h4) (Nat.mod_lt _ (by norm_num)) (by norm_num : 1 ≤ 4) e
      rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have := bv_inj (by omega) (by omega) e1
        right; rw [← e2, this]
      · have := bv_inj (by omega) (by omega) e2
        left; rw [← e1, show c - 1 = t / 4 by omega]
  · obtain ⟨n, -, e⟩ := dlt_ray0 h h0
    have hx := congrArg Prod.fst e
    simp only [TwoEndedCut.ray0Pt, rho_X0 h] at hx
    exact absurd (by rw [← hx]; omega) (seg1_x_mod hZ)
  · obtain ⟨n, -, e⟩ := dlt_ray1 h h1
    have hx := congrArg Prod.fst e
    simp only [shieldRayPt] at hx
    exact absurd (by rw [hx]; exact shieldBase_x_mod h) (seg1_x_mod hZ)

/-- **Micro neighbours on `ρ`.**  A first micro point of a bond at a non-final route vertex `r_g`
lies on `ρ` only along the bonds of `ρ` at `r_g`. -/
theorem rho_nbr (h : IsShield S P i j k) {g : ℕ} (hg : g + 1 < (cutRoute h).length) {Z : Position 2}
    (hZ : Adjacent ((route h)[g]'(by have := (cutRoute_prefix h).length_le; omega)) Z)
    (hon : (rho h).OnCut (segPt ((route h)[g]'(by have := (cutRoute_prefix h).length_le; omega)) Z 1)) :
    Z = rPred h g ∨ Z = (route h)[g + 1]'(by have := (cutRoute_prefix h).length_le; omega) := by
  have hW := qStar_contact h
  have hl := (cutRoute_prefix h).length_le
  have hnd := route_nodup h
  rcases rho_point_cases h hon with h0 | h1 | ⟨w, w1, w2, ew⟩ | ⟨m, hm, em⟩ |
      ⟨m, σ, hm, σ0, σ4, em⟩ | ⟨v, v0, v2, ev⟩
  · obtain ⟨n, -, e⟩ := h0
    have hx := congrArg Prod.fst e
    simp only [TwoEndedCut.ray0Pt, rho_X0 h] at hx
    exact absurd (by rw [← hx]; omega) (seg1_x_mod hZ)
  · have hx := (rho_ray1 h h1).1
    exact absurd (by rw [hx]; exact glueMid_k_mod h) (seg1_x_mod hZ)
  · have hs := sym2_of_segPt (pathPos_adjacent P (a := i) (by have := h.lt_len; have := h.lt_ik; omega))
      hZ (by omega) (by omega) (by norm_num : 1 ≤ 4) ew.symm
    rcases Sym2.eq_iff.mp hs with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact absurd (by rw [e1]; exact List.getElem_mem _) (route_i_not_mem h)
    · left
      obtain ⟨rest, hr⟩ := cutRoute_head h
      have h0 : (route h)[0]'(by omega) = pathPos P (i + 1) := by
        rw [cutRoute_getElem h (by omega)]; simp [hr]
      have := hnd.getElem_inj_iff.mp (e2.symm.trans h0.symm)
      subst this
      simp [rPred, e1]
  · rw [rW_vertexAt_route h hm] at em
    have := segPt_tile hZ (k := 1) (by norm_num) (c := ((route h)[m]'(by omega)) 0)
      (r := ((route h)[m]'(by omega)) 1) em
    omega
  · have hs := sym2_of_segPt ((rW h).adjacent_vertexAt hm) hZ σ0 σ4 (by norm_num : 1 ≤ 4) em.symm
    rw [rW_vertexAt_route h (by omega), rW_vertexAt_route h hm] at hs
    rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := hnd.getElem_inj_iff.mp e1
      subst this
      right; exact e2.symm
    · have := hnd.getElem_inj_iff.mp e2
      left
      have hg0 : g ≠ 0 := by omega
      simp only [rPred, if_neg hg0]
      rw [rW_vertexAt_route h (by omega), ← e1]
      congr 1; omega
  · have hs := sym2_of_segPt (adj_tstar hW) hZ v0 (by omega) (by norm_num : 1 ≤ 4) ev.symm
    have hpos : 0 < (cutRoute h).length := rc_len_pos hW
    have hlt1 : (cutRoute h).length - 1 < (cutRoute h).length := Nat.sub_lt hpos Nat.one_pos
    have hlv : lastV (rW h) = (route h)[(cutRoute h).length - 1]'(lt_of_lt_of_le hlt1 hl) :=
      rW_vertexAt_route h hlt1
    rcases Sym2.eq_iff.mp hs with ⟨e1, -⟩ | ⟨e1, e2⟩
    · have := hnd.getElem_inj_iff.mp (hlv.symm.trans e1)
      omega
    · exfalso
      rw [← e1, ← e2, segPt_symm _ _ (by norm_num : 1 ≤ 4)] at ev
      have := segPt_index_inj (adj_tstar hW) ev
      omega

end Nbrs

section ShieldBase

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- The moved-back glue `k` bond is horizontal: `Bpt (4k+σ) = 4·bv_k + (dσ, 0)`, `d = ±1`. -/
theorem Bpt_k (h : IsShield S P i j k) : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
    ∀ σ ≤ 4, Bpt P i j (4 * k + σ) = (4 * bv P i j k 0 + d * σ, 4 * bv P i j k 1) := by
  have hlen := h.lt_len
  obtain ⟨-, -, hyP⟩ := glueMid_k h
  have hy : bv P i j (k + 1) 1 = bv P i j k 1 := by
    simp only [bv, Position.translate, Pi.add_apply]; rw [hyP]
  rcases segPt_cases (bv_adj (P := P) (i := i) (j := j) (n := k) (by omega)) with
    ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩
  · exact ⟨1, Or.inl rfl, fun σ hσ => by rw [Bpt_seg (by omega) hσ, e']; exact pt_eq (by ring) rfl⟩
  · exact ⟨-1, Or.inr rfl, fun σ hσ => by rw [Bpt_seg (by omega) hσ, e']; exact pt_eq (by ring) rfl⟩
  · omega
  · omega

theorem segPt_offgrid {A B : Position 2} (hAB : Adjacent A B) (σ : ℕ)
    (h1 : (segPt A B σ).1 % 4 = 2) (h2 : (segPt A B σ).2 % 4 = 1) : False := by
  rcases segPt_cases hAB with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] at h1 h2 <;>
    simp only at h1 h2 <;> omega

theorem shieldRayPt_one (h : IsShield S P i j k) :
    shieldRayPt P i j k 1 = shieldBase P i j k + stepVector north := by
  rw [stepVector_north]; unfold shieldRayPt
  exact pt_eq (by simp) (by simp)

/-- The north tail of `δ` starts at `shieldBase`. -/
theorem dlt_north (h : IsShield S P i j k) :
    (dlt h).cutPt (((4 * (k - j) : ℕ) : ℤ) + 1) = shieldBase P i j k + stepVector north := by
  have hjk := h.le_jk
  have em : (dlt h).core.pt (dlt h).m = shieldBase P i j k := by
    rw [← (dlt h).cutPt_nat le_rfl, dlt_m h, dlt_cutPt_core h le_rfl,
      show 4 * j + 2 + 4 * (k - j) = 4 * k + 2 by omega, Bpt_shieldBase h]
  have e := (dlt h).cutPt_ray1' 1
  rw [dlt_m h] at e
  rw [show (((4 * (k - j) : ℕ) : ℤ) + 1) = ((4 * (k - j) : ℕ) : ℤ) + ((1 : ℕ) : ℤ) by simp, e,
    ← shieldRayPt_one h]
  have hd : (dlt h).d1.coefficient = 1 := rfl
  unfold TwoEndedCut.X1 TwoEndedCut.y1 shieldRayPt
  rw [em, hd]; simp

theorem Bpt_k3_not_dlt (h : IsShield S P i j k) : ¬(dlt h).OnCut (Bpt P i j (4 * k + 3)) := by
  have hlen := h.lt_len
  have hjk := h.le_jk
  obtain ⟨d, hd, hB⟩ := Bpt_k h
  intro hon
  rcases ((dlt h).onCut_iff _).mp hon with ⟨u, hu, e⟩ | h0 | h1
  · rw [dlt_m h] at hu
    rw [← (dlt h).cutPt_nat (by rw [dlt_m h]; exact hu), dlt_cutPt_core h hu] at e
    have := Bpt_inj (by omega) (by omega) e
    omega
  · obtain ⟨n, -, e⟩ := dlt_ray0 h h0
    have hx := congrArg Prod.fst e
    simp only [TwoEndedCut.ray0Pt, rho_X0 h] at hx
    rw [hB 3 (by norm_num)] at hx
    simp only at hx
    rcases hd with rfl | rfl <;> omega
  · obtain ⟨n, -, e⟩ := dlt_ray1 h h1
    have hx := congrArg Prod.fst e
    simp only [shieldRayPt] at hx
    rw [← Bpt_shieldBase h, hB 3 (by norm_num), hB 2 (by norm_num)] at hx
    simp only at hx
    rcases hd with rfl | rfl <;> omega

/-- `δ` at `shieldBase`: it arrives along the glue `k` bond and leaves north. -/
theorem dlt_corner_k (h : IsShield S P i j k) (hjk : j < k) :
    (dlt h).IsCutStep (Bpt P i j (4 * k + 1)) (shieldBase P i j k) ∧
      (dlt h).IsCutStep (shieldBase P i j k) (shieldBase P i j k + stepVector north) := by
  have hm : 1 ≤ 4 * (k - j) := by omega
  refine ⟨⟨((4 * (k - j) - 1 : ℕ) : ℤ), ?_, ?_⟩, ⟨((4 * (k - j) : ℕ) : ℤ), ?_, dlt_north h⟩⟩
  · rw [dlt_cutPt_core h (by omega)]; congr 1; omega
  · rw [show ((4 * (k - j) - 1 : ℕ) : ℤ) + 1 = ((4 * (k - j) : ℕ) : ℤ) by omega,
      dlt_cutPt_core h le_rfl, ← Bpt_shieldBase h]; congr 1; omega
  · rw [dlt_cutPt_core h le_rfl, ← Bpt_shieldBase h]; congr 1; omega

/-- The point beyond `shieldBase` on the glue `k` bond is `δ`-right iff glue `k` points east. -/
theorem dlt_Bpt_k3 (h : IsShield S P i j k) (hjk : j < k) {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hB : ∀ σ ≤ 4, Bpt P i j (4 * k + σ) = (4 * bv P i j k 0 + d * σ, 4 * bv P i j k 1)) :
    (d = 1 → (dlt h).StrictRight (Bpt P i j (4 * k + 3))) ∧
      (d = -1 → ¬(dlt h).StrictRight (Bpt P i j (4 * k + 3))) := by
  obtain ⟨c1, c2⟩ := dlt_corner_k h hjk
  have hoff := Bpt_k3_not_dlt h
  have hsb := Bpt_shieldBase h
  rw [hB 2 (by norm_num)] at hsb
  rw [← hsb] at c1 c2
  rw [hB 1 (by norm_num)] at c1
  rw [hB 3 (by norm_num)] at hoff ⊢
  constructor
  · rintro rfl
    have g := (dlt h).g1_17 (h := east) (o := north) (e := east) c1 c2
      (by rw [stepVector_east]; exact pt_eq (by push_cast; ring) (by ring)) rfl
      (by rw [stepVector_east]; exact pt_eq (by push_cast; ring) (by ring)) hoff
    exact g.1.mpr order_ENE
  · rintro rfl hr
    have g := (dlt h).g1_17 (h := west) (o := north) (e := west) c1 c2
      (by rw [stepVector_west]; exact pt_eq (by push_cast; ring) (by ring)) rfl
      (by rw [stepVector_west]; exact pt_eq (by push_cast; ring) (by ring)) hoff
    exact not_order_WNW (g.1.mp hr)

/-- **`ρ` cannot run west through `shieldBase`**: the point above it would be right of `ρ`, hence
in `C`, but it is strictly left of `c` (Claim 3.4). -/
theorem rho_west_false (h : IsShield S P i j k) {K : ℤ} (hK : 1 ≤ K)
    (e0 : (rho h).cutPt (K - 1) = shieldBase P i j k + stepVector east)
    (e1 : (rho h).cutPt K = shieldBase P i j k)
    (e2 : (rho h).cutPt (K + 1) = shieldBase P i j k + stepVector west) : False := by
  have hW := qStar_contact h
  have hsx := shieldBase_x_mod h
  have hsy : (shieldBase P i j k).2 % 4 = 0 := by
    obtain ⟨d, -, hB⟩ := Bpt_k h
    rw [← Bpt_shieldBase h, hB 2 (by norm_num)]; simp only; omega
  have hoff : ¬(rho h).OnCut (shieldBase P i j k + stepVector north) := by
    intro hon
    have qx : (shieldBase P i j k + stepVector north).1 % 4 = 2 := by
      rw [stepVector_north]; simp only [Prod.fst_add]; omega
    have qy : (shieldBase P i j k + stepVector north).2 % 4 = 1 := by
      rw [stepVector_north]; simp only [Prod.snd_add]; omega
    rcases rho_point_cases h hon with h0 | h1 | ⟨w, -, -, ew⟩ | ⟨m, hm, em⟩ |
        ⟨m, σ, hm, -, -, em⟩ | ⟨v, -, -, ev⟩
    · obtain ⟨n, hn, e⟩ := h0
      have a := (rho h).cutPt_ray0' (n + 1)
      have b := (rho h).cutPt_ray0' n
      have hd0 : (rho h).d0.coefficient = -1 := rfl
      rw [hd0] at a b
      unfold TwoEndedCut.ray0Pt at e
      rw [hd0, stepVector_north] at e
      have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      simp only [Prod.fst_add, Prod.snd_add] at ex ey
      have : (rho h).cutPt (-((n + 1 : ℕ) : ℤ)) = (rho h).cutPt K := by
        rw [a, e1]; refine Prod.ext ?_ ?_ <;> simp only <;> push_cast <;> omega
      have := (rho h).cutPt_injective this
      omega
    · have hx := (rho_ray1 h h1).1
      rw [stepVector_north] at hx
      simp only [Prod.fst_add, add_zero] at hx
      exact Bpt_shieldBase_x h (by rw [Bpt_shieldBase h]; exact hx)
    · exact segPt_offgrid (pathPos_adjacent P (a := i) (by have := h.lt_len; have := h.lt_ik; omega))
        w (by rw [← ew]; exact qx) (by rw [← ew]; exact qy)
    · rw [em] at qx; simp only [scale4Position] at qx; omega
    · exact segPt_offgrid ((rW h).adjacent_vertexAt hm) σ (by rw [← em]; exact qx)
        (by rw [← em]; exact qy)
    · exact segPt_offgrid (adj_tstar hW) v (by rw [← ev]; exact qx) (by rw [← ev]; exact qy)
  have g := (rho h).g1_17 (h := west) (o := west) (e := north)
    (q := shieldBase P i j k + stepVector north)
    ⟨K - 1, rfl, by rw [sub_add_cancel]⟩ ⟨K, rfl, rfl⟩
    (by rw [e0, e1, add_assoc, stepVector_east, stepVector_west]
        refine Prod.ext ?_ ?_ <;> simp)
    (by rw [e1, e2]) (by rw [e1]) hoff
  have hr := g.1.mpr order_WWN
  have hc := (rcCut_nest hW).2.2.2.1 _ hr
  rw [← shieldRayPt_one h] at hc
  exact not_closedRight_of_strictLeft h.cut ((h.claim34 1).2.2 le_rfl) (Or.inr hc)

end ShieldBase

section Corner

theorem cutPt_dir (κ : TwoEndedCut) (K : ℤ) :
    ∃ d : Direction 2, κ.cutPt K = κ.cutPt (K - 1) + stepVector d := by
  have := κ.cutPt_unitStep (K - 1)
  rw [sub_add_cancel] at this
  exact exists_dir this

/-- **G1.17 at a common cut point.**  `κ` and `σ` pass through `X = κ(U) = σ(S)`.  If `σ` leaves
to the strict left of `κ` and either arrives along `κ` (S1/S2) or from the strict right of `κ`
(S3), or if `σ` leaves backwards along `κ` arriving from its strict right (S4), then the next
point `κ(U+1)` of `κ`, when off `σ`, is strictly right of `σ`. -/
theorem corner_right (κ σ : TwoEndedCut) {U S : ℤ} (hX : κ.cutPt U = σ.cutPt S)
    (hoff : ¬σ.OnCut (κ.cutPt (U + 1)))
    (hcase : (κ.StrictLeft (σ.cutPt (S + 1)) ∧
        (σ.cutPt (S - 1) = κ.cutPt (U - 1) ∨ κ.StrictRight (σ.cutPt (S - 1)))) ∨
      (σ.cutPt (S + 1) = κ.cutPt (U - 1) ∧ κ.StrictRight (σ.cutPt (S - 1)))) :
    σ.StrictRight (κ.cutPt (U + 1)) := by
  obtain ⟨hk, ek⟩ := cutPt_dir κ U
  obtain ⟨ok, fk⟩ := cutPt_dir κ (U + 1)
  obtain ⟨hs, es⟩ := cutPt_dir σ S
  obtain ⟨os, fs⟩ := cutPt_dir σ (S + 1)
  rw [add_sub_cancel_right] at fk fs
  have hq : κ.cutPt (U + 1) = σ.cutPt S + stepVector ok := by rw [fk, hX]
  have gs := σ.g1_17 (h := hs) (o := os) (e := ok) ⟨S - 1, rfl, by rw [sub_add_cancel]⟩
    ⟨S, rfl, rfl⟩ es fs hq hoff
  apply gs.1.mpr
  have prevS : σ.cutPt (S - 1) = σ.cutPt S + stepVector hs.opposite := by
    rw [stepVector_opposite, es, add_neg_cancel_right]
  have prevK : κ.cutPt (U - 1) = κ.cutPt U + stepVector hk.opposite := by
    rw [stepVector_opposite, ek, add_neg_cancel_right]
  rcases hcase with ⟨hL, hin⟩ | ⟨hback, hR⟩
  · have hq' : σ.cutPt (S + 1) = κ.cutPt U + stepVector os := by rw [fs, hX]
    have gk := κ.g1_17 (h := hk) (o := ok) (e := os) ⟨U - 1, rfl, by rw [sub_add_cancel]⟩
      ⟨U, rfl, rfl⟩ ek fk hq' hL.1
    have o1 := gk.2.mp hL
    rcases hin with he | hR
    · have : stepVector hs = stepVector hk := by
        have a1 := es; have a2 := ek
        rw [he, ← hX] at a1
        exact add_left_cancel (a1.symm.trans a2)
      rw [stepVector_injective this]; exact o1
    · have hp : σ.cutPt (S - 1) = κ.cutPt U + stepVector hs.opposite := by rw [prevS, hX]
      have gk' := κ.g1_17 (h := hk) (o := ok) (e := hs.opposite) ⟨U - 1, rfl, by rw [sub_add_cancel]⟩
        ⟨U, rfl, rfl⟩ ek fk hp hR.1
      have o2 := gk'.1.mp hR
      have := order_s3 o1 o2
      rwa [Direction.opposite_opposite] at this
  · have hos : os = hk.opposite := by
      apply stepVector_injective
      have a1 : κ.cutPt U + stepVector os = κ.cutPt U + stepVector hk.opposite := by
        rw [← prevK, ← hback, fs, hX]
      exact add_left_cancel a1
    have hp : σ.cutPt (S - 1) = κ.cutPt U + stepVector hs.opposite := by rw [prevS, hX]
    have gk' := κ.g1_17 (h := hk) (o := ok) (e := hs.opposite) ⟨U - 1, rfl, by rw [sub_add_cancel]⟩
      ⟨U, rfl, rfl⟩ ek fk hp hR.1
    have := order_s4 (gk'.1.mp hR)
    rw [Direction.opposite_opposite] at this
    rw [hos]; exact this

end Corner

section Reverse

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem rl (h : IsShield S P i j k) : (cutRoute h).length ≤ (route h).length :=
  (cutRoute_prefix h).length_le

theorem rho_bond (h : IsShield S P i j k) {g σ : ℕ} (hg : g + 1 < (cutRoute h).length) (hσ : σ ≤ 4) :
    (rho h).cutPt ((2 + 4 * g + σ : ℕ) : ℤ) =
      segPt ((route h)[g]'(by have := rl h; omega)) ((route h)[g + 1]'(by have := rl h; omega)) σ := by
  have := rcCut_bond (qStar_contact h) hg hσ
  rwa [rW_vertexAt_route h (by omega), rW_vertexAt_route h hg] at this

theorem route_zero (h : IsShield S P i j k) (h0 : 0 < (cutRoute h).length) :
    (route h)[0]'(by have := rl h; omega) = bv P i j (j + 1) := by
  obtain ⟨rest, hr⟩ := cutRoute_head h
  rw [cutRoute_getElem h h0, bv_j_succ h]; simp [hr]

theorem dlt_cutPt_vertex (h : IsShield S P i j k) {a : ℕ} (ha1 : j + 1 ≤ a) (hak : a ≤ k) :
    (dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ)) = scale4Position (bv P i j a) ∧
    (dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ) + 1) = segPt (bv P i j a) (bv P i j (a + 1)) 1 ∧
    (dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ) - 1) = segPt (bv P i j a) (bv P i j (a - 1)) 1 := by
  have hlen := h.lt_len
  refine ⟨?_, ?_, ?_⟩
  · rw [dlt_cutPt_core h (by omega), show 4 * j + 2 + (4 * a - 4 * j - 2) = 4 * a by omega,
      Bpt_vertex (by omega)]
  · rw [show ((4 * a - 4 * j - 2 : ℕ) : ℤ) + 1 = ((4 * a - 4 * j - 1 : ℕ) : ℤ) by omega,
      dlt_cutPt_core h (by omega), show 4 * j + 2 + (4 * a - 4 * j - 1) = 4 * a + 1 by omega,
      Bpt_seg (by omega) (by norm_num)]
  · rw [show ((4 * a - 4 * j - 2 : ℕ) : ℤ) - 1 = ((4 * a - 4 * j - 3 : ℕ) : ℤ) by omega,
      dlt_cutPt_core h (by omega), show 4 * j + 2 + (4 * a - 4 * j - 3) = 4 * (a - 1) + 3 by omega,
      Bpt_seg (by omega) (by norm_num), show a - 1 + 1 = a by omega,
      segPt_symm _ _ (by norm_num : 3 ≤ 4)]

/-- **A reversed moved-back glue `k` bond** `bv_{k+1} → bv_k` on the route is impossible: for an
east glue `ρ` runs west through `shieldBase` (Claim 3.4); for a west glue its first micro point
is strictly left of `δ` before the first departure. -/
theorem rb_false (h : IsShield S P i j k) (hjk : j < k) {m : ℕ} (hm : m + 1 < (cutRoute h).length)
    (e1 : (route h)[m]'(by have := rl h; omega) = bv P i j (k + 1))
    (e2 : (route h)[m + 1]'(by have := rl h; omega) = bv P i j k)
    (hcl : (dlt h).ClosedRight ((rho h).cutPt ((2 + 4 * m + 1 : ℕ) : ℤ))) : False := by
  have hlen := h.lt_len
  obtain ⟨d, hd, hB⟩ := Bpt_k h
  have hpt : ∀ σ τ, σ ≤ 4 → σ + τ = 4 →
      (rho h).cutPt ((2 + 4 * m + σ : ℕ) : ℤ) = Bpt P i j (4 * k + τ) := by
    intro σ τ hσ hστ
    rw [rho_bond h hm hσ, e1, e2, segPt_symm _ _ hσ, show 4 - σ = τ by omega,
      Bpt_seg (by omega) (by omega)]
  rcases hd with rfl | rfl
  · apply rho_west_false h (K := ((2 + 4 * m + 2 : ℕ) : ℤ)) (by omega)
    · rw [show ((2 + 4 * m + 2 : ℕ) : ℤ) - 1 = ((2 + 4 * m + 1 : ℕ) : ℤ) by omega,
        hpt 1 3 (by norm_num) rfl, ← Bpt_shieldBase h, hB 3 (by norm_num), hB 2 (by norm_num),
        stepVector_east]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
    · rw [hpt 2 2 (by norm_num) rfl, Bpt_shieldBase h]
    · rw [show ((2 + 4 * m + 2 : ℕ) : ℤ) + 1 = ((2 + 4 * m + 3 : ℕ) : ℤ) by omega,
        hpt 3 1 (by norm_num) rfl, ← Bpt_shieldBase h, hB 1 (by norm_num), hB 2 (by norm_num),
        stepVector_west]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  · rw [hpt 1 3 (by norm_num) rfl] at hcl
    rcases hcl with hc | hr
    · exact Bpt_k3_not_dlt h hc
    · exact (dlt_Bpt_k3 h hjk (Or.inr rfl) hB).2 rfl hr

/-- **S4, tracked backwards.**  If the route arrives at `r_{b+1} = bv_c` and then follows the
moved-back curve backwards to `bv_{c−1}`, then — following it back while it stays on the moved-back
curve — some earlier route vertex leaves the moved-back curve, and there `δ`'s next micro point
is strictly right of `ρ`: an excursion.  Reaching `r_0 = bv_{j+1}` or `bv_{k+1}` is impossible. -/
theorem s4_false (h : IsShield S P i j k) (hjk : j < k) : ∀ b c : ℕ,
    (hb : b + 1 < (cutRoute h).length) →
    (route h)[b]'(by have := rl h; omega) = bv P i j c →
    (route h)[b + 1]'(by have := rl h; omega) = bv P i j (c - 1) → j + 2 ≤ c → c ≤ k →
    (∀ u ≤ 2 + 4 * b, (dlt h).ClosedRight ((rho h).cutPt (u : ℤ))) → False := by
  have hlen := h.lt_len
  have hnd := route_nodup h
  intro b
  induction b with
  | zero =>
    intro c hb e0 _ hc _ _
    have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) ((route_zero h (by omega)).symm.trans e0)
    omega
  | succ b ih =>
    intro c hb e0 e1 hc1 hck hcl
    by_cases hp : (route h)[b]'(by have := rl h; omega) = bv P i j (c + 1)
    · rcases Nat.lt_or_ge c k with hlt | hge
      · exact ih (c + 1) (by omega) hp (by rw [show c + 1 - 1 = c by omega]; exact e0) (by omega) hlt
          (fun u hu => hcl u (by omega))
      · obtain rfl : c = k := by omega
        exact rb_false h hjk (m := b) (by omega) hp e0 (hcl _ (by omega))
    by_cases hq : (route h)[b]'(by have := rl h; omega) = bv P i j (c - 1)
    · have := hnd.getElem_inj_iff.mp (hq.trans e1.symm)
      omega
    obtain ⟨hX, hDn, hDp⟩ := dlt_cutPt_vertex h (a := c) (by omega) hck
    have hadjp : Adjacent (bv P i j c) ((route h)[b]'(by have := rl h; omega)) := by
      rw [← e0]; exact (route_adj h (g := b) (by have := rl h; omega)).symm
    have hnext : (rho h).cutPt (((2 + 4 * (b + 1) + 0 : ℕ) : ℤ) + 1) =
        (dlt h).cutPt (((4 * c - 4 * j - 2 : ℕ) : ℤ) - 1) := by
      rw [hDp, show ((2 + 4 * (b + 1) + 0 : ℕ) : ℤ) + 1 = ((2 + 4 * (b + 1) + 1 : ℕ) : ℤ) by omega,
        rho_bond h hb (by norm_num), e0, e1]
    have hRp : (dlt h).StrictRight ((rho h).cutPt (((2 + 4 * (b + 1) + 0 : ℕ) : ℤ) - 1)) := by
      rw [show ((2 + 4 * (b + 1) + 0 : ℕ) : ℤ) - 1 = ((2 + 4 * b + 3 : ℕ) : ℤ) by omega]
      have hc := hcl (2 + 4 * b + 3) (by omega)
      rw [rho_bond h (g := b) (by omega) (by norm_num), e0, segPt_symm _ _ (by norm_num : 3 ≤ 4)]
        at hc ⊢
      rcases hc with hon | hr
      · exfalso
        rcases dlt_nbr h (c := c) (by omega) hck hadjp hon with h1 | h1
        · exact hq h1
        · exact hp h1
      · exact hr
    have hoff : ¬(rho h).OnCut ((dlt h).cutPt (((4 * c - 4 * j - 2 : ℕ) : ℤ) + 1)) := by
      rw [hDn]
      intro hon
      rw [← e0] at hon
      have hadj : Adjacent ((route h)[b + 1]'(by have := rl h; omega)) (bv P i j (c + 1)) := by
        rw [e0]; exact bv_adj (by omega)
      rcases rho_nbr h (g := b + 1) hb hadj hon with h1 | h1
      · apply hp
        rw [h1]; simp only [rPred, show b + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
        exact (rW_vertexAt_route h (g := b) (by omega)).symm
      · have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) (h1.trans e1)
        omega
    have hR := corner_right (dlt h) (rho h) (U := ((4 * c - 4 * j - 2 : ℕ) : ℤ))
      (S := ((2 + 4 * (b + 1) + 0 : ℕ) : ℤ))
      (by rw [hX, rho_bond h hb (by norm_num), segPt_zero, e0]) hoff (Or.inr ⟨hnext, hRp⟩)
    rw [hDn] at hR
    exact excursion_false h (b := b + 1) (c := c) (by omega) (by omega) hck e0
      (by rw [Bpt_seg (by omega) (by norm_num)]; exact hR)

end Reverse

section Departure

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **First departure at a route vertex** `r_g = bv_a` (S1–S4). -/
theorem lattice_false (h : IsShield S P i j k) (hjk : j < k) {g a : ℕ}
    (hg : g + 1 < (cutRoute h).length)
    (hga : (route h)[g]'(by have := rl h; omega) = bv P i j a) (ha1 : j + 1 ≤ a) (hak : a ≤ k)
    (hnotcut : ∀ K : ℤ, (rho h).cutPt ((2 + 4 * g : ℕ) : ℤ) = (dlt h).cutPt K →
      ((rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) + 1) = (dlt h).cutPt (K + 1) ∨
        (rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) + 1) = (dlt h).cutPt (K - 1)) → False)
    (hcl : ∀ u ≤ 2 + 4 * g, (dlt h).ClosedRight ((rho h).cutPt (u : ℤ)))
    (hend : ¬(dlt h).OnCut ((rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) + 1)) →
      (dlt h).StrictLeft ((rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) + 1))) : False := by
  have hlen := h.lt_len
  have hl := rl h
  obtain ⟨hX, hDn, hDp⟩ := dlt_cutPt_vertex h ha1 hak
  have hS : (rho h).cutPt ((2 + 4 * g : ℕ) : ℤ) = scale4Position (bv P i j a) := by
    have := rho_bond h hg (σ := 0) (by norm_num)
    rw [Nat.add_zero] at this
    rw [this, segPt_zero, hga]
  have hRn : (rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) + 1) =
      segPt (bv P i j a) ((route h)[g + 1]'(by omega)) 1 := by
    rw [show ((2 + 4 * g : ℕ) : ℤ) + 1 = ((2 + 4 * g + 1 : ℕ) : ℤ) by push_cast; ring,
      rho_bond h hg (by norm_num), hga]
  have hXS := hX.trans hS.symm
  have hadjn : Adjacent (bv P i j a) ((route h)[g + 1]'(by omega)) := by
    rw [← hga]; exact route_adj h (by omega)
  have hnn1 : (route h)[g + 1]'(by omega) ≠ bv P i j (a + 1) := fun e =>
    hnotcut _ hXS.symm (Or.inl (by rw [hRn, hDn, e]))
  have hnn2 : (route h)[g + 1]'(by omega) ≠ bv P i j (a - 1) := fun e =>
    hnotcut _ hXS.symm (Or.inr (by rw [hRn, hDp, e]))
  have hL := hend (by
    rw [hRn]; intro hon
    rcases dlt_nbr h ha1 hak hadjn hon with e | e
    · exact hnn2 e
    · exact hnn1 e)
  have hadjd : Adjacent ((route h)[g]'(by omega)) (bv P i j (a + 1)) := by
    rw [hga]; exact bv_adj (by omega)
  have finish : rPred h g ≠ bv P i j (a + 1) →
      ((rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) - 1) =
          (dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ) - 1) ∨
        (dlt h).StrictRight ((rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) - 1))) → False := by
    intro hpn hin
    have hoff : ¬(rho h).OnCut ((dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ) + 1)) := by
      rw [hDn, ← hga]; intro hon
      rcases rho_nbr h hg hadjd hon with e | e
      · exact hpn e.symm
      · exact hnn1 e.symm
    have hR := corner_right (dlt h) (rho h) hXS hoff (Or.inl ⟨hL, hin⟩)
    rw [hDn] at hR
    exact excursion_false h (b := g) (c := a) (by omega) ha1 hak hga
      (by rw [Bpt_seg (by omega) (by norm_num)]; exact hR)
  rcases g with _ | g
  · have ha : a = j + 1 := by
      have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega)
        ((route_zero h (by omega)).symm.trans hga)
      omega
    apply finish
    · simp only [rPred, if_true]
      rw [← bv_j h]; intro e
      have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) e
      omega
    · left
      rw [show ((2 + 4 * 0 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by norm_num,
        show ((4 * a - 4 * j - 2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by omega,
        rho_cutPt_entry h (by norm_num), dlt_cutPt_core h (by omega)]
  · have hpred : rPred h (g + 1) = (route h)[g]'(by omega) := by
      simp only [rPred, show g + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
      exact rW_vertexAt_route h (by omega)
    have hRp : (rho h).cutPt (((2 + 4 * (g + 1) : ℕ) : ℤ) - 1) =
        segPt (bv P i j a) ((route h)[g]'(by omega)) 1 := by
      rw [show ((2 + 4 * (g + 1) : ℕ) : ℤ) - 1 = ((2 + 4 * g + 3 : ℕ) : ℤ) by omega,
        rho_bond h (g := g) (by omega) (by norm_num), hga, segPt_symm _ _ (by norm_num : 3 ≤ 4)]
    by_cases p1 : (route h)[g]'(by omega) = bv P i j (a + 1)
    · rcases Nat.lt_or_ge a k with hlt | hge
      · exact s4_false h hjk g (a + 1) (by omega) p1 (by rw [show a + 1 - 1 = a by omega]; exact hga)
          (by omega) (by omega) (fun u hu => hcl u (by omega))
      · obtain rfl : a = k := by omega
        exact rb_false h hjk (m := g) (by omega) p1 hga (hcl _ (by omega))
    apply finish (by rw [hpred]; exact p1)
    by_cases p2 : (route h)[g]'(by omega) = bv P i j (a - 1)
    · left; rw [hRp, hDp, p2]
    · right
      have hc := hcl (2 + 4 * g + 3) (by omega)
      rw [show ((2 + 4 * g + 3 : ℕ) : ℤ) = ((2 + 4 * (g + 1) : ℕ) : ℤ) - 1 by omega, hRp] at hc
      rw [hRp]
      rcases hc with hon | hr
      · exfalso
        have hadjp : Adjacent (bv P i j a) ((route h)[g]'(by omega)) := by
          rw [← hga]; exact (route_adj h (g := g) (by omega)).symm
        rcases dlt_nbr h ha1 hak hadjp hon with e | e
        · exact p2 e
        · exact p1 e
      · exact hr

/-- **First departure inside a bond**: only possible as a straight continuation through
`shieldBase`, which is excluded at both glue orientations. -/
theorem nonlattice_false (h : IsShield S P i j k) (hjk : j < k) {g σ u : ℕ}
    (hg : g + 1 < (cutRoute h).length) (hσ0 : 0 < σ) (hσ4 : σ < 4) (hu2 : 2 ≤ u)
    (hu : u ≤ 4 * (k - j))
    (he : (rho h).cutPt ((2 + 4 * g + σ : ℕ) : ℤ) = (dlt h).cutPt (u : ℤ))
    (hnotcut : ∀ K : ℤ, (rho h).cutPt ((2 + 4 * g + σ : ℕ) : ℤ) = (dlt h).cutPt K →
      ((rho h).cutPt (((2 + 4 * g + σ : ℕ) : ℤ) + 1) = (dlt h).cutPt (K + 1) ∨
        (rho h).cutPt (((2 + 4 * g + σ : ℕ) : ℤ) + 1) = (dlt h).cutPt (K - 1)) → False)
    (hend : ¬(dlt h).OnCut ((rho h).cutPt (((2 + 4 * g + σ : ℕ) : ℤ) + 1)) →
      (dlt h).StrictLeft ((rho h).cutPt (((2 + 4 * g + σ : ℕ) : ℤ) + 1))) : False := by
  have hlen := h.lt_len
  have hl := rl h
  obtain ⟨t, ht⟩ : ∃ t, t = 4 * j + 2 + u := ⟨_, rfl⟩
  have hB : (dlt h).cutPt (u : ℤ) = Bpt P i j t := by rw [dlt_cutPt_core h hu, ht]
  have hβ := rho_bond h hg hσ4.le
  have hβ1 : (rho h).cutPt (((2 + 4 * g + σ : ℕ) : ℤ) + 1) =
      segPt ((route h)[g]'(by omega)) ((route h)[g + 1]'(by omega)) (σ + 1) := by
    rw [show ((2 + 4 * g + σ : ℕ) : ℤ) + 1 = ((2 + 4 * g + (σ + 1) : ℕ) : ℤ) by push_cast; ring,
      rho_bond h hg (by omega)]
  have hadj := route_adj h (g := g) (by omega)
  have e1 := hβ.symm.trans (he.trans hB)
  by_cases h4 : t % 4 = 0
  · rw [show t = 4 * (t / 4) by omega, Bpt_vertex (by omega)] at e1
    have := segPt_tile hadj hσ4 (c := bv P i j (t / 4) 0) (r := bv P i j (t / 4) 1) e1
    omega
  rw [Bpt_mod h (by omega)] at e1
  obtain ⟨n, hn⟩ : ∃ n, n = t / 4 := ⟨_, rfl⟩
  rw [← hn] at e1
  have hs := sym2_of_segPt (bv_adj (P := P) (i := i) (j := j) (n := n) (by omega)) hadj
    (Nat.pos_of_ne_zero h4) (Nat.mod_lt _ (by norm_num)) hσ4.le e1.symm
  rcases Sym2.eq_iff.mp hs with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · rw [← f1, ← f2] at e1 hβ1
    have hσt := segPt_index_inj (bv_adj (by omega)) e1
    by_cases ht2 : t + 1 ≤ 4 * k + 2
    · apply hnotcut u he (Or.inl ?_)
      rw [hβ1, show (u : ℤ) + 1 = ((u + 1 : ℕ) : ℤ) by push_cast; ring,
        dlt_cutPt_core h (by omega), show 4 * j + 2 + (u + 1) = 4 * n + (σ + 1) by omega,
        Bpt_seg (by omega) (by omega)]
    · obtain rfl : n = k := by omega
      obtain rfl : σ = 2 := by omega
      obtain ⟨d, hd, hBk⟩ := Bpt_k h
      rcases hd with rfl | rfl
      · have e3 : (rho h).cutPt (((2 + 4 * g + 2 : ℕ) : ℤ) + 1) = Bpt P i j (4 * n + 3) := by
          rw [hβ1, Bpt_seg (by omega) (by norm_num)]
        have hL := hend (by rw [e3]; exact Bpt_k3_not_dlt h)
        rw [e3] at hL
        exact not_closedRight_of_strictLeft _ hL
          (Or.inr ((dlt_Bpt_k3 h hjk (Or.inl rfl) hBk).1 rfl))
      · apply rho_west_false h (K := ((2 + 4 * g + 2 : ℕ) : ℤ)) (by omega)
        · rw [show ((2 + 4 * g + 2 : ℕ) : ℤ) - 1 = ((2 + 4 * g + 1 : ℕ) : ℤ) by omega,
            rho_bond h hg (by norm_num), ← f1, ← f2, ← Bpt_seg (by omega) (by norm_num),
            ← Bpt_shieldBase h, hBk 1 (by norm_num), hBk 2 (by norm_num), stepVector_east]
          refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
        · rw [hβ, ← f1, ← f2, ← Bpt_seg (by omega) (by norm_num), Bpt_shieldBase h]
        · rw [hβ1, ← Bpt_seg (by omega) (by norm_num), ← Bpt_shieldBase h, hBk 3 (by norm_num),
            hBk 2 (by norm_num), stepVector_west]
          refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  · rw [← f1, ← f2] at e1 hβ1
    rw [segPt_symm _ _ hσ4.le] at e1
    have hσt := segPt_index_inj (bv_adj (by omega)) e1
    apply hnotcut u he (Or.inr ?_)
    rw [hβ1, segPt_symm _ _ (by omega : σ + 1 ≤ 4), show (u : ℤ) - 1 = ((u - 1 : ℕ) : ℤ) by omega,
      dlt_cutPt_core h (by omega), show 4 * j + 2 + (u - 1) = 4 * n + (4 - (σ + 1)) by omega,
      Bpt_seg (by omega) (by omega)]

/-- **Row 33 — Claim 3.13** (mrw. 1330–1654): `E[r̂ + P_iP_j]` is in `D`, edge-aware, for a
shield with `j < k`. -/
theorem translatedRouteInD (h : IsShield S P i j k) (hjk : j < k) : TranslatedRouteInD h := by
  apply translatedRouteInD_of_steps h
  by_contra hne
  push Not at hne
  have hW := qStar_contact h
  have hlen := h.lt_len
  have hl := rl h
  have hM : rcM (rW h) = 2 + 4 * ((cutRoute h).length - 1) := rfl
  have hpos : 0 < (cutRoute h).length := rc_len_pos hW
  have h0 : (dlt h).OnCut ((rho h).cutPt ((0 : ℕ) : ℤ)) :=
    ⟨0, by rw [rho_cutPt_entry h (Nat.zero_le _), ← dlt_cutPt_core h (Nat.zero_le _)]; rfl⟩
  obtain ⟨s, hsn, -, -, hon, hprops, hcl, hend⟩ := (dlt h).g1_16'
    (fun u : ℕ => (rho h).cutPt (u : ℤ)) (rcM (rW h))
    (fun u _ => by have := (rho h).cutPt_unitStep (u : ℤ); push_cast; exact this) h0 hne
  try push_cast at hprops hend
  have hnotcut : ∀ K : ℤ, (rho h).cutPt (s : ℤ) = (dlt h).cutPt K →
      ((rho h).cutPt ((s : ℤ) + 1) = (dlt h).cutPt (K + 1) ∨
        (rho h).cutPt ((s : ℤ) + 1) = (dlt h).cutPt (K - 1)) → False := by
    intro K e1 e2
    obtain ⟨E, hE⟩ := UnitEdge.exists_traverses ((rho h).cutPt_unitStep (s : ℤ))
    apply (hprops E hE).1
    rcases e2 with e2 | e2
    · exact ⟨K, by rw [← e1, ← e2]; exact hE⟩
    · exact ⟨K - 1, by rw [sub_add_cancel, ← e1, ← e2]; exact (UnitEdge.traverses_comm _ _ _).mp hE⟩
  have hs2 : 2 ≤ s := by
    by_contra hs2
    apply hnotcut s (by rw [rho_cutPt_entry h (by omega), ← dlt_cutPt_core h (by omega)]) (Or.inl ?_)
    rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) by push_cast; ring, rho_cutPt_entry h (by omega),
      dlt_cutPt_core h (by omega)]
  rcases ((dlt h).onCut_iff _).mp hon with ⟨u, hu, eu⟩ | hr0 | hr1
  · have hu' : u ≤ 4 * (k - j) := by rw [dlt_m h] at hu; exact hu
    have eu' : (rho h).cutPt (s : ℤ) = (dlt h).cutPt (u : ℤ) :=
      eu.symm.trans ((dlt h).cutPt_nat hu).symm
    have hu2 : 2 ≤ u := by
      by_contra hu2
      rw [dlt_cutPt_core h hu', ← rho_cutPt_entry h (by omega)] at eu'
      have := (rho h).cutPt_injective eu'
      omega
    obtain ⟨g, σ, hσ4, hsg⟩ : ∃ g σ, σ < 4 ∧ s = 2 + 4 * g + σ :=
      ⟨(s - 2) / 4, (s - 2) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    have hg : g + 1 < (cutRoute h).length := by omega
    subst hsg
    by_cases hσ : σ = 0
    · subst hσ
      rw [Nat.add_zero] at eu' hnotcut hcl hend
      have e2 := rho_bond h hg (σ := 0) (by norm_num)
      rw [Nat.add_zero, segPt_zero, eu', dlt_cutPt_core h hu'] at e2
      have h4 := Bpt_lattice h (by omega) e2
      rw [show 4 * j + 2 + u = 4 * ((4 * j + 2 + u) / 4) by omega, Bpt_vertex (by omega)] at e2
      have hga := (scale4_inj e2).symm
      exact lattice_false h hjk hg hga (by omega) (by omega)
        (fun K a b => hnotcut K (by exact_mod_cast a) (by exact_mod_cast b))
        (fun v hv => hcl v hv) (by exact_mod_cast hend)
    · exact nonlattice_false h hjk hg (Nat.pos_of_ne_zero hσ) hσ4 hu2 hu' eu'
        (fun K a b => hnotcut K (by exact_mod_cast a) (by exact_mod_cast b))
        (by exact_mod_cast hend)
  · obtain ⟨n, hn, e⟩ := dlt_ray0 h hr0
    have a := (rho h).cutPt_ray0' n
    unfold TwoEndedCut.ray0Pt at e
    rw [e] at a
    have := (rho h).cutPt_injective a
    omega
  · exact rho_not_dlt_ray1 h ⟨s, rfl⟩ hr1

end Departure

/-- **Row 33 in the shape consumed by `shieldLemma_of_rows`** (its hypothesis `hD`). -/
theorem translatedRouteInD_rows :
    ∀ (S : System 2 Label), S.TemperatureOne →
      ∀ (parent : Node 2 (GluePort Label)) (P : TypedPath 2 S.glue.interactionLaw),
        SeedAnchored S parent P →
        ∀ i j k (h : IsShield S P i j k),
          P.nodes.length = k + 2 → j < k → TranslatedRouteInD h :=
  fun _ _ _ _ _ _ _ _ h _ hjk => translatedRouteInD h hjk

end Route

end MRW20

end Tile



end

theorem solution.{u} {Label : Type u} [DecidableEq Label] :
    ∀ (S : Tile.ATAM.System 2 Label), S.TemperatureOne →
      ∀ (parent : Tile.ATAM.Paths.Node 2 (Tile.ATAM.GluePort Label))
        (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw),
        Tile.ATAM.Paths.SeedAnchored S parent P →
        ∀ (i j k : ℕ) (h : Tile.MRW20.IsShield S P i j k),
          P.nodes.length = k + 2 → j < k → Tile.MRW20.Route.TranslatedRouteInD h :=
  Tile.MRW20.Route.translatedRouteInD_rows
