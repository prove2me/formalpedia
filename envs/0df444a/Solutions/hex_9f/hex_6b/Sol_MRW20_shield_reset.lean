-- Prove2me | solution 1 for MRW20.shield_reset
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-14T01:39:52.117203+00:00
-- url     : https://prove2.me/submissions/869d4f1a-264d-44ac-a9d4-a1e22af638f0

import Definitions.hex_69.hex_ea.Def_Tile_Geometry_Grid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Definitions.hex_34.hex_7a.Def_Tile_Geometry_Planar_Lattice
import Definitions.hex_d8.hex_8c.Def_Tile_Geometry_Planar_Turn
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
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Definitions.hex_71.hex_24.Def_Tile_ATAM_Paths_Priority
import Definitions.hex_80.hex_10.Def_Tile_Geometry_Planar_Embedding
import Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility
import Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield
import Definitions.hex_5a.hex_36.Def_Tile_MRW20_Route_Selector
import Definitions.hex_a4.hex_38.Def_Tile_MRW20_Route_Candidate
import Definitions.hex_c5.hex_76.Def_Tile_MRW20_Workspace
import Definitions.hex_3b.hex_43.Def_Tile_MRW20_Route_ContactCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Definitions.hex_1a.hex_6c.Def_Tile_MRW20_Dominant
import Definitions.hex_3f.hex_c5.Def_Tile_MRW20_Route_Contacts
import Definitions.hex_55.hex_02.Def_Tile_MRW20_RegionD
import Definitions.hex_c3.hex_fc.Def_Tile_MRW20_RouteRegion
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
import Definitions.hex_8c.hex_95.Def_Tile_MRW20_TwoWay
import Definitions.hex_4d.hex_f3.Def_Tile_MRW20_ShieldInduction
import Definitions.hex_3c.hex_6e.Def_Tile_MRW20_SideRegion
import Definitions.hex_b5.hex_fc.Def_Tile_MRW20_Init
import Definitions.hex_04.hex_f7.Def_Tile_MRW20_Confinement
import Definitions.hex_9f.hex_05.Def_Tile_MRW20_ResetCut
import Definitions.hex_80.hex_c3.Def_Tile_MRW20_CaseB
import Definitions.hex_80.hex_0d.Def_Tile_ATAM_Paths_PumpCertificate
import Definitions.hex_0f.hex_fa.Def_Tile_MRW20_ClaimR
import Definitions.hex_60.hex_fb.Def_Tile_MRW20_CaseBReset
import Definitions.hex_7b.hex_2a.Def_Tile_MRW20_ResetClaimR
import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_b5.hex_db.Def_Tile_ATAM_Glue

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Planar.Lattice
section

namespace Tile

namespace Geometry

namespace Planar

namespace Point

end Point

namespace UnitStep

end UnitStep

theorem scale4Position_injective : Function.Injective scale4Position := by
  intro p q h
  apply Point.ofPosition_injective
  simp only [scale4Position, Prod.mk.injEq] at h
  simp only [Point.ofPosition, Prod.mk.injEq]
  omega

end Planar

end Geometry

end Tile



end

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

section Translate

variable (t : Position 2)

end Translate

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

/-- **G1.14 (final entry).** A finite unit-step walk that starts on the cut and ends strictly left
has a last cut vertex `τ < n`; every later vertex is strictly left, and the edge `β_τ β_{τ+1}` is
not a cut edge. -/
theorem g1_14 (β : ℕ → Point) (n : ℕ) (hstep : ∀ i < n, UnitStep (β i) (β (i + 1)))
    (h0 : κ.OnCut (β 0)) (hn : κ.StrictLeft (β n)) :
    ∃ τ, τ < n ∧ κ.OnCut (β τ) ∧ (∀ i, i ≤ n → κ.OnCut (β i) → i ≤ τ) ∧
      (∀ j, τ < j → j ≤ n → κ.StrictLeft (β j)) ∧
      (∀ e : UnitEdge, e.Traverses (β τ) (β (τ + 1)) → ¬κ.isCutEdge e) := by
  classical
  have hex : ∃ i, i ≤ n ∧ κ.OnCut (β i) := ⟨0, Nat.zero_le _, h0⟩
  -- the greatest index: apply `Nat.findGreatest`
  let τ := Nat.findGreatest (fun i => κ.OnCut (β i)) n
  have hτ : κ.OnCut (β τ) := by
    have := Nat.findGreatest_spec (P := fun i => κ.OnCut (β i)) (Nat.zero_le n) h0
    exact this
  have hτn : τ ≤ n := Nat.findGreatest_le n
  have hτlt : τ < n := by
    rcases Nat.lt_or_ge τ n with h | h
    · exact h
    · exfalso
      have : τ = n := le_antisymm hτn h
      rw [this] at hτ
      exact hn.1 hτ
  have hgreat : ∀ i, i ≤ n → κ.OnCut (β i) → i ≤ τ := fun i hi hc => Nat.le_findGreatest hi hc
  have hafter : ∀ j, τ < j → j ≤ n → ¬κ.OnCut (β j) := by
    intro j hj hjn hc
    have := hgreat j hjn hc
    omega
  refine ⟨τ, hτlt, hτ, hgreat, ?_, ?_⟩
  · intro j hj hjn
    have hw := κ.pointParity_walk (fun i => β (τ + 1 + i)) (n - (τ + 1)) (fun i hi => by
        have := hstep (τ + 1 + i) (by omega)
        simpa [Nat.add_assoc] using this)
      (fun i hi => hafter (τ + 1 + i) (by omega) (by omega))
    have hwn := hw (n - (τ + 1)) le_rfl
    have hwj := hw (j - (τ + 1)) (by omega)
    simp only [show τ + 1 + (n - (τ + 1)) = n by omega, Nat.add_zero] at hwn
    simp only [show τ + 1 + (j - (τ + 1)) = j by omega, Nat.add_zero] at hwj
    exact ⟨hafter j hj hjn, by rw [hwj, ← hwn]; exact hn.2⟩
  · intro e he hc
    have := (κ.onCut_of_cutEdge he hc).2
    exact hafter (τ + 1) (by omega) (by omega) this

end TwoEndedCut

theorem zmod2_sum_ne (a b : ZMod 2) (h : a ≠ b) : a + b = 1 := by revert a b; decide

theorem zmod2_sum_eq (a b : ZMod 2) (h : a = b) : a + b = 0 := by revert a b; decide

theorem zmod2_swap (a b c d : ZMod 2) (h : a + b = c + d) : a + c = b + d := by
  revert a b c d; decide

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

theorem exists_sector {p : Point} {c : Cell} (hc : CellIncident p c) : ∃ d, sectorCell p d = c := by
  obtain ⟨a, b⟩ := p
  obtain ⟨x, y⟩ := c
  obtain ⟨h1, h2⟩ := hc
  simp only at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact ⟨east, sectorCell_east _ _⟩
  · exact ⟨south, sectorCell_south _ _⟩
  · exact ⟨north, sectorCell_north _ _⟩
  · exact ⟨west, sectorCell_west _ _⟩

theorem zmod2_cycle (s t : Direction 2 → ZMod 2)
    (h : ∀ d, s d + s (turnRight d) = t d + t (turnRight d)) (d d' : Direction 2) :
    s d + s d' = t d + t d' := by
  have hD : ∀ d, s d + t d = s (turnRight d) + t (turnRight d) := fun d =>
    zmod2_swap _ _ _ _ (h d)
  have hE : ∀ d, s d + t d = s east + t east := by
    intro d
    rcases direction_cases d with rfl | rfl | rfl | rfl
    · rfl
    · have h1 := hD east; have h2 := hD south
      rw [turnRight_east] at h1; rw [turnRight_south] at h2
      exact h2.symm.trans h1.symm
    · have h1 := hD east; have h2 := hD south; have h3 := hD west
      rw [turnRight_east] at h1; rw [turnRight_south] at h2; rw [turnRight_west] at h3
      exact h3.symm.trans (h2.symm.trans h1.symm)
    · have h1 := hD east
      rw [turnRight_east] at h1
      exact h1.symm
  have := zmod2_swap _ _ _ _ ((hE d).trans (hE d').symm)
  exact this

theorem zmod2_iff_left (x a y b : ZMod 2) (h : x + a = y + b) : (x = a ↔ y = b) := by
  revert x a y b; decide

theorem zmod2_iff_right (x a y b : ZMod 2) (h : x + a = y + b) : (x = a + 1 ↔ y = b + 1) := by
  revert x a y b; decide

namespace TwoEndedCut

variable (κ : TwoEndedCut)

theorem IsCutStep.unitStep {κ : TwoEndedCut} {p q : Point} (h : κ.IsCutStep p q) : UnitStep p q := by
  obtain ⟨k, rfl, rfl⟩ := h
  exact κ.cutPt_unitStep k

theorem onCut_of_step_right {u p : Point} (h : κ.IsCutStep u p) : κ.OnCut p := by
  obtain ⟨k, -, h⟩ := h
  exact ⟨k + 1, h⟩

theorem leftCell_in_incident {u p : Point} (h : UnitStep u p) : CellIncident p (leftCell u p) := by
  rw [leftCell_swap h.symm]
  exact (leftCell_incident h.symm).2

/-- Two cuts sharing the incoming and outgoing steps at `p` have the same sector pattern at `p`,
up to the calibrations. -/
theorem common_arc (σ : TwoEndedCut) {u p v : Point} (h1 : κ.IsCutStep u p)
    (h2 : κ.IsCutStep p v) (h3 : σ.IsCutStep u p) (h4 : σ.IsCutStep p v) (c : Cell)
    (hc : CellIncident p c) :
    κ.sideParity c + κ.leftValue = σ.sideParity c + σ.leftValue := by
  obtain ⟨kk, a1, a2, a3⟩ := κ.star_of_steps h1 h2
  obtain ⟨ks, b1, b2, b3⟩ := σ.star_of_steps h3 h4
  have hs : ∀ d, κ.sideParity (sectorCell p d) + κ.sideParity (sectorCell p (turnRight d)) =
      σ.sideParity (sectorCell p d) + σ.sideParity (sectorCell p (turnRight d)) := by
    intro d
    rw [κ.star_sectors a2, σ.star_sectors b2, a1, a3, b1, b3]
  obtain ⟨dc, hdc⟩ := exists_sector hc
  obtain ⟨dL, hdL⟩ := exists_sector (leftCell_in_incident h1.unitStep)
  have := zmod2_cycle (fun d => κ.sideParity (sectorCell p d))
    (fun d => σ.sideParity (sectorCell p d)) hs dc dL
  simp only [hdc, hdL] at this
  have e1 := (κ.g1_8.1 u p h1).1
  have e2 := (σ.g1_8.1 u p h3).1
  rw [e1, e2] at this
  exact this

/-- **G1.12 (common arc agreement).** If `u → p` and `p → v` are oriented cut steps of both `κ` and
`σ`, then at `p`: every incident cell has the same label for `κ` and `σ`; the strict-side labels
agree for neighbours off both cuts; and both flanks of every non-cut incident edge have the same
labels. -/
theorem g1_12 (σ : TwoEndedCut) {u p v : Point} (h1 : κ.IsCutStep u p) (h2 : κ.IsCutStep p v)
    (h3 : σ.IsCutStep u p) (h4 : σ.IsCutStep p v) :
    (∀ c, CellIncident p c → (κ.LeftCell c ↔ σ.LeftCell c) ∧ (κ.RightCell c ↔ σ.RightCell c)) ∧
    (∀ q, UnitStep p q → ¬κ.OnCut q → ¬σ.OnCut q →
      (κ.StrictLeft q ↔ σ.StrictLeft q) ∧ (κ.StrictRight q ↔ σ.StrictRight q)) ∧
    (∀ e : UnitEdge, (e.base = p ∨ e.tip = p) → ¬κ.isCutEdge e → ¬σ.isCutEdge e →
      ((κ.LeftCell e.flankLo ↔ σ.LeftCell e.flankLo) ∧ (κ.RightCell e.flankLo ↔ σ.RightCell e.flankLo)) ∧
      ((κ.LeftCell e.flankHi ↔ σ.LeftCell e.flankHi) ∧ (κ.RightCell e.flankHi ↔ σ.RightCell e.flankHi))) := by
  have hcell : ∀ c, CellIncident p c →
      (κ.LeftCell c ↔ σ.LeftCell c) ∧ (κ.RightCell c ↔ σ.RightCell c) := fun c hc =>
    ⟨zmod2_iff_left _ _ _ _ (κ.common_arc σ h1 h2 h3 h4 c hc),
      zmod2_iff_right _ _ _ _ (κ.common_arc σ h1 h2 h3 h4 c hc)⟩
  refine ⟨hcell, ?_, ?_⟩
  · intro q hpq hq1 hq2
    have hc := (leftCell_incident hpq).1
    have g1 := κ.g1_9 (κ.onCut_of_step_right h1) hpq hq1 _ (Or.inl rfl)
    have g2 := σ.g1_9 (σ.onCut_of_step_right h3) hpq hq2 _ (Or.inl rfl)
    obtain ⟨l, r⟩ := hcell _ hc
    exact ⟨g1.1.trans (l.trans g2.1.symm), g1.2.trans (r.trans g2.2.symm)⟩
  · intro e he _ _
    have hT : ∃ q, e.Traverses p q := by
      rcases he with he | he
      · exact ⟨e.tip, Or.inl ⟨he.symm, rfl⟩⟩
      · exact ⟨e.base, Or.inr ⟨he.symm, rfl⟩⟩
    obtain ⟨q, hq⟩ := hT
    have hi := (flank_incident hq).1
    exact ⟨hcell _ hi.1, hcell _ hi.2⟩

end TwoEndedCut

namespace TwoEndedCut

variable (κ : TwoEndedCut)

end TwoEndedCut

end Planar

end Geometry

end Tile



end

-- source: Tile.MRW20.Visibility
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*}

section Accessors

variable {d : ℕ} {PortState : Type*} {law : Model.InteractionLaw PortState}

theorem pathPos_zero (P : TypedPath d law) : pathPos P 0 = P.head.1 := by
  rw [pathPos_eq_getElem P P.nodes_length_pos, P.head_eq_getElem]

end Accessors

section Planar

variable {law : Model.InteractionLaw (GluePort Label)}

end Planar

section Obstacles

variable [DecidableEq Label] (S : System 2 Label)

end Obstacles

section Micro

variable (L : LatticePath 2) {a b : ℕ} (hab : a ≤ b) (hb : b + 1 < L.vertices.length)

variable {L hab hb}

variable {d0 d1 : AxisSign}
  {hv0 : VisibleFrom (pathObstacles L) ⟨1, d0⟩ (L.vertexAt a) (L.vertexAt (a + 1))}
  {hv1 : VisibleFrom (pathObstacles L) ⟨1, d1⟩ (L.vertexAt b) (L.vertexAt (b + 1))}
  {hnd : a = b → d0 ≠ d1}

end Micro

section Escape

end Escape

section Lemma23

variable [DecidableEq Label] (S : System 2 Label)

end Lemma23

end MRW20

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

end Admissible

section Deg

variable {law : Model.InteractionLaw (GluePort Label)}

variable {P : TypedPath 2 law} {i j k : ℕ} {r : List (Position 2)}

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

end Cut

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.Workspace
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- Two unit segments through a common micro point share an endpoint. -/
theorem segPt_share {A B C D : Position 2} (hAB : Adjacent A B) (hCD : Adjacent C D) {k l : ℕ}
    (hk : k ≤ 4) (hl : l ≤ 4) (e : segPt A B k = segPt C D l) :
    A = C ∨ A = D ∨ B = C ∨ B = D := by
  have key : (A 0 = C 0 ∧ A 1 = C 1) ∨ (A 0 = D 0 ∧ A 1 = D 1) ∨ (B 0 = C 0 ∧ B 1 = C 1) ∨
      (B 0 = D 0 ∧ B 1 = D 1) := by
    rcases segPt_cases hAB with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
      rcases segPt_cases hCD with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
      rw [ea, ec] at e <;> simp only [Prod.mk.injEq] at e <;> omega
  rcases key with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl (position2_ext h0 h1)
  · exact Or.inr (Or.inl (position2_ext h0 h1))
  · exact Or.inr (Or.inr (Or.inl (position2_ext h0 h1)))
  · exact Or.inr (Or.inr (Or.inr (position2_ext h0 h1)))

/-- Two different unit segments from a common endpoint `A` meet only at `A`. -/
theorem segPt_fan {A B C : Position 2} (hAB : Adjacent A B) (hAC : Adjacent A C) (hBC : B ≠ C)
    {k l : ℕ} (hk : k ≤ 4) (hl : l ≤ 4) (e : segPt A B k = segPt A C l) : k = 0 := by
  have hBC' : ¬(B 0 = C 0 ∧ B 1 = C 1) := fun h => hBC (position2_ext h.1 h.2)
  rcases segPt_cases hAB with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
    rcases segPt_cases hAC with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
    rw [ea, ec] at e <;> simp only [Prod.mk.injEq] at e <;> omega

section Claim32

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Claim32

section Shielded

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

/-- **Rows 19 / 32, common core** (mrw. 819–852, repaired S02/X1).  Let `a ≤ b`, glue `a`
point east and be visible from the south, glue `b` be visible from the north (against
`O(P,σ)`), and let `P` be producible.  For the glue cut from glue `a` (south tail) to glue `b`
(north tail), every seed tile and every tile `P_n`, `n ≤ a`, is strictly left.

Proof: the micro point just before the midpoint of glue `a` is strictly left (it is incident to
the left cell of the first core step); from there the micro walk back to `P_0`, the anchor
segment to the parent seed tile and the seed–seed segments of a connecting chain (the seed is
an assembly) are walks along segments of `O(P,σ)`.  None of their points is a core point
(simplicity of `P`, vacancy of the seed at the tiles of `P`, and the parent is not `P_1`), and
none is on a tail (the visibility of glues `a` and `b` is against `O(P,σ)`), so the side parity
is constant along them (G1.6). -/
theorem glueCut_strictLeft {a b : ℕ} (hab : a ≤ b)
    (hb : b + 1 < (positionPath P).vertices.length) (hP : ProduciblePath S P)
    (hva : GlueVisible S P a south) (hea : GluePoints P a east)
    (hvb : GlueVisible S P b north) (hnd : a = b → AxisSign.negative ≠ AxisSign.positive) :
    (∀ x ∈ S.seed.support,
      (glueCut (positionPath P) hab hb .negative .positive hva.lattice hvb.lattice hnd).StrictLeft
        (scale4Position x)) ∧
    ∀ n ≤ a,
      (glueCut (positionPath P) hab hb .negative .positive hva.lattice hvb.lattice hnd).StrictLeft
        (scale4Position (pathPos P n)) := by
  obtain ⟨parent, hanch⟩ := hP
  have hlenP : (positionPath P).vertices.length = P.nodes.length := positionPath_length P
  have VP : ∀ n, n < P.nodes.length → (positionPath P).vertexAt n = pathPos P n :=
    fun n hn => positionPath_vertexAt P hn
  set L := positionPath P with hL
  set κ := glueCut L hab hb .negative .positive hva.lattice hvb.lattice hnd with hκ
  set W := microWalk L with hW
  obtain ⟨M, hM⟩ : ∃ M, L.vertices.length = M + 1 := ⟨L.vertices.length - 1, by omega⟩
  have hWlen : MicroPath.len W = 4 * M := by
    unfold MicroPath.len; rw [hW, microWalk_length]; omega
  have Winj : ∀ t t', t ≤ 4 * M → t' ≤ 4 * M → W.pt t = W.pt t' → t = t' :=
    fun t t' ht ht' h => (e4_micro L).2.2.2 t t' (by omega) (by omega) h
  -- the seed is vacant at every tile of `P`
  have vac : ∀ n, n < P.nodes.length → pathPos P n ∉ S.seed.support := by
    intro n hn hs
    have hmem : pathNode P n ∈ P.nodes := by
      rw [pathNode_eq_getElem P hn]; exact List.getElem_mem hn
    exact hs (hanch.vacant _ hmem)
  have hpar : parent.1 ∈ S.seed.support := by
    have h1 : S.seed parent.1 = some parent.2 := hanch.parent_occupied
    show S.seed parent.1 ≠ none
    rw [h1]; exact Option.some_ne_none _
  have hadjPar : Adjacent (pathPos P 0) parent.1 := by
    obtain ⟨dir, hdir, -⟩ := hanch.parent_step
    rw [pathPos_zero]; exact ⟨dir, hdir.symm⟩
  -- points on a segment of `O(P,σ)` that are not core points are off the cut
  have offO : ∀ x, (∃ s ∈ obstacles S P, SegmentHits s x) →
      (∀ t, 4 * a + 2 ≤ t → t ≤ 4 * b + 2 → W.pt t ≠ x) → ¬κ.OnCut x := by
    rintro x ⟨s, hs, hhit⟩ hcore hon
    rcases glueCut_onCut hon with ⟨t, h1, h2, he⟩ | hr | hr
    · exact hcore t h1 h2 he
    · rw [VP a (by omega), VP (a + 1) (by omega)] at hr
      exact hva.2 s hs x hr hhit
    · rw [VP b (by omega), VP (b + 1) (by omega)] at hr
      exact hvb.2 s hs x hr hhit
  have Wbond : ∀ t ≤ 4 * M, ∃ s ∈ obstacles S P, SegmentHits s (W.pt t) := by
    intro t ht
    obtain ⟨s, hs, hh⟩ := microWalk_hits L (by omega) (t := t) (by omega)
    exact ⟨s, pathObstacles_subset S P hs, hh⟩
  have offW : ∀ t ≤ 4 * a + 1, ¬κ.OnCut (W.pt t) := by
    intro t ht
    refine offO _ (Wbond t (by omega)) ?_
    intro t' h1 h2 he
    have := Winj t' t (by omega) (by omega) he
    omega
  have coreBond : ∀ t, 4 * a + 2 ≤ t → t ≤ 4 * b + 2 → ∃ c l, c + 1 ≤ M ∧ 1 ≤ l ∧ l ≤ 4 ∧
      W.pt t = segPt (pathPos P c) (pathPos P (c + 1)) l := by
    intro t h1 h2
    obtain ⟨c, l, hc, hl1, hl4, -, hpt⟩ := microWalk_pt_bond L (t := t) (by omega) (by omega)
    rw [VP c (by omega), VP (c + 1) (by omega)] at hpt
    exact ⟨c, l, by omega, hl1, hl4, hpt⟩
  -- seed–seed segments are off the cut
  have seedSegOff : ∀ s s', s ∈ S.seed.support → s' ∈ S.seed.support → Adjacent s s' →
      ∀ k ≤ 4, ¬κ.OnCut (segPt s s' k) := by
    intro s s' hs hs' hadj k hk
    refine offO _ ⟨(s, s'), Or.inl (Or.inr ⟨hadj, hs, hs'⟩),
      (segmentHits_iff hadj _).mpr ⟨k, hk, rfl⟩⟩ ?_
    intro t h1 h2 he
    obtain ⟨c, l, hc, hl1, hl4, hpt⟩ := coreBond t h1 h2
    rw [hpt] at he
    rcases segPt_share (pathPos_adjacent P (by omega)) hadj hl4 hk he with e | e | e | e
    · exact vac c (by omega) (by rw [e]; exact hs)
    · exact vac c (by omega) (by rw [e]; exact hs')
    · exact vac (c + 1) (by omega) (by rw [e]; exact hs)
    · exact vac (c + 1) (by omega) (by rw [e]; exact hs')
  -- the anchor segment is off the cut
  have hP1 : pathPos P 1 ≠ parent.1 := fun e => vac 1 (by omega) (by rw [e]; exact hpar)
  have anchorOff : ∀ k ≤ 4, ¬κ.OnCut (segPt (pathPos P 0) parent.1 k) := by
    intro k hk
    refine offO _ ⟨(pathPos P 0, parent.1), Or.inr ⟨pathPos_zero P, hadjPar, hpar⟩,
      (segmentHits_iff hadjPar _).mpr ⟨k, hk, rfl⟩⟩ ?_
    intro t h1 h2 he
    obtain ⟨c, l, hc, hl1, hl4, hpt⟩ := coreBond t h1 h2
    rw [hpt] at he
    rcases segPt_share (pathPos_adjacent P (by omega)) hadjPar hl4 hk he with e | e | e | e
    · have hc0 : c = 0 := pathPos_inj P (by omega) (by omega) e
      subst hc0
      have := segPt_fan (pathPos_adjacent P (a := 0) (by omega)) hadjPar hP1 hl4 hk he
      omega
    · exact vac c (by omega) (by rw [e]; exact hpar)
    · have := pathPos_inj P (by omega) (by omega) e; omega
    · exact vac (c + 1) (by omega) (by rw [e]; exact hpar)
  -- the germ: the micro point before the midpoint of glue `a` is strictly left
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P a).mp hea
  have hgerm : κ.StrictLeft (W.pt (4 * a + 1)) := by
    refine ⟨offW _ le_rfl, ?_⟩
    have hp : W.pt (4 * a + 1) = (4 * pathPos P a 0 + 1, 4 * pathPos P a 1) := by
      rw [hW, microWalk_glue L (c := a) (by omega) (k := 1) (by norm_num), VP a (by omega),
        VP (a + 1) (by omega)]
      simp only [segPt, hx1, hy1, Nat.cast_one, one_mul, Prod.mk.injEq]
      constructor <;> ring
    have hstart : κ.core.pt 0 = scale4Midpoint (L.vertexAt a) (L.vertexAt (a + 1)) :=
      glueCut_start
    rw [VP a (by omega), VP (a + 1) (by omega)] at hstart
    have hc0 : κ.cutPt 0 = (4 * pathPos P a 0 + 2, 4 * pathPos P a 1) := by
      have e2 := κ.cutPt_nat (x := 0) (by omega)
      simp only [Nat.cast_zero] at e2
      rw [e2, hstart]
      simp only [scale4Midpoint, hx1, hy1, Prod.mk.injEq]
      constructor <;> ring
    have hcm1 : κ.cutPt (-1) = (4 * pathPos P a 0 + 2, 4 * pathPos P a 1 - 1) := by
      have e1 := κ.cutPt_ray0' 1
      have hd : κ.d0.coefficient = -1 := rfl
      rw [hd] at e1
      simp only [Nat.cast_one, mul_one] at e1
      rw [e1]
      unfold TwoEndedCut.X0 TwoEndedCut.y0
      rw [hstart]
      simp only [scale4Midpoint, hx1, hy1, Prod.mk.injEq]
      constructor <;> ring
    have hcell : leftCell (κ.cutPt (-1)) (κ.cutPt 0) =
        (4 * pathPos P a 0 + 1, 4 * pathPos P a 1 - 1) := by
      rw [hcm1, hc0]
      unfold leftCell
      rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
        if_pos (by dsimp only; constructor <;> omega)]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    have hinc : CellIncident (W.pt (4 * a + 1)) (4 * pathPos P a 0 + 1, 4 * pathPos P a 1 - 1) := by
      rw [hp]; unfold CellIncident; dsimp only; omega
    rw [κ.leftValue_eq, hcell, κ.g1_5.2.1 _ (offW _ le_rfl) _ hinc]
  -- the tiles `P_n`, `n ≤ a`
  have tileW : ∀ n, n ≤ a → W.pt (4 * n) = scale4Position (pathPos P n) := by
    intro n hn
    have := microWalk_glue L (c := n) (by omega) (k := 0) (by norm_num)
    rw [add_zero, segPt_zero, VP n (by omega)] at this
    exact this
  have walkLeft : ∀ n ≤ a, κ.StrictLeft (W.pt (4 * n)) := by
    intro n hn
    have hw := κ.pointParity_walk (fun i => W.pt (4 * n + i)) (4 * a + 1 - 4 * n)
      (fun i hi => W.pt_unitStep (by rw [hWlen]; omega))
      (fun i hi => offW _ (by omega)) _ le_rfl
    simp only [add_zero] at hw
    rw [show 4 * n + (4 * a + 1 - 4 * n) = 4 * a + 1 by omega] at hw
    exact ⟨offW _ (by omega), by rw [← hw]; exact hgerm.2⟩
  -- the parent seed tile
  have parLeft : κ.StrictLeft (scale4Position parent.1) := by
    have hw := κ.pointParity_walk (fun k => segPt (pathPos P 0) parent.1 k) 4
      (fun k _ => segPt_unitStep hadjPar k) (fun k hk => anchorOff k hk) _ le_rfl
    simp only [segPt_zero, segPt_four] at hw
    have h0 := walkLeft 0 (Nat.zero_le _)
    rw [tileW 0 (Nat.zero_le _)] at h0
    have hoff := anchorOff 4 le_rfl
    rw [segPt_four] at hoff
    exact ⟨hoff, by rw [hw]; exact h0.2⟩
  -- every seed tile, along a chain of seed–seed segments
  have seedLeft : ∀ x, Relation.ReflTransGen (RestrictedEdge Adjacent S.seed.support) parent.1 x →
      κ.StrictLeft (scale4Position x) := by
    intro x hr
    induction hr with
    | refl => exact parLeft
    | tail _ hbc ih =>
      obtain ⟨hb1, hc1, hadj⟩ := hbc
      have hw := κ.pointParity_walk (fun k => segPt _ _ k) 4
        (fun k _ => segPt_unitStep hadj k) (fun k hk => seedSegOff _ _ hb1 hc1 hadj k hk) _ le_rfl
      simp only [segPt_zero, segPt_four] at hw
      have hoff := seedSegOff _ _ hb1 hc1 hadj 4 le_rfl
      rw [segPt_four] at hoff
      exact ⟨hoff, by rw [hw]; exact ih.2⟩
  refine ⟨fun x hx => seedLeft x (S.seed_isAssembly.connected hpar hx), fun n hn => ?_⟩
  rw [← tileW n hn]
  exact walkLeft n hn

variable {i j k : ℕ}

end Shielded

section Claim34

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Claim34

section RegionD

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 32 — Claim 3.12** (mrw. 1325–1328, the analogue of Claim 3.3 with `j`, `d`, `D`).
Every seed tile and every tile of `P_{0..j}` is strictly left of `d`. -/
theorem IsShield.claim312 (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    (∀ x ∈ S.seed.support, h.cutD.StrictLeft (scale4Position x)) ∧
      ∀ n ≤ j, h.cutD.StrictLeft (scale4Position (pathPos P n)) :=
  glueCut_strictLeft h.le_jk h.len_pos hP h.vis_j h.east_j h.vis_k _

end RegionD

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

theorem m1_ge : 6 ≤ auxM1 i e := by
  have := inv_two_le hW hI; unfold auxM1; omega

end Basic

section Cross

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)

include hW hI

end Cross

section Build

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)

include hW hI

theorem auxCut_m : (auxCut hW hI).m = auxM2 i e b W + 2 :=
  ofPoints_len (auxF P i k e b W) (auxM2 i e b W + 2) (fun _ hu => auxF_step hW hI hu) (fun _ _ hu hu' hc => auxF_inj hW hI hu hu' hc)

theorem auxCut_pt {u : ℕ} (hu : u ≤ auxM2 i e b W + 2) :
    (auxCut hW hI).core.pt u = auxF P i k e b W u :=
  ofPoints_pt (auxF P i k e b W) (auxM2 i e b W + 2) (fun _ hu => auxF_step hW hI hu) (fun _ _ hu hu' hc => auxF_inj hW hI hu hu' hc) hu

theorem auxCut_cutPt_nat {u : ℕ} (hu : u ≤ auxM2 i e b W + 2) :
    (auxCut hW hI).cutPt (u : ℤ) = auxF P i k e b W u := by
  rw [TwoEndedCut.cutPt_nat (κ := auxCut hW hI) (x := u) (by rw [auxCut_m]; exact hu),
    auxCut_pt hW hI hu]

/-- On the common arc (`l^i`, `J`, `E[P_{i+1..e}]`) `s` and `c` have the same points. -/
theorem auxCut_low {K : ℤ} (hK : K ≤ auxM1 i e) : (auxCut hW hI).cutPt K = h.cut.cutPt K := by
  have hm1 := m1_le hW hI
  have hle := m12 hW hI (b := b)
  by_cases h0 : K ≤ 0
  · rw [TwoEndedCut.cutPt_ray0 (auxCut hW hI) h0, TwoEndedCut.cutPt_ray0 h.cut h0]
    have e0 : (auxCut hW hI).core.pt 0 = h.cut.core.pt 0 := by
      rw [auxCut_pt hW hI (Nat.zero_le _), auxF_zero hW hI]
    simp only [TwoEndedCut.X0, TwoEndedCut.y0, e0, cut_d0_coeff h, auxCut_d0_coeff hW hI]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
    rw [auxCut_cutPt_nat hW hI (u := n) (by omega), auxF_A hW hI (u := n) (by omega),
      cut_cutPt_nat h (u := n) (by omega)]

theorem auxCut_X1 : (auxCut hW hI).X1 = (glueMid P k).1 := by
  show ((auxCut hW hI).core.pt (auxCut hW hI).m).1 = _
  rw [auxCut_m, auxCut_pt hW hI le_rfl, auxF_T hW hI (u := auxM2 i e b W + 2) (by omega),
    show auxM2 i e b W + 2 - auxM2 i e b W = 2 by omega, segPt_tstar_two hW]

theorem auxCut_y1 : (auxCut hW hI).y1 = 4 * lastV W 1 := by
  show ((auxCut hW hI).core.pt (auxCut hW hI).m).2 = _
  rw [auxCut_m, auxCut_pt hW hI le_rfl, auxF_T hW hI (u := auxM2 i e b W + 2) (by omega),
    show auxM2 i e b W + 2 - auxM2 i e b W = 2 by omega, segPt_tstar_two hW]

theorem auxCut_X0 : (auxCut hW hI).X0 = h.cut.X0 := by
  show ((auxCut hW hI).core.pt 0).1 = (h.cut.core.pt 0).1
  rw [auxCut_pt hW hI (Nat.zero_le _), auxF_zero hW hI]

/-- The north tail of `s` runs along the north tail of `c`. -/
theorem auxCut_high {K : ℤ} (hK : ((auxM2 i e b W + 2 : ℕ) : ℤ) ≤ K) :
    (auxCut hW hI).cutPt K = h.cut.cutPt
      (h.cut.m + (4 * lastV W 1 - (glueMid P k).2) + (K - (auxM2 i e b W + 2 : ℕ))) := by
  have hY := hW.term_y
  rw [TwoEndedCut.cutPt_ray1 (auxCut hW hI) (k := K) (by rw [auxCut_m]; exact hK),
    cut_high h (by omega), auxCut_X1 hW hI, auxCut_y1 hW hI, cut_X1 h, cut_y1 h, auxCut_m,
    auxCut_d1_coeff hW hI]
  exact pt_eq rfl (by ring)

theorem auxCut_inClosedRight : h.cut.CurveInClosedRight (auxCut hW hI) := by
  have hm1 := m1_le hW hI
  have hm1' := m1_ge hW hI
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  have hb := hI.lt_b
  rintro E ⟨K, hK⟩
  by_cases r1 : K + 1 ≤ auxM1 i e
  · rw [auxCut_low hW hI (K := K) (by omega), auxCut_low hW hI (K := K + 1) r1] at hK
    exact Or.inl ⟨K, hK⟩
  by_cases r2 : K + 1 ≤ auxM2 i e b W
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      auxCut_cutPt_nat hW hI (u := n) (by omega), auxCut_cutPt_nat hW hI (u := n + 1) (by omega),
      auxF_B hW hI (u := n) (by omega) (by omega), auxF_B hW hI (u := n + 1) (by omega) (by omega),
      show 4 * b + (n + 1 - auxM1 i e) = 4 * b + (n - auxM1 i e) + 1 by omega] at hK
    obtain ⟨e1, e2⟩ := mw_step_seg W (t := 4 * b + (n - auxM1 i e)) (by omega)
    unfold Wpt at hK
    rw [e1, e2] at hK
    exact hW.bond_right _ (by omega) _ (Nat.mod_lt _ (by norm_num)) E hK
  by_cases r3 : K + 1 ≤ auxM2 i e b W + 2
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      auxCut_cutPt_nat hW hI (u := n) (by omega), auxCut_cutPt_nat hW hI (u := n + 1) (by omega),
      auxF_T hW hI (u := n) (by omega), auxF_T hW hI (u := n + 1) (by omega),
      show n + 1 - auxM2 i e b W = n - auxM2 i e b W + 1 by omega] at hK
    exact hW.term_right _ (by omega) E hK
  · rw [auxCut_high hW hI (K := K) (by omega), auxCut_high hW hI (K := K + 1) (by omega),
      show h.cut.m + (4 * lastV W 1 - (glueMid P k).2) + (K + 1 - (auxM2 i e b W + 2 : ℕ)) =
        h.cut.m + (4 * lastV W 1 - (glueMid P k).2) + (K - (auxM2 i e b W + 2 : ℕ)) + 1 by
        ring] at hK
    exact Or.inl ⟨_, hK⟩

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

/-- **P3 §5 (5.3)**: `4·P_d` (on `c`, off `s`) is strictly left of `s` (G1.11 with the
far-west cell, G1.7). -/
theorem Pd_strictLeft : (auxCut hW hI).StrictLeft (scale4Position (pathPos P d)) := by
  have hm1 := m1_eq hW hI
  have hm1' := m1_le hW hI
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  have hb := hI.lt_b
  have hab := hI.lt_ab
  have hed := hI.lt_ed
  have hdk := hI.le_dk
  have hle := hI.le_e
  have hlen := h.lt_len
  -- the far-west cell, left for both cuts (G1.7)
  obtain ⟨x1, hx1⟩ := exists_west (MicroPath.pt h.cut.core) h.cut.m
  obtain ⟨x2, hx2⟩ := exists_west (MicroPath.pt (auxCut hW hI).core) (auxCut hW hI).m
  have hwk : h.cut.LeftCell (min x1 x2, 0) :=
    ((h.cut.g1_7).2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ fun t ht =>
      lt_of_le_of_lt (min_le_left _ _) (hx1 t ht)
  have hws : (auxCut hW hI).LeftCell (min x1 x2, 0) :=
    (((auxCut hW hI).g1_7).2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ fun t ht =>
      lt_of_le_of_lt (min_le_right _ _) (hx2 t ht)
  have nest := h.cut.g1_11 (auxCut hW hI)
    (fun hc => by rw [cut_d0 h, cut_d1 h] at hc; cases hc)
    (fun hc => by change AxisSign.negative = AxisSign.positive at hc; cases hc)
    (auxCut_inClosedRight hW hI) _ hwk hws
  apply nest.2.2.2.2
  · -- `4·P_d` is on `c`
    have := h.onCut_segPt (n := d) (t := 0) (by omega) hdk (by norm_num)
      (fun hd => by omega) (fun _ => by norm_num)
    rwa [segPt_zero] at this
  · -- `4·P_d` is not on `s`
    intro hon
    rcases ((auxCut hW hI).onCut_iff _).mp hon with ⟨u, hu, hpu⟩ | ⟨n, -, hn⟩ | ⟨n, -, hn⟩
    · rw [auxCut_m] at hu
      rw [auxCut_pt hW hI hu] at hpu
      rcases (show u ≤ auxM1 i e ∨ (auxM1 i e ≤ u ∧ u ≤ auxM2 i e b W) ∨ auxM2 i e b W ≤ u by
        omega) with r | r | r
      · rw [auxF_A hW hI r, ← Ppt_vertex P (n := d) (by omega)] at hpu
        have := Ppt_inj P (by omega) (by omega) hpu
        omega
      · rw [auxF_B hW hI r.1 r.2, ← hI.at_a] at hpu
        unfold Wpt at hpu
        rw [← mw_vertex W (n := a) (by omega)] at hpu
        have := mw_inj W (by omega) (by omega) hpu
        omega
      · rw [auxF_T hW hI r, segPt_tstar] at hpu
        simp only [scale4Position, Prod.mk.injEq] at hpu
        have hu0 : u - auxM2 i e b W = 0 := by
          rcases tδ_cases hW with ⟨hd, -⟩ | ⟨hd, -⟩ <;> rw [hd] at hpu <;> omega
        rw [hu0] at hpu
        simp only [Nat.cast_zero, zero_mul, add_zero] at hpu
        have heq : lastV W = W.vertexAt a := by
          rw [hI.at_a]; exact position2_ext (by omega) (by omega)
        have := W.vertexAt_inj (by omega) (by omega) heq
        omega
    · have h1 := congrArg Prod.fst hn
      simp only [TwoEndedCut.ray0Pt, scale4Position] at h1
      rw [auxCut_X0 hW hI, cut_X0 h] at h1
      omega
    · have h1 := congrArg Prod.fst hn
      simp only [TwoEndedCut.ray1Pt, scale4Position] at h1
      rw [auxCut_X1 hW hI] at h1
      rcases tδ_cases hW with ⟨-, hX⟩ | ⟨-, hX⟩ <;> omega

/-- **Row 29 core (P3 §6).**  An inversion with minimal `e` is impossible. -/
theorem inversion_false : False := by
  have hm1 := m1_eq hW hI
  have hm1' := m1_le hW hI
  have hm1g := m1_ge hW hI
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  have hb := hI.lt_b
  have hab := hI.lt_ab
  have hlen := h.lt_len
  have h2 := inv_len hW hI
  have hY := hW.term_y
  -- the micro walk of `W_{0..a}` runs from `4·P_{i+1}` (on `s`) to `4·P_d` (strictly left)
  have hstep : ∀ t < 4 * a, UnitStep (Wpt W t) (Wpt W (t + 1)) := fun t ht => mw_step W (by omega)
  have hβ0 : (auxCut hW hI).OnCut (Wpt W 0) := by
    refine ⟨((2 : ℕ) : ℤ), ?_⟩
    rw [auxCut_cutPt_nat hW hI (u := 2) (by omega), auxF_A hW hI (u := 2) (by omega)]
    have e0 := mw_vertex W (n := 0) (by omega)
    rw [Nat.mul_zero] at e0
    unfold Wpt
    rw [e0, show 4 * i + 2 + 2 = 4 * (i + 1) by ring, Ppt_vertex P (n := i + 1) (by omega),
      hW.head]
  have hβa : (auxCut hW hI).StrictLeft (Wpt W (4 * a)) := by
    unfold Wpt
    rw [mw_vertex W (n := a) (by omega), hI.at_a]
    exact Pd_strictLeft hW hI
  obtain ⟨τ, hτ, hτon, -, hafter, hnotcut⟩ := (auxCut hW hI).g1_14 (Wpt W) (4 * a) hstep hβ0 hβa
  -- the departing step is a route step: a `RightEdge` of `c`
  obtain ⟨E, hE⟩ := UnitEdge.exists_traverses (hstep τ hτ)
  obtain ⟨e1, e2⟩ := mw_step_seg W (t := τ) (by omega)
  have hER : h.cut.RightEdge E := by
    have hE' : E.Traverses (segPt (W.vertexAt (τ / 4)) (W.vertexAt (τ / 4 + 1)) (τ % 4))
        (segPt (W.vertexAt (τ / 4)) (W.vertexAt (τ / 4 + 1)) (τ % 4 + 1)) := by
      unfold Wpt at hE; rw [e1, e2] at hE; exact hE
    exact hW.bond_right _ (by omega) _ (Nat.mod_lt _ (by norm_num)) E hE'
  have hEs : ¬(auxCut hW hI).isCutEdge E := hnotcut E hE
  -- its flanks are `s`-left
  have hq := hafter (τ + 1) (by omega) (by omega)
  have hfl := (auxCut hW hI).flank_parity_of_offcut hE hq.1
  have hsLo : (auxCut hW hI).LeftCell E.flankLo := by
    unfold TwoEndedCut.LeftCell; rw [hfl.1]; exact hq.2
  -- where is the last contact `x = W(τ)` on `s`?
  obtain ⟨K, hK⟩ := hτon
  by_cases r1 : K + 1 ≤ auxM1 i e
  · -- common arc of `c` and `s` (G1.12): the departing step would have `c`-left flanks
    have l0 := auxCut_low hW hI (K := K - 1) (by omega)
    have l1 := auxCut_low hW hI (K := K) (by omega)
    have l2 := auxCut_low hW hI (K := K + 1) r1
    have st1 : (auxCut hW hI).IsCutStep ((auxCut hW hI).cutPt (K - 1)) ((auxCut hW hI).cutPt K) :=
      ⟨K - 1, rfl, by rw [sub_add_cancel]⟩
    have st2 : (auxCut hW hI).IsCutStep ((auxCut hW hI).cutPt K) ((auxCut hW hI).cutPt (K + 1)) :=
      ⟨K, rfl, rfl⟩
    have ct1 : h.cut.IsCutStep ((auxCut hW hI).cutPt (K - 1)) ((auxCut hW hI).cutPt K) := by
      rw [l0, l1]; exact ⟨K - 1, rfl, by rw [sub_add_cancel]⟩
    have ct2 : h.cut.IsCutStep ((auxCut hW hI).cutPt K) ((auxCut hW hI).cutPt (K + 1)) := by
      rw [l1, l2]; exact ⟨K, rfl, rfl⟩
    have hEx : E.base = (auxCut hW hI).cutPt K ∨ E.tip = (auxCut hW hI).cutPt K := by
      rw [hK]
      rcases hE with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
    have hEc : ¬h.cut.isCutEdge E := by
      intro hc
      have hEx' := hEx
      rw [l1] at hEx'
      rcases h.cut.cutEdge_at hEx' hc with ht | ht
      · rw [← l0, ← l1] at ht
        exact hEs ⟨K - 1, by rw [sub_add_cancel]; exact ht⟩
      · rw [← l1, ← l2] at ht
        exact hEs ⟨K, ht⟩
    have g12 := (h.cut.g1_12 (auxCut hW hI) ct1 ct2 st1 st2).2.2 E hEx hEc hEs
    have hcLo : h.cut.LeftCell E.flankLo := g12.1.1.mpr hsLo
    rcases hER with hc | ⟨hr, -⟩
    · exact hEc hc
    · exact TwoEndedCut.zmod2_not_self_add_one _ (hcLo.symm.trans hr)
  · by_cases r2 : K ≤ auxM2 i e b W
    · -- `x ∈ E[W_{b..N}]`: excluded by simplicity of `W`
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
      rw [auxCut_cutPt_nat hW hI (u := n) (by omega), auxF_B hW hI (u := n) (by omega) (by omega)]
        at hK
      unfold Wpt at hK
      have := mw_inj W (by omega) (by omega) hK
      omega
    · by_cases r3 : K ≤ auxM2 i e b W + 2
      · -- `x` in the open terminal half segment: its bond would contain `W_N`
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
        rw [auxCut_cutPt_nat hW hI (u := n) (by omega), auxF_T hW hI (u := n) (by omega)] at hK
        unfold Wpt at hK
        rw [e1] at hK
        rcases seg_meet (by omega : n - auxM2 i e b W < 4) (Nat.mod_lt τ (by norm_num))
            (fun _ => adj_tstar hW) (fun _ => W.adjacent_vertexAt (by omega)) hK with
          ⟨h0, -, -⟩ | ⟨-, -, ht, -⟩
        · omega
        · rcases ht with ht | ht
          · have := W.vertexAt_inj (by omega) (by omega) ht
            omega
          · have := W.vertexAt_inj (by omega) (by omega) ht
            omega
      · -- `x` on the north tail of `s`, i.e. on the open north tail of `c`
        rw [auxCut_high hW hI (K := K) (by omega)] at hK
        obtain ⟨g, σ, hg, hσ, -, eg⟩ := mw_bond W h2 (t := τ) (by omega)
        unfold Wpt at hK
        rw [eg] at hK
        apply (bond_avoids_rays h (W.adjacent_vertexAt hg) (hW.bond_right g hg) hσ).2
        rw [← hK, cut_high h (by omega)]
        exact (onRay1_iff h _).mpr ⟨rfl, by show h.cut.y1 < h.cut.y1 + _; omega⟩

end Final

end Aux

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.Dominant
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {law : Model.InteractionLaw (GluePort Label)}

end Defs

section Rows

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m : ℕ}

/-- A south ray whose column is east of the start column of a south/north cut and which
avoids the cut lies strictly right of it (G1.18-cal with `d = south`). -/
theorem south_strictRight (κ : TwoEndedCut) (hd0 : κ.d0 = .negative)
    (hd1 : κ.d1 = .positive) {x : Point} (hX : κ.X0 ≤ x.1)
    (hoff : ∀ r : ℕ, ¬κ.OnCut (x.1, x.2 - r)) : κ.StrictRight x := by
  have hc : AxisSign.negative.coefficient = -1 := rfl
  have hoff' : ∀ n : ℕ, 1 ≤ n →
      ¬κ.OnCut (x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ)) := by
    intro n hn
    have e : ((x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ)) : Point) =
        (x.1, x.2 - ((n - 1 : ℕ) : ℤ)) :=
      Prod.ext rfl (by simp only [hc]; push_cast [Nat.cast_sub hn]; ring)
    rw [e]; exact hoff (n - 1)
  have hcal := κ.g1_18_cal (x.1, x.2 + 1) .negative (Or.inl hd0.symm) 1 (Or.inr rfl)
    (fun n => (x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ))) (fun _ => rfl)
    hoff' 1 le_rfl
  have hx : ((x.1, x.2 + 1 + AxisSign.negative.coefficient * ((1 : ℕ) : ℤ)) : Point) = x :=
    Prod.ext rfl (by simp only [hc]; push_cast; ring)
  simp only at hcal
  rw [hx] at hcal
  refine hcal.2.2.mpr ?_
  have hF : κ.farCount .negative (x.1, x.2 + 1).1 = 1 := by
    unfold TwoEndedCut.farCount
    rw [(TwoEndedCut.ind_eq_one_iff _).mpr ⟨hd0, hX⟩,
      TwoEndedCut.ind_false _ (fun h => by have := h.1; rw [hd1] at this; cases this)]
    rfl
  rw [hF, (κ.g1_7.2.2.2.1) ⟨hd0, hd1⟩]
  rfl

theorem IsShield.cut_X0 (h : IsShield S P i j k) : h.cut.X0 = 4 * pathPos P i 0 + 2 := by
  have hk := h.lt_len
  have hik := h.lt_ik
  obtain ⟨-, hx1, -⟩ := (gluePoints_east_iff P i).mp h.east_i
  have e : h.cut.core.pt 0 =
      scale4Midpoint ((positionPath P).vertexAt i) ((positionPath P).vertexAt (i + 1)) :=
    glueCut_start
  rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at e
  unfold TwoEndedCut.X0
  rw [e]; simp only [scale4Midpoint, hx1]; ring

end Rows

end MRW20

end Tile



end

-- source: Tile.MRW20.Route.Contacts
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Lists

end Lists

section Forward

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
  {h : IsShield S P i j k} {W : LatticePath 2}

/-- No inversion: strong induction on the later index `e`; an inversion whose `e` is minimal
contradicts `inversion_false` (P3 §4: "assume `e` minimal"). -/
theorem no_inversion (hW : ContactWalk h W) : ∀ e : ℕ, ∀ {a b d : ℕ}, a < b →
    b < W.vertices.length → d ≤ k → i + 1 ≤ e → W.vertexAt a = pathPos P d →
    W.vertexAt b = pathPos P e → ¬e < d := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro a b d hab hb hdk he hda heb hed
    by_cases hmin : ∀ g, a < g → g < W.vertices.length → ∀ f, i + 1 ≤ f → f < e →
        W.vertexAt g ≠ pathPos P f
    · exact inversion_false hW ⟨hab, hb, hed, hdk, he, hda, heb, hmin⟩
    · push Not at hmin
      obtain ⟨g, hag, hg, f, hf1, hfe, hgf⟩ := hmin
      exact ih f hfe hag hg hdk hf1 hda hgf (lt_trans hfe hed)

/-- **Claim 3.10 for a `ContactWalk`.** -/
theorem forward_of_contactWalk (hW : ContactWalk h W) {a b d e : ℕ} (hab : a < b)
    (hb : b < W.vertices.length) (hdk : d ≤ k) (he : i + 1 ≤ e)
    (hda : W.vertexAt a = pathPos P d) (heb : W.vertexAt b = pathPos P e) : d < e := by
  rcases lt_trichotomy d e with h1 | h1 | h1
  · exact h1
  · subst h1
    have := W.vertexAt_inj (by omega) hb (hda.trans heb.symm)
    omega
  · exact absurd h1 (no_inversion hW e hab hb hdk he hda heb)

end Forward

section Adm

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
  {h : IsShield S P i j k} {q : List (Position 2)}

end Adm

section Claim

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 29 — Claim 3.10** (mrw. 1157–1257), repaired form (PLAN v10 row 29, proof P3):
for **every** admissible route `q` (the paper's `S`, `Admissible`) and its DEG-normalised route
`r̂ = normalize (q_{1..})` (row 28a), if `r̂_a = pos(P_d)` and `r̂_b = pos(P_e)` with `a < b` and
`d, e ∈ {i+1, …, k}`, then `d < e`.  No selector or maximality is used. -/
theorem claim_3_10 (h : IsShield S P i j k) {q : List (Position 2)} (hq : Admissible h q)
    {a b d e : ℕ} (hab : a < b) (hb : b < (normalize P i j k q.tail).length)
    (hd : i + 1 ≤ d ∧ d ≤ k) (he : i + 1 ≤ e ∧ e ≤ k)
    (ha' : (normalize P i j k q.tail)[a] = pathPos P d)
    (hb' : (normalize P i j k q.tail)[b] = pathPos P e) : d < e :=
  forward_of_contactWalk (routePath_contact hq) hab hb hd.2 he.1
    ((routePath_vertexAt hq (by omega)).trans ha') ((routePath_vertexAt hq hb).trans hb')

/-- **Row 29 — Claim 3.10 for `r̂ = cutRoute h`**, the normalised `≻_H`-selected route. -/
theorem claim_3_10_cutRoute (h : IsShield S P i j k) {a b d e : ℕ} (hab : a < b)
    (hb : b < (cutRoute h).length) (hd : i + 1 ≤ d ∧ d ≤ k) (he : i + 1 ≤ e ∧ e ≤ k)
    (ha' : (cutRoute h)[a] = pathPos P d) (hb' : (cutRoute h)[b] = pathPos P e) : d < e :=
  claim_3_10 h (qStar_admissible h) hab hb hd he ha' hb'

end Claim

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

end Vectors

section Embedded

theorem EmbeddedInClosedRight.vertex {κ : TwoEndedCut} {r : List (Position 2)}
    (h : EmbeddedInClosedRight κ r) {y : Position 2} (hy : y ∈ r) :
    κ.ClosedRight (scale4Position y) :=
  h.pts _ (Or.inl ⟨y, hy, rfl⟩)

end Embedded

section Claim313

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 33, consumed form.**  Every translated vertex `r̂_s + P_iP_j` is in `D`. -/
theorem TranslatedRouteInD.vertex {h : IsShield S P i j k} (h33 : TranslatedRouteInD h)
    {y : Position 2} (hy : y ∈ cutRoute h) :
    h.cutD.ClosedRight (scale4Position (Position.translate (fwdShift P i j) y)) :=
  EmbeddedInClosedRight.vertex h33 (List.mem_map_of_mem hy)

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

-- source: Tile.MRW20.TwoWay
section

namespace Tile

namespace MRW20

namespace TwoWay

open Geometry Geometry.Planar ATAM ATAM.Paths Route

variable {Label : Type*} [DecidableEq Label]

section Steps

variable {law : Model.InteractionLaw (GluePort Label)}

end Steps

section Grow

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

end Grow

section RouteFacts

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem route_facts (h : IsShield S P i j k) :
    (route h).Nodup ∧ (route h).IsChain (GraphEdge P i j k) ∧
      (∀ x ∈ route h, GraphVertex P i j k x ∧ x ≠ pathPos P i) ∧
      ∀ x ∈ route h, h.cut.ClosedRight (scale4Position x) := by
  have hq := qStar_admissible h
  have he := qStar_eq_cons h
  have hnd := hq.nodup
  rw [he, List.nodup_cons] at hnd
  have hch := hq.edges
  rw [he] at hch
  refine ⟨hnd.2, hch.tail, fun x hx => ⟨hq.vertices x (by rw [he]; exact List.mem_cons_of_mem _ hx),
    fun e => hnd.1 (e ▸ hx)⟩, fun x hx => hq.curve _ (Or.inr (Or.inl ⟨x, ?_, rfl⟩))⟩
  rw [he]; exact hx

theorem cutRoute_facts (h : IsShield S P i j k) :
    (cutRoute h).Nodup ∧ (cutRoute h).IsChain (GraphEdge P i j k) ∧
      (∀ x ∈ cutRoute h, GraphVertex P i j k x ∧ x ≠ pathPos P i) ∧
      ∀ x ∈ cutRoute h, h.cut.ClosedRight (scale4Position x) := by
  obtain ⟨t, ht⟩ := cutRoute_prefix h
  obtain ⟨h1, h2, h3, h4⟩ := route_facts h
  rw [← ht] at h1 h2 h3 h4
  exact ⟨(List.nodup_append.mp h1).1, (List.isChain_append.mp h2).1,
    fun x hx => h3 x (List.mem_append_left _ hx), fun x hx => h4 x (List.mem_append_left _ hx)⟩

end RouteFacts

section Common

variable {S : System 2 Label}

section Defs

variable (P : TypedPath 2 S.glue.interactionLaw) (i j k : ℕ)

end Defs

variable {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Common

section Witness

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Witness

section Main

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Main

end TwoWay

end MRW20

end Tile



end

-- source: Tile.MRW20.SideRegion
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section OfFn

variable {g : ℕ → Point} {L : ℕ} {hstep : ∀ n < L, UnitStep (g n) (g (n + 1))}
  {hinj : ∀ s t, s ≤ L → t ≤ L → g s = g t → s = t}

end OfFn

section Emb

variable {law : Model.InteractionLaw (GluePort Label)}

end Emb

section Shield

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Shield

section Core

variable {law : Model.InteractionLaw (GluePort Label)}

end Core

section State

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem StateCurveShape.fa_fst {law : Model.InteractionLaw (GluePort Label)}
    {P : TypedPath 2 law} {i j k m₀ m s : ℕ} {a : ℤ} {f : ℤ → Point}
    (hs : StateCurveShape P i j k m₀ m s a f) :
    (f a).1 = 4 * pathPos P m₀ 0 + 4 * (s * (pathPos P j 0 - pathPos P i 0)) := by
  have e0 := hs.tail 0
  simp only [Nat.cast_zero, sub_zero] at e0
  rw [e0]
  simp [domRayPt, shiftPt]

end State

section Cut

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem sideFn_L {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    sideFn P i j k u m v a f (sideLen k u m v a) = (h.cut.X1, h.cut.y1) := by
  rw [sideFn_R3 hst (by unfold sideLen; omega), ← h.cut_end]
  congr 1
  have := hst.contact.hi
  unfold sideLen
  omega

theorem IsShield.sideCut_m (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f) :
    (h.sideCut hst).m = sideLen k u m v a :=
  microPathOfFn_len (hstep := sideFn_step hst) (hinj := sideFn_inj hst)

theorem IsShield.sideCut_pt (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f)
    {n : ℕ} (hn : n ≤ sideLen k u m v a) :
    (h.sideCut hst).core.pt n = sideFn P i j k u m v a f n :=
  microPathOfFn_pt (hstep := sideFn_step hst) (hinj := sideFn_inj hst) hn

theorem IsShield.sideCut_cutPt_core (h : IsShield S P i j k)
    (hst : OrdinaryState h m₀ u m v s a f) {n : ℕ} (hn : n ≤ sideLen k u m v a) :
    (h.sideCut hst).cutPt n = sideFn P i j k u m v a f n := by
  rw [(h.sideCut hst).cutPt_core (by positivity) (by rw [h.sideCut_m]; exact_mod_cast hn),
    Int.toNat_natCast, h.sideCut_pt hst hn]

theorem IsShield.sideCut_cutPt_neg (h : IsShield S P i j k)
    (hst : OrdinaryState h m₀ u m v s a f) (r : ℕ) :
    (h.sideCut hst).cutPt (-(r : ℤ)) = f (a - r) + shiftPt P i j 1 := by
  rw [(h.sideCut hst).cutPt_ray0 (by omega), hst.shape.tail_pt r]
  have h0 : (h.sideCut hst).core.pt 0 = f a + shiftPt P i j 1 := by
    rw [h.sideCut_pt hst (Nat.zero_le _), sideFn_R1 (Nat.zero_le _)]; simp
  unfold TwoEndedCut.X0 TwoEndedCut.y0
  rw [h0]
  have hc : (h.sideCut hst).d0.coefficient = -1 := rfl
  rw [hc]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, neg_neg]; ring

theorem IsShield.sideCut_cutPt_end (h : IsShield S P i j k)
    (hst : OrdinaryState h m₀ u m v s a f) (r : ℕ) :
    (h.sideCut hst).cutPt ((sideLen k u m v a : ℤ) + r) = h.cut.cutPt (h.cut.m + r) := by
  rw [(h.sideCut hst).cutPt_ray1 (by rw [h.sideCut_m]; omega), h.cut.cutPt_ray1 (by omega)]
  have hL : (h.sideCut hst).core.pt (h.sideCut hst).m = (h.cut.X1, h.cut.y1) := by
    rw [h.sideCut_m, h.sideCut_pt hst le_rfl, sideFn_L hst]
  unfold TwoEndedCut.X1 TwoEndedCut.y1
  rw [hL]
  have hc : (h.sideCut hst).d1.coefficient = 1 := rfl
  have hc' : h.cut.d1.coefficient = 1 := rfl
  rw [hc, hc', h.sideCut_m]
  refine Prod.ext rfl ?_
  simp only [TwoEndedCut.y1]
  ring

theorem IsShield.cutPt_embPt (h : IsShield S P i j k) {t : ℕ} (h1 : 4 * i + 2 ≤ t)
    (h2 : t ≤ 4 * k + 2) : h.cut.cutPt ((t - (4 * i + 2) : ℕ) : ℤ) = embPt P t :=
  h.cutPt_walk h1 h2

/-- Points of `h_n`: `f + w`, `E[P_{u..m}] + w`, `E[P_{v..k}] ∪ [P_k, l^k(0)]`, or the north
tail `l^k` of `c` above `l^k(0)`. -/
theorem IsShield.sideCut_onCut (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f)
    {x : Point} (hx : (h.sideCut hst).OnCut x) :
    (∃ z : ℤ, z ≤ 0 ∧ x = f z + shiftPt P i j 1) ∨
      (∃ t, 4 * u ≤ t ∧ t ≤ 4 * m ∧ x = embPt P t + shiftPt P i j 1) ∨
      (∃ t, 4 * v ≤ t ∧ t ≤ 4 * k + 2 ∧ x = embPt P t) ∨
      (∃ r : ℕ, 1 ≤ r ∧ x = h.cut.cutPt (h.cut.m + r)) := by
  obtain ⟨t, rfl⟩ := hx
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  rcases le_or_gt t 0 with h0 | h0
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = -(r : ℤ) := ⟨(-t).toNat, by omega⟩
    exact Or.inl ⟨a - r, by have := hst.shape.cutoff_nonpos; omega, h.sideCut_cutPt_neg hst r⟩
  rcases le_or_gt t (sideLen k u m v a) with hL | hL
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    have hn : n ≤ sideLen k u m v a := by exact_mod_cast hL
    rw [h.sideCut_cutPt_core hst hn]
    unfold sideLen at hn
    rcases le_or_gt n (-a).toNat with h1 | h1
    · exact Or.inl ⟨a + n, by omega, sideFn_R1 h1⟩
    rcases le_or_gt n ((-a).toNat + 4 * (m - u)) with h2 | h2
    · exact Or.inr (Or.inl ⟨_, by omega, by omega, sideFn_R2 hst h1.le h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, by omega, by omega, sideFn_R3 hst h2.le⟩))
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = (sideLen k u m v a : ℤ) + r :=
      ⟨(t - sideLen k u m v a).toNat, by omega⟩
    exact Or.inr (Or.inr (Or.inr ⟨r, by omega, h.sideCut_cutPt_end hst r⟩))

/-- **H2 + H3 ⇒ `f + P_iP_j` is strictly right of `c`** (mrw. 2052–2055).  Its south tail
`L_{m₀} + (s+1)·P_iP_j` lies east of `l^i` and avoids `c` (H3), so it is strictly right
(G1.18-cal); the finite part avoids `c` (H3) and keeps the parity (G1.6). -/
theorem OrdinaryState.fw_strictRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {z : ℤ} (hz : z ≤ 0) :
    h.cut.StrictRight (f z + shiftPt P i j 1) := by
  have hv := h.vector_east
  have heast := hm.eligible.east
  have hcut := hst.shape.cutoff_nonpos
  have htail : ∀ r : ℕ, h.cut.StrictRight (f (a - r) + shiftPt P i j 1) := by
    intro r
    refine south_strictRight h.cut rfl rfl ?_ ?_
    · rw [h.cut_X0, hst.shape.tail_pt r]
      simp only [Prod.fst_add]
      rw [hst.shape.fa_fst]
      have : 0 ≤ (s : ℤ) * (pathPos P j 0 - pathPos P i 0) :=
        mul_nonneg (by positivity) (by omega)
      simp only [shiftPt]
      linarith
    · intro r'
      have e : (((f (a - r) + shiftPt P i j 1).1, (f (a - r) + shiftPt P i j 1).2 - r') : Point) =
          f (a - ((r + r' : ℕ) : ℤ)) + shiftPt P i j 1 := by
        rw [hst.shape.tail_pt r, hst.shape.tail_pt (r + r')]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add]; push_cast; ring
      rw [e]
      exact hst.sep1 (by omega)
  rcases le_or_gt z a with hza | hza
  · have := htail (a - z).toNat
    rwa [show a - ((a - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - a).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a + r) + shiftPt P i j 1)
        (f (a + (r + 1 : ℕ)) + shiftPt P i j 1) := by
      intro r hr
      apply unitStep_add
      have := hst.shape.step (a + r) (by omega)
      rwa [show a + ((r + 1 : ℕ) : ℤ) = a + r + 1 by push_cast; ring]
    have hpar := h.cut.pointParity_walk (fun r => f (a + r) + shiftPt P i j 1) n hstep
      (fun r hr => hst.sep1 (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a + (n : ℤ) = z by omega] at hpar
    exact ⟨hst.sep1 hz, by rw [hpar]; exact h0.2⟩

/-- The reversed translated interval `E[P_{u..m}] + w` (core parameters `[A, A + M)`) is
strictly right of `c` (H4: it meets `c` only at its end `P_v`). -/
theorem OrdinaryState.R2_strictRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {n : ℕ} (h1 : (-a).toNat ≤ n)
    (h2 : n < (-a).toNat + 4 * (m - u)) :
    h.cut.StrictRight (sideFn P i j k u m v a f n) := by
  have hk := h.lt_len
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hoff : ∀ r ≤ n - (-a).toNat, ¬h.cut.OnCut (sideFn P i j k u m v a f ((-a).toNat + r)) := by
    intro r hr hon
    rw [sideFn_R2 hst (by omega) (by omega)] at hon
    have hx := hst.contact.cut_once _ ⟨_, by omega, by omega, rfl⟩ hon
    rw [← hst.uv, ← embPt_tile P (by omega)] at hx
    have := embPt_inj P (by omega) (by omega) (add_right_cancel hx)
    omega
  have hpar := h.cut.pointParity_walk (fun r => sideFn P i j k u m v a f ((-a).toNat + r))
    (n - (-a).toNat) (fun r hr => sideFn_step hst _ (by unfold sideLen; omega)) hoff
    (n - (-a).toNat) le_rfl
  simp only [add_zero] at hpar
  rw [show (-a).toNat + (n - (-a).toNat) = n by omega] at hpar
  have h0 : sideFn P i j k u m v a f (-a).toNat = f 0 + shiftPt P i j 1 := by
    rw [sideFn_R1 le_rfl, show a + ((-a).toNat : ℤ) = 0 by have := hst.toNat_cutoff; omega]
  rw [h0] at hpar
  have hoffn := hoff (n - (-a).toNat) le_rfl
  rw [show (-a).toNat + (n - (-a).toNat) = n by omega] at hoffn
  exact ⟨hoffn, by rw [hpar]; exact (hst.fw_strictRight hm le_rfl).2⟩

/-- **Row 36d, edge containment (NEW-7 producer)**: every cut edge of `h_n` is a cut edge of
`c` or has both flanking cells right of `c` (the hypothesis of G1.11). -/
theorem IsShield.sideCut_inClosedRight (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) : h.cut.CurveInClosedRight (h.sideCut hst) := by
  rintro e ⟨t, he⟩
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  have hR : ∀ p q, e.Traverses p q → h.cut.StrictRight q → h.cut.RightEdge e := by
    intro p q hpq hq
    obtain ⟨f1, f2, -⟩ := h.cut.flank_parity_of_offcut hpq hq.1
    exact Or.inr ⟨by unfold TwoEndedCut.RightCell; rw [f1]; exact hq.2,
      by unfold TwoEndedCut.RightCell; rw [f2]; exact hq.2⟩
  have hswap : e.Traverses ((h.sideCut hst).cutPt (t + 1)) ((h.sideCut hst).cutPt t) := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  rcases lt_or_ge t ((-a).toNat : ℤ) with h1 | h1
  · apply hR _ _ he
    rcases le_or_gt (t + 1) 0 with h2 | h2
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, t + 1 = -(r : ℤ) := ⟨(-(t + 1)).toNat, by omega⟩
      rw [hr, h.sideCut_cutPt_neg hst]
      exact hst.fw_strictRight hm (by omega)
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, t + 1 = n := ⟨(t + 1).toNat, by omega⟩
      rw [hn, h.sideCut_cutPt_core hst (by unfold sideLen; omega), sideFn_R1 (by omega)]
      exact hst.fw_strictRight hm (by omega)
  rcases lt_or_ge t (((-a).toNat + 4 * (m - u) : ℕ) : ℤ) with h2 | h2
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    apply hR _ _ hswap
    rw [hn, h.sideCut_cutPt_core hst (by unfold sideLen; omega)]
    exact hst.R2_strictRight hm (by omega) (by omega)
  rcases lt_or_ge t (sideLen k u m v a : ℤ) with h3 | h3
  · left
    obtain ⟨n, hn⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    have hnL : n < sideLen k u m v a := by omega
    unfold sideLen at hnL
    refine ⟨((4 * v + (n - (-a).toNat - 4 * (m - u)) - (4 * i + 2) : ℕ) : ℤ), ?_⟩
    rw [h.cutPt_embPt (by omega) (by omega),
      show (((4 * v + (n - (-a).toNat - 4 * (m - u)) - (4 * i + 2) : ℕ) : ℤ) + 1) =
        ((4 * v + (n + 1 - (-a).toNat - 4 * (m - u)) - (4 * i + 2) : ℕ) : ℤ) by omega,
      h.cutPt_embPt (by omega) (by omega)]
    have e1 := h.sideCut_cutPt_core hst (n := n) (by unfold sideLen; omega)
    have e2 := h.sideCut_cutPt_core hst (n := n + 1) (by unfold sideLen; omega)
    rw [sideFn_R3 hst (by omega)] at e1 e2
    rw [hn, e1, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, e2] at he
    exact he
  · left
    obtain ⟨r, hr⟩ : ∃ r : ℕ, t = (sideLen k u m v a : ℤ) + r :=
      ⟨(t - sideLen k u m v a).toNat, by omega⟩
    refine ⟨h.cut.m + r, ?_⟩
    rw [hr, h.sideCut_cutPt_end hst,
      show (sideLen k u m v a : ℤ) + r + 1 = (sideLen k u m v a : ℤ) + ((r + 1 : ℕ) : ℤ) by
        push_cast; ring, h.sideCut_cutPt_end hst] at he
    rw [show ((h.cut.m : ℤ) + r + 1) = (h.cut.m : ℤ) + ((r + 1 : ℕ) : ℤ) by push_cast; ring]
    exact he

/-- **Row 36d** (I4, mrw. 2016–2097; F2 §1.1).  `H_n ⊆ C`, and a micro point of
`E[P_{i+1..k}]` lies in `H_n` iff it lies in `E[P_{v..k}]`. -/
theorem IsShield.side_facts (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) :
    (∀ x, (h.sideCut hst).ClosedRight x → h.cut.ClosedRight x) ∧
      ∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k →
        ((h.sideCut hst).ClosedRight (embPt P t) ↔ 4 * v ≤ t) := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  set σ := h.sideCut hst
  -- a cell left of both cuts
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (∀ t ≤ h.cut.m, B ≤ (h.cut.core.pt t).1) ∧
      ∀ t ≤ σ.m, B ≤ (σ.core.pt t).1 := by
    refine ⟨-(∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1| +
      ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1|), fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := Finset.single_le_sum (f := fun t => |(h.cut.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (h.cut.core.pt t).1
      linarith
    · have h1 := Finset.single_le_sum (f := fun t => |(σ.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (σ.core.pt t).1
      linarith
  have hwc : h.cut.LeftCell (B - 1, 0) :=
    (h.cut.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => by have := hB.1 t ht; dsimp only; omega)
  have hws : σ.LeftCell (B - 1, 0) :=
    (σ.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => by have := hB.2 t ht; dsimp only; omega)
  have hmix : h.cut.d0 ≠ h.cut.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  have hmixs : σ.d0 ≠ σ.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  have nest := h.cut.g1_11 σ hmix hmixs (h.sideCut_inClosedRight hm hst) _ hwc hws
  refine ⟨nest.2.2.1, fun t h1 h2 => ⟨fun hR => ?_, fun hv => ?_⟩⟩
  · by_contra hlt
    push_neg at hlt
    have hon : h.cut.OnCut (embPt P t) := h.onCut_embPt (by omega) (by omega)
    have hnot : ¬σ.OnCut (embPt P t) := by
      intro hs
      rcases h.sideCut_onCut hst hs with ⟨z, hz, e⟩ | ⟨t', h1', h2', e⟩ | ⟨t', h1', h2', e⟩ |
          ⟨r, hr, e⟩
      · exact hst.sep1 hz (e ▸ hon)
      · have hx := hst.contact.cut_once _ ⟨t', h1', h2', e⟩ hon
        rw [← embPt_tile P (by omega)] at hx
        have := embPt_inj P (by omega) (by omega) hx
        omega
      · have := embPt_inj P (by omega) (by omega) e
        omega
      · rw [← h.cutPt_embPt (by omega) (by omega)] at e
        have := h.cut.cutPt_injective e
        rw [h.cut_m] at this
        omega
    have hL := nest.2.2.2.2 _ hon hnot
    rcases hR with hR | hR
    · exact hnot hR
    · have e := hL.2.symm.trans hR.2
      have hz : ∀ x : ZMod 2, x ≠ x + 1 := by decide
      exact hz _ e
  · left
    refine ⟨((((-a).toNat + 4 * (m - u) + (t - 4 * v)) : ℕ) : ℤ), ?_⟩
    rw [h.sideCut_cutPt_core hst (by unfold sideLen; omega), sideFn_R3 hst (by omega)]
    congr 1
    omega

end Cut

end MRW20

end Tile



end

-- source: Tile.MRW20.Init
section

namespace Tile

namespace MRW20

namespace Init

open Geometry Geometry.Planar ATAM ATAM.Paths Route TwoWay

variable {Label : Type*} [DecidableEq Label]

theorem rv_eq {r : List (Position 2)} {n : ℕ} (hn : n < r.length) : rv r n = r[n] := by
  unfold rv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem rv_zero (h : IsShield S P i j k) : rv (cutRoute h) 0 = pathPos P (i + 1) := by
  obtain ⟨rest, hr⟩ := cutRoute_head h
  rw [hr]; rfl

/-- **Row 35, `v₀ ≥ j + 1`** (mrw. 1899–1901 in the paper's case analysis; here direct):
given row 33, every translated route vertex is in `D`, and Claim 3.12 puts `P_{0..j}` strictly
left of `d`. -/
theorem contact_ge_succ_j (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h33 : TranslatedRouteInD h) {a v : ℕ}
    (ha : a < (cutRoute h).length) (hc : Contact h a v) : j + 1 ≤ v := by
  obtain ⟨-, -, e⟩ := hc
  have hD := h33.vertex (List.getElem_mem ha)
  rw [← rv_eq ha, e] at hD
  by_contra hlt
  exact not_closedRight_of_strictLeft _ ((h.claim312 ⟨parent, hP⟩).2 v (by omega)) hD

section Crossing

theorem segPt_rev (A B : Position 2) {l : ℕ} (hl : l ≤ 4) : segPt B A l = segPt A B (4 - l) := by
  simp only [segPt, Prod.mk.injEq]
  constructor <;> (push_cast [Nat.cast_sub hl]; ring)

theorem segPt_interior_ne {A B : Position 2} (hAB : Adjacent A B) {l : ℕ} (hl1 : 1 ≤ l)
    (hl3 : l ≤ 3) (X : Position 2) : segPt A B l ≠ scale4Position X := by
  intro e
  rcases segPt_cases hAB with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ <;>
    rw [e'] at e <;> simp only [scale4Position, Prod.mk.injEq] at e <;> omega

/-- Edges of the route off `P_i` are source bonds of one of the two copies, in either
orientation. -/
theorem bond_cases (h : IsShield S P i j k) {y x : Position 2} (he : GraphEdge P i j k y x)
    (hy : y ≠ pathPos P i) (hx : x ≠ pathPos P i) :
    (∃ a, i + 1 ≤ a ∧ a < k ∧ ((y = pathPos P a ∧ x = pathPos P (a + 1)) ∨
      (y = pathPos P (a + 1) ∧ x = pathPos P a))) ∨
    ∃ a, j + 1 ≤ a ∧ a < k ∧
      ((y = Position.translate (backShift P i j) (pathPos P a) ∧
          x = Position.translate (backShift P i j) (pathPos P (a + 1))) ∨
        (y = Position.translate (backShift P i j) (pathPos P (a + 1)) ∧
          x = Position.translate (backShift P i j) (pathPos P a))) := by
  rcases he with hE | ⟨n, hn1, hn2, hE⟩ | ⟨n, hn1, hn2, hE⟩
  · rcases Sym2.eq_iff.mp hE with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact absurd rfl hy
    · exact absurd rfl hx
  · exact Or.inl ⟨n, hn1, hn2, Sym2.eq_iff.mp hE⟩
  · exact Or.inr ⟨n, hn1, hn2, Sym2.eq_iff.mp hE⟩

end Crossing

section Run

/-- Between the last contact `a` and `b`, every route edge is an original source bond
(`R_{a+1..b}` has no translated vertex, so no translated edge enters it). -/
theorem contact_step (h : IsShield S P i j k) {a b : ℕ} (hb : b < (cutRoute h).length)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) {s : ℕ} (has : a ≤ s) (hsb : s < b) :
    ∃ n, i + 1 ≤ n ∧ n < k ∧
      ((rv (cutRoute h) s = pathPos P n ∧ rv (cutRoute h) (s + 1) = pathPos P (n + 1)) ∨
        (rv (cutRoute h) s = pathPos P (n + 1) ∧ rv (cutRoute h) (s + 1) = pathPos P n)) := by
  have hij := h.lt_ij
  obtain ⟨-, hch, hvert, -⟩ := cutRoute_facts h
  have he := List.isChain_iff_getElem.mp hch s (by omega)
  rw [← rv_eq (by omega), ← rv_eq (by omega)] at he
  have hm1 : rv (cutRoute h) s ∈ cutRoute h := by rw [rv_eq (by omega)]; exact List.getElem_mem _
  have hm2 : rv (cutRoute h) (s + 1) ∈ cutRoute h := by
    rw [rv_eq (by omega)]; exact List.getElem_mem _
  rcases bond_cases h he (hvert _ hm1).2 (hvert _ hm2).2 with ⟨n, h1, h2, hyx⟩ | ⟨n, h1, h2, hyx⟩
  · exact ⟨n, h1, h2, hyx⟩
  · exfalso
    obtain ⟨n', hn1, hn2, hx⟩ : ∃ n', j + 1 ≤ n' ∧ n' ≤ k ∧
        rv (cutRoute h) (s + 1) = Position.translate (backShift P i j) (pathPos P n') := by
      rcases hyx with ⟨-, hx⟩ | ⟨-, hx⟩
      · exact ⟨n + 1, by omega, by omega, hx⟩
      · exact ⟨n, h1, by omega, hx⟩
    exact hnc (s + 1) (by omega) (by omega) n' ⟨by omega, hn2, by rw [hx]; exact fwd_back _⟩

/-- **Claim 3.15 (mrw. 1839–1846): `R_{a..b}` is a run of `P` ending at `P_{m₀}`.**  Reading back
from `R_b = P_{m₀}`, the route vertices `R_{b−d}`, `d ≤ b − a`, are `P_{m₀−d}` for all `d`, or
`P_{m₀+d}` for all `d` (simplicity of `r̂` forbids turning back).  The paper's `u₀ < m₀` (first
alternative) is Claim 3.10 (row 29). -/
theorem contact_run (h : IsShield S P i j k) {a b m₀ : ℕ} (hb : b < (cutRoute h).length)
    (hab : a < b) (hrb : rv (cutRoute h) b = pathPos P m₀) (hm0 : m₀ ≤ k)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) :
    (∀ d, d ≤ b - a → i + 1 ≤ m₀ - d ∧ d ≤ m₀ ∧ rv (cutRoute h) (b - d) = pathPos P (m₀ - d)) ∨
      ∀ d, d ≤ b - a → m₀ + d ≤ k ∧ rv (cutRoute h) (b - d) = pathPos P (m₀ + d) := by
  have hk := h.lt_len
  have hnd := (cutRoute_facts h).1
  have rvinj : ∀ s s', s < (cutRoute h).length → s' < (cutRoute h).length →
      rv (cutRoute h) s = rv (cutRoute h) s' → s = s' := fun s s' hs hs' e => by
    rw [rv_eq hs, rv_eq hs'] at e; exact hnd.getElem_inj_iff.mp e
  -- the predecessor of `P_c` on the run is `P_{c−1}` or `P_{c+1}`
  have pred : ∀ s, a ≤ s → s < b → ∀ c, c ≤ k → rv (cutRoute h) (s + 1) = pathPos P c →
      (i + 1 ≤ c - 1 ∧ 1 ≤ c ∧ rv (cutRoute h) s = pathPos P (c - 1)) ∨
        (c + 1 ≤ k ∧ rv (cutRoute h) s = pathPos P (c + 1)) := by
    intro s has hsb c hc e
    obtain ⟨n, h1, h2, hyx⟩ := contact_step h hb hnc has hsb
    rcases hyx with ⟨hy, hx⟩ | ⟨hy, hx⟩
    · have : c = n + 1 := pathPos_inj P (by omega) (by omega) (e.symm.trans hx)
      left; subst this; exact ⟨by omega, by omega, by rw [hy]; rfl⟩
    · have : c = n := pathPos_inj P (by omega) (by omega) (e.symm.trans hx)
      right; subst this; exact ⟨by omega, hy⟩
  have hb1 : rv (cutRoute h) (b - 1 + 1) = pathPos P m₀ := by
    rw [show b - 1 + 1 = b by omega]; exact hrb
  rcases pred (b - 1) (by omega) (by omega) m₀ hm0 hb1 with ⟨hc1, hc2, hdec⟩ | ⟨hc1, hinc⟩
  · left
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
        · refine ⟨?_, by omega, by simpa using hrb⟩
          omega
        · exact ⟨hc1, hc2, hdec⟩
      · obtain ⟨-, i1, e1⟩ := ih (d - 1) (by omega) (by omega)
        obtain ⟨-, -, e2⟩ := ih (d - 2) (by omega) (by omega)
        rcases pred (b - d) (by omega) (by omega) (m₀ - (d - 1)) (by omega)
          (by rw [show b - d + 1 = b - (d - 1) by omega]; exact e1) with ⟨h1, h2, h3⟩ | ⟨-, h3⟩
        · exact ⟨by omega, by omega, by rw [h3]; congr 1; omega⟩
        · exfalso
          have := rvinj (b - d) (b - (d - 2)) (by omega) (by omega)
            (by rw [h3, e2]; congr 1; omega)
          omega
  · right
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
        · exact ⟨by omega, by simpa using hrb⟩
        · exact ⟨hc1, hinc⟩
      · obtain ⟨i1, e1⟩ := ih (d - 1) (by omega) (by omega)
        obtain ⟨-, e2⟩ := ih (d - 2) (by omega) (by omega)
        rcases pred (b - d) (by omega) (by omega) (m₀ + (d - 1)) i1
          (by rw [show b - d + 1 = b - (d - 1) by omega]; exact e1) with ⟨-, -, h3⟩ | ⟨h1, h3⟩
        · exfalso
          have := rvinj (b - d) (b - (d - 2)) (by omega) (by omega)
            (by rw [h3, e2]; congr 1; omega)
          omega
        · exact ⟨by omega, by rw [h3]; congr 1; omega⟩

/-- **Claim 3.15 (mrw. 1839–1846), the run is forward.**  With Claim 3.10 (row 29,
`claim_3_10_cutRoute`), the run `R_{a..b}` of `contact_run` reads `P_{m₀−(b−a)..m₀}` forward:
`R_{b−d} = P_{m₀−d}` for `d ≤ b − a`.  The backward alternative would put `P_{m₀+1}` before
`P_{m₀}` on `r̂`, an inversion. -/
theorem contact_run_forward (h : IsShield S P i j k) {a b m₀ : ℕ} (hb : b < (cutRoute h).length)
    (hab : a < b) (hrb : rv (cutRoute h) b = pathPos P m₀) (hm0 : m₀ ≤ k) (hlo : i + 1 ≤ m₀)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) :
    ∀ d, d ≤ b - a → i + 1 ≤ m₀ - d ∧ d ≤ m₀ ∧ rv (cutRoute h) (b - d) = pathPos P (m₀ - d) := by
  rcases contact_run h hb hab hrb hm0 hnc with hrun | hrun
  · exact hrun
  · exfalso
    obtain ⟨h1, e1⟩ := hrun 1 (by omega)
    have := claim_3_10_cutRoute h (a := b - 1) (b := b) (d := m₀ + 1) (e := m₀) (by omega) hb
      ⟨by omega, h1⟩ ⟨hlo, hm0⟩ (by rw [← rv_eq (by omega)]; exact e1)
      (by rw [← rv_eq hb]; exact hrb)
    omega

end Run

section Micro

/-- `segPt` commutes with translation. -/
theorem segPt_translate (w A B : Position 2) (l : ℕ) :
    segPt (Position.translate w A) (Position.translate w B) l = segPt A B l + scale4Position w := by
  simp only [segPt, Position.translate, scale4Position, Pi.add_apply, Prod.mk_add_mk,
    Prod.mk.injEq]
  constructor <;> ring

theorem adjacent_translate (w : Position 2) {A B : Position 2} (h : Adjacent A B) :
    Adjacent (Position.translate w A) (Position.translate w B) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, by simp only [Position.translate]; exact add_left_comm _ _ _⟩

/-- Two unit bonds with a common interior micro point are the same bond. -/
theorem segPt_same_bond {A B C D : Position 2} (hAB : Adjacent A B) (hCD : Adjacent C D)
    {l l' : ℕ} (hl1 : 1 ≤ l) (hl : l < 4) (hl1' : 1 ≤ l') (hl' : l' < 4)
    (e : segPt A B l = segPt C D l') : (A = C ∧ B = D ∧ l = l') ∨ (A = D ∧ B = C) := by
  have h1 := segPt_meet hAB hCD hl hl' e
  have e' : segPt B A (4 - l) = segPt D C (4 - l') := by
    rw [segPt_rev A B (by omega), segPt_rev C D (by omega),
      show 4 - (4 - l) = l by omega, show 4 - (4 - l') = l' by omega]
    exact e
  have h2 := segPt_meet hAB.symm hCD.symm (by omega) (by omega) e'
  have hne : A ≠ B := by
    rintro rfl
    rcases adjacent_coords hAB with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h0⟩ | ⟨-, h0⟩ <;> omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl ⟨rfl, rfl, segPt_index_inj hCD e⟩
  · exact absurd rfl hne
  · exact absurd rfl hne
  · exact Or.inr ⟨rfl, rfl⟩

/-- The micro point `t` of `E[P]` as a point of bond `⌊t/4⌋`. -/
theorem embPt_div (P : TypedPath 2 S.glue.interactionLaw) {t : ℕ}
    (ht : t / 4 + 1 < P.nodes.length) :
    embPt P t = segPt (pathPos P (t / 4)) (pathPos P (t / 4 + 1)) (t % 4) := by
  have := embPt_bond P ht (l := t % 4) (by omega)
  rwa [Nat.div_add_mod] at this

/-- **Micro contacts of the translated run with `E[P]` between the glues `i` and `k`.**
Let `i+1 ≤ u ≤ m ≤ k`, and suppose no tile `P_n`, `u < n ≤ m`, is translated onto a tile of
`P_{i+1..k}` (`hnc`) and `P_u + P_iP_j ≠ P_{i+1}` (`hnot`).  If the micro point `t ∈ [4u, 4m]`
of `E[P] + P_iP_j` equals the micro point `s ∈ [4i+2, 4k+2]` of `E[P]`, then either it is the
tile `P_u + P_iP_j = P_{s/4}` (`t = 4u`), or (exit) `P_u + P_iP_j = P_k`,
`P_{u+1} + P_iP_j = P_{k+1}` and the point is on the exit half bond `(4k, 4k+2]`. -/
theorem trans_core_contact (hk : k + 1 < P.nodes.length) {u m : ℕ} (hu : i + 1 ≤ u)
    (hum : u ≤ m) (hmk : m ≤ k)
    (hnc : ∀ n v, u < n → n ≤ m → i + 1 ≤ v → v ≤ k →
      Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P v)
    (hnot : Position.translate (fwdShift P i j) (pathPos P u) ≠ pathPos P (i + 1))
    {t s : ℕ} (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m) (hs1 : 4 * i + 2 ≤ s) (hs2 : s ≤ 4 * k + 2)
    (e : embPt P t + scale4Position (fwdShift P i j) = embPt P s) :
    (t = 4 * u ∧ s % 4 = 0 ∧ i + 1 ≤ s / 4 ∧ s / 4 ≤ k ∧
      Position.translate (fwdShift P i j) (pathPos P u) = pathPos P (s / 4)) ∨
    (u < m ∧ Position.translate (fwdShift P i j) (pathPos P u) = pathPos P k ∧
      Position.translate (fwdShift P i j) (pathPos P (u + 1)) = pathPos P (k + 1) ∧
      4 * k < s ∧ t = 4 * u + (s - 4 * k)) := by
  set w := fwdShift P i j with hw
  have hs := embPt_div P (t := s) (by omega)
  have hCD := pathPos_adjacent P (a := s / 4) (by omega)
  rcases eq_or_lt_of_le ht2 with htm | htm
  · -- the last tile `P_m + w`
    subst htm
    have e2 : segPt (pathPos P (s / 4)) (pathPos P (s / 4 + 1)) (s % 4) =
        scale4Position (Position.translate w (pathPos P m)) := by
      rw [← hs, ← e, embPt_tile P (by omega)]
      simp only [scale4Position, Position.translate, Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> ring
    obtain ⟨hl0, hx0, hx1⟩ := segPt_tile hCD (by omega) e2
    have hP' : pathPos P (s / 4) = Position.translate w (pathPos P m) := position2_ext hx0 hx1
    rcases eq_or_lt_of_le hum with rfl | hlt
    · exact Or.inl ⟨rfl, hl0, by omega, by omega, hP'.symm⟩
    · exact absurd hP'.symm (hnc m (s / 4) hlt le_rfl (by omega) (by omega))
  · have hc : t / 4 + 1 < P.nodes.length := by omega
    have ht := embPt_div P hc
    have hAB := adjacent_translate w (pathPos_adjacent P hc)
    have e1 : segPt (Position.translate w (pathPos P (t / 4)))
        (Position.translate w (pathPos P (t / 4 + 1))) (t % 4) =
        segPt (pathPos P (s / 4)) (pathPos P (s / 4 + 1)) (s % 4) := by
      rw [segPt_translate, ← ht, e, hs]
    rcases Nat.eq_zero_or_pos (t % 4) with hl0 | hl0
    · rw [hl0, segPt_zero] at e1
      obtain ⟨hl0', hx0, hx1⟩ := segPt_tile hCD (by omega) e1.symm
      have hP' : pathPos P (s / 4) = Position.translate w (pathPos P (t / 4)) :=
        position2_ext hx0 hx1
      rcases eq_or_lt_of_le (show u ≤ t / 4 by omega) with hu' | hlt
      · left
        refine ⟨by omega, hl0', by omega, by omega, ?_⟩
        rw [hu', hP']
      · exact absurd hP'.symm (hnc (t / 4) (s / 4) hlt (by omega) (by omega) (by omega))
    · rcases Nat.eq_zero_or_pos (s % 4) with hs0 | hs0
      · rw [hs0, segPt_zero] at e1
        exact absurd e1 (segPt_interior_ne hAB hl0 (by omega) _)
      rcases segPt_same_bond hAB hCD hl0 (by omega) hs0 (by omega) e1 with
        ⟨hA, hB, hll⟩ | ⟨hA, hB⟩
      · -- same orientation: `P_{c+1} + w = P_{c'+1}` forces `c' = k`
        by_cases hck : s / 4 + 1 ≤ k
        · exact absurd hB (hnc (t / 4 + 1) (s / 4 + 1) (by omega) (by omega) (by omega) hck)
        have hsk : s / 4 = k := by omega
        rw [hsk] at hA hB
        rcases eq_or_lt_of_le (show u ≤ t / 4 by omega) with hu' | hlt
        · right
          rw [← hu'] at hA hB
          exact ⟨by omega, hA, hB, by omega, by omega⟩
        · exact absurd hA (hnc (t / 4) k hlt (by omega) (by omega) le_rfl)
      · -- opposite orientation: `P_{c+1} + w = P_{c'}` forces `c' = i`
        by_cases hci : i + 1 ≤ s / 4
        · exact absurd hB (hnc (t / 4 + 1) (s / 4) (by omega) (by omega) hci (by omega))
        have hsi : s / 4 = i := by omega
        rw [hsi] at hA
        rcases eq_or_lt_of_le (show u ≤ t / 4 by omega) with hu' | hlt
        · rw [← hu'] at hA; exact absurd hA hnot
        · exact absurd hA (hnc (t / 4) (i + 1) hlt (by omega) le_rfl (by omega))

/-- **The translated run misses the open north ray `l^k`** (mrw. 1890–1895): this is the shield
condition `clear` (Definition 7(3)) translated by `P_iP_j`. -/
theorem trans_misses_north (h : IsShield S P i j k) {u m t : ℕ} (hu : i + 1 ≤ u) (hmk : m ≤ k)
    (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m) :
    ¬OnOpenRay (glueMid P k) north (embPt P t + scale4Position (fwdShift P i j)) := by
  have hk := h.lt_len
  have hik := h.lt_ik
  intro hray
  set a := (t - 1) / 4
  have ha : a + 1 < P.nodes.length := by omega
  have e := embPt_bond P ha (l := t - 4 * a) (by omega)
  rw [show 4 * a + (t - 4 * a) = t by omega] at e
  have hhit : SegmentHits (pathPos P a, pathPos P (a + 1)) (embPt P t) :=
    (segmentHits_iff (pathPos_adjacent P ha) _).mpr ⟨t - 4 * a, by omega, e⟩
  refine h.clear a (by omega) (by omega) (embPt P t) ?_ hhit
  rw [onOpenRay_north_iff] at hray ⊢
  obtain ⟨h1, h2⟩ := hray
  simp only [shieldBase, fwdShift, scale4Position, Prod.fst_add, Prod.snd_add, Pi.sub_apply]
    at h1 h2 ⊢
  constructor <;> linarith

/-- **The open south ray `l^i` is strictly left of `d`** (used for Claim 3.15, Conclusion 4).
Walk from `pos(P_i)` (strictly left of `d`, Claim 3.12) along bond `i` to `l^i(0)` and down
`l^i`: no point is on `d` (bond `i` is before glue `j` on `P`; `l^i` meets no bond of `P`
(visibility of glue `i`), is off the column of `l^j` (`x_i < x_j`), and does not meet `l^k`
(else `l^k` would pass through `l^i(0)`, a point of bond `i`)), so the side parity is constant. -/
theorem ray_i_strictLeft_cutD (h : IsShield S P i j k) (hP : ProduciblePath S P) {x : Point}
    (hx : OnOpenRay (glueMid P i) south x) : h.cutD.StrictLeft x := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hv := h.vector_east
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  obtain ⟨-, hxj1, hyj1⟩ := (gluePoints_east_iff P j).mp h.east_j
  have hgm : glueMid P i = (4 * pathPos P i 0 + 2, 4 * pathPos P i 1) := by
    simp only [glueMid, scale4Midpoint, hx1, hy1, Prod.mk.injEq]; constructor <;> ring
  have hgj : (glueMid P j).1 = 4 * pathPos P j 0 + 2 := by
    simp only [glueMid, scale4Midpoint, hxj1]; ring
  rw [onOpenRay_south_iff, hgm] at hx
  obtain ⟨hxa, hxb⟩ := hx
  have hbi : ∀ n, n ≤ 4 → embPt P (4 * i + n) = (4 * pathPos P i 0 + n, 4 * pathPos P i 1) := by
    intro n hn
    rw [embPt_bond P (by omega) hn]
    simp only [segPt, hx1, hy1, Prod.mk.injEq]; constructor <;> ring
  have hadj := pathPos_adjacent P (a := i) (by omega)
  have hobs : ∀ a, a + 1 < P.nodes.length → (pathPos P a, pathPos P (a + 1)) ∈ obstacles S P :=
    fun a ha => pathObstacles_subset S P (bond_mem P ha)
  have Winj : ∀ t t', t ≤ 4 * (k + 1) → t' ≤ 4 * (k + 1) → embPt P t = embPt P t' → t = t' :=
    fun t t' ht ht' e => (e4_micro (positionPath P)).2.2.2 t t'
      (by rw [positionPath_length]; omega) (by rw [positionPath_length]; omega) e
  -- a core point of `d` is a point of a bond of `P` (index `≥ j`)
  have core_hits : ∀ s, 4 * j + 2 ≤ s → s ≤ 4 * k + 2 →
      SegmentHits (pathPos P ((s - 1) / 4), pathPos P ((s - 1) / 4 + 1)) (embPt P s) := by
    intro s h1 h2
    have e := embPt_bond P (c := (s - 1) / 4) (by omega) (l := s - 4 * ((s - 1) / 4)) (by omega)
    rw [show 4 * ((s - 1) / 4) + (s - 4 * ((s - 1) / 4)) = s by omega] at e
    exact (segmentHits_iff (pathPos_adjacent P (by omega)) _).mpr ⟨_, by omega, e⟩
  set N := (4 * pathPos P i 1 - x.2).toNat with hN
  let β : ℕ → Point := fun n =>
    if n ≤ 2 then embPt P (4 * i + n) else (4 * pathPos P i 0 + 2, 4 * pathPos P i 1 + 2 - n)
  have hβlo : ∀ n, n ≤ 2 → β n = (4 * pathPos P i 0 + n, 4 * pathPos P i 1) := by
    intro n hn; simp only [β, if_pos hn]; exact hbi n (by omega)
  have hβhi : ∀ n, 3 ≤ n → β n = (4 * pathPos P i 0 + 2, 4 * pathPos P i 1 + 2 - n) := by
    intro n hn; simp only [β, if_neg (show ¬n ≤ 2 by omega)]
  have hβx : β (N + 2) = x := by
    rw [hβhi _ (by omega)]
    ext
    · simp only; omega
    · simp only; push_cast; omega
  have hstep : ∀ n < N + 2, UnitStep (β n) (β (n + 1)) := by
    intro n hn
    rcases (by omega : n + 1 ≤ 2 ∨ n = 2 ∨ 3 ≤ n) with h1 | rfl | h1
    · rw [hβlo n (by omega), hβlo (n + 1) h1]
      dsimp only [UnitStep]; push_cast; omega
    · rw [hβlo 2 le_rfl, hβhi 3 le_rfl]
      dsimp only [UnitStep]; push_cast; omega
    · rw [hβhi n h1, hβhi (n + 1) (by omega)]
      dsimp only [UnitStep]; push_cast; omega
  have hoff : ∀ n ≤ N + 2, ¬h.cutD.OnCut (β n) := by
    intro n hn hon
    rcases glueCut_onCut hon with ⟨s, h1, h2, he⟩ | hr | hr
    · change embPt P s = β n at he
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · have e' : embPt P s = embPt P (4 * i + n) := by
          rw [he]; simp only [β, if_pos (show n ≤ 2 by omega)]
        have := Winj s (4 * i + n) (by omega) (by omega) e'
        omega
      · refine h.vis_i.2 _ (hobs _ (by omega)) (embPt P s) ?_ (core_hits s h1 h2)
        have hgm' : scale4Midpoint (pathPos P i) (pathPos P (i + 1)) =
            (4 * pathPos P i 0 + 2, 4 * pathPos P i 1) := hgm
        rw [onOpenRay_south_iff, hgm', he, hβhi n h3]
        constructor
        · rfl
        · simp only; push_cast; omega
    · rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at hr
      have hr' := ((onOpenRay_south_iff _ _).mp hr).1
      change (β n).1 = (glueMid P j).1 at hr'
      rw [hgj] at hr'
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · rw [hβlo n (by omega)] at hr'; simp only at hr'; omega
      · rw [hβhi n h3] at hr'; simp only at hr'; omega
    · rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · refine h.vis_k.2 _ (hobs i (by omega)) (β n) hr ?_
        rw [hβlo n (by omega), ← hbi n (by omega)]
        have e := embPt_bond P (c := i) (by omega) (l := n) (by omega)
        exact (segmentHits_iff hadj _).mpr ⟨n, by omega, e⟩
      · have hr2 := (onOpenRay_north_iff _ _).mp hr
        rw [hβhi n h3] at hr2
        obtain ⟨r1, r2⟩ := hr2
        simp only at r1 r2
        refine h.vis_k.2 _ (hobs i (by omega)) (glueMid P i) ?_ (hits_mid hadj)
        rw [onOpenRay_north_iff, hgm]
        constructor
        · simp only; omega
        · simp only; push_cast at r2; omega
  have hw := h.cutD.pointParity_walk β (N + 2) hstep hoff
  have h0 : β 0 = scale4Position (pathPos P i) := by
    simp only [β, if_pos (show (0 : ℕ) ≤ 2 by omega), add_zero]
    exact embPt_tile P (by omega)
  have hl := ((h.claim312 hP).2 i hij.le).2
  refine ⟨?_, ?_⟩
  · rw [← hβx]; exact hoff _ le_rfl
  · rw [← hβx, hw (N + 2) le_rfl, h0]; exact hl

/-- **The translated run misses the open south ray `l^i`**, given row 33: its micro points are
micro points of `E[r̂] + P_iP_j ⊆ D`, and `l^i` is strictly left of `d`. -/
theorem run_misses_south (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (h33 : TranslatedRouteInD h) {a b u m : ℕ} (hb : b < (cutRoute h).length)
    (hbam : u + (b - a) = m) (hab : a ≤ b) (hmk : m ≤ k)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    {t : ℕ} (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m) :
    ¬OnOpenRay (glueMid P i) south (embPt P t + scale4Position (fwdShift P i j)) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  intro hray
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  have hcol := ((onOpenRay_south_iff _ _).mp hray).1
  simp only [glueMid, scale4Midpoint, hx1, Prod.fst_add, scale4Position] at hcol
  -- the point is interior to a bond: `t mod 4 ≠ 0`, so `t < 4m`
  have hc : t / 4 + 1 < P.nodes.length := by omega
  have ht := embPt_div P hc
  have hcol' := hcol
  rw [ht] at hcol'
  have hl : t % 4 ≠ 0 := by
    intro h0
    rw [h0, segPt_zero] at hcol'
    simp only [scale4Position] at hcol'
    omega
  have htm : t / 4 < m := by omega
  set c := t / 4 - u
  have hd1 := hrun c (by omega)
  have hd2 := hrun (c + 1) (by omega)
  rw [show u + c = t / 4 by omega] at hd1
  rw [show u + (c + 1) = t / 4 + 1 by omega, ← add_assoc] at hd2
  have hlen : a + c + 1 < (cutRoute h).length := by omega
  have hemb : EmbPt (translatedRoute P i j (cutRoute h))
      (embPt P t + scale4Position (fwdShift P i j)) := by
    right
    refine ⟨(Position.translate (fwdShift P i j) (pathPos P (t / 4)),
      Position.translate (fwdShift P i j) (pathPos P (t / 4 + 1))), ?_, t % 4, by omega, ?_⟩
    · rw [List.mem_iff_getElem]
      refine ⟨a + c, by simp [translatedRoute]; omega, ?_⟩
      simp only [translatedRoute, List.getElem_zip, List.getElem_tail, List.getElem_map]
      rw [← rv_eq (by omega), ← rv_eq hlen, hd1, hd2]
    · rw [segPt_translate, ← ht]
  have hD := h33.pts _ hemb
  exact not_closedRight_of_strictLeft h.cutD (ray_i_strictLeft_cutD h hP hray) hD

/-- The tile facts of the run data (`claim315_partial`): `P_u + P_iP_j = P_{v₀}`, no later tile
of the run is translated onto `P_{i+1..k}`, and `P_u + P_iP_j ≠ P_{i+1}`. -/
theorem run_facts (h : IsShield S P i j k) {a b u m v₀ : ℕ}
    (hbam : u + (b - a) = m) (hab : a ≤ b)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    (hc : Contact h a v₀) (hv : j + 1 ≤ v₀)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) :
    Position.translate (fwdShift P i j) (pathPos P u) = pathPos P v₀ ∧
      (∀ n v, u < n → n ≤ m → i + 1 ≤ v → v ≤ k →
        Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P v) ∧
      Position.translate (fwdShift P i j) (pathPos P u) ≠ pathPos P (i + 1) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hcu : Position.translate (fwdShift P i j) (pathPos P u) = pathPos P v₀ := by
    have e0 := hrun 0 (Nat.zero_le _)
    simp only [add_zero] at e0
    have := hc.2.2
    rwa [e0] at this
  refine ⟨hcu, ?_, ?_⟩
  · intro n v h1 h2 h3 h4 e
    apply hnc (a + (n - u)) (by omega) (by omega) v
    refine ⟨h3, h4, ?_⟩
    rw [hrun (n - u) (by omega), show u + (n - u) = n by omega]
    exact e
  · rw [hcu]
    intro e
    have := pathPos_inj P (by have := hc.2.1; omega) (by omega) e
    omega

end Micro

section Claim315

end Claim315

end Init

end MRW20

end Tile



end

-- source: Tile.MRW20.Confinement
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- A south ray whose column is west of the start column of a south/north cut and which avoids
the cut lies strictly left of it (G1.18-cal with `d = south`). -/
theorem south_strictLeft (κ : TwoEndedCut) (hd0 : κ.d0 = .negative)
    (hd1 : κ.d1 = .positive) {x : Point} (hX : x.1 < κ.X0)
    (hoff : ∀ r : ℕ, ¬κ.OnCut (x.1, x.2 - r)) : κ.StrictLeft x := by
  have hc : AxisSign.negative.coefficient = -1 := rfl
  have hoff' : ∀ n : ℕ, 1 ≤ n →
      ¬κ.OnCut (x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ)) := by
    intro n hn
    have e : ((x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ)) : Point) =
        (x.1, x.2 - ((n - 1 : ℕ) : ℤ)) :=
      Prod.ext rfl (by simp only [hc]; push_cast [Nat.cast_sub hn]; ring)
    rw [e]; exact hoff (n - 1)
  have hcal := κ.g1_18_cal (x.1, x.2 + 1) .negative (Or.inl hd0.symm) 1 (Or.inr rfl)
    (fun n => (x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ))) (fun _ => rfl)
    hoff' 1 le_rfl
  have hx : ((x.1, x.2 + 1 + AxisSign.negative.coefficient * ((1 : ℕ) : ℤ)) : Point) = x :=
    Prod.ext rfl (by simp only [hc]; push_cast; ring)
  simp only at hcal
  rw [hx] at hcal
  refine hcal.2.1.mpr ?_
  have hF : κ.farCount .negative (x.1, x.2 + 1).1 = 0 := by
    unfold TwoEndedCut.farCount
    rw [TwoEndedCut.ind_false _ (fun h => by have := h.2; dsimp only at this; omega),
      TwoEndedCut.ind_false _ (fun h => by have := h.1; rw [hd1] at this; cases this)]
    rfl
  rw [hF, (κ.g1_7.2.2.2.1) ⟨hd0, hd1⟩]

section Arith

variable {law : Model.InteractionLaw (GluePort Label)}

theorem shiftPt_add (P : TypedPath 2 law) (i j : ℕ) (p q : ℤ) :
    shiftPt P i j (p + q) = shiftPt P i j p + shiftPt P i j q := by
  refine Prod.ext ?_ ?_ <;> simp only [shiftPt, Prod.fst_add, Prod.snd_add] <;> ring

/-- `pos(P_b) + q·P_iP_j = pos(P_c)`, read on coordinates. -/
theorem transEq_iff (P : TypedPath 2 law) (i j b c : ℕ) (q : ℤ) :
    pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P c ↔
      pathPos P b 0 + q * (pathPos P j 0 - pathPos P i 0) = pathPos P c 0 ∧
        pathPos P b 1 + q * (pathPos P j 1 - pathPos P i 1) = pathPos P c 1 := by
  constructor
  · intro e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0 e1
    exact ⟨e0, e1⟩
  · rintro ⟨e0, e1⟩
    funext d
    fin_cases d
    · simpa using e0
    · simpa using e1

/-- Micro-point form of a translate equation. -/
theorem transEq_of_scale4 (P : TypedPath 2 law) (i j b c : ℕ) (q : ℤ)
    (e : scale4Position (pathPos P b) + shiftPt P i j q = scale4Position (pathPos P c)) :
    pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P c := by
  rw [transEq_iff]
  have e0 := congrArg Prod.fst e
  have e1 := congrArg Prod.snd e
  simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add] at e0 e1
  constructor <;> linarith

/-- A micro point of `E[P]` at a tile point has index `≡ 0 (mod 4)`. -/
theorem embPt_tile_index (P : TypedPath 2 law) {τ : ℕ} (hτ : τ < 4 * (P.nodes.length - 1))
    {p : Point} (hp : 4 ∣ p.1 ∧ 4 ∣ p.2) (e : embPt P τ = p) : τ % 4 = 0 := by
  have hq : τ / 4 + 1 < P.nodes.length := by omega
  have eb := embPt_bond P hq (l := τ % 4) (by omega)
  rw [Nat.div_add_mod] at eb
  rw [eb] at e
  subst e
  obtain ⟨⟨c0, h0⟩, ⟨c1, h1⟩⟩ := hp
  rcases segPt_cases (pathPos_adjacent P hq) with ⟨-, -, eq⟩ | ⟨-, -, eq⟩ | ⟨-, -, eq⟩ |
      ⟨-, -, eq⟩ <;> rw [eq] at h0 h1 <;> dsimp only at h0 h1 <;> omega

/-- **Shared bond.** Two non-tile micro points of `E[P]`, one translated by `q·P_iP_j`, coincide
only if the two bonds coincide (in the same or the opposite orientation). -/
theorem embPt_overlap (P : TypedPath 2 law) (i j : ℕ) (q : ℤ) {b c l l' : ℕ}
    (hb : b + 1 < P.nodes.length) (hc : c + 1 < P.nodes.length) (hl : 1 ≤ l ∧ l ≤ 3)
    (hl' : 1 ≤ l' ∧ l' ≤ 3)
    (e : embPt P (4 * b + l) + shiftPt P i j q = embPt P (4 * c + l')) :
    (pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P c ∧
        pathPos P (b + 1) + q • (pathPos P j - pathPos P i) = pathPos P (c + 1) ∧ l = l') ∨
      (pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P (c + 1) ∧
        pathPos P (b + 1) + q • (pathPos P j - pathPos P i) = pathPos P c ∧ l + l' = 4) := by
  rw [embPt_bond P hb (by omega), embPt_bond P hc (by omega)] at e
  simp only [transEq_iff]
  have e0 := congrArg Prod.fst e
  have e1 := congrArg Prod.snd e
  simp only [shiftPt, Prod.fst_add, Prod.snd_add] at e0 e1
  generalize q * (pathPos P j 0 - pathPos P i 0) = Q0 at *
  generalize q * (pathPos P j 1 - pathPos P i 1) = Q1 at *
  rcases segPt_cases (pathPos_adjacent P hb) with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ |
      ⟨a0, a1, ea⟩ <;>
    rcases segPt_cases (pathPos_adjacent P hc) with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ |
      ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
    rw [ea, ec] at e0 e1 <;> dsimp only at e0 e1 <;> omega

end Arith

section Confine

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- Points of `f` other than its end are off `h_n` (H2, H3, H4). -/
theorem OrdinaryState.f_off_side {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f)
    {z : ℤ} (hz : z < 0) : ¬(h.sideCut hst).OnCut (f z) := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hon2 : ¬h.cut.OnCut (f z) := fun hon => by
    have := (hst.inC z hz.le).2.mp hon; omega
  intro hs
  rcases h.sideCut_onCut hst hs with ⟨z', hz', e⟩ | ⟨t', h1, h2, e⟩ | ⟨t', h1, h2, e⟩ | ⟨r, hr, e⟩
  · have := (hst.sep 1 le_rfl).1 z' z hz' hz.le
    rw [Nat.cast_one] at this
    exact this e.symm
  · have hx := hst.contact.bdry_once _ ⟨t', h1, h2, e⟩ (Or.inl ⟨z, hz.le, rfl⟩)
    have hPv : h.cut.OnCut (scale4Position (pathPos P v)) := by
      rw [← embPt_tile P (by omega)]; exact h.onCut_embPt (by omega) (by omega)
    exact hon2 (by rw [hx]; exact hPv)
  · exact hon2 (e ▸ h.onCut_embPt (by omega) (by omega))
  · exact hon2 (e ▸ ⟨_, rfl⟩)

/-- **Row 36d/36f**: `f` without its end is strictly left of `h_n` (its south tail is west of
the tail of `f + w`). -/
theorem OrdinaryState.f_strictLeft {h : IsShield S P i j k}
    (hst : OrdinaryState h m₀ u m v s a f) {z : ℤ} (hz : z < 0) :
    (h.sideCut hst).StrictLeft (f z) := by
  have hv := h.vector_east
  have hcut := hst.shape.cutoff_nonpos
  set σ := h.sideCut hst
  have hX0 : σ.X0 = (f a).1 + 4 * (pathPos P j 0 - pathPos P i 0) := by
    unfold TwoEndedCut.X0
    rw [h.sideCut_pt hst (Nat.zero_le _), sideFn_R1 (Nat.zero_le _)]
    simp [shiftPt]
  have htail : ∀ r : ℕ, σ.StrictLeft (f (a - 1 - r)) := by
    intro r
    refine south_strictLeft σ rfl rfl ?_ ?_
    · rw [show a - 1 - (r : ℤ) = a - ((1 + r : ℕ) : ℤ) by push_cast; ring,
        hst.shape.tail_pt, hX0]
      dsimp only
      omega
    · intro r'
      have e : (((f (a - 1 - r)).1, (f (a - 1 - r)).2 - r') : Point) =
          f (a - ((1 + r + r' : ℕ) : ℤ)) := by
        rw [show a - 1 - (r : ℤ) = a - ((1 + r : ℕ) : ℤ) by push_cast; ring,
          hst.shape.tail_pt, hst.shape.tail_pt]
        refine Prod.ext rfl ?_
        dsimp only; push_cast; ring
      rw [e]
      exact hst.f_off_side (by omega)
  rcases le_or_gt z (a - 1) with hza | hza
  · have := htail (a - 1 - z).toNat
    rwa [show a - 1 - ((a - 1 - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - (a - 1)).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a - 1 + r)) (f (a - 1 + (r + 1 : ℕ))) := by
      intro r hr
      have := hst.shape.step (a - 1 + r) (by omega)
      rwa [show a - 1 + ((r + 1 : ℕ) : ℤ) = a - 1 + r + 1 by push_cast; ring]
    have hpar := σ.pointParity_walk (fun r => f (a - 1 + r)) n hstep
      (fun r hr => hst.f_off_side (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a - 1 + (n : ℤ) = z by omega] at hpar
    exact ⟨hst.f_off_side hz, by rw [hpar]; exact h0.2⟩

/-- `f ∩ H_n ⊆ {f 0}`, and `f 0 = P_m ∈ H_n` only if `v ≤ m`. -/
theorem OrdinaryState.f_closedRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {z : ℤ} (hz : z ≤ 0)
    (hR : (h.sideCut hst).ClosedRight (f z)) : z = 0 ∧ v ≤ m := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  rcases eq_or_lt_of_le hz with rfl | hz
  · rw [hst.f0] at hR
    have := ((h.side_facts hm hst).2 (4 * m) (by omega) (by omega)).mp hR
    exact ⟨rfl, by omega⟩
  · exact absurd hR (not_closedRight_of_strictLeft _ (hst.f_strictLeft hz))

/-- For `q ≥ 2`, `f + q·w` is strictly right of `h_n` (it avoids `h_n` by H3, and its south
tail is east of the tail of `f + w`). -/
theorem OrdinaryState.fq_strictRight {h : IsShield S P i j k}
    (hst : OrdinaryState h m₀ u m v s a f) {q : ℕ} (hq : 2 ≤ q) {z : ℤ} (hz : z ≤ 0) :
    (h.sideCut hst).StrictRight (f z + shiftPt P i j q) := by
  have hv := h.vector_east
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hcut := hst.shape.cutoff_nonpos
  set σ := h.sideCut hst
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  have hoff : ∀ z, z ≤ 0 → ¬σ.OnCut (f z + shiftPt P i j q) := by
    intro z hz hs
    have sep1 := (hst.sep (q - 1) (by omega)).1
    have sep2 := (hst.sep (q - 1) (by omega)).2 z hz
    have sep3 := (hst.sep q (by omega)).2 z hz
    rcases h.sideCut_onCut hst hs with ⟨z', hz', e⟩ | ⟨t', h1, h2, e⟩ | ⟨t', h1, h2, e⟩ |
        ⟨r, hr, e⟩
    · rw [hsplit, ← add_assoc] at e
      exact sep1 z z' hz hz' (add_right_cancel e)
    · rw [hsplit, ← add_assoc] at e
      exact sep2 (add_right_cancel e ▸ h.onCut_embPt (by omega) (by omega))
    · exact sep3 (e ▸ h.onCut_embPt (by omega) (by omega))
    · exact sep3 (e ▸ ⟨_, rfl⟩)
  have hX0 : σ.X0 = (f a).1 + 4 * (pathPos P j 0 - pathPos P i 0) := by
    unfold TwoEndedCut.X0
    rw [h.sideCut_pt hst (Nat.zero_le _), sideFn_R1 (Nat.zero_le _)]
    simp [shiftPt]
  have htail : ∀ r : ℕ, σ.StrictRight (f (a - r) + shiftPt P i j q) := by
    intro r
    refine south_strictRight σ rfl rfl ?_ ?_
    · rw [hX0, hst.shape.tail_pt]
      simp only [Prod.fst_add, shiftPt]
      have : (pathPos P j 0 - pathPos P i 0) ≤ (q : ℤ) * (pathPos P j 0 - pathPos P i 0) := by
        have : (1 : ℤ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
        nlinarith
      linarith
    · intro r'
      have e : (((f (a - r) + shiftPt P i j q).1, (f (a - r) + shiftPt P i j q).2 - r') : Point) =
          f (a - ((r + r' : ℕ) : ℤ)) + shiftPt P i j q := by
        rw [hst.shape.tail_pt r, hst.shape.tail_pt (r + r')]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add]; push_cast; ring
      rw [e]
      exact hoff _ (by omega)
  rcases le_or_gt z a with hza | hza
  · have := htail (a - z).toNat
    rwa [show a - ((a - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - a).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a + r) + shiftPt P i j q)
        (f (a + (r + 1 : ℕ)) + shiftPt P i j q) := by
      intro r hr
      apply unitStep_add
      have := hst.shape.step (a + r) (by omega)
      rwa [show a + ((r + 1 : ℕ) : ℤ) = a + r + 1 by push_cast; ring]
    have hpar := σ.pointParity_walk (fun r => f (a + r) + shiftPt P i j q) n hstep
      (fun r hr => hoff _ (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a + (n : ℤ) = z by omega] at hpar
    exact ⟨hoff z hz, by rw [hpar]; exact h0.2⟩

/-- **Row 36f, contact step.**  Under confinement of the translate `q − 1`, a point
`τ ∈ (4a, 4m]` of `E[P_{a..m}] + q·w` (`q ≥ 2`) on `h_n` forces the exit half-edge geometry
`P_a + q·w = P_k`, `P_{a+1} + q·w = P_{k+1}` and `τ ≤ 4a + 2`. -/
theorem OrdinaryState.contact_step {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    {q : ℕ} (hq : 2 ≤ q) (hprev : Confined h hst b (q - 1)) {τ : ℕ} (h1 : 4 * b < τ)
    (h2 : τ ≤ 4 * m) (hon : (h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q)) :
    (pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k ∧
      pathPos P (b + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1)) ∧
      τ ≤ 4 * b + 2 := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hub := hext.cand.1
  have hbm := hext.cand.2.1
  -- maximality: no contact `(b', q')` with `b' > b`
  have hmax : ∀ b' q' c : ℕ, b < b' → b' ≤ m → 1 ≤ q' → i + 1 ≤ c → c ≤ k →
      pathPos P b' + (q' : ℤ) • (pathPos P j - pathPos P i) = pathPos P c → False := by
    intro b' q' c hb' hb'm hq' hc1 hc2 e
    rcases hext.max b' q' c ⟨by omega, hb'm, hq', hc1, hc2, e⟩ with h | ⟨h, -⟩ <;> omega
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  have hlen : 4 * m < 4 * (P.nodes.length - 1) := by omega
  -- a point of the translate `q − 1` equal to `P_m = P_v` gives a contact `(τ/4, q − 1)`
  have hPm : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = scale4Position (pathPos P m) →
      False := by
    intro e
    have hτ : τ % 4 = 0 := by
      have e' : embPt P τ = scale4Position (pathPos P m) - shiftPt P i j ((q - 1 : ℕ) : ℤ) := by
        rw [← e]; simp
      refine embPt_tile_index P (by omega) ?_ e'
      simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
      exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _, by rw [← mul_sub]; exact dvd_mul_right _ _⟩
    have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [eb] at e
    exact hmax (τ / 4) (q - 1) m (by omega) (by omega) (by omega) (by omega) (by omega)
      (transEq_of_scale4 P i j _ _ _ e)
  rcases h.sideCut_onCut hst hon with ⟨z, hz, e⟩ | ⟨t', h1', h2', e⟩ | ⟨t', h1', h2', e⟩ |
      ⟨r, hr, e⟩
  · -- on `f + w`: the translate `q − 1` meets `f`
    rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    have hR := hprev τ (by omega) h2
    rw [e'] at hR
    obtain ⟨rfl, hvm⟩ := hst.f_closedRight hm hz hR
    rw [hst.shape.endpoint] at e'
    exact (hPm e').elim
  · -- on `E[P_{u..m}] + w`: the translate `q − 1` meets `E[P_{u..m}]`
    rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    have hR := hprev τ (by omega) h2
    rw [e'] at hR
    have ht' := ((h.side_facts hm hst).2 t' (by omega) (by omega)).mp hR
    have : t' = 4 * m := by omega
    rw [this, embPt_tile P (by omega)] at e'
    exact (hPm e').elim
  · -- on `E[P_{v..k}] ∪ [P_k, l^k(0)]`: shared tile or shared bond
    by_cases hτ : τ % 4 = 0
    · have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      rw [eb] at e
      have ht' : t' % 4 = 0 := by
        refine embPt_tile_index P (by omega) ?_ e.symm
        simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add]
        exact ⟨by rw [← mul_add]; exact dvd_mul_right _ _,
          by rw [← mul_add]; exact dvd_mul_right _ _⟩
      have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      rw [ec] at e
      exact (hmax (τ / 4) q (t' / 4) (by omega) (by omega) (by omega) (by omega) (by omega)
        (transEq_of_scale4 P i j _ _ _ e)).elim
    · by_cases ht' : t' % 4 = 0
      · exfalso
        have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
          rw [← embPt_tile P (by omega)]; congr 1; omega
        rw [ec] at e
        have e' : embPt P τ = scale4Position (pathPos P (t' / 4)) - shiftPt P i j q := by
          rw [← e]; simp
        refine hτ (embPt_tile_index P (by omega) ?_ e')
        simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
        exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _, by rw [← mul_sub]; exact dvd_mul_right _ _⟩
      · have eτ : τ = 4 * (τ / 4) + τ % 4 := (Nat.div_add_mod τ 4).symm
        have et : t' = 4 * (t' / 4) + t' % 4 := (Nat.div_add_mod t' 4).symm
        rw [eτ, et] at e
        rcases embPt_overlap P i j q (b := τ / 4) (c := t' / 4) (by omega) (by omega)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e with ⟨e1, e2, hl⟩ | ⟨e1, e2, hl⟩
        · by_cases hbb : τ / 4 = b
          · by_cases hck : t' / 4 = k
            · rw [hbb, hck] at e1 e2
              exact ⟨⟨e1, e2⟩, by omega⟩
            · exact (hmax (b + 1) q (t' / 4 + 1) (by omega) (by omega) (by omega) (by omega)
                (by omega) (hbb ▸ e2)).elim
          · exact (hmax (τ / 4) q (t' / 4) (by omega) (by omega) (by omega) (by omega)
              (by omega) e1).elim
        · exact (hmax (τ / 4 + 1) q (t' / 4) (by omega) (by omega) (by omega) (by omega)
            (by omega) e2).elim
  · -- on `l^k`: the translate `q − 1` meets `l^k + P_jP_i` above its base (Claim 3.4)
    rw [hsplit, ← add_assoc] at e
    have hR := (h.side_facts hm hst).1 _ (hprev τ (by omega) h2)
    have hray : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = shieldRayPt P i j k r := by
      have e2 : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) =
          h.cut.cutPt (h.cut.m + r) - shiftPt P i j 1 := by rw [← e]; simp
      rw [e2, h.cut.cutPt_ray1 (by omega)]
      have hc : h.cut.d1.coefficient = 1 := rfl
      have hend : (h.cut.X1, h.cut.y1) = glueMid P k := by
        rw [← h.cut_end, embPt_bond P hk (by norm_num : (2 : ℕ) ≤ 4)]
        simp only [glueMid, scale4Midpoint]
        rcases segPt_cases (pathPos_adjacent P hk) with ⟨e0, e1, eq⟩ | ⟨e0, e1, eq⟩ |
            ⟨e0, e1, eq⟩ | ⟨e0, e1, eq⟩ <;> rw [eq] <;> refine Prod.ext ?_ ?_ <;> dsimp only <;>
          push_cast <;> omega
      have hX := congrArg Prod.fst hend
      have hY := congrArg Prod.snd hend
      simp only at hX hY
      rw [hc]
      refine Prod.ext ?_ ?_ <;>
        simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
          Prod.snd_add, hX, hY] <;> push_cast <;> ring
    rw [hray] at hR
    exact absurd hR (not_closedRight_of_strictLeft _ ((h.claim34 r).2.2 hr))

end Confine

theorem scale4_of_transEq {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    (i j b c : ℕ) (q : ℤ) (e : pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P c) :
    scale4Position (pathPos P b) + shiftPt P i j q = scale4Position (pathPos P c) := by
  obtain ⟨e0, e1⟩ := (transEq_iff P i j b c q).mp e
  refine Prod.ext ?_ ?_ <;> simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add] <;>
    linarith

section Confine2

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- Micro points `t ∈ [4v, 4k + 2]` of `E[P]` are on `h_n`. -/
theorem IsShield.sideCut_onCut_E (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f)
    {t : ℕ} (h1 : 4 * v ≤ t) (h2 : t ≤ 4 * k + 2) : (h.sideCut hst).OnCut (embPt P t) := by
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  refine ⟨((((-a).toNat + 4 * (m - u) + (t - 4 * v)) : ℕ) : ℤ), ?_⟩
  rw [h.sideCut_cutPt_core hst (by unfold sideLen; omega), sideFn_R3 hst (by omega)]
  congr 1
  omega

/-- **Row 36f — confinement for all `q ≥ 1`** (I6, mrw. 2114–2225; repaired scope F2 §1.2:
`q = 1` included, exit half-edge case (e) included).  For the extremal contact `(b, t, m')` of
an ordinary state, every translate `E[P_{b..m}] + q·P_iP_j`, `q ≥ 1`, lies in `H_n`. -/
theorem IsShield.confinement (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ}
    (hext : ExtremalContact P i j k u m b t m') : ∀ q : ℕ, 1 ≤ q → Confined h hst b q := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hub := hext.cand.1
  have hbm := hext.cand.2.1
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq τ h1 h2
    rcases eq_or_lt_of_le hq with rfl | hq2
    · -- `q = 1`: the translate is part of `h_n`
      left
      refine ⟨((((-a).toNat + (4 * m - τ)) : ℕ) : ℤ), ?_⟩
      rw [h.sideCut_cutPt_core hst (by unfold sideLen; omega), sideFn_R2 hst (by omega) (by omega)]
      simp only [Nat.cast_one]
      congr 2
      omega
    · have hprev : Confined h hst b (q - 1) := ih (q - 1) (by omega) (by omega)
      by_cases hon : (h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q)
      · exact Or.inl hon
      · -- every later point of the translate is off `h_n`
        have hoff : ∀ τ', τ ≤ τ' → τ' ≤ 4 * m →
            ¬(h.sideCut hst).OnCut (embPt P τ' + shiftPt P i j q) := by
          intro τ' h1' h2' hon'
          rcases eq_or_lt_of_le (show 4 * b ≤ τ' by omega) with heq | hlt
          · exact hon (by rw [show τ = τ' by omega]; exact hon')
          · obtain ⟨⟨eA, eB⟩, hτ'⟩ := hst.contact_step hm hext (by omega) hprev hlt h2' hon'
            apply hon
            obtain ⟨eA0, eA1⟩ := (transEq_iff P i j _ _ _).mp eA
            obtain ⟨eB0, eB1⟩ := (transEq_iff P i j _ _ _).mp eB
            have e : embPt P τ + shiftPt P i j q = embPt P (4 * k + (τ - 4 * b)) := by
              rw [show τ = 4 * b + (τ - 4 * b) by omega, embPt_bond P (by omega) (by omega),
                embPt_bond P hk (by omega), show 4 * b + (τ - 4 * b) - 4 * b = τ - 4 * b by omega]
              refine Prod.ext ?_ ?_ <;> simp only [segPt, shiftPt, Prod.fst_add, Prod.snd_add]
              · rw [← eA0, ← eB0]; ring
              · rw [← eA1, ← eB1]; ring
            rw [e]
            exact h.sideCut_onCut_E hst (by omega) (by omega)
        -- walk from `P_m + q·w = f 0 + q·w` back to `τ`
        have hstep : ∀ r < 4 * m - τ, UnitStep (embPt P (4 * m - r) + shiftPt P i j q)
            (embPt P (4 * m - (r + 1)) + shiftPt P i j q) := by
          intro r hr
          apply unitStep_add
          rw [show 4 * m - r = 4 * m - (r + 1) + 1 by omega]
          exact (embPt_step P (by omega)).symm
        have hpar := (h.sideCut hst).pointParity_walk
          (fun r => embPt P (4 * m - r) + shiftPt P i j q) (4 * m - τ) hstep
          (fun r hr => hoff _ (by omega) (by omega)) (4 * m - τ) le_rfl
        simp only [Nat.sub_zero] at hpar
        rw [show 4 * m - (4 * m - τ) = τ by omega, ← hst.f0] at hpar
        refine Or.inr ⟨hon, ?_⟩
        rw [hpar]
        exact (hst.fq_strictRight (by omega) le_rfl).2

end Confine2

end MRW20

end Tile



end

-- source: Tile.MRW20.ResetCut
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Core

variable {law : Model.InteractionLaw (GluePort Label)}

end Core

section State

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ M s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- `l^k(0) = glueMid P k`. -/
theorem IsShield.glueMid_eq (h : IsShield S P i j k) : glueMid P k = (h.cut.X1, h.cut.y1) := by
  have hk := h.lt_len
  rw [← h.cut_end, embPt_bond P (c := k) hk (l := 2) (by norm_num)]
  simp only [glueMid, scale4Midpoint, segPt, Nat.cast_ofNat]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

end State

section Cut

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ M s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem IsShield.stateCut_m (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f) :
    (h.stateCut hps).m = stateLen k M a :=
  microPathOfFn_len (hstep := stateFn_step hps) (hinj := stateFn_inj hps)

theorem IsShield.stateCut_pt (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f)
    {n : ℕ} (hn : n ≤ stateLen k M a) : (h.stateCut hps).core.pt n = stateFn P M a f n :=
  microPathOfFn_pt (hstep := stateFn_step hps) (hinj := stateFn_inj hps) hn

theorem IsShield.stateCut_cutPt_core (h : IsShield S P i j k)
    (hps : PartialState h m₀ M s a f) {n : ℕ} (hn : n ≤ stateLen k M a) :
    (h.stateCut hps).cutPt n = stateFn P M a f n := by
  rw [(h.stateCut hps).cutPt_core (by positivity) (by rw [h.stateCut_m]; exact_mod_cast hn),
    Int.toNat_natCast, h.stateCut_pt hps hn]

theorem IsShield.stateCut_cutPt_neg (h : IsShield S P i j k)
    (hps : PartialState h m₀ M s a f) (r : ℕ) :
    (h.stateCut hps).cutPt (-(r : ℤ)) = f (a - r) := by
  rw [(h.stateCut hps).cutPt_ray0 (by omega), hps.shape.tail_pt r]
  have h0 : (h.stateCut hps).core.pt 0 = f a := by
    rw [h.stateCut_pt hps (Nat.zero_le _), stateFn_R1 (Nat.zero_le _)]; simp
  unfold TwoEndedCut.X0 TwoEndedCut.y0
  rw [h0]
  have hc : (h.stateCut hps).d0.coefficient = -1 := rfl
  rw [hc]
  refine Prod.ext rfl ?_
  dsimp only; ring

theorem IsShield.stateCut_end (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f) :
    (h.stateCut hps).core.pt (h.stateCut hps).m = (h.cut.X1, h.cut.y1) := by
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  rw [h.stateCut_m, h.stateCut_pt hps le_rfl, stateFn_R2 hps (by unfold stateLen; omega),
    ← h.cut_end]
  congr 1
  unfold stateLen
  omega

theorem IsShield.stateCut_cutPt_end (h : IsShield S P i j k)
    (hps : PartialState h m₀ M s a f) (r : ℕ) :
    (h.stateCut hps).cutPt ((stateLen k M a : ℤ) + r) = (h.cut.X1, h.cut.y1 + r) := by
  rw [(h.stateCut hps).cutPt_ray1 (by rw [h.stateCut_m]; omega)]
  unfold TwoEndedCut.X1 TwoEndedCut.y1
  rw [h.stateCut_end hps]
  have hc : (h.stateCut hps).d1.coefficient = 1 := rfl
  rw [hc, h.stateCut_m]
  refine Prod.ext rfl ?_
  dsimp only [TwoEndedCut.y1]; ring

/-- **Row 36j — the points of `g`** are exactly the boundary points `StateBoundaryPoint P k m f`
of the partial state: `f`, `E[P_{m..k}] ∪ [P_k, l^k(0)]`, and the open north ray `l^k`. -/
theorem IsShield.stateCut_onCut_iff (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f)
    (x : Point) : (h.stateCut hps).OnCut x ↔ StateBoundaryPoint P k M f x := by
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  have ha := hps.toNat_cutoff
  have hcut := hps.shape.cutoff_nonpos
  rw [StateBoundaryPoint, h.glueMid_eq, onOpenRay_north_iff]
  constructor
  · rintro ⟨t, rfl⟩
    rcases le_or_gt t 0 with h0 | h0
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = -(r : ℤ) := ⟨(-t).toNat, by omega⟩
      exact Or.inl ⟨a - r, by omega, (h.stateCut_cutPt_neg hps r).symm⟩
    rcases le_or_gt t (stateLen k M a) with hL | hL
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
      have hn : n ≤ stateLen k M a := by exact_mod_cast hL
      rw [h.stateCut_cutPt_core hps hn]
      unfold stateLen at hn
      rcases le_or_gt n (-a).toNat with h1 | h1
      · exact Or.inl ⟨a + n, by omega, (stateFn_R1 h1).symm⟩
      · exact Or.inr (Or.inl ⟨_, by omega, by omega, (stateFn_R2 hps h1.le).symm⟩)
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = (stateLen k M a : ℤ) + r :=
        ⟨(t - stateLen k M a).toNat, by omega⟩
      rw [h.stateCut_cutPt_end hps r]
      exact Or.inr (Or.inr ⟨rfl, by dsimp only; omega⟩)
  · rintro (⟨z, hz, rfl⟩ | ⟨t, h1, h2, rfl⟩ | ⟨hx1, hx2⟩)
    · rcases le_or_gt a z with haz | haz
      · obtain ⟨n, hn⟩ : ∃ n : ℕ, z = a + n := ⟨(z - a).toNat, by omega⟩
        refine ⟨n, ?_⟩
        rw [h.stateCut_cutPt_core hps (by unfold stateLen; omega), stateFn_R1 (by omega), hn]
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, z = a - r := ⟨(a - z).toNat, by omega⟩
        refine ⟨-(r : ℤ), ?_⟩
        rw [h.stateCut_cutPt_neg hps r, hr]
    · refine ⟨((-a).toNat + (t - 4 * M) : ℕ), ?_⟩
      rw [h.stateCut_cutPt_core hps (by unfold stateLen; omega), stateFn_R2 hps (by omega)]
      congr 1
      omega
    · refine ⟨(stateLen k M a : ℤ) + (x.2 - h.cut.y1), ?_⟩
      rw [show (stateLen k M a : ℤ) + (x.2 - h.cut.y1) =
          (stateLen k M a : ℤ) + ((x.2 - h.cut.y1).toNat : ℕ) by omega,
        h.stateCut_cutPt_end hps]
      refine Prod.ext hx1.symm ?_
      dsimp only; omega

end Cut

end MRW20

end Tile



end

-- source: Tile.MRW20.CaseB
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Curve

variable {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) (i j b m t : ℕ)
  (f : ℤ → Point)

theorem caseBCurve_first {z : ℤ} (hz : z ≤ -(4 * ((m : ℤ) - b))) :
    caseBCurve P i j b m t f z = f (z + 4 * ((m : ℤ) - b)) + shiftPt P i j t := by
  unfold caseBCurve; rw [if_pos hz]

theorem caseBCurve_second {n : ℕ} (hn : n < 4 * (m - b)) :
    caseBCurve P i j b m t f (-(n : ℤ)) = embPt P (4 * b + n) + shiftPt P i j t := by
  unfold caseBCurve
  rw [if_neg (by omega)]
  simp

theorem caseBCurve_cases (hbm : b ≤ m) {z : ℤ} (hz : z ≤ 0) :
    (z ≤ -(4 * ((m : ℤ) - b)) ∧
        caseBCurve P i j b m t f z = f (z + 4 * ((m : ℤ) - b)) + shiftPt P i j t) ∨
      (∃ n : ℕ, n < 4 * (m - b) ∧ z = -(n : ℤ) ∧
        caseBCurve P i j b m t f z = embPt P (4 * b + n) + shiftPt P i j t) := by
  by_cases h1 : z ≤ -(4 * ((m : ℤ) - b))
  · exact Or.inl ⟨h1, caseBCurve_first P i j b m t f h1⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = -(n : ℤ) := ⟨(-z).toNat, by omega⟩
    exact Or.inr ⟨n, by omega, rfl, caseBCurve_second P i j b m t f (by omega)⟩

/-- The reversed piece `E[P_{b..m}]^← + t·w` on the window `[−4(m − b), 0]`. -/
theorem caseBCurve_last (hbm : b ≤ m) (hf0 : f 0 = embPt P (4 * m)) {n : ℕ}
    (hn : n ≤ 4 * (m - b)) :
    caseBCurve P i j b m t f (-(4 * ((m : ℤ) - b)) + n) = embPt P (4 * m - n) + shiftPt P i j t := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [caseBCurve_first P i j b m t f (z := -(4 * ((m : ℤ) - b)) + ((0 : ℕ) : ℤ)) (by simp)]
    simp [hf0]
  · rw [show -(4 * ((m : ℤ) - b)) + n = -((4 * (m - b) - n : ℕ) : ℤ) by omega,
      caseBCurve_second P i j b m t f (by omega)]
    congr 2
    omega

end Curve

section Extremal

variable {law : Model.InteractionLaw (GluePort Label)} {P : TypedPath 2 law} {i j k u m b t m' : ℕ}

/-- E1: no contact with a first index beyond `b`. -/
theorem ExtremalContact.no_later (hext : ExtremalContact P i j k u m b t m') {b' q c : ℕ}
    (hb : b < b') (hb' : b' ≤ m) (hq : 1 ≤ q) (hc1 : i + 1 ≤ c) (hc2 : c ≤ k)
    (e : pathPos P b' + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P c) : False := by
  have := hext.cand.1
  rcases hext.max b' q c ⟨by omega, hb', hq, hc1, hc2, e⟩ with h | ⟨h, -⟩ <;> omega

/-- E2: no contact from `b` with an exponent beyond `t`. -/
theorem ExtremalContact.no_higher (hext : ExtremalContact P i j k u m b t m') {q c : ℕ}
    (hq : t < q) (hc1 : i + 1 ≤ c) (hc2 : c ≤ k)
    (e : pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P c) : False := by
  have := hext.cand.2.2.1
  rcases hext.max b q c ⟨hext.cand.1, hext.cand.2.1, by omega, hc1, hc2, e⟩ with h | ⟨-, h⟩ <;>
    omega

end Extremal

section Side

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **Row 36d, item 3** (F2 §1.1; G1.11): a point of `c` in `H_n` is on `h_n`. -/
theorem IsShield.sideCut_onCut_of_cut (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {x : Point} (hon : h.cut.OnCut x)
    (hR : (h.sideCut hst).ClosedRight x) : (h.sideCut hst).OnCut x := by
  set σ := h.sideCut hst
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (∀ t ≤ h.cut.m, B ≤ (h.cut.core.pt t).1) ∧
      ∀ t ≤ σ.m, B ≤ (σ.core.pt t).1 := by
    refine ⟨-(∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1| +
      ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1|), fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := Finset.single_le_sum (f := fun t => |(h.cut.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (h.cut.core.pt t).1
      linarith
    · have h1 := Finset.single_le_sum (f := fun t => |(σ.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (σ.core.pt t).1
      linarith
  have hwc : h.cut.LeftCell (B - 1, 0) :=
    (h.cut.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => by have := hB.1 t ht; dsimp only; omega)
  have hws : σ.LeftCell (B - 1, 0) :=
    (σ.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => by have := hB.2 t ht; dsimp only; omega)
  have hmix : h.cut.d0 ≠ h.cut.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  have hmixs : σ.d0 ≠ σ.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  have nest := h.cut.g1_11 σ hmix hmixs (h.sideCut_inClosedRight hm hst) _ hwc hws
  by_contra hnot
  exact not_closedRight_of_strictLeft _ (nest.2.2.2.2 x hon hnot) hR

/-- **Row 36d, item 3** (F2 §1.1): `c ∩ H_n = c[P_v, ∞)`. -/
theorem IsShield.cut_closedRight_side (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {x : Point} (hon : h.cut.OnCut x)
    (hR : (h.sideCut hst).ClosedRight x) :
    (∃ t, 4 * v ≤ t ∧ t ≤ 4 * k + 2 ∧ x = embPt P t) ∨
      (∃ r : ℕ, 1 ≤ r ∧ x = h.cut.cutPt (h.cut.m + r)) := by
  have hk := h.lt_len
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  rcases h.sideCut_onCut hst (h.sideCut_onCut_of_cut hm hst hon hR) with ⟨z, hz, e⟩ |
      ⟨t', h1, h2, e⟩ | ht | hr
  · rw [e] at hon
    exact absurd hon (hst.sep1 hz)
  · have hx := hst.contact.cut_once _ ⟨t', h1, h2, e⟩ hon
    exact Or.inl ⟨4 * v, le_rfl, by omega, by rw [hx, embPt_tile P (by omega)]⟩
  · exact Or.inl ht
  · exact Or.inr hr

theorem IsShield.cut_X1 (h : IsShield S P i j k) : h.cut.X1 = (glueMid P k).1 := by
  rw [← embPt_glueMid P h.lt_len, h.cut_end]

end Side

section NoExit

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **Row 36f, case (e) excluded** (F2 §1.2 (d), (e)).  For the extremal contact `(b, t, m')`
and `q ≥ 2`, `b < m`, the exit geometry `P_b + q·w = P_k`, `P_{b+1} + q·w = P_{k+1}` is
impossible: the point `l^k(0) − w` of `E[P_{b..b+1}] + (q − 1)·w` is in `H_n ⊆ C` (row 36f), hence
on `c` (Claim 3.4) and in `c[P_v, ∞)` (row 36d), so it is the midpoint of a bond of
`E[P_{v..k}]` and `(b + 1, q − 1)` is a contact, against E1. -/
theorem OrdinaryState.no_exit {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    {q : ℕ} (hq : 2 ≤ q) (hbm : b < m)
    (eA : pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k)
    (eB : pathPos P (b + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1)) :
    False := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hub := hext.cand.1
  have hw := h.vector_east
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  obtain ⟨eA0, eA1⟩ := (transEq_iff P i j _ _ _).mp eA
  obtain ⟨eB0, eB1⟩ := (transEq_iff P i j _ _ _).mp eB
  have e : embPt P (4 * b + 2) + shiftPt P i j q = embPt P (4 * k + 2) := by
    rw [embPt_bond P (by omega) (by norm_num), embPt_bond P hk (by norm_num)]
    refine Prod.ext ?_ ?_ <;> simp only [segPt, shiftPt, Prod.fst_add, Prod.snd_add]
    · rw [← eA0, ← eB0]; push_cast; ring
    · rw [← eA1, ← eB1]; push_cast; ring
  have hy : embPt P (4 * b + 2) + shiftPt P i j ((q - 1 : ℕ) : ℤ) = shieldRayPt P i j k 0 := by
    have e2 : embPt P (4 * b + 2) + shiftPt P i j ((q - 1 : ℕ) : ℤ) =
        glueMid P k - shiftPt P i j 1 := by
      rw [← embPt_glueMid P hk, ← e, hsplit, ← add_assoc, add_sub_cancel_right]
    rw [e2]
    refine Prod.ext ?_ ?_ <;>
      simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
        Prod.snd_add] <;> push_cast <;> ring
  have hR : (h.sideCut hst).ClosedRight (shieldRayPt P i j k 0) := by
    rw [← hy]
    exact h.confinement hm hst hext (q - 1) (by omega) (4 * b + 2) (by omega) (by omega)
  have hon : h.cut.OnCut (shieldRayPt P i j k 0) :=
    (h.claim34 0).1.mp ((h.side_facts hm hst).1 _ hR)
  rcases h.cut_closedRight_side hm hst hon hR with ⟨t', h1, h2, et⟩ | ⟨r, hr, er⟩
  · rw [← hy] at et
    by_cases h42 : t' = 4 * k + 2
    · rw [h42, ← e, hsplit, ← add_assoc] at et
      have := congrArg Prod.fst et
      simp only [shiftPt, Prod.fst_add] at this
      linarith
    by_cases h40 : t' % 4 = 0
    · have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      have e' : embPt P (4 * b + 2) =
          scale4Position (pathPos P (t' / 4)) - shiftPt P i j ((q - 1 : ℕ) : ℤ) := by
        rw [← ec, ← et]; simp
      have := embPt_tile_index P (by omega) (by
        simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
        exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _,
          by rw [← mul_sub]; exact dvd_mul_right _ _⟩) e'
      omega
    · have eτ : t' = 4 * (t' / 4) + t' % 4 := (Nat.div_add_mod t' 4).symm
      rw [eτ] at et
      rcases embPt_overlap P i j ((q - 1 : ℕ) : ℤ) (b := b) (c := t' / 4) (l := 2) (l' := t' % 4)
          (by omega) (by omega) ⟨by norm_num, by norm_num⟩ ⟨by omega, by omega⟩ et with
        ⟨-, e2, hl⟩ | ⟨-, e2, hl⟩
      · exact hext.no_later (b' := b + 1) (q := q - 1) (c := t' / 4 + 1) (by omega) (by omega)
          (by omega) (by omega) (by omega) e2
      · exact hext.no_later (b' := b + 1) (q := q - 1) (c := t' / 4) (by omega) (by omega)
          (by omega) (by omega) (by omega) e2
  · have hx := congrArg Prod.fst er
    rw [h.cut.cutPt_ray1' r, h.cut_X1] at hx
    simp only [shieldRayPt, shieldBase, Prod.fst_add] at hx
    omega

/-- For `q ≥ 2`, the points of `E[P_{b..m}] + q·w` after its start are off `h_n`. -/
theorem OrdinaryState.translate_off_side {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    {q : ℕ} (hq : 2 ≤ q) {τ : ℕ} (h1 : 4 * b < τ) (h2 : τ ≤ 4 * m) :
    ¬(h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q) := by
  intro hon
  obtain ⟨⟨eA, eB⟩, -⟩ := hst.contact_step hm hext hq
    (h.confinement hm hst hext (q - 1) (by omega)) h1 h2 hon
  exact hst.no_exit hm hext hq (by omega) eA eB

/-- For `q ≥ 2`, the points of `E[P_{b..m}] + q·w` after its start are off `c`. -/
theorem OrdinaryState.translate_off_cut {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    {q : ℕ} (hq : 2 ≤ q) {τ : ℕ} (h1 : 4 * b < τ) (h2 : τ ≤ 4 * m) :
    ¬h.cut.OnCut (embPt P τ + shiftPt P i j q) := fun hon =>
  hst.translate_off_side hm hext hq h1 h2 (h.sideCut_onCut_of_cut hm hst hon
    (h.confinement hm hst hext q (by omega) τ (by omega) h2))

/-- E2 on `c`: for `q > t`, `P_b + q·w` is off `c`. -/
theorem OrdinaryState.start_off_cut {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    {q : ℕ} (hq : t < q) : ¬h.cut.OnCut (embPt P (4 * b) + shiftPt P i j q) := by
  intro hon
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hbm := hext.cand.2.1
  have ht := hext.cand.2.2.1
  have hR := h.confinement hm hst hext q (by omega) (4 * b) le_rfl (by omega)
  rcases h.cut_closedRight_side hm hst hon hR with ⟨t', h1, h2, et⟩ | ⟨r, hr, er⟩
  · rw [embPt_tile P (by omega)] at et
    have ht' : t' % 4 = 0 := embPt_tile_index P (by omega) (by
      simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add]
      exact ⟨by rw [← mul_add]; exact dvd_mul_right _ _,
        by rw [← mul_add]; exact dvd_mul_right _ _⟩) et.symm
    have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [ec] at et
    exact hext.no_higher (q := q) (c := t' / 4) hq (by have := hst.contact.lo; omega) (by omega)
      (transEq_of_scale4 P i j _ _ _ et)
  · have hx := congrArg Prod.fst er
    rw [h.cut.cutPt_ray1' r, h.cut_X1, embPt_tile P (by omega)] at hx
    have hc := h.mid_k_col
    simp only [scale4Position, shiftPt, Prod.fst_add, glueMid, scale4Midpoint] at hx
    omega

/-- **Row 36i, the equation `P_τ + q·w = P_m`** (F2 §1.4, "impossible when `m' > m`").  A point
of `E[P_{b..m}] + q·w` (`q ≥ 1`) is never `pos(P_m)` when `m < m'`. -/
theorem OrdinaryState.translate_ne_end {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f)
    {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m') (hB : m < m') {q : ℕ} (hq : 1 ≤ q)
    {τ : ℕ} (h1 : 4 * b ≤ τ) (h2 : τ ≤ 4 * m)
    (e : embPt P τ + shiftPt P i j q = scale4Position (pathPos P m)) : False := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hw := h.vector_east
  obtain ⟨hub, hbm, ht, hm1, hm2, ebt⟩ := hext.cand
  have hτ : τ % 4 = 0 := by
    have e' : embPt P τ = scale4Position (pathPos P m) - shiftPt P i j q := by rw [← e]; simp
    refine embPt_tile_index P (by omega) ?_ e'
    simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
    exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _, by rw [← mul_sub]; exact dvd_mul_right _ _⟩
  have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
    rw [← embPt_tile P (by omega)]; congr 1; omega
  rw [eb] at e
  have e1 := transEq_of_scale4 P i j _ _ _ e
  rcases lt_or_eq_of_le (show b ≤ τ / 4 by omega) with hlt | heq
  · exact hext.no_later hlt (by omega) hq (by omega) (by omega) e1
  · rw [← heq] at e1
    rcases lt_trichotomy t q with htq | rfl | hqt
    · exact hext.no_higher htq (by omega) (by omega) e1
    · have := pathPos_inj P (by omega) (by omega) (e1.symm.trans ebt)
      omega
    · obtain ⟨e10, e11⟩ := (transEq_iff P i j _ _ _).mp e1
      obtain ⟨eb0, eb1⟩ := (transEq_iff P i j _ _ _).mp ebt
      rcases lt_or_eq_of_le hbm with hbm' | rfl
      · refine hext.no_later (b' := m) (q := t - q) (c := m') hbm' le_rfl (by omega) hm1 hm2 ?_
        rw [transEq_iff]
        push_cast [Nat.cast_sub hqt.le]
        constructor <;> nlinarith
      · have : (q : ℤ) * (pathPos P j 0 - pathPos P i 0) = 0 := by linarith
        have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
        have := mul_pos hq0 (show (0 : ℤ) < pathPos P j 0 - pathPos P i 0 by omega)
        omega

end NoExit

section CaseB

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **Row 36i, H1′** (mrw. 2252–2258; F2 §1.4): `f'` is the simple curve
`concat(f, E[P_{b..m}]^←) + t·w`, its tail is `L_{m₀}^← + (s + t)·w`, its pieces are the old
pieces translated by `t·w` and one reversed piece `E[P_{b..m}] + t·w`, and it ends at
`P_b + t·w = P_{m'}`. -/
theorem IsShield.caseB_shape (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f)
    {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m') :
    StateCurveShape P i j k m₀ m' (s + t) (caseBCutoff b m a) (caseBCurve P i j b m t f) := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.shape.cutoff_nonpos
  obtain ⟨hub, hbm, ht, hm1, hm2, ebt⟩ := hext.cand
  have hf0 := hst.f0
  have hEinj : ∀ {t t' : ℕ}, t ≤ 4 * k + 2 → t' ≤ 4 * k + 2 → embPt P t = embPt P t' →
      t = t' := fun _ _ e => embPt_inj P (by omega) (by omega) e
  -- the end point
  have hend : caseBCurve P i j b m t f 0 = scale4Position (pathPos P m') := by
    rw [← scale4_of_transEq P i j b m' t ebt]
    rcases caseBCurve_cases P i j b m t f hbm le_rfl with ⟨h1, e⟩ | ⟨n, hn, hz, e⟩
    · have hb : b = m := by omega
      rw [e, show (0 : ℤ) + 4 * ((m : ℤ) - b) = 0 by omega, hst.shape.endpoint, hb]
    · have : n = 0 := by omega
      subst this
      rw [e, Nat.add_zero, embPt_tile P (by omega)]
  -- piece bookkeeping of `f`
  obtain ⟨N, bs, p, q, r, rev, h0, hN, hpc⟩ := hst.shape.pieces
  have hmono : ∀ l ≤ N, bs l ≤ 0 := by
    have key : ∀ d l, l + d = N → bs l ≤ bs N := by
      intro d
      induction d with
      | zero => intro l hl; rw [show l = N by omega]
      | succ d ih =>
        intro l hl
        obtain ⟨-, h2, -, h4, -⟩ := hpc l (by omega)
        have := ih (l + 1) (by omega)
        omega
    intro l hl
    have := key (N - l) l (by omega)
    omega
  refine ⟨?_, ?_, ?_, hend, ?_, ?_, hm1, hm2⟩
  · unfold caseBCutoff; omega
  · -- unit steps
    intro z hz
    by_cases h1 : z + 1 ≤ -(4 * ((m : ℤ) - b))
    · rw [caseBCurve_first P i j b m t f h1, caseBCurve_first P i j b m t f (by omega)]
      apply unitStep_add
      have := hst.shape.step (z + 4 * ((m : ℤ) - b)) (by omega)
      rwa [show z + 4 * ((m : ℤ) - b) + 1 = z + 1 + 4 * ((m : ℤ) - b) by ring] at this
    by_cases h2 : z ≤ -(4 * ((m : ℤ) - b))
    · rw [caseBCurve_first P i j b m t f h2, show z + 4 * ((m : ℤ) - b) = 0 by omega, hf0,
        show z + 1 = -((4 * (m - b) - 1 : ℕ) : ℤ) by omega,
        caseBCurve_second P i j b m t f (by omega)]
      apply unitStep_add
      rw [show 4 * b + (4 * (m - b) - 1) = 4 * m - 1 by omega]
      have := embPt_step P (t := 4 * m - 1) (by omega)
      rw [show 4 * m - 1 + 1 = 4 * m by omega] at this
      exact this.symm
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = -(n : ℤ) := ⟨(-z).toNat, by omega⟩
      rw [caseBCurve_second P i j b m t f (by omega),
        show -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) by omega, caseBCurve_second P i j b m t f (by omega)]
      apply unitStep_add
      have := embPt_step P (t := 4 * b + (n - 1)) (by omega)
      rw [show 4 * b + (n - 1) + 1 = 4 * b + n by omega] at this
      exact this.symm
  · -- simplicity
    have mixed : ∀ z n, z ≤ -(4 * ((m : ℤ) - b)) → n < 4 * (m - b) →
        caseBCurve P i j b m t f z ≠ caseBCurve P i j b m t f (-(n : ℤ)) := by
      intro z n hz hn e
      rw [caseBCurve_first P i j b m t f hz, caseBCurve_second P i j b m t f hn] at e
      have e' := add_right_cancel e
      have hon : h.cut.OnCut (f (z + 4 * ((m : ℤ) - b))) := by
        rw [e']; exact h.onCut_embPt (by omega) (by omega)
      have hz0 := (hst.inC _ (by omega)).2.mp hon
      rw [hz0, hf0] at e'
      have := hEinj (by omega) (by omega) e'
      omega
    intro z z' hz hz' e
    rcases caseBCurve_cases P i j b m t f hbm hz with ⟨h1, e1⟩ | ⟨n, hn, rfl, e1⟩ <;>
      rcases caseBCurve_cases P i j b m t f hbm hz' with ⟨h1', e1'⟩ | ⟨n', hn', rfl, e1'⟩
    · rw [e1, e1'] at e
      have := hst.shape.simple _ _ (by omega) (by omega) (add_right_cancel e)
      omega
    · exact absurd e (mixed z n' h1 hn')
    · exact absurd e.symm (mixed z' n h1' hn)
    · rw [e1, e1'] at e
      have := hEinj (by omega) (by omega) (add_right_cancel e)
      omega
  · -- the tail
    intro n
    unfold caseBCutoff
    rw [caseBCurve_first P i j b m t f (by omega),
      show a - 4 * ((m : ℤ) - b) - n + 4 * ((m : ℤ) - b) = a - n by ring, hst.shape.tail n,
      add_assoc, ← shiftPt_add, Nat.cast_add]
  · -- the pieces
    refine ⟨N + 1, fun l => if l ≤ N then bs l - 4 * ((m : ℤ) - b) else 0,
      fun l => if l < N then p l else b, fun l => if l < N then q l else m,
      fun l => if l < N then r l + t else t, fun l => if l < N then rev l else true, ?_, ?_, ?_⟩
    · simp [h0, caseBCutoff]
    · simp
    · intro l hl
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hl | heq
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hpc l hl
        have hbl := hmono (l + 1) (by omega)
        simp only [if_pos hl, if_pos hl.le, if_pos (show l + 1 ≤ N by omega)]
        refine ⟨h1, h2, h3, by rw [h4]; ring, ?_⟩
        intro n hn
        have := h5 n hn
        rw [caseBCurve_first P i j b m t f (by omega),
          show bs l - 4 * ((m : ℤ) - b) + n + 4 * ((m : ℤ) - b) = bs l + n by ring, this,
          add_assoc, ← shiftPt_add, Nat.cast_add]
      · rw [heq]
        simp only [lt_irrefl, if_false, le_refl, if_true, hN, show ¬(N + 1 ≤ N) by omega]
        refine ⟨by omega, hbm, by omega, by ring, ?_⟩
        intro n hn
        rw [zero_sub, caseBCurve_last P i j b m t f hbm hf0 hn]
        simp

/-- **Row 36i, H2′** (mrw. 2259–2263; F2 §1.4): `f' ⊆ C` and `f' ∩ c = {P_{m'}}`. -/
theorem IsShield.caseB_inC (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m') :
    StateCurveInWorkspace h (caseBCurve P i j b m t f) := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  obtain ⟨hub, hbm, ht, hm1, hm2, ebt⟩ := hext.cand
  have hside := h.side_facts hm hst
  have hend : h.cut.OnCut (caseBCurve P i j b m t f 0) := by
    rw [(h.caseB_shape hst hext).endpoint, ← embPt_tile P (by omega)]
    exact h.onCut_embPt (by omega) (by omega)
  have hCR : ∀ z : ℤ, z ≤ 0 → h.cut.ClosedRight (caseBCurve P i j b m t f z) := by
    intro z hz
    rcases caseBCurve_cases P i j b m t f hbm hz with ⟨h1, e⟩ | ⟨n, hn, rfl, e⟩
    · rw [e]
      rcases eq_or_lt_of_le ht with ht1 | ht2
      · rw [← ht1, Nat.cast_one]
        exact Or.inr (hst.fw_strictRight hm (by omega))
      · exact hside.1 _ (Or.inr (hst.fq_strictRight ht2 (by omega)))
    · rw [e]
      exact hside.1 _ (h.confinement hm hst hext t ht (4 * b + n) (by omega) (by omega))
  have hoff : ∀ z : ℤ, z < 0 → ¬h.cut.OnCut (caseBCurve P i j b m t f z) := by
    intro z hz
    rcases caseBCurve_cases P i j b m t f hbm hz.le with ⟨h1, e⟩ | ⟨n, hn, rfl, e⟩
    · rw [e]
      exact (hst.sep t ht).2 _ (by omega)
    · rw [e]
      rcases eq_or_lt_of_le ht with ht1 | ht2
      · rw [← ht1, Nat.cast_one]
        intro hon
        have hx := hst.contact.cut_once _ ⟨4 * b + n, by omega, by omega, rfl⟩ hon
        rw [← hst.uv, ← embPt_tile P (by omega)] at hx
        have := embPt_inj P (by omega) (by omega) (add_right_cancel hx)
        omega
      · exact hst.translate_off_cut hm hext ht2 (by omega) (by omega)
  intro z hz
  refine ⟨hCR z hz, ?_⟩
  rcases eq_or_lt_of_le hz with rfl | hz'
  · exact iff_of_true hend rfl
  · exact iff_of_false (hoff z hz') (by omega)

/-- **Row 36i, H3′** (mrw. 2264–2297, S40 corrected to `t·w`; F2 §1.4, four pairs and the
equation `P_b + q·w = P_m` excluded for `q > t`, `q = t`, `q < t`). -/
theorem IsShield.caseB_sep (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    (hB : m < m') : StateCurveSeparated h (caseBCurve P i j b m t f) := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  obtain ⟨hub, hbm, ht, hm1, hm2, ebt⟩ := hext.cand
  have hside := h.side_facts hm hst
  have hadd : ∀ (x : Point) (q : ℕ), x + shiftPt P i j t + shiftPt P i j q =
      x + shiftPt P i j ((t + q : ℕ) : ℤ) := by
    intro x q
    rw [add_assoc, ← shiftPt_add, Nat.cast_add]
  intro q hq
  refine ⟨?_, ?_⟩
  · intro z z' hz hz' e
    rcases caseBCurve_cases P i j b m t f hbm hz with ⟨h1, e1⟩ | ⟨n, hn, rfl, e1⟩ <;>
      rcases caseBCurve_cases P i j b m t f hbm hz' with ⟨h1', e1'⟩ | ⟨n', hn', rfl, e1'⟩ <;>
      rw [e1, e1', add_right_comm] at e <;> have e' := add_right_cancel e
    · exact (hst.sep q hq).1 _ _ (by omega) (by omega) e'
    · exact (hst.sep q hq).2 (z + 4 * ((m : ℤ) - b)) (by omega)
        (by rw [e']; exact h.onCut_embPt (by omega) (by omega))
    · have hR := h.confinement hm hst hext q hq (4 * b + n) (by omega) (by omega)
      rw [e'] at hR
      obtain ⟨hz0, -⟩ := hst.f_closedRight hm (by omega) hR
      rw [hz0, hst.shape.endpoint] at e'
      exact hst.translate_ne_end hext hB hq (by omega) (by omega) e'
    · have hR := h.confinement hm hst hext q hq (4 * b + n) (by omega) (by omega)
      rw [e'] at hR
      have := (hside.2 (4 * b + n') (by omega) (by omega)).mp hR
      omega
  · intro z hz
    rcases caseBCurve_cases P i j b m t f hbm hz with ⟨h1, e1⟩ | ⟨n, hn, rfl, e1⟩
    · rw [e1, hadd]
      exact (hst.sep (t + q) (by omega)).2 _ (by omega)
    · rw [e1, hadd]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · rw [Nat.add_zero]
        exact hst.start_off_cut hm hext (by omega)
      · exact hst.translate_off_cut hm hext (by omega) (by omega) (by omega)

/-- **Row 36i** (I9, mrw. 2247–2297; S40): in Case B (`m < m'`) the extended curve
`f' = concat(f, E[P_{b..m}]^←) + t·P_iP_j` satisfies H1′–H3′ at level `s + t`.  H4′ is not
claimed here (row 36j). -/
theorem IsShield.caseB_partialState (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    (hB : m < m') :
    PartialState h m₀ m' (s + t) (caseBCutoff b m a) (caseBCurve P i j b m t f) :=
  ⟨h.caseB_shape hst hext, h.caseB_inC hm hst hext, h.caseB_sep hm hst hext hB⟩

end CaseB

end MRW20

end Tile



end

-- source: Tile.MRW20.ClaimR
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {law : Model.InteractionLaw (GluePort Label)}

end Defs

section R3

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem shiftPt_natZero (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    shiftPt P i j ((0 : ℕ) : ℤ) = 0 :=
  Prod.ext (by simp [shiftPt]) (by simp [shiftPt])

/-- Q22 (F2 §3): in an ordinary state `u < m` (`u = m` puts `P_m + w = P_v` on `c`, against H3). -/
theorem OrdinaryState.u_lt_m {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    u < m := by
  rcases eq_or_lt_of_le hst.contact.um with heq | hlt
  · exfalso
    have hk := h.lt_len
    have hlo := hst.contact.lo
    have hmv := hst.contact.mv
    have hvk := hst.contact.hi
    have hon : h.cut.OnCut (f 0 + shiftPt P i j 1) := by
      rw [hst.shape.endpoint, ← heq, hst.uv, ← embPt_tile P (by omega)]
      exact h.onCut_embPt (by omega) (by omega)
    exact hst.sep1 le_rfl hon
  · exact hlt

end R3

end MRW20

end Tile



end

-- source: Tile.MRW20.ResetInit
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Nest

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ M s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- `c` at `l^k(0)` and above: `c.cutPt (c.m + r) = (X1, y1 + r)`. -/
theorem IsShield.cut_cutPt_end (h : IsShield S P i j k) (r : ℕ) :
    h.cut.cutPt (h.cut.m + r) = (h.cut.X1, h.cut.y1 + r) := by
  rw [h.cut.cutPt_ray1 (by omega)]
  have hc : h.cut.d1.coefficient = 1 := rfl
  rw [hc]
  refine Prod.ext rfl ?_
  dsimp only; ring

/-- **Row 36j.**  From the core position of `P_M` on, the cut `g` of a partial state is the
cut `c` shifted by `(-a) − (4M − 4i − 2)` parameters. -/
theorem IsShield.stateCut_cutPt_shift (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f)
    {t : ℤ} (ht : ((-a).toNat : ℤ) ≤ t) :
    (h.stateCut hps).cutPt t =
      h.cut.cutPt (t - ((-a).toNat : ℤ) + ((4 * M - (4 * i + 2) : ℕ) : ℤ)) := by
  have hk := h.lt_len
  have hlo := hps.shape.m_lo
  have hMk := hps.shape.m_hi
  rcases le_or_gt t (stateLen k M a) with hL | hL
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    have hn : n ≤ stateLen k M a := by exact_mod_cast hL
    unfold stateLen at hn
    rw [h.stateCut_cutPt_core hps (by unfold stateLen; omega), stateFn_R2 hps (by omega),
      show ((n : ℤ) - ((-a).toNat : ℤ) + ((4 * M - (4 * i + 2) : ℕ) : ℤ)) =
        (((4 * M + (n - (-a).toNat)) - (4 * i + 2) : ℕ) : ℤ) by omega,
      h.cutPt_embPt (by omega) (by omega)]
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = (stateLen k M a : ℤ) + r :=
      ⟨(t - stateLen k M a).toNat, by omega⟩
    rw [h.stateCut_cutPt_end hps r,
      show (stateLen k M a : ℤ) + r - ((-a).toNat : ℤ) + ((4 * M - (4 * i + 2) : ℕ) : ℤ) =
        (h.cut.m : ℤ) + r by rw [h.cut_m]; unfold stateLen; omega,
      h.cut_cutPt_end]

/-- `f z` with `z < 0` is strictly right of `c` (H2). -/
theorem PartialState.f_strictRight {h : IsShield S P i j k} (hps : PartialState h m₀ M s a f)
    {z : ℤ} (hz : z < 0) : h.cut.StrictRight (f z) := by
  obtain ⟨hcr, hiff⟩ := hps.inC z hz.le
  have hoff : ¬h.cut.OnCut (f z) := fun hon => by have := hiff.mp hon; omega
  rcases hcr with hon | hr
  · exact absurd hon hoff
  · exact hr

/-- The parameters `t < (-a)` of `g` are the points `f (a + t)` of the curve. -/
theorem IsShield.stateCut_cutPt_f (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f)
    {t : ℤ} (ht : t ≤ ((-a).toNat : ℤ)) : (h.stateCut hps).cutPt t = f (a + t) := by
  have ha := hps.toNat_cutoff
  rcases le_or_gt t 0 with h0 | h0
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, t = -(r : ℤ) := ⟨(-t).toNat, by omega⟩
    rw [hr, h.stateCut_cutPt_neg hps r]
    congr 1
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    rw [hn, h.stateCut_cutPt_core hps (by unfold stateLen; omega), stateFn_R1 (by omega)]

/-- **Row 36j, edge containment** (the hypothesis of G1.11 for `g`): every cut edge of `g` is a
cut edge of `c` or has both flanking cells right of `c`. -/
theorem IsShield.stateCut_inClosedRight (h : IsShield S P i j k)
    (hps : PartialState h m₀ M s a f) : h.cut.CurveInClosedRight (h.stateCut hps) := by
  rintro e ⟨t, he⟩
  have ha := hps.toNat_cutoff
  have hR : ∀ p q, e.Traverses p q → h.cut.StrictRight q → h.cut.RightEdge e := by
    intro p q hpq hq
    obtain ⟨f1, f2, -⟩ := h.cut.flank_parity_of_offcut hpq hq.1
    exact Or.inr ⟨by unfold TwoEndedCut.RightCell; rw [f1]; exact hq.2,
      by unfold TwoEndedCut.RightCell; rw [f2]; exact hq.2⟩
  have hswap : e.Traverses ((h.stateCut hps).cutPt (t + 1)) ((h.stateCut hps).cutPt t) := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  rcases lt_or_ge t ((-a).toNat : ℤ) with h1 | h1
  · apply hR _ _ hswap
    rw [h.stateCut_cutPt_f hps h1.le]
    exact hps.f_strictRight (by omega)
  · left
    refine ⟨t - ((-a).toNat : ℤ) + ((4 * M - (4 * i + 2) : ℕ) : ℤ), ?_⟩
    rw [h.stateCut_cutPt_shift hps h1, h.stateCut_cutPt_shift hps (by omega),
      show t + 1 - ((-a).toNat : ℤ) + ((4 * M - (4 * i + 2) : ℕ) : ℤ) =
        t - ((-a).toNat : ℤ) + ((4 * M - (4 * i + 2) : ℕ) : ℤ) + 1 by ring] at he
    exact he

/-- A micro point `4(i+1) ≤ t < 4M` of `E[P]` is not on `g`. -/
theorem IsShield.stateCut_not_onCut_embPt (h : IsShield S P i j k)
    (hps : PartialState h m₀ M s a f) {t : ℕ} (h1 : 4 * (i + 1) ≤ t) (h2 : t < 4 * M) :
    ¬(h.stateCut hps).OnCut (embPt P t) := by
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  intro hs
  rw [h.stateCut_onCut_iff] at hs
  rcases hs with ⟨z, hz, e⟩ | ⟨t', h1', h2', e⟩ | hr
  · have hon : h.cut.OnCut (f z) := by rw [e]; exact h.onCut_embPt (by omega) (by omega)
    have hz0 := (hps.inC z hz).2.mp hon
    rw [hz0, hps.f0] at e
    have := embPt_inj P (by omega) (by omega) e
    omega
  · have := embPt_inj P (by omega) (by omega) e
    omega
  · rw [onOpenRay_north_iff, h.glueMid_eq] at hr
    exact h.embPt_not_north (by omega) (by omega) hr.1 hr.2

/-- **Row 36j, piece 3** (the analogue of `IsShield.side_facts` for the cut `g` of a partial
state; mrw. 2340–2359).  `G ⊆ C` (with `G` the closed right shore of `g`), the strict left side
of `c` is strictly left of `g`, and a micro point of `E[P_{i+1..k}]` is in `G` iff its index is
at least `4M`; below `4M` it is strictly left of `g`. -/
theorem IsShield.stateCut_facts (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f) :
    (∀ x, (h.stateCut hps).ClosedRight x → h.cut.ClosedRight x) ∧
      (∀ x, h.cut.StrictLeft x → (h.stateCut hps).StrictLeft x) ∧
      (∀ t, 4 * (i + 1) ≤ t → t < 4 * M → (h.stateCut hps).StrictLeft (embPt P t)) ∧
      ∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k →
        ((h.stateCut hps).ClosedRight (embPt P t) ↔ 4 * M ≤ t) := by
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  have ha := hps.toNat_cutoff
  set σ := h.stateCut hps with hσ
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (∀ t ≤ h.cut.m, B ≤ (h.cut.core.pt t).1) ∧
      ∀ t ≤ σ.m, B ≤ (σ.core.pt t).1 := by
    refine ⟨-(∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1| +
      ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1|), fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := Finset.single_le_sum (f := fun t => |(h.cut.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (h.cut.core.pt t).1
      linarith
    · have h1 := Finset.single_le_sum (f := fun t => |(σ.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (σ.core.pt t).1
      linarith
  have hwc : h.cut.LeftCell (B - 1, 0) :=
    (h.cut.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => by have := hB.1 t ht; dsimp only; omega)
  have hws : σ.LeftCell (B - 1, 0) :=
    (σ.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => by have := hB.2 t ht; dsimp only; omega)
  have hmix : h.cut.d0 ≠ h.cut.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  have hmixs : σ.d0 ≠ σ.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  have nest := h.cut.g1_11 σ hmix hmixs (h.stateCut_inClosedRight hps) _ hwc hws
  have hleft : ∀ t, 4 * (i + 1) ≤ t → t < 4 * M → σ.StrictLeft (embPt P t) := fun t h1 h2 =>
    nest.2.2.2.2 _ (h.onCut_embPt (by omega) (by omega)) (h.stateCut_not_onCut_embPt hps h1 h2)
  refine ⟨nest.2.2.1, nest.2.1, hleft, fun t h1 h2 => ⟨fun hR => ?_, fun hv => ?_⟩⟩
  · refine (Nat.lt_or_ge t (4 * M)).resolve_left fun hlt => ?_
    have hL := hleft t h1 hlt
    rcases hR with hR | hR
    · exact hL.1 hR
    · have e := hL.2.symm.trans hR.2
      have hz : ∀ x : ZMod 2, x ≠ x + 1 := by decide
      exact hz _ e
  · exact Or.inl ((h.stateCut_onCut_iff hps _).mpr (Or.inr (Or.inl ⟨t, hv, by omega, rfl⟩)))

end Nest

section Visit

open Tile.MRW20.Route Tile.MRW20.TwoWay Tile.MRW20.Init

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ M s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- Micro points of `E[P]` lie on tile rows or tile columns. -/
theorem embPt_lattice (P : TypedPath 2 S.glue.interactionLaw) {t : ℕ}
    (ht : t / 4 + 1 < P.nodes.length) : (embPt P t).1 % 4 = 0 ∨ (embPt P t).2 % 4 = 0 := by
  rw [embPt_div P ht]
  rcases segPt_cases (pathPos_adjacent P ht) with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
    rw [e] <;> dsimp only <;> omega

theorem shiftPt_lattice (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) (q : ℤ) {x : Point}
    (hx : x.1 % 4 = 0 ∨ x.2 % 4 = 0) :
    (x + shiftPt P i j q).1 % 4 = 0 ∨ (x + shiftPt P i j q).2 % 4 = 0 := by
  obtain ⟨c1, c2, hc⟩ : ∃ c1 c2 : ℤ, shiftPt P i j q = (4 * c1, 4 * c2) := ⟨_, _, rfl⟩
  rw [hc]; simp only [Prod.fst_add, Prod.snd_add]; omega

/-- **H1 consequence.**  Every point of `f` lies on a tile row or a tile column (the tail is on
a tile column; every piece is a translate of `E[P]` by a multiple of `4·P_iP_j`). -/
theorem PartialState.f_lattice {h : IsShield S P i j k} (hps : PartialState h m₀ M s a f)
    {z : ℤ} (hz : z ≤ 0) : (f z).1 % 4 = 0 ∨ (f z).2 % 4 = 0 := by
  have hk := h.lt_len
  rcases le_or_gt z a with hza | hza
  · rw [show z = a - ((a - z).toNat : ℕ) by omega, hps.shape.tail]
    exact shiftPt_lattice P i j _ (Or.inl (by simp only [domRayPt]; omega))
  obtain ⟨N, b, p, q, r, rev, hb0, hbN, hl⟩ := hps.shape.pieces
  have key : ∀ l ≤ N, ∀ z, a < z → z ≤ b l → (f z).1 % 4 = 0 ∨ (f z).2 % 4 = 0 := by
    intro l
    induction l with
    | zero => intro _ z h1 h2; rw [hb0] at h2; omega
    | succ l ih =>
      intro hlN z h1 h2
      rcases le_or_gt z (b l) with h3 | h3
      · exact ih (by omega) z h1 h3
      obtain ⟨hp1, hpq, hqk, hbs, hpc⟩ := hl l (by omega)
      have hn : (z - b l).toNat ≤ 4 * (q l - p l) := by omega
      rw [show z = b l + (((z - b l).toNat : ℕ) : ℤ) by omega, hpc _ hn]
      exact shiftPt_lattice P i j _ (embPt_lattice P (by split_ifs <;> omega))
  exact key N le_rfl z hza (by rw [hbN]; exact hz)

theorem scale4_back_fwd (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    scale4Position (backShift P i j) + scale4Position (fwdShift P i j) = (0, 0) := by
  simp only [scale4Position, backShift, fwdShift, Pi.sub_apply, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem shiftPt_one_fwd (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    shiftPt P i j ((1 : ℕ) : ℤ) = scale4Position (fwdShift P i j) := by
  simp only [shiftPt, scale4Position, fwdShift, Pi.sub_apply, Nat.cast_one, one_mul]

theorem scale4_back_translate (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ)
    (X : Position 2) : scale4Position (Position.translate (backShift P i j) X) +
      scale4Position (fwdShift P i j) = scale4Position X := by
  simp only [scale4Position, Position.translate, backShift, fwdShift, Pi.add_apply,
    Pi.sub_apply, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

/-- **Route micro points.**  A micro point of the walk along `r` is a micro point of
`E[P_{i+1..k}]` or of `E[P_{j+1..k}] − P_iP_j`. -/
theorem route_walk_cls (h : IsShield S P i j k) {t : ℕ} (ht : t ≤ 4 * ((route h).length - 1)) :
    ∃ τ, 4 * (i + 1) ≤ τ ∧ τ ≤ 4 * k ∧
      (walkPt (rv (route h)) 0 t = embPt P τ ∨
        walkPt (rv (route h)) 0 t + scale4Position (fwdShift P i j) = embPt P τ) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  obtain ⟨-, hch, hvert, -⟩ := route_facts h
  have hqlen : 0 < (route h).length := List.length_pos_iff.mpr (route_ne_nil h)
  have hBF := scale4_back_fwd P i j
  by_cases hl : t % 4 = 0
  · have hc : t / 4 < (route h).length := by omega
    rw [walkPt_of_mod hl, zero_add]
    have hmem : rv (route h) (t / 4) ∈ route h := by rw [rv_eq hc]; exact List.getElem_mem hc
    obtain ⟨hv, hne⟩ := hvert _ hmem
    rcases hv with e | ⟨n, h1, h2, e⟩ | ⟨n, h1, h2, e⟩
    · exact absurd e hne
    · exact ⟨4 * n, by omega, by omega, Or.inl (by rw [e, embPt_tile P (by omega)])⟩
    · refine ⟨4 * n, by omega, by omega, Or.inr ?_⟩
      rw [e, scale4_back_translate, embPt_tile P (by omega)]
  · have hc : t / 4 + 1 < (route h).length := by omega
    have he := List.isChain_iff_getElem.mp hch (t / 4) hc
    rw [← rv_eq (by omega), ← rv_eq hc] at he
    have hm1 : rv (route h) (t / 4) ∈ route h := by rw [rv_eq (by omega)]; exact List.getElem_mem _
    have hm2 : rv (route h) (t / 4 + 1) ∈ route h := by rw [rv_eq hc]; exact List.getElem_mem _
    unfold walkPt
    rw [zero_add]
    rcases bond_cases h he (hvert _ hm1).2 (hvert _ hm2).2 with
      ⟨n, h1, h2, ⟨hy, hx⟩ | ⟨hy, hx⟩⟩ | ⟨n, h1, h2, ⟨hy, hx⟩ | ⟨hy, hx⟩⟩
    · refine ⟨4 * n + t % 4, by omega, by omega, Or.inl ?_⟩
      rw [hy, hx, embPt_bond P (by omega) (by omega)]
    · refine ⟨4 * n + (4 - t % 4), by omega, by omega, Or.inl ?_⟩
      rw [hy, hx, segPt_rev _ _ (by omega), embPt_bond P (by omega) (by omega)]
    · refine ⟨4 * n + t % 4, by omega, by omega, Or.inr ?_⟩
      rw [hy, hx, segPt_translate, add_assoc, hBF, embPt_bond P (by omega) (by omega)]
      simp
    · refine ⟨4 * n + (4 - t % 4), by omega, by omega, Or.inr ?_⟩
      rw [hy, hx, segPt_translate, add_assoc, hBF, segPt_rev _ _ (by omega),
        embPt_bond P (by omega) (by omega)]
      simp

/-- A tile point on the route walk is a route vertex. -/
theorem route_walk_tile (h : IsShield S P i j k) {t : ℕ} (ht : t ≤ 4 * ((route h).length - 1))
    {X : Position 2} (e : walkPt (rv (route h)) 0 t = scale4Position X) : X ∈ route h := by
  have hk := h.lt_len
  have hik := h.lt_ik
  obtain ⟨-, hch, -, -⟩ := route_facts h
  have hqlen : 0 < (route h).length := List.length_pos_iff.mpr (route_ne_nil h)
  by_cases hl : t % 4 = 0
  · have hc : t / 4 < (route h).length := by omega
    rw [walkPt_of_mod hl, zero_add, rv_eq hc] at e
    rw [← scale4Position_injective e]; exact List.getElem_mem hc
  · exfalso
    have hc : t / 4 + 1 < (route h).length := by omega
    have he := List.isChain_iff_getElem.mp hch (t / 4) hc
    rw [← rv_eq (by omega), ← rv_eq hc] at he
    unfold walkPt at e
    rw [zero_add] at e
    exact segPt_interior_ne (GraphEdge.adjacent hk he hik) (by omega) (by omega) X e

/-- Points `(X, y)` of the column of `l^k` with `y ≥ l^k(0).y` are on `c`. -/
theorem IsShield.onCut_kcol (h : IsShield S P i j k) {y : ℤ} (hy : (glueMid P k).2 ≤ y) :
    h.cut.OnCut ((glueMid P k).1, y) := by
  rw [h.glueMid_eq] at hy ⊢
  rcases eq_or_lt_of_le hy with e | hlt
  · dsimp only at e
    rw [← e, ← h.cut_end]
    exact h.onCut_embPt (by have := h.lt_ik; omega) le_rfl
  · exact h.onCut_north hlt

/-- **Row 36j, piece 1** (mrw. 2340–2346; Q4515 §2.1–2.2).  For a partial state `(M, f)` with
`i + 1 < M`, the route `r` passes through `pos(P_M)`.  The walk along `r` and its terminal half
segment starts strictly left of `g` (`stateCut_facts`) and ends on the north tail; at the first
contact it is on `f`, where H2/H3 leave only `f 0 = pos(P_M)` (a translated route point plus
`P_iP_j` would be a point of `f + P_iP_j` on `c`; the terminal half segment is off the tile
rows and columns that carry `f`), or on the common arc of `c` and `g` beyond `P_M`, excluded by
G1.12 exactly as in `Init.m0_mem_route`. -/
theorem IsShield.stateM_mem_route (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f)
    (hiM : i + 1 < M) : pathPos P M ∈ route h := by
  classical
  have hk := h.lt_len
  have hik := h.lt_ik
  have hMk := hps.shape.m_hi
  have ha := hps.toNat_cutoff
  obtain ⟨-, -, hleft, -⟩ := h.stateCut_facts hps
  have hqne := route_ne_nil h
  have hqlen : 0 < (route h).length := List.length_pos_iff.mpr hqne
  obtain ⟨-, hch, hvert, -⟩ := route_facts h
  have hadm := qStar_admissible h
  have hlastq : (route h).getLast? = some (rv (route h) ((route h).length - 1)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), rv_eq (by omega)]
  have hlast : lastPos (qStar h) = rv (route h) ((route h).length - 1) := by
    unfold lastPos
    rw [qStar_eq_cons h]
    obtain ⟨y, q', hq'⟩ := List.exists_cons_of_ne_nil hqne
    rw [hq'] at hlastq ⊢
    rw [List.getLast?_cons_cons, hlastq]; rfl
  set q := route h with hq
  set N := q.length - 1 with hN
  set L := rv q N with hL
  have hadj : ∀ c, c < N → Adjacent (rv q c) (rv q (c + 1)) := fun c hc => by
    rw [rv_eq (by omega), rv_eq (by omega)]
    exact GraphEdge.adjacent hk (List.isChain_iff_getElem.mp hch c (by omega)) hik
  obtain ⟨hT1, hT2⟩ := hadm.terminal
  rw [hlast] at hT1 hT2
  set X := (glueMid P k).1 with hX
  set Y := (glueMid P k).2 with hY
  set σ : ℤ := if X = 4 * L 0 + 2 then 1 else -1 with hσ
  have hσX : X = 4 * L 0 + 2 * σ ∧ (σ = 1 ∨ σ = -1) := by
    by_cases hx : X = 4 * L 0 + 2
    · rw [hσ, if_pos hx]; exact ⟨by omega, Or.inl rfl⟩
    · rw [hσ, if_neg hx]; exact ⟨by omega, Or.inr rfl⟩
  let β : ℕ → Point := fun t =>
    if t ≤ 4 * N then walkPt (rv q) 0 t else (4 * L 0 + σ * ((t - 4 * N : ℕ) : ℤ), 4 * L 1)
  have hβw : ∀ t, t ≤ 4 * N → β t = walkPt (rv q) 0 t := fun t ht => if_pos ht
  have hβt : ∀ t, 4 * N < t → β t = (4 * L 0 + σ * ((t - 4 * N : ℕ) : ℤ), 4 * L 1) :=
    fun t ht => if_neg (by omega)
  have hβN : β (4 * N) = (4 * L 0, 4 * L 1) := by
    rw [hβw _ le_rfl, walkPt_of_mod (by omega), zero_add, Nat.mul_div_cancel_left _ (by norm_num)]
    rfl
  have hstep : ∀ t < 4 * N + 2, UnitStep (β t) (β (t + 1)) := by
    intro t ht
    by_cases h1 : t + 1 ≤ 4 * N
    · rw [hβw _ (by omega), hβw _ h1]
      exact walkPt_unitStep (by simpa only [zero_add] using hadj (t / 4) (by omega))
    · by_cases h2 : t = 4 * N
      · subst h2
        rw [hβN, hβt _ (by omega), show 4 * N + 1 - 4 * N = 1 by omega]
        unfold UnitStep
        rcases hσX.2 with e | e <;> rw [e] <;> push_cast <;> omega
      · rw [hβt _ (by omega), hβt _ (by omega), show t = 4 * N + 1 by omega,
          show 4 * N + 1 - 4 * N = 1 by omega, show 4 * N + 1 + 1 - 4 * N = 2 by omega]
        unfold UnitStep
        rcases hσX.2 with e | e <;> rw [e] <;> push_cast <;> omega
  set κ := h.stateCut hps with hκ
  -- the start is strictly left of `g`
  have hβ0 : β 0 = scale4Position (pathPos P (i + 1)) := by
    rw [hβw _ (Nat.zero_le _), walkPt_of_mod (by norm_num), zero_add, Nat.zero_div]
    obtain ⟨rest, hr⟩ := route_head h
    rw [hq, hr]; rfl
  have hS : κ.StrictLeft (β 0) := by
    rw [hβ0, ← embPt_tile P (by omega)]; exact hleft _ le_rfl (by omega)
  -- the end is on the north tail of `g`
  have hg := h.glueMid_eq
  have hXc : X = h.cut.X1 := by rw [hX, hg]
  have hYc : Y = h.cut.y1 := by rw [hY, hg]
  have hend : κ.OnCut (β (4 * N + 2)) := by
    rw [hβt _ (by omega), show 4 * N + 2 - 4 * N = 2 by omega]
    refine ⟨(stateLen k M a : ℤ) + ((4 * L 1 - Y).toNat : ℕ), ?_⟩
    rw [h.stateCut_cutPt_end hps]
    refine Prod.ext ?_ ?_
    · show h.cut.X1 = _
      push_cast; omega
    · show h.cut.y1 + (((4 * L 1 - Y).toNat : ℕ) : ℤ) = 4 * L 1
      omega
  -- the first contact
  have hex : ∃ t, t ≤ 4 * N + 2 ∧ κ.OnCut (β t) := ⟨_, le_rfl, hend⟩
  set ts := Nat.find hex with hts
  obtain ⟨hts1, hts2⟩ : ts ≤ 4 * N + 2 ∧ κ.OnCut (β ts) := Nat.find_spec hex
  have hmin : ∀ t, t < ts → ¬κ.OnCut (β t) := fun t ht hc =>
    Nat.find_min hex ht ⟨by omega, hc⟩
  have hts0 : 0 < ts := by
    rcases Nat.eq_zero_or_pos ts with e | e
    · exact absurd (e ▸ hts2) hS.1
    · exact e
  have hp : κ.StrictLeft (β (ts - 1)) := by
    have hw := κ.pointParity_walk β (ts - 1)
      (fun t ht => hstep t (by omega)) (fun t ht => hmin t (by omega)) (ts - 1) le_rfl
    exact ⟨hmin _ (by omega), by rw [hw]; exact hS.2⟩
  -- terminal points are off the tile columns
  have hterm : 4 * N < ts → ∀ X' : Position 2, β ts ≠ scale4Position X' := by
    intro hlt X' e
    rw [hβt _ hlt] at e
    have e1 := congrArg Prod.fst e
    simp only [scale4Position] at e1
    have : ts - 4 * N = 1 ∨ ts - 4 * N = 2 := by omega
    rcases this with e5 | e5 <;> rw [e5] at e1 <;> rcases hσX.2 with e' | e' <;> rw [e'] at e1 <;>
      push_cast at e1 <;> omega
  -- a tile contact `P_M` is a route vertex
  have htile : β ts = scale4Position (pathPos P M) → pathPos P M ∈ q := by
    intro e
    by_cases hw : ts ≤ 4 * N
    · rw [hβw _ hw] at e; exact route_walk_tile h hw e
    · exact absurd e (hterm (by omega) _)
  -- contact on `f`
  have onF : ∀ z, z ≤ 0 → f z = β ts → pathPos P M ∈ q := by
    intro z hz e
    have hon0 : h.cut.OnCut (f z) → pathPos P M ∈ q := by
      intro hon
      have hz0 := (hps.inC z hz).2.mp hon
      rw [hz0, hps.shape.endpoint] at e
      exact htile e.symm
    by_cases hw : ts ≤ 4 * N
    · obtain ⟨τ, h1, h2, hτ | hτ⟩ := route_walk_cls h hw
      · apply hon0
        rw [e, hβw _ hw, hτ]; exact h.onCut_embPt (by omega) (by omega)
      · exfalso
        have := (hps.sep 1 le_rfl).2 z hz
        rw [shiftPt_one_fwd, e, hβw _ hw, hτ] at this
        exact this (h.onCut_embPt (by omega) (by omega))
    · exfalso
      rcases (by omega : ts = 4 * N + 1 ∨ ts = 4 * N + 2) with e5 | e5
      · rcases eq_or_lt_of_le hz with hz0 | hz0
        · rw [hz0, hps.shape.endpoint] at e
          exact hterm (by omega) _ e.symm
        have hb : β ts = (4 * L 0 + σ, 4 * L 1) := by
          rw [hβt _ (by omega), e5, show 4 * N + 1 - 4 * N = 1 by omega]; push_cast; ring_nf
        rw [hb] at e
        -- both neighbours of `f z` on `f` are `(4L₀ + 2σ, 4L₁)`
        have nb : ∀ z', z' ≤ 0 → UnitStep (f z) (f z') → f z' = (4 * L 0 + 2 * σ, 4 * L 1) := by
          intro z' hz' hst
          have hlat := hps.f_lattice hz'
          rw [e] at hst
          unfold UnitStep at hst
          have hc : (f z').2 = 4 * L 1 ∧ ((f z').1 = 4 * L 0 ∨ (f z').1 = 4 * L 0 + 2 * σ) := by
            rcases hσX.2 with e' | e' <;> rw [e'] at hst ⊢ <;> dsimp only at hst <;> omega
          rcases hc.2 with h0 | h0
          · exfalso
            refine hmin (4 * N) (by omega) ?_
            rw [hβN, show ((4 * L 0, 4 * L 1) : Point) = f z' from Prod.ext h0.symm hc.1.symm]
            exact (h.stateCut_onCut_iff hps _).mpr (Or.inl ⟨z', hz', rfl⟩)
          · exact Prod.ext h0 hc.1
        have e1 := nb (z + 1) (by omega) (hps.shape.step z hz0)
        have e2 := nb (z - 1) (by omega) (by
          have := hps.shape.step (z - 1) (by omega)
          rw [show z - 1 + 1 = z by ring] at this
          unfold UnitStep at this ⊢; omega)
        have := hps.shape.simple _ _ (by omega) (by omega) (e1.trans e2.symm)
        omega
      · apply hterm (by omega) (pathPos P M)
        have hon : h.cut.OnCut (f z) := by
          rw [e, hβt _ (by omega), e5, show 4 * N + 2 - 4 * N = 2 by omega]
          have : (4 * L 0 + σ * ((2 : ℕ) : ℤ)) = X := by push_cast; omega
          rw [this]; exact h.onCut_kcol (by omega)
        have hz0 := (hps.inC z hz).2.mp hon
        rw [← e, hz0, hps.shape.endpoint]
  -- contact on the common arc of `c` and `g` beyond `P_M`: impossible
  set A : ℤ := ((-a).toNat : ℤ) with hA
  set E : ℤ := ((4 * M - (4 * i + 2) : ℕ) : ℤ) - A with hE
  have sh : ∀ s' : ℤ, A ≤ s' → κ.cutPt s' = h.cut.cutPt (s' + E) := fun s' hs' => by
    rw [hκ, h.stateCut_cutPt_shift hps hs']; congr 1; rw [hE, hA]; ring
  have arc : ∀ s' : ℤ, A + 1 ≤ s' → κ.cutPt s' = β ts → False := by
    intro s hs1 hzs
    obtain ⟨e, he⟩ := UnitEdge.exists_traverses (hstep (ts - 1) (by omega))
    rw [show ts - 1 + 1 = ts by omega] at he
    have hrs : RouteStep P i k (qStar h) (β (ts - 1)) (β ts) := by
      by_cases hw : ts ≤ 4 * N
      · right; left
        set c' := (ts - 1) / 4 with hc'
        set l' := (ts - 1) % 4 with hl'
        have hc'N : c' < N := by omega
        refine ⟨(rv q c', rv q (c' + 1)), ?_, l', by omega, ?_, ?_⟩
        · show (rv q c', rv q (c' + 1)) ∈ q.zip q.tail
          refine Geometry.mem_zip_tail_iff.mpr ⟨c', by omega, ?_⟩
          rw [rv_eq (by omega), rv_eq (by omega)]
        · rw [hβw _ (by omega)]; unfold walkPt; rw [zero_add]
        · rw [hβw _ hw]
          by_cases h3 : l' < 3
          · unfold walkPt
            rw [zero_add, show ts / 4 = c' by omega, show ts % 4 = l' + 1 by omega]
          · rw [walkPt_of_mod (by omega), zero_add, show ts / 4 = c' + 1 by omega,
              show l' + 1 = 4 by omega, segPt_four]
      · right; right
        have hst := hstep (ts - 1) (by omega)
        rw [show ts - 1 + 1 = ts by omega] at hst
        refine ⟨hst, ?_, ?_⟩
        · by_cases h4 : ts - 1 = 4 * N
          · rw [h4, hβN]
            refine ⟨by rw [hlast], ?_, ?_⟩ <;> rw [hlast] <;>
              simp only [min_def, max_def] <;> split_ifs <;> rcases hσX.2 with e' | e' <;> omega
          · rw [hβt _ (by omega), show ts - 1 - 4 * N = 1 by omega]
            refine ⟨by rw [hlast], ?_, ?_⟩ <;> rw [hlast] <;>
              simp only [min_def, max_def] <;> split_ifs <;> rcases hσX.2 with e' | e' <;>
              rw [e'] <;> push_cast <;> omega
        · rw [hβt _ (by omega)]
          have : ts - 4 * N = 1 ∨ ts - 4 * N = 2 := by omega
          refine ⟨by rw [hlast], ?_, ?_⟩ <;> rw [hlast] <;>
            rcases this with e5 | e5 <;> rw [e5] <;>
            simp only [min_def, max_def] <;> split_ifs <;> rcases hσX.2 with e' | e' <;>
            rw [e'] <;> push_cast <;> omega
    have hRE := hadm.curve_edges _ _ hrs e he
    have hu : h.cut.IsCutStep (κ.cutPt (s - 1)) (β ts) :=
      ⟨s - 1 + E, (sh (s - 1) (by omega)).symm, by
        rw [show s - 1 + E + 1 = s + E by ring, ← sh s (by omega), hzs]⟩
    have hv : h.cut.IsCutStep (β ts) (κ.cutPt (s + 1)) :=
      ⟨s + E, by rw [← sh s (by omega), hzs], by rw [sh (s + 1) (by omega)]; congr 1; ring⟩
    have hu' : κ.IsCutStep (κ.cutPt (s - 1)) (β ts) :=
      ⟨s - 1, rfl, by rw [show s - 1 + 1 = s by ring, hzs]⟩
    have hv' : κ.IsCutStep (β ts) (κ.cutPt (s + 1)) := ⟨s, hzs, rfl⟩
    have hinj := h.cut.cutPt_injective
    have cutEdge_c : h.cut.isCutEdge e → False := by
      rintro ⟨k', hk'⟩
      have hzc : β ts = h.cut.cutPt (s + E) := by rw [← sh s (by omega), hzs]
      rcases he with ⟨ep, ez⟩ | ⟨ep, ez⟩ <;> rcases hk' with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · have : k' + 1 = s + E := hinj (by rw [a2, ← ez, hzc])
        apply hp.1; rw [ep, ← a1, show k' = s - 1 + E by omega, ← sh (s - 1) (by omega)]
        exact ⟨_, rfl⟩
      · have : k' = s + E := hinj (by rw [a1, ← ez, hzc])
        apply hp.1; rw [ep, ← a2, show k' + 1 = s + 1 + E by omega, ← sh (s + 1) (by omega)]
        exact ⟨_, rfl⟩
      · have : k' = s + E := hinj (by rw [a1, ← ez, hzc])
        apply hp.1; rw [ep, ← a2, show k' + 1 = s + 1 + E by omega, ← sh (s + 1) (by omega)]
        exact ⟨_, rfl⟩
      · have : k' + 1 = s + E := hinj (by rw [a2, ← ez, hzc])
        apply hp.1; rw [ep, ← a1, show k' = s - 1 + E by omega, ← sh (s - 1) (by omega)]
        exact ⟨_, rfl⟩
    rcases hRE with hc | ⟨hlo, hhi⟩
    · exact cutEdge_c hc
    · by_cases hc : h.cut.isCutEdge e
      · exact cutEdge_c hc
      by_cases hd : κ.isCutEdge e
      · exact hp.1 (κ.onCut_of_cutEdge he hd).1
      have hbt : e.base = β ts ∨ e.tip = β ts := by
        rcases he with ⟨-, ez⟩ | ⟨-, ez⟩
        · exact Or.inr ez.symm
        · exact Or.inl ez.symm
      obtain ⟨⟨-, hlo'⟩, -⟩ := (h.cut.g1_12 κ hu hv hu' hv').2.2 e hbt hc hd
      have hR := hlo'.mp hlo
      obtain ⟨f1, -, -⟩ := κ.flank_parity_of_offcut
        ((UnitEdge.traverses_comm _ _ _).mp he) hp.1
      unfold TwoEndedCut.RightCell at hR
      rw [f1, hp.2] at hR
      have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
      exact hz _ hR
  rcases (h.stateCut_onCut_iff hps _).mp hts2 with ⟨z, hz, e⟩ | ⟨t', h1, h2, e⟩ | hR
  · exact onF z hz e
  · rcases eq_or_lt_of_le h1 with e4 | hlt
    · rw [← e4, embPt_tile P (by omega)] at e
      exact htile e.symm
    · exfalso
      refine arc (A + ((t' - 4 * M : ℕ) : ℤ)) (by omega) ?_
      rw [hA, show ((-a).toNat : ℤ) + ((t' - 4 * M : ℕ) : ℤ) =
          (((-a).toNat + (t' - 4 * M) : ℕ) : ℤ) by push_cast; ring,
        h.stateCut_cutPt_core hps (by unfold stateLen; omega), stateFn_R2 hps (by omega),
        show 4 * M + ((-a).toNat + (t' - 4 * M) - (-a).toNat) = t' by omega]
      exact e
  · exfalso
    rw [onOpenRay_north_iff, hg] at hR
    obtain ⟨hR1, hR2⟩ := hR
    refine arc ((stateLen k M a : ℤ) + (((β ts).2 - h.cut.y1).toNat : ℕ)) (by
      unfold stateLen; omega) ?_
    rw [h.stateCut_cutPt_end hps]
    refine Prod.ext hR1.symm ?_
    show h.cut.y1 + ((((β ts).2 - h.cut.y1).toNat : ℕ) : ℤ) = (β ts).2
    omega

/-- Under DEG the dropped final vertex is a translated vertex, never `pos(P_M)` (H3: `P_M + w`
is not on `c`); hence `pos(P_M) ∈ r` gives `pos(P_M) ∈ r̂`. -/
theorem IsShield.stateM_mem_cutRoute (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f)
    (hiM : i + 1 < M) : pathPos P M ∈ cutRoute h := by
  have hk := h.lt_len
  have hr := h.stateM_mem_route hps hiM
  unfold cutRoute
  by_cases hd : FinalEdgeDeg P i j k (route h)
  · have hd' := hd
    obtain ⟨pre, a', b', hrt, -, n, hn1, hn2, hnab⟩ := hd'
    rw [normalize_of_deg hd, hrt, show pre ++ [a', b'] = (pre ++ [a']) ++ [b'] by simp,
      List.dropLast_concat]
    rw [hrt] at hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | hr | hr
    · exact List.mem_append_left _ hr
    · rw [hr]; exact List.mem_append_right _ (List.mem_singleton_self _)
    · exfalso
      have hb : ∃ c, j + 1 ≤ c ∧ c ≤ k ∧
          b' = Position.translate (backShift P i j) (pathPos P c) := by
        rcases Sym2.eq_iff.mp hnab with ⟨-, hb⟩ | ⟨-, hb⟩
        · exact ⟨n + 1, by omega, by omega, hb⟩
        · exact ⟨n, hn1, by omega, hb⟩
      obtain ⟨c, hc1, hc2, hbc⟩ := hb
      have := (hps.sep 1 le_rfl).2 0 le_rfl
      rw [shiftPt_one_fwd, hps.shape.endpoint, hr, hbc, scale4_back_translate,
        ← embPt_tile P (by omega)] at this
      exact this (h.onCut_embPt (by have := h.lt_ij; have := h.le_jk; omega) (by omega))
  · rw [normalize_of_not hd]; exact hr

end Visit

section Reset

open Tile.MRW20.Route Tile.MRW20.TwoWay Tile.MRW20.Init

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ M s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem shiftPt_one_fwd' (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    shiftPt P i j 1 = scale4Position (fwdShift P i j) := by
  simp only [shiftPt, scale4Position, fwdShift, Pi.sub_apply, one_mul]

theorem scale4_translatePos (w X : Position 2) :
    scale4Position (Position.translate w X) = scale4Position X + scale4Position w := by
  simp only [scale4Position, Position.translate, Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem fwd_eq_iff (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) {X Y : Position 2} :
    Position.translate (fwdShift P i j) X = Y ↔
      X + ((1 : ℕ) : ℤ) • (pathPos P j - pathPos P i) = Y := by
  constructor <;> intro e <;> rw [← e] <;> funext c <;>
    simp only [Position.translate, fwdShift, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Nat.cast_one, one_mul] <;> ring

/-- The start column of `g` is the column of the tail of `f`. -/
theorem IsShield.stateCut_X0 (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f) :
    (h.stateCut hps).X0 = (f a).1 := by
  unfold TwoEndedCut.X0
  rw [h.stateCut_pt hps (Nat.zero_le _), stateFn_R1 (Nat.zero_le _)]
  simp

/-- **H3 ⇒ `f + P_iP_j` is strictly right of `g`.**  It misses `f` and `c ⊇ g ∖ f` (H3), and its
south tail lies east of the tail of `g`. -/
theorem PartialState.fw_strictRight_g {h : IsShield S P i j k} (hps : PartialState h m₀ M s a f)
    {z : ℤ} (hz : z ≤ 0) : (h.stateCut hps).StrictRight (f z + shiftPt P i j 1) := by
  have hv := h.vector_east
  have hcut := hps.shape.cutoff_nonpos
  have s1 : ∀ z1 z2 : ℤ, z1 ≤ 0 → z2 ≤ 0 → f z1 + shiftPt P i j 1 ≠ f z2 := fun z1 z2 h1 h2 => by
    have := (hps.sep 1 le_rfl).1 z1 z2 h1 h2; rwa [Nat.cast_one] at this
  have s2 : ∀ z1 : ℤ, z1 ≤ 0 → ¬h.cut.OnCut (f z1 + shiftPt P i j 1) := fun z1 h1 => by
    have := (hps.sep 1 le_rfl).2 z1 h1; rwa [Nat.cast_one] at this
  have hoff : ∀ z', z' ≤ 0 → ¬(h.stateCut hps).OnCut (f z' + shiftPt P i j 1) := by
    intro z' hz' hon
    rcases (h.stateCut_onCut_iff hps _).mp hon with ⟨z'', hz'', e⟩ | ⟨t, h1, h2, e⟩ | hr
    · exact s1 z' z'' hz' hz'' e.symm
    · apply s2 z' hz'
      rw [← e]; exact h.onCut_embPt (by have := hps.shape.m_lo; omega) h2
    · apply s2 z' hz'
      rw [onOpenRay_north_iff] at hr
      have e : f z' + shiftPt P i j 1 = ((glueMid P k).1, (f z' + shiftPt P i j 1).2) :=
        Prod.ext hr.1 rfl
      rw [e]; exact h.onCut_kcol hr.2.le
  have htail : ∀ r : ℕ, (h.stateCut hps).StrictRight (f (a - r) + shiftPt P i j 1) := by
    intro r
    refine south_strictRight (h.stateCut hps) rfl rfl ?_ ?_
    · rw [h.stateCut_X0, hps.shape.tail_pt r]
      simp only [Prod.fst_add, shiftPt]
      linarith
    · intro r'
      have e : (((f (a - r) + shiftPt P i j 1).1, (f (a - r) + shiftPt P i j 1).2 - r') : Point) =
          f (a - ((r + r' : ℕ) : ℤ)) + shiftPt P i j 1 := by
        rw [hps.shape.tail_pt r, hps.shape.tail_pt (r + r')]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add]; push_cast; ring
      rw [e]
      exact hoff _ (by omega)
  rcases le_or_gt z a with hza | hza
  · have := htail (a - z).toNat
    rwa [show a - ((a - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - a).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a + r) + shiftPt P i j 1)
        (f (a + (r + 1 : ℕ)) + shiftPt P i j 1) := by
      intro r hr
      apply unitStep_add
      have := hps.shape.step (a + r) (by omega)
      rwa [show a + ((r + 1 : ℕ) : ℤ) = a + r + 1 by push_cast; ring]
    have hpar := (h.stateCut hps).pointParity_walk (fun r => f (a + r) + shiftPt P i j 1) n hstep
      (fun r hr => hoff _ (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a + (n : ℤ) = z by omega] at hpar
    exact ⟨hoff z hz, by rw [hpar]; exact h0.2⟩

/-- **Row 36j, the reset data at a partial state** (Q4515 §2.3–2.4).  For a partial state
`(M, f)` with `i + 1 < M` and `j < k`: the route index `b` of `P_M`, the last route contact
`a < b` with its unique target `v'`, no contact in `(a, b]` (at `b` by H3), and the forward run
`R_{a..b} = P_{u'..M}` (Claim 3.10). -/
theorem IsShield.state_contact_data (h : IsShield S P i j k) (hjk : j < k)
    (hps : PartialState h m₀ M s a f) (hiM : i + 1 < M) :
    ∃ b a' u' v', a' < b ∧ b < (cutRoute h).length ∧ i + 1 ≤ u' ∧ u' < M ∧ i + 1 ≤ v' ∧
      v' ≤ k ∧ rv (cutRoute h) b = pathPos P M ∧
      (∀ d, d ≤ b - a' → rv (cutRoute h) (a' + d) = pathPos P (u' + d)) ∧ u' + (b - a') = M ∧
      Contact h a' v' ∧ (∀ v, Contact h a' v → v = v') ∧
      ∀ a'', a' < a'' → a'' ≤ b → ∀ v, ¬Contact h a'' v := by
  classical
  have hk := h.lt_len
  have hij := h.lt_ij
  have hMk := hps.shape.m_hi
  have hlo := hps.shape.m_lo
  obtain ⟨b, hbl, hbget⟩ := List.mem_iff_getElem.mp (h.stateM_mem_cutRoute hps hiM)
  have hrb : rv (cutRoute h) b = pathPos P M := by rw [rv_eq hbl]; exact hbget
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [rv_zero h] at hrb
    have := pathPos_inj P (by omega) (by omega) hrb
    omega
  have hc0 : Contact h 0 (j + 1) := ⟨by omega, hjk, by rw [rv_zero h, h.fwd_succ]⟩
  let F : Finset ℕ := (Finset.range b).filter fun a => ∃ v, Contact h a v
  have h0F : 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), _, hc0⟩
  obtain ⟨a', haF, hmax⟩ := F.exists_max_image id ⟨0, h0F⟩
  obtain ⟨hab, v', hv'⟩ := Finset.mem_filter.mp haF
  rw [Finset.mem_range] at hab
  have hnc : ∀ a'', a' < a'' → a'' ≤ b → ∀ v, ¬Contact h a'' v := by
    intro a'' h1 h2 v hc
    rcases lt_or_eq_of_le h2 with hlt | rfl
    · have := hmax a'' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, v, hc⟩)
      simp only [id] at this; omega
    · obtain ⟨hv1, hv2, e⟩ := hc
      rw [hrb] at e
      have := (hps.sep 1 le_rfl).2 0 le_rfl
      rw [shiftPt_one_fwd, hps.shape.endpoint, ← scale4_translatePos, e,
        ← embPt_tile P (by omega)] at this
      exact this (h.onCut_embPt (by omega) (by omega))
  have huniq : ∀ v, Contact h a' v → v = v' := by
    rintro v ⟨-, hv2, hv⟩
    have := hv'.2.1
    exact pathPos_inj P (by omega) (by omega) (hv.symm.trans hv'.2.2)
  have hrun := contact_run_forward h hbl hab hrb hMk hlo hnc
  obtain ⟨h1, h2, e⟩ := hrun (b - a') le_rfl
  rw [show b - (b - a') = a' by omega] at e
  refine ⟨b, a', M - (b - a'), v', hab, hbl, h1, by omega, hv'.1, hv'.2.1, hrb, fun d hd => ?_,
    by omega, hv', huniq, hnc⟩
  obtain ⟨-, -, e'⟩ := hrun (b - a' - d) (by omega)
  rw [show b - (b - a' - d) = a' + d by omega,
    show M - (b - a' - d) = M - (b - a') + d by omega] at e'
  exact e'

/-- **Translated source contacts with exponent `q`.**  If no tile `P_n`, `b < n ≤ m`, is moved by
`q·P_iP_j` onto a tile of `P_{i+1..k}`, then a micro point `σ ∈ [4b, 4m]` of `E[P] + q·P_iP_j`
on `E[P_{i+1..k}]` (index `τ ∈ [4(i+1), 4k]`) is the tile `P_b + q·P_iP_j = P_{τ/4}`. -/
theorem trans_q_contact (hk : k + 1 < P.nodes.length) {b m q : ℕ} (hmk : m ≤ k)
    (hnc : ∀ n d, b < n → n ≤ m → i + 1 ≤ d → d ≤ k →
      pathPos P n + (q : ℤ) • (pathPos P j - pathPos P i) ≠ pathPos P d)
    {σ τ : ℕ} (h1 : 4 * b ≤ σ) (h2 : σ ≤ 4 * m) (h3 : 4 * (i + 1) ≤ τ) (h4 : τ ≤ 4 * k)
    (e : embPt P σ + shiftPt P i j q = embPt P τ) :
    σ = 4 * b ∧ τ % 4 = 0 ∧
      pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (τ / 4) := by
  have hτlen : τ < 4 * (P.nodes.length - 1) := by omega
  have hσlen : σ < 4 * (P.nodes.length - 1) := by omega
  obtain ⟨c1, c2, hc⟩ : ∃ c1 c2 : ℤ, shiftPt P i j q = (4 * c1, 4 * c2) := ⟨_, _, rfl⟩
  have tileOf : ∀ n, n % 4 = 0 → n < 4 * (P.nodes.length - 1) →
      embPt P n = scale4Position (pathPos P (n / 4)) := fun n hn hn' => by
    have := embPt_tile P (n := n / 4) (by omega)
    rwa [show 4 * (n / 4) = n by omega] at this
  by_cases hτ0 : τ % 4 = 0
  · have eτ := tileOf τ hτ0 hτlen
    have e' := e
    rw [hc, eτ] at e'
    have e0 := congrArg Prod.fst e'
    have e1 := congrArg Prod.snd e'
    simp only [Prod.fst_add, Prod.snd_add, scale4Position] at e0 e1
    have hσ0 : σ % 4 = 0 := embPt_tile_index P hσlen (p := embPt P σ)
      ⟨⟨pathPos P (τ / 4) 0 - c1, by linarith⟩, ⟨pathPos P (τ / 4) 1 - c2, by linarith⟩⟩ rfl
    rw [tileOf σ hσ0 hσlen, eτ] at e
    have et := transEq_of_scale4 P i j _ _ _ e
    have hσb : σ / 4 = b := by
      by_contra hne
      exact hnc (σ / 4) (τ / 4) (by omega) (by omega) (by omega) (by omega) et
    refine ⟨by omega, hτ0, ?_⟩
    rw [← hσb]; exact et
  · exfalso
    by_cases hσ0 : σ % 4 = 0
    · have e' := e
      rw [hc, tileOf σ hσ0 hσlen] at e'
      have e0 := congrArg Prod.fst e'
      have e1 := congrArg Prod.snd e'
      simp only [Prod.fst_add, Prod.snd_add, scale4Position] at e0 e1
      exact hτ0 (embPt_tile_index P hτlen (p := embPt P τ)
        ⟨⟨pathPos P (σ / 4) 0 + c1, by linarith⟩, ⟨pathPos P (σ / 4) 1 + c2, by linarith⟩⟩ rfl)
    · have e2 : embPt P (4 * (σ / 4) + σ % 4) + shiftPt P i j q =
          embPt P (4 * (τ / 4) + τ % 4) := by
        rw [Nat.div_add_mod, Nat.div_add_mod]; exact e
      rcases embPt_overlap P i j q (b := σ / 4) (c := τ / 4) (by omega) (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e2 with ⟨-, eB, -⟩ | ⟨-, eB, -⟩
      · exact hnc (σ / 4 + 1) (τ / 4 + 1) (by omega) (by omega) (by omega) (by omega) eB
      · exact hnc (σ / 4 + 1) (τ / 4) (by omega) (by omega) (by omega) (by omega) eB

/-- **Row 36j, piece 2** (F2 §1.5 "`Q′ ∩ f′ ⊆ {P_{m′}}` for `t ≥ 2`" and §2 "sub-case
`u′ > m`").  Let `f' = caseBCurve P i j b m t f` be the Case-B curve and `E[P_{u'..M}]` a run
with no later contact.  Unless `t = 1` and `u' ≤ m`, a micro point of `E[P_{u'..M}] + P_iP_j` on
`f'` is the start `P_{u'} + P_iP_j`: on the old part `f + t·w` it would put `f + (t−1)·w` on `c`
(H3) or, for `t = 1`, a point of `E[P_{u'..}]` on `f` (H2 forces `P_m`, before `u'`); on the
reversed part `E[P_{b..m}] + t·w` it is a source contact of exponent `t − 1` (E1 leaves only
`P_b`, so the point is `P_M`) or, for `t = 1`, a source point before `u'`. -/
theorem IsShield.caseB_curve_trans (h : IsShield S P i j k) {u m v b t M' : ℕ}
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m b t M')
    {u' : ℕ} (hu1 : i + 1 ≤ u') (hdir : 2 ≤ t ∨ m < u') (hu'M : u' ≤ M') (hMk : M' ≤ k)
    (hnc : ∀ n d, u' < n → n ≤ M' → i + 1 ≤ d → d ≤ k →
      Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P d)
    {τ : ℕ} (h1 : 4 * u' ≤ τ) (h2 : τ ≤ 4 * M') {z : ℤ} (hz : z ≤ 0)
    (e : caseBCurve P i j b m t f z = embPt P τ + shiftPt P i j 1) : τ = 4 * u' := by
  have hk := h.lt_len
  have hbm := hext.cand.2.1
  have ht := hext.cand.2.2.1
  have hub := hext.cand.1
  have hmk : m ≤ k := hst.shape.m_hi
  have hsep : ∀ q : ℕ, 1 ≤ q → ∀ z', z' ≤ 0 → ¬h.cut.OnCut (f z' + shiftPt P i j q) :=
    fun q hq z' hz' => (hst.sep q hq).2 z' hz'
  have hsplit : shiftPt P i j (t : ℤ) = shiftPt P i j ((t - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; omega
  rcases caseBCurve_cases P i j b m t f hbm hz with ⟨hz1, ef⟩ | ⟨n, hn, rfl, ef⟩
  · rw [ef] at e
    set z' := z + 4 * ((m : ℤ) - b)
    have hz' : z' ≤ 0 := by omega
    rcases hdir with ht2 | hmu
    · exfalso
      rw [hsplit, ← add_assoc] at e
      have e' := add_right_cancel e
      exact hsep (t - 1) (by omega) z' hz' (by rw [e']; exact h.onCut_embPt (by omega) (by omega))
    · rcases Nat.lt_or_ge t 2 with ht1 | ht2
      · obtain rfl : t = 1 := by omega
        rw [Nat.cast_one] at e
        have e' := add_right_cancel e
        have hon : h.cut.OnCut (f z') := by rw [e']; exact h.onCut_embPt (by omega) (by omega)
        have hz0 := (hst.inC z' hz').2.mp hon
        rw [hz0, hst.f0] at e'
        have := embPt_inj P (by omega) (by omega) e'
        omega
      · exfalso
        rw [hsplit, ← add_assoc] at e
        have e' := add_right_cancel e
        exact hsep (t - 1) (by omega) z' hz' (by rw [e']; exact h.onCut_embPt (by omega) (by omega))
  · rw [ef] at e
    rcases Nat.lt_or_ge t 2 with ht1 | ht2
    · obtain rfl : t = 1 := by omega
      rw [Nat.cast_one] at e
      have := embPt_inj P (by omega) (by omega) (add_right_cancel e)
      omega
    · rw [hsplit, ← add_assoc] at e
      have e' := add_right_cancel e
      obtain ⟨-, hτ0, et⟩ := trans_q_contact (i := i) (j := j) (b := b) (m := m) (q := t - 1) hk hmk
        (fun n d hn1 hn2 hd1 hd2 ed =>
          hext.no_later hn1 hn2 (q := t - 1) (by omega) hd1 hd2 ed)
        (σ := 4 * b + n) (τ := τ) (by omega) (by omega) (by omega) (by omega) e'
      -- `P_{τ/4} + w = P_b + t·w = P_{M'}`
      have hM := hext.cand.2.2.2.2.2
      obtain ⟨a0, a1⟩ := (transEq_iff P i j _ _ _).mp et
      obtain ⟨b0, b1⟩ := (transEq_iff P i j _ _ _).mp hM
      have htt : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      rw [htt] at a0 a1
      have hcont : Position.translate (fwdShift P i j) (pathPos P (τ / 4)) = pathPos P M' := by
        refine position2_ext ?_ ?_ <;>
          simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
        · linear_combination b0 - a0
        · linear_combination b1 - a1
      by_contra hne
      exact hnc (τ / 4) M' (by omega) (by omega) (by have := hext.cand.2.2.2.1; omega) hMk hcont

/-- **Row 36j, Lemma A** (`caseB_direct_or_claimR`, Q4492 §4, Q4515 §3.1; F2 §1.5 and §2).
At a Case-B step `(b, t, M)` of an ordinary state, given row 33 and the typed common route: the
Case-B curve completes to an ordinary state at `M`, or to a special state at `M`, or the step is
the Claim-R pattern `b = u`, `t = 1`, `M = v` with condition L. -/
theorem IsShield.caseB_direct_or_claimR (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (hjk : j < k)
    (hm : IsDominant P i j k m₀) (h33 : TranslatedRouteInD h) (hR : CommonRoute h)
    {u m v b t M' : ℕ} (hst : OrdinaryState h m₀ u m v s a f)
    (hext : ExtremalContact P i j k u m b t M') (hB : m < M') :
    (∃ u' v', OrdinaryState h m₀ u' M' v' (s + t) (caseBCutoff b m a)
        (caseBCurve P i j b m t f)) ∨
      (∃ u', SpecialState h m₀ u' M' (s + t) (caseBCutoff b m a) (caseBCurve P i j b m t f)) ∨
      (b = u ∧ t = 1 ∧ M' = v ∧ m < v ∧ NoIntermediateContact P i j k m v) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hP' : ProduciblePath S P := ⟨parent, hP⟩
  have hps := h.caseB_partialState hm hst hext hB
  have hlo := hst.shape.m_lo
  have hMk := hps.shape.m_hi
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  obtain ⟨br, ar, u', v', hab, hb, hu1, hu'M, hv1, hvk', hrb, hrun, hbam, hc, huniq, hnc⟩ :=
    h.state_contact_data hjk hps (by omega)
  have hv := contact_ge_succ_j h hP h33 (by omega) hc
  obtain ⟨hcu, hnc', hnot⟩ := run_facts h hbam hab.le hrun hc hv hnc
  have hra : rv (cutRoute h) ar = pathPos P u' := by
    have := hrun 0 (Nat.zero_le _); simpa using this
  -- a contact at a run index after `ar`
  have runContact : ∀ n d, u' < n → n ≤ M' → i + 1 ≤ d → d ≤ k →
      pathPos P n + ((1 : ℕ) : ℤ) • (pathPos P j - pathPos P i) = pathPos P d → False := by
    intro n d h1 h2 h3 h4 ed
    exact hnc' n d h1 h2 h3 h4 ((fwd_eq_iff P i j).mpr ed)
  by_cases hfail : t = 1 ∧ u' ≤ m
  · -- the Claim-R pattern
    obtain ⟨rfl, hum'⟩ := hfail
    have hM := hext.cand.2.2.2.2.2
    rw [Nat.cast_one] at hM
    have hub := hext.cand.1
    have hbm := hext.cand.2.1
    have hx : TransEmb P i j u m 1 (embPt P (4 * b) + shiftPt P i j 1) :=
      ⟨4 * b, by omega, by omega, rfl⟩
    have hbM : embPt P (4 * b) + shiftPt P i j 1 = scale4Position (pathPos P M') := by
      rw [embPt_tile P (by omega)]; exact scale4_of_transEq P i j b M' 1 hM
    have hon : h.cut.OnCut (embPt P (4 * b) + shiftPt P i j 1) := by
      rw [hbM, ← embPt_tile P (by omega)]; exact h.onCut_embPt (by omega) (by omega)
    have e := hst.contact.cut_once _ hx hon
    rw [hbM] at e
    have hMv : M' = v := pathPos_inj P (by omega) (by omega) (scale4Position_injective e)
    have huv := hst.uv
    rw [← hMv, ← hbM, ← embPt_tile P (by omega)] at huv
    have hbu : b = u := by
      have := embPt_inj P (by omega) (by omega) (add_right_cancel huv)
      omega
    have hu'b : u' = b := by
      rcases lt_trichotomy u' b with hlt | heq | hgt
      · exfalso
        apply hnc (ar + (b - u')) (by omega) (by omega) M'
        refine ⟨by omega, hMk, ?_⟩
        rw [hrun (b - u') (by omega), show u' + (b - u') = b by omega, fwd_eq_iff, Nat.cast_one]
        exact hM
      · exact heq
      · exfalso
        have hcand : ContactCandidate P i j k u m u' 1 v' :=
          ⟨by omega, hum', le_rfl, hv1, hvk', (fwd_eq_iff P i j).mp hcu⟩
        rcases hext.max u' 1 v' hcand with h1 | ⟨h1, -⟩ <;> omega
    refine Or.inr (Or.inr ⟨hbu, rfl, hMv, by omega, fun b' h1 h2 d hd1 hd2 ed => ?_⟩)
    exact runContact b' d (by omega) (by omega) hd1 hd2 ed
  -- the direct reset
  have hdir : 2 ≤ t ∨ m < u' := by have := hext.cand.2.2.1; omega
  set w4 := scale4Position (fwdShift P i j) with hw4
  have hs1 : shiftPt P i j 1 = w4 := shiftPt_one_fwd' P i j
  have hX0 : embPt P (4 * u') + w4 = scale4Position (pathPos P v') := by
    rw [embPt_tile P (by omega), ← hcu, scale4_translatePos]
  have key : ∀ t', 4 * u' ≤ t' → t' ≤ 4 * M' → ∀ s', 4 * i + 2 ≤ s' → s' ≤ 4 * k + 2 →
      embPt P s' = embPt P t' + w4 →
      embPt P t' + w4 = scale4Position (pathPos P v') ∨
        (v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t' + w4)) := by
    intro t' ht1 ht2 s' hs1' hs2 he
    rcases trans_core_contact hk hu1 hu'M.le hMk hnc' hnot ht1 ht2 hs1' hs2 he.symm with
      ⟨rfl, -, -, -, -⟩ | ⟨-, hA, hB', hsk, -⟩
    · exact Or.inl hX0
    · have hvk'' : v' = k := pathPos_inj P (by omega) (by omega) (hcu.symm.trans hA)
      exact Or.inr ⟨hvk'', hB', s', by omega, hs2, he⟩
  have cutc : ∀ t', 4 * u' ≤ t' → t' ≤ 4 * M' →
      h.cut.OnCut (embPt P t' + w4) →
      embPt P t' + w4 = scale4Position (pathPos P v') ∨
        (v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t' + w4)) := by
    intro t' ht1 ht2 hon
    rcases glueCut_onCut hon with ⟨s', h1, h2, he⟩ | hr | hr
    · exact key t' ht1 ht2 s' h1 h2 he
    · exfalso
      rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at hr
      exact run_misses_south h hP' h33 hb hbam hab.le hMk hrun ht1 ht2 hr
    · exfalso
      rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
      exact trans_misses_north h hu1 hMk ht1 ht2 hr
  have bdry : ∀ t', 4 * u' ≤ t' → t' ≤ 4 * M' →
      StateBoundaryPoint P k M' (caseBCurve P i j b m t f) (embPt P t' + w4) →
      embPt P t' + w4 = scale4Position (pathPos P v') ∨
        (v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t' + w4)) := by
    intro t' ht1 ht2 hx
    rcases hx with ⟨z, hz, ez⟩ | ⟨s', h1, h2, he⟩ | hr
    · rw [← hs1] at ez
      have := h.caseB_curve_trans hst hext hu1 hdir hu'M.le hMk hnc' ht1 ht2 hz ez
      subst this
      exact Or.inl hX0
    · exact key t' ht1 ht2 s' (by omega) h2 he
    · exact absurd hr (trans_misses_north h hu1 hMk ht1 ht2)
  -- `M ≤ v'`: the translated run joins `P_{v'}` to `P_M + w` without meeting `g`
  have hMv : M' ≤ v' := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨-, -, hleft, -⟩ := h.stateCut_facts hps
    set κ := h.stateCut hps with hκ
    have hL : κ.StrictLeft (scale4Position (pathPos P v')) := by
      rw [← embPt_tile P (by omega)]; exact hleft _ (by omega) (by omega)
    set N := 4 * (M' - u') with hN
    let β : ℕ → Point := fun n => embPt P (4 * u' + n) + w4
    have hstep : ∀ n < N, UnitStep (β n) (β (n + 1)) := by
      intro n hn
      simp only [β]
      apply unitStep_add
      rw [show 4 * u' + (n + 1) = 4 * u' + n + 1 by omega]
      exact embPt_step P (by omega)
    have hoff : ∀ n ≤ N, ¬κ.OnCut (β n) := by
      intro n hn hon
      rcases bdry (4 * u' + n) (by omega) (by omega) ((h.stateCut_onCut_iff hps _).mp hon) with
        e | ⟨hvk'', -, -⟩
      · exact hL.1 (by rw [← e]; exact hon)
      · omega
    have hw := κ.pointParity_walk β N hstep hoff N le_rfl
    have hNpt : β N = caseBCurve P i j b m t f 0 + shiftPt P i j 1 := by
      simp only [β]
      rw [hps.shape.endpoint, show 4 * u' + N = 4 * M' by omega, embPt_tile P (by omega), hs1]
    have hR := hps.fw_strictRight_g (z := 0) le_rfl
    rw [← hNpt] at hR
    have h0 : β 0 = scale4Position (pathPos P v') := by simp only [β, add_zero]; exact hX0
    have e1 := hR.2
    rw [hw, h0, hL.2] at e1
    have hz : ∀ x : ZMod 2, x ≠ x + 1 := by decide
    exact hz _ e1
  have hshift : pathPos P v' - pathPos P u' = pathPos P j - pathPos P i := by
    rw [← hcu]
    funext c
    simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
    ring
  have htyped : (pathNode P u').2 = (pathNode P v').2 := by
    obtain ⟨R, hpos, ht1, ht2, -, -⟩ := hR
    have hmem : pathPos P u' ∈ TypedWord.positions R := by
      rw [hpos, ← hra, rv_eq (by omega)]; exact List.getElem_mem _
    obtain ⟨n, hnR, hn1⟩ := List.mem_map.mp hmem
    have e1 := ht1 n hnR u' hu1 (by omega) hn1
    have e2 := ht2 n hnR v' hv hvk' (by
      rw [hn1, ← hcu]
      funext c
      simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
      ring)
    exact e1.symm.trans e2
  have hTE : ∀ x, TransEmb P i j u' M' 1 x → ∃ t', 4 * u' ≤ t' ∧ t' ≤ 4 * M' ∧
      x = embPt P t' + w4 := by
    rintro x ⟨t', h1, h2, rfl⟩
    exact ⟨t', h1, h2, by rw [hs1]⟩
  by_cases hsp : v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) =
      pathPos P (k + 1)
  · right; left
    obtain ⟨hvk'', hk1⟩ := hsp
    have hex : ExitHalfPoint P k (scale4Position (pathPos P v')) :=
      ⟨4 * k, le_rfl, by omega, by rw [embPt_tile P (by omega), hvk'']⟩
    refine ⟨u', ⟨hps, hu1, hu'M.le, hMk, by rw [← hvk'']; exact hshift,
      by rw [← hvk'']; exact htyped, ?_, ?_, ?_⟩⟩
    · rw [← hk1]
      funext c
      simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
      ring
    · intro x hx hon
      obtain ⟨t', h1, h2, rfl⟩ := hTE x hx
      rcases cutc t' h1 h2 hon with e | ⟨-, -, hE⟩
      · rw [e]; exact hex
      · exact hE
    · intro x hx hbd
      obtain ⟨t', h1, h2, rfl⟩ := hTE x hx
      rcases bdry t' h1 h2 hbd with e | ⟨-, -, hE⟩
      · rw [e]; exact hex
      · exact hE
  · left
    refine ⟨u', v', hps, ⟨hu1, hu'M.le, hMv, hvk', hshift, htyped, ?_, ?_⟩⟩
    · intro x hx hon
      obtain ⟨t', h1, h2, rfl⟩ := hTE x hx
      rcases cutc t' h1 h2 hon with e | ⟨h1', h2', -⟩
      · exact e
      · exact absurd ⟨h1', h2'⟩ hsp
    · intro x hx hbd
      obtain ⟨t', h1, h2, rfl⟩ := hTE x hx
      rcases bdry t' h1 h2 hbd with e | ⟨h1', h2', -⟩
      · exact e
      · exact absurd ⟨h1', h2'⟩ hsp

/-- **Row 36j, `ResetDichotomy`** (Lemma A) from row 33 and the typed common route. -/
theorem IsShield.resetDichotomy_of_route (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (hjk : j < k)
    (hm : IsDominant P i j k m₀) (h33 : TranslatedRouteInD h) (hR : CommonRoute h) :
    ResetDichotomy h m₀ := by
  intro u m v s a f b t M' hst hext hB
  rcases h.caseB_direct_or_claimR hP hjk hm h33 hR hst hext hB with hd | hd | hd
  · exact Or.inr (Or.inl hd)
  · exact Or.inr (Or.inr (Or.inl hd))
  · exact Or.inr (Or.inr (Or.inr hd))

end Reset

end MRW20

end Tile



end

-- source: Tile.MRW20.ResetClaimR
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {law : Model.InteractionLaw (GluePort Label)}

end Defs

section Extremal2

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 36e from one candidate** (the bounded-exponent argument of
`IsShield.exists_extremal_contact`, which needs only one `ContactCandidate`). -/
theorem IsShield.exists_extremal_of_candidate (h : IsShield S P i j k) {u m a₀ t₀ d₀ : ℕ}
    (hmk : m ≤ k) (hc : ContactCandidate P i j k u m a₀ t₀ d₀) :
    ∃ a t m', ExtremalContact P i j k u m a t m' := by
  classical
  have hv := h.vector_east
  set B : ℕ := 2 * ∑ n ∈ Finset.range (k + 1), (pathPos P n 0).natAbs with hB
  have habs : ∀ n ≤ k, ((pathPos P n 0).natAbs : ℤ) ≤ ∑ n ∈ Finset.range (k + 1),
      ((pathPos P n 0).natAbs : ℤ) := fun n hn =>
    Finset.single_le_sum (f := fun n => ((pathPos P n 0).natAbs : ℤ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega))
  have hbound : ∀ a t q, ContactCandidate P i j k u m a t q → t ≤ B := by
    rintro a t q ⟨-, ham, ht, -, hq, e⟩
    have e0 := congrFun e 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0
    have h1 : (t : ℤ) ≤ t * (pathPos P j 0 - pathPos P i 0) := by
      have : (1 : ℤ) ≤ pathPos P j 0 - pathPos P i 0 := by omega
      nlinarith
    have ha := habs a (by omega)
    have hq' := habs q hq
    have hsum : (B : ℤ) = 2 * ∑ n ∈ Finset.range (k + 1), ((pathPos P n 0).natAbs : ℤ) := by
      rw [hB]; push_cast; rfl
    have hx1 : pathPos P q 0 ≤ ((pathPos P q 0).natAbs : ℤ) := Int.le_natAbs
    have hx2 : -pathPos P a 0 ≤ ((pathPos P a 0).natAbs : ℤ) := by
      rw [← Int.natAbs_neg]; exact Int.le_natAbs
    have : (t : ℤ) ≤ B := by linarith
    exact_mod_cast this
  let F : Finset (ℕ × ℕ) := ((Finset.range (m + 1)) ×ˢ (Finset.range (B + 1))).filter
    (fun p => ∃ q ∈ Finset.range (k + 1), ContactCandidate P i j k u m p.1 p.2 q)
  have hmemF : ∀ a t q, ContactCandidate P i j k u m a t q → (a, t) ∈ F := by
    intro a t q hcand
    have := hbound a t q hcand
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by have := hcand.2.1; omega, by omega⟩, q, by have := hcand.2.2.2.2.1; omega, hcand⟩
  obtain ⟨⟨a, t⟩, hF, hmax⟩ := F.exists_max_image (fun p => p.1 * (B + 1) + p.2)
    ⟨_, hmemF _ _ _ hc⟩
  simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hF
  obtain ⟨⟨-, htB⟩, q, -, hq⟩ := hF
  refine ⟨a, t, q, hq, ?_⟩
  intro a' t' q' hcand
  have hle := hmax _ (hmemF _ _ _ hcand)
  have ht'B := hbound _ _ _ hcand
  dsimp only at hle
  rcases lt_trichotomy a' a with hlt | heq | hgt
  · exact Or.inl hlt
  · subst heq
    exact Or.inr ⟨rfl, by omega⟩
  · exfalso
    have : (a + 1) * (B + 1) ≤ a' * (B + 1) := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, one_mul] at this
    omega

end Extremal2

section Confine

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- A point of `E[P_{c..v}] + q·w` after its start is not a point of `E[P_{v..k}]` or of the
exit half-edge, unless it is the exit geometry at `c`. -/
theorem IsShield.claimR2_noE (h : IsShield S P i j k) {c v : ℕ} (hic : i + 1 ≤ c) (hcv : c < v)
    (hvk : v ≤ k) (hJ : BlockNoContact P i j k c v) {q τ t' : ℕ} (hq : 1 ≤ q)
    (hX : pathPos P c + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k →
      pathPos P (c + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1) → False)
    (h1 : 4 * c < τ) (h2 : τ ≤ 4 * v) (h1' : 4 * v ≤ t') (h2' : t' ≤ 4 * k + 2)
    (e : embPt P τ + shiftPt P i j q = embPt P t') : False := by
  have hk := h.lt_len
  by_cases hτ : τ % 4 = 0
  · have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [eb] at e
    have ht' : t' % 4 = 0 := by
      refine embPt_tile_index P (by omega) ?_ e.symm
      simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add]
      exact ⟨by rw [← mul_add]; exact dvd_mul_right _ _,
        by rw [← mul_add]; exact dvd_mul_right _ _⟩
    have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [ec] at e
    exact hJ (τ / 4) q (t' / 4) (by omega) (by omega) hq (by omega) (by omega)
      (transEq_of_scale4 P i j _ _ _ e)
  · by_cases ht' : t' % 4 = 0
    · have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      rw [ec] at e
      have e' : embPt P τ = scale4Position (pathPos P (t' / 4)) - shiftPt P i j q := by
        rw [← e]; simp
      refine hτ (embPt_tile_index P (by omega) ?_ e')
      simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
      exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _, by rw [← mul_sub]; exact dvd_mul_right _ _⟩
    · have eτ : τ = 4 * (τ / 4) + τ % 4 := (Nat.div_add_mod τ 4).symm
      have et : t' = 4 * (t' / 4) + t' % 4 := (Nat.div_add_mod t' 4).symm
      rw [eτ, et] at e
      rcases embPt_overlap P i j q (b := τ / 4) (c := t' / 4) (by omega) (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e with ⟨e1, e2, hl⟩ | ⟨e1, e2, hl⟩
      · by_cases hb : τ / 4 = c
        · by_cases hd : t' / 4 = k
          · rw [hb, hd] at e1 e2
            exact hX e1 e2
          · exact hJ (τ / 4 + 1) q (t' / 4 + 1) (by omega) (by omega) hq (by omega) (by omega) e2
        · exact hJ (τ / 4) q (t' / 4) (by omega) (by omega) hq (by omega) (by omega) e1
      · exact hJ (τ / 4 + 1) q (t' / 4) (by omega) (by omega) hq (by omega) (by omega) e2

/-- **No exit geometry at `c` for `q ≥ 2`** (row 36f case (e), `OrdinaryState.no_exit`, with
`BlockNoContact` in place of E1): the point `l^k(0) − w` of `E[P_{c..c+1}] + (q − 1)·w` is in
`H_n`, hence on `c[P_v, ∞)`, and `(c + 1, q − 1)` would be a contact. -/
theorem OrdinaryState.claimR2_noExit {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {c : ℕ} (hic : i + 1 ≤ c) (hcv : c < v)
    (hJ : BlockNoContact P i j k c v) {q : ℕ} (hq : 2 ≤ q) (hprev : ConfinedB h hst c (q - 1))
    (eA : pathPos P c + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k)
    (eB : pathPos P (c + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1)) :
    False := by
  have hk := h.lt_len
  have hvk := hst.contact.hi
  have hw := h.vector_east
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  obtain ⟨eA0, eA1⟩ := (transEq_iff P i j _ _ _).mp eA
  obtain ⟨eB0, eB1⟩ := (transEq_iff P i j _ _ _).mp eB
  have e : embPt P (4 * c + 2) + shiftPt P i j q = embPt P (4 * k + 2) := by
    rw [embPt_bond P (by omega) (by norm_num), embPt_bond P hk (by norm_num)]
    refine Prod.ext ?_ ?_ <;> simp only [segPt, shiftPt, Prod.fst_add, Prod.snd_add]
    · rw [← eA0, ← eB0]; push_cast; ring
    · rw [← eA1, ← eB1]; push_cast; ring
  have hy : embPt P (4 * c + 2) + shiftPt P i j ((q - 1 : ℕ) : ℤ) = shieldRayPt P i j k 0 := by
    have e2 : embPt P (4 * c + 2) + shiftPt P i j ((q - 1 : ℕ) : ℤ) =
        glueMid P k - shiftPt P i j 1 := by
      rw [← embPt_glueMid P hk, ← e, hsplit, ← add_assoc, add_sub_cancel_right]
    rw [e2]
    refine Prod.ext ?_ ?_ <;>
      simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
        Prod.snd_add] <;> push_cast <;> ring
  have hR : (h.sideCut hst).ClosedRight (shieldRayPt P i j k 0) := by
    rw [← hy]
    exact hprev (4 * c + 2) (by omega) (by omega)
  have hon : h.cut.OnCut (shieldRayPt P i j k 0) :=
    (h.claim34 0).1.mp ((h.side_facts hm hst).1 _ hR)
  rcases h.cut_closedRight_side hm hst hon hR with ⟨t', h1, h2, et⟩ | ⟨r, hr, er⟩
  · rw [← hy] at et
    by_cases h42 : t' = 4 * k + 2
    · rw [h42, ← e, hsplit, ← add_assoc] at et
      have := congrArg Prod.fst et
      simp only [shiftPt, Prod.fst_add] at this
      linarith
    by_cases h40 : t' % 4 = 0
    · have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      have e' : embPt P (4 * c + 2) =
          scale4Position (pathPos P (t' / 4)) - shiftPt P i j ((q - 1 : ℕ) : ℤ) := by
        rw [← ec, ← et]; simp
      have := embPt_tile_index P (by omega) (by
        simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
        exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _,
          by rw [← mul_sub]; exact dvd_mul_right _ _⟩) e'
      omega
    · have eτ : t' = 4 * (t' / 4) + t' % 4 := (Nat.div_add_mod t' 4).symm
      rw [eτ] at et
      rcases embPt_overlap P i j ((q - 1 : ℕ) : ℤ) (b := c) (c := t' / 4) (l := 2) (l' := t' % 4)
          (by omega) (by omega) ⟨by norm_num, by norm_num⟩ ⟨by omega, by omega⟩ et with
        ⟨-, e2, hl⟩ | ⟨-, e2, hl⟩
      · exact hJ (c + 1) (q - 1) (t' / 4 + 1) (by omega) (by omega) (by omega) (by omega)
          (by omega) e2
      · exact hJ (c + 1) (q - 1) (t' / 4) (by omega) (by omega) (by omega) (by omega)
          (by omega) e2
  · have hx := congrArg Prod.fst er
    rw [h.cut.cutPt_ray1' r, h.cut_X1] at hx
    simp only [shieldRayPt, shieldBase, Prod.fst_add] at hx
    omega

/-- **Points of `E[P_{c..v}] + q·w` after its start are off `h_n`** (`claimR_off` with the block
`[c, v]`, `m < c`, in place of `[m, v]` and Ẽ1). -/
theorem OrdinaryState.claimR2_off {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {c : ℕ} (hmc : m < c) (hcv : c < v)
    (hJ : BlockNoContact P i j k c v) {q : ℕ} (hq : 1 ≤ q)
    (hprev : 2 ≤ q → ConfinedB h hst c (q - 1))
    (hX : pathPos P c + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k →
      pathPos P (c + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1) → False)
    {τ : ℕ} (h1 : 4 * c < τ) (h2 : τ ≤ 4 * v) :
    ¬(h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q) := by
  intro hon
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hvk := hst.contact.hi
  have hside := h.side_facts hm hst
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub hq]; ring
  have hprevpt : (2 ≤ q → (h.sideCut hst).ClosedRight
      (embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ))) ∧
      (q = 1 → embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = embPt P τ) := by
    refine ⟨fun hq2 => hprev hq2 τ (by omega) h2, fun hq1 => ?_⟩
    rw [hq1, show 1 - 1 = 0 from rfl, shiftPt_natZero, add_zero]
  have hEc : h.cut.OnCut (embPt P τ) := h.onCut_embPt (by omega) (by omega)
  rcases h.sideCut_onCut hst hon with ⟨z, hz, e⟩ | ⟨t', h1', h2', e⟩ | ⟨t', h1', h2', e⟩ |
      ⟨r, hr, e⟩
  · rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    rcases eq_or_lt_of_le hq with hq1 | hq2
    · rw [hprevpt.2 hq1.symm] at e'
      have hz0 := (hst.inC z hz).2.mp (by rw [← e']; exact hEc)
      rw [hz0, hst.f0] at e'
      have := embPt_inj P (by omega) (by omega) e'
      omega
    · have hR := hprevpt.1 hq2
      rw [e'] at hR
      obtain ⟨-, hvm⟩ := hst.f_closedRight hm hz hR
      omega
  · rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    rcases eq_or_lt_of_le hq with hq1 | hq2
    · rw [hprevpt.2 hq1.symm] at e'
      have := embPt_inj P (by omega) (by omega) e'
      omega
    · have hR := hprevpt.1 hq2
      rw [e'] at hR
      have := (hside.2 t' (by omega) (by omega)).mp hR
      omega
  · exact h.claimR2_noE (by omega) hcv hvk hJ hq hX h1 h2 h1' h2' e
  · have hray : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = shieldRayPt P i j k r := by
      have e2 : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) =
          h.cut.cutPt (h.cut.m + r) - shiftPt P i j 1 := by
        rw [← e, hsplit, ← add_assoc, add_sub_cancel_right]
      rw [e2, h.cut.cutPt_ray1' r]
      have hc : h.cut.d1.coefficient = 1 := rfl
      have hend : (h.cut.X1, h.cut.y1) = glueMid P k := by rw [← h.cut_end, embPt_glueMid P hk]
      have hX := congrArg Prod.fst hend
      have hY := congrArg Prod.snd hend
      simp only at hX hY
      rw [hc]
      refine Prod.ext ?_ ?_ <;>
        simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
          Prod.snd_add, hX, hY] <;> push_cast <;> ring
    have hL34 := (h.claim34 r).2.2 hr
    rw [← hray] at hL34
    rcases eq_or_lt_of_le hq with hq1 | hq2
    · rw [hprevpt.2 hq1.symm] at hL34
      exact hL34.1 hEc
    · exact not_closedRight_of_strictLeft _ hL34 (hside.1 _ (hprevpt.1 hq2))

/-- **Confinement of the second block** (Q4515 §3.4, on `H_n`): with `(u, 1, v)` extremal, L,
`m < c < v` and no contact from `(c, v]`, every translate `E[P_{c..v}] + q·w`, `q ≥ 1`, lies in
`H_n`. -/
theorem IsShield.claimR2_confined (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) {c : ℕ} (hmc : m < c) (hcv : c < v)
    (hJ : BlockNoContact P i j k c v) : ∀ q : ℕ, 1 ≤ q → ConfinedB h hst c q := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hvk := hst.contact.hi
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq τ h1 h2
    have hprev : 2 ≤ q → ConfinedB h hst c (q - 1) := fun hq2 => ih (q - 1) (by omega) (by omega)
    have hX : pathPos P c + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k →
        pathPos P (c + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1) → False := by
      intro eA eB
      rcases eq_or_lt_of_le hq with hq1 | hq2
      · obtain rfl : q = 1 := hq1.symm
        exact hL c hmc hcv k (by omega) le_rfl eA
      · exact hst.claimR2_noExit hm (by omega) hcv hJ hq2 (hprev hq2) eA eB
    have hoff : ∀ τ', 4 * c < τ' → τ' ≤ 4 * v →
        ¬(h.sideCut hst).OnCut (embPt P τ' + shiftPt P i j q) :=
      fun τ' a b => hst.claimR2_off hm hmc hcv hJ hq hprev hX a b
    have hanchor : (h.sideCut hst).StrictRight (embPt P (4 * v) + shiftPt P i j q) := by
      have hCR : (h.sideCut hst).ClosedRight (embPt P (4 * v) + shiftPt P i j q) := by
        have := h.confinement hm hst hext (q + 1) (by omega) (4 * u) le_rfl (by omega)
        rwa [embPt_tile P (by omega), show ((q + 1 : ℕ) : ℤ) = 1 + q by push_cast; ring,
          shiftPt_add, ← add_assoc, hst.uv, ← embPt_tile P (by omega)] at this
      rcases hCR with hon | hR
      · exact absurd hon (hoff (4 * v) (by omega) le_rfl)
      · exact hR
    by_cases hon : (h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q)
    · exact Or.inl hon
    have hoff' : ∀ τ', τ ≤ τ' → τ' ≤ 4 * v →
        ¬(h.sideCut hst).OnCut (embPt P τ' + shiftPt P i j q) := by
      intro τ' a b
      rcases eq_or_lt_of_le a with rfl | hlt
      · exact hon
      · exact hoff τ' (by omega) b
    have hstep : ∀ r < 4 * v - τ, UnitStep (embPt P (4 * v - r) + shiftPt P i j q)
        (embPt P (4 * v - (r + 1)) + shiftPt P i j q) := by
      intro r hr
      apply unitStep_add
      rw [show 4 * v - r = 4 * v - (r + 1) + 1 by omega]
      exact (embPt_step P (by omega)).symm
    have hpar := (h.sideCut hst).pointParity_walk
      (fun r => embPt P (4 * v - r) + shiftPt P i j q) (4 * v - τ) hstep
      (fun r hr => hoff' _ (by omega) (by omega)) (4 * v - τ) le_rfl
    simp only [Nat.sub_zero] at hpar
    rw [show 4 * v - (4 * v - τ) = τ by omega] at hpar
    exact Or.inr ⟨hon, by rw [hpar]; exact hanchor.2⟩

end Confine

section Second

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **The second block is off `h_n` after its start, for every `q ≥ 1`.** -/
theorem IsShield.claimR2_offAll (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) {c : ℕ} (hmc : m < c) (hcv : c < v)
    (hJ : BlockNoContact P i j k c v) {q : ℕ} (hq : 1 ≤ q) {τ : ℕ} (h1 : 4 * c < τ)
    (h2 : τ ≤ 4 * v) : ¬(h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q) := by
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hvk := hst.contact.hi
  have hconf := h.claimR2_confined hm hst hext hL hmc hcv hJ
  refine hst.claimR2_off hm hmc hcv hJ hq (fun hq2 => hconf (q - 1) (by omega)) ?_ h1 h2
  intro eA eB
  rcases eq_or_lt_of_le hq with hq1 | hq2
  · obtain rfl : q = 1 := hq1.symm
    exact hL c hmc hcv k (by omega) le_rfl eA
  · exact hst.claimR2_noExit hm (by omega) hcv hJ hq2 (hconf (q - 1) (by omega)) eA eB

/-- The second block is off `c` after its start, for every `q ≥ 1`. -/
theorem IsShield.claimR2_offCut (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) {c : ℕ} (hmc : m < c) (hcv : c < v)
    (hJ : BlockNoContact P i j k c v) {q : ℕ} (hq : 1 ≤ q) {τ : ℕ} (h1 : 4 * c < τ)
    (h2 : τ ≤ 4 * v) : ¬h.cut.OnCut (embPt P τ + shiftPt P i j q) := fun hon =>
  h.claimR2_offAll hm hst hext hL hmc hcv hJ hq h1 h2 (h.sideCut_onCut_of_cut hm hst hon
    (h.claimR2_confined hm hst hext hL hmc hcv hJ q hq τ (by omega) h2))

/-- E2 for the second contact on `c`: for `q > t₂`, `P_{a₂} + q·w` is off `c`. -/
theorem IsShield.claimR2_startOff (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) {c t b₂ : ℕ}
    (hext₂ : ExtremalContact P i j k u v c t b₂) (hmc : m < c) (hcv : c < v)
    (hJ : BlockNoContact P i j k c v) {q : ℕ} (hq : t < q) :
    ¬h.cut.OnCut (embPt P (4 * c) + shiftPt P i j q) := by
  intro hon
  have hk := h.lt_len
  have hvk := hst.contact.hi
  have ht := hext₂.cand.2.2.1
  have hR := h.claimR2_confined hm hst hext hL hmc hcv hJ q (by omega) (4 * c) le_rfl (by omega)
  rcases h.cut_closedRight_side hm hst hon hR with ⟨t', h1, h2, et⟩ | ⟨r, hr, er⟩
  · rw [embPt_tile P (by omega)] at et
    have ht' : t' % 4 = 0 := embPt_tile_index P (by omega) (by
      simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add]
      exact ⟨by rw [← mul_add]; exact dvd_mul_right _ _,
        by rw [← mul_add]; exact dvd_mul_right _ _⟩) et.symm
    have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [ec] at et
    exact hext₂.no_higher (q := q) (c := t' / 4) hq (by have := hst.contact.lo; have := hst.contact.um; omega) (by omega)
      (transEq_of_scale4 P i j _ _ _ et)
  · have hx := congrArg Prod.fst er
    rw [h.cut.cutPt_ray1' r, h.cut_X1, embPt_tile P (by omega)] at hx
    have hc := h.mid_k_col
    simp only [scale4Position, shiftPt, Prod.fst_add, glueMid, scale4Midpoint] at hx
    omega

/-- **The second extremal contact** (Q4515 §3.3–3.4).  If `(a₂, t₂, b₂)` is the largest contact
over the sources `[u, v]` and some `b ∈ (m, v]` has a contact of exponent `≥ 2` (`¬Ẽ1`), then
`m < a₂ < v`, `t₂ ≥ 2`, no source of `(a₂, v]` has a contact, and `v < b₂`. -/
theorem IsShield.claimR2_data (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) {b' q' d : ℕ} (hb1 : m < b') (hb2 : b' ≤ v)
    (hq' : 2 ≤ q') (hd1 : i + 1 ≤ d) (hd2 : d ≤ k)
    (e : pathPos P b' + (q' : ℤ) • (pathPos P j - pathPos P i) = pathPos P d)
    {a₂ t₂ b₂ : ℕ} (hext₂ : ExtremalContact P i j k u v a₂ t₂ b₂) :
    m < a₂ ∧ a₂ < v ∧ 2 ≤ t₂ ∧ BlockNoContact P i j k a₂ v ∧ v < b₂ := by
  have hk := h.lt_len
  have hum := hst.u_lt_m
  have hlo := hst.contact.lo
  have hvk := hst.contact.hi
  have hs := hst.contact.shift
  have hmax := hext₂.max b' q' d ⟨by omega, hb2, by omega, hd1, hd2, e⟩
  have hma : m < a₂ := by omega
  obtain ⟨hua, hav', ht1, hb₂1, hb₂2, eb⟩ := hext₂.cand
  have hav : a₂ < v := by
    by_contra hcon
    have hav2 : a₂ = v := by omega
    rw [hav2] at eb
    refine hext.no_higher (q := t₂ + 1) (c := b₂) (by omega) hb₂1 hb₂2 ?_
    have h0 := congrFun hs 0
    have h1 := congrFun hs 1
    simp only [Pi.sub_apply] at h0 h1
    rw [transEq_iff] at eb ⊢
    push_cast at eb ⊢
    constructor <;> linarith [eb.1, eb.2]
  have ht2 : 2 ≤ t₂ := by
    by_contra hcon
    have ht21 : t₂ = 1 := by omega
    rw [ht21] at eb
    exact hL a₂ hma hav b₂ hb₂1 hb₂2 eb
  have hJ : BlockNoContact P i j k a₂ v := fun b q d h1 h2 h3 h4 h5 e =>
    hext₂.no_later h1 h2 h3 h4 h5 e
  refine ⟨hma, hav, ht2, hJ, ?_⟩
  have hconf := h.claimR2_confined hm hst hext hL hma hav hJ
  have hside := h.side_facts hm hst
  have hR := hconf t₂ (by omega) (4 * a₂) le_rfl (by omega)
  rw [embPt_tile P (by omega), scale4_of_transEq P i j a₂ b₂ t₂ eb,
    ← embPt_tile P (by omega)] at hR
  have hvb := (hside.2 (4 * b₂) (by omega) (by omega)).mp hR
  rcases lt_or_eq_of_le (show v ≤ b₂ by omega) with hlt | heq
  · exact hlt
  · exfalso
    rw [← heq] at eb
    have eu : pathPos P a₂ + ((t₂ - 1 : ℕ) : ℤ) • (pathPos P j - pathPos P i) = pathPos P u := by
      have h0 := congrFun hs 0
      have h1 := congrFun hs 1
      simp only [Pi.sub_apply] at h0 h1
      rw [transEq_iff] at eb ⊢
      push_cast [Nat.cast_sub (by omega : 1 ≤ t₂)]
      constructor <;> linarith [eb.1, eb.2]
    have hR' := hconf (t₂ - 1) (by omega) (4 * a₂) le_rfl (by omega)
    rw [embPt_tile P (by omega), scale4_of_transEq P i j a₂ u _ eu,
      ← embPt_tile P (by omega)] at hR'
    have := (hside.2 (4 * u) (by omega) (by omega)).mp hR'
    omega

/-- **H1 for a Case-B curve over a partial state** (`IsShield.caseB_shape` uses only H1, H2). -/
theorem PartialState.caseB_shape' {h : IsShield S P i j k} {M : ℕ}
    (hps : PartialState h m₀ M s a f) {b t m' : ℕ} (hb1 : i + 1 ≤ b) (hbm : b ≤ M)
    (hm1 : i + 1 ≤ m') (hm2 : m' ≤ k)
    (ebt : pathPos P b + (t : ℤ) • (pathPos P j - pathPos P i) = pathPos P m') :
    StateCurveShape P i j k m₀ m' (s + t) (caseBCutoff b M a) (caseBCurve P i j b M t f) := by
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  have ha := hps.shape.cutoff_nonpos
  have hf0 : f 0 = embPt P (4 * M) := by rw [hps.shape.endpoint, embPt_tile P (by omega)]
  have hEinj : ∀ {t t' : ℕ}, t ≤ 4 * k + 2 → t' ≤ 4 * k + 2 → embPt P t = embPt P t' →
      t = t' := fun _ _ e => embPt_inj P (by omega) (by omega) e
  have hend : caseBCurve P i j b M t f 0 = scale4Position (pathPos P m') := by
    rw [← scale4_of_transEq P i j b m' t ebt]
    rcases caseBCurve_cases P i j b M t f hbm le_rfl with ⟨h1, e⟩ | ⟨n, hn, hz, e⟩
    · have hb : b = M := by omega
      rw [e, show (0 : ℤ) + 4 * ((M : ℤ) - b) = 0 by omega, hps.shape.endpoint, hb]
    · have : n = 0 := by omega
      subst this
      rw [e, Nat.add_zero, embPt_tile P (by omega)]
  obtain ⟨N, bs, p, q, r, rev, h0, hN, hpc⟩ := hps.shape.pieces
  have hmono : ∀ l ≤ N, bs l ≤ 0 := by
    have key : ∀ d l, l + d = N → bs l ≤ bs N := by
      intro d
      induction d with
      | zero => intro l hl; rw [show l = N by omega]
      | succ d ih =>
        intro l hl
        obtain ⟨-, h2, -, h4, -⟩ := hpc l (by omega)
        have := ih (l + 1) (by omega)
        omega
    intro l hl
    have := key (N - l) l (by omega)
    omega
  refine ⟨?_, ?_, ?_, hend, ?_, ?_, hm1, hm2⟩
  · unfold caseBCutoff; omega
  · intro z hz
    by_cases h1 : z + 1 ≤ -(4 * ((M : ℤ) - b))
    · rw [caseBCurve_first P i j b M t f h1, caseBCurve_first P i j b M t f (by omega)]
      apply unitStep_add
      have := hps.shape.step (z + 4 * ((M : ℤ) - b)) (by omega)
      rwa [show z + 4 * ((M : ℤ) - b) + 1 = z + 1 + 4 * ((M : ℤ) - b) by ring] at this
    by_cases h2 : z ≤ -(4 * ((M : ℤ) - b))
    · rw [caseBCurve_first P i j b M t f h2, show z + 4 * ((M : ℤ) - b) = 0 by omega, hf0,
        show z + 1 = -((4 * (M - b) - 1 : ℕ) : ℤ) by omega,
        caseBCurve_second P i j b M t f (by omega)]
      apply unitStep_add
      rw [show 4 * b + (4 * (M - b) - 1) = 4 * M - 1 by omega]
      have := embPt_step P (t := 4 * M - 1) (by omega)
      rw [show 4 * M - 1 + 1 = 4 * M by omega] at this
      exact this.symm
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = -(n : ℤ) := ⟨(-z).toNat, by omega⟩
      rw [caseBCurve_second P i j b M t f (by omega),
        show -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) by omega, caseBCurve_second P i j b M t f (by omega)]
      apply unitStep_add
      have := embPt_step P (t := 4 * b + (n - 1)) (by omega)
      rw [show 4 * b + (n - 1) + 1 = 4 * b + n by omega] at this
      exact this.symm
  · have mixed : ∀ z n, z ≤ -(4 * ((M : ℤ) - b)) → n < 4 * (M - b) →
        caseBCurve P i j b M t f z ≠ caseBCurve P i j b M t f (-(n : ℤ)) := by
      intro z n hz hn e
      rw [caseBCurve_first P i j b M t f hz, caseBCurve_second P i j b M t f hn] at e
      have e' := add_right_cancel e
      have hon : h.cut.OnCut (f (z + 4 * ((M : ℤ) - b))) := by
        rw [e']; exact h.onCut_embPt (by omega) (by omega)
      have hz0 := (hps.inC _ (by omega)).2.mp hon
      rw [hz0, hf0] at e'
      have := hEinj (by omega) (by omega) e'
      omega
    intro z z' hz hz' e
    rcases caseBCurve_cases P i j b M t f hbm hz with ⟨h1, e1⟩ | ⟨n, hn, rfl, e1⟩ <;>
      rcases caseBCurve_cases P i j b M t f hbm hz' with ⟨h1', e1'⟩ | ⟨n', hn', rfl, e1'⟩
    · rw [e1, e1'] at e
      have := hps.shape.simple _ _ (by omega) (by omega) (add_right_cancel e)
      omega
    · exact absurd e (mixed z n' h1 hn')
    · exact absurd e.symm (mixed z' n h1' hn)
    · rw [e1, e1'] at e
      have := hEinj (by omega) (by omega) (add_right_cancel e)
      omega
  · intro n
    unfold caseBCutoff
    rw [caseBCurve_first P i j b M t f (by omega),
      show a - 4 * ((M : ℤ) - b) - n + 4 * ((M : ℤ) - b) = a - n by ring, hps.shape.tail n,
      add_assoc, ← shiftPt_add, Nat.cast_add]
  · refine ⟨N + 1, fun l => if l ≤ N then bs l - 4 * ((M : ℤ) - b) else 0,
      fun l => if l < N then p l else b, fun l => if l < N then q l else M,
      fun l => if l < N then r l + t else t, fun l => if l < N then rev l else true, ?_, ?_, ?_⟩
    · simp [h0, caseBCutoff]
    · simp
    · intro l hl
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hl | heq
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hpc l hl
        have hbl := hmono (l + 1) (by omega)
        simp only [if_pos hl, if_pos hl.le, if_pos (show l + 1 ≤ N by omega)]
        refine ⟨h1, h2, h3, by rw [h4]; ring, ?_⟩
        intro n hn
        have := h5 n hn
        rw [caseBCurve_first P i j b M t f (by omega),
          show bs l - 4 * ((M : ℤ) - b) + n + 4 * ((M : ℤ) - b) = bs l + n by ring, this,
          add_assoc, ← shiftPt_add, Nat.cast_add]
      · rw [heq]
        simp only [lt_irrefl, if_false, le_refl, if_true, hN, show ¬(N + 1 ≤ N) by omega]
        refine ⟨hb1, hbm, by omega, by ring, ?_⟩
        intro n hn
        rw [zero_sub, caseBCurve_last P i j b M t f hbm hf0 hn]
        simp

/-- **The second partial state** (Q4515 §3.5, on `H_n`): with `f₁ = caseBCurve P i j u m 1 f`
(the first Claim-R curve), `f₂ = caseBCurve P i j a₂ v t₂ f₁` satisfies H1–H3 at `b₂`. -/
theorem IsShield.claimR2_partialState (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hmv : m < v) (hL : NoIntermediateContact P i j k m v) {a₂ t₂ b₂ : ℕ}
    (hext₂ : ExtremalContact P i j k u v a₂ t₂ b₂) (hma : m < a₂) (hav : a₂ < v) (ht2 : 2 ≤ t₂)
    (hJ : BlockNoContact P i j k a₂ v) :
    PartialState h m₀ b₂ (s + 1 + t₂) (caseBCutoff a₂ v (caseBCutoff u m a))
      (caseBCurve P i j a₂ v t₂ (caseBCurve P i j u m 1 f)) := by
  have hk := h.lt_len
  have hum := hst.u_lt_m
  have hlo := hst.contact.lo
  have hvk := hst.contact.hi
  obtain ⟨-, -, -, hb₂1, hb₂2, eb⟩ := hext₂.cand
  have pf₁ := h.caseB_partialState hm hst hext hmv
  have hconf := h.claimR2_confined hm hst hext hL hma hav hJ
  have hside := h.side_facts hm hst
  have hP2 : embPt P (4 * a₂) + shiftPt P i j t₂ = embPt P (4 * b₂) := by
    rw [embPt_tile P (by omega), scale4_of_transEq P i j a₂ b₂ t₂ eb, ← embPt_tile P (by omega)]
  have hsplit : ∀ q : ℕ, 1 ≤ q →
      shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    intro q hq
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub hq]; ring
  have hadd : ∀ (x : Point) (p q : ℕ), x + shiftPt P i j p + shiftPt P i j q =
      x + shiftPt P i j ((p + q : ℕ) : ℤ) := by
    intro x p q
    rw [add_assoc, ← shiftPt_add, Nat.cast_add]
  -- a point of the block plus `q·w` is never a point of the first curve
  have blockF1 : ∀ q : ℕ, 1 ≤ q → ∀ τ, 4 * a₂ ≤ τ → τ ≤ 4 * v → ∀ z₁ : ℤ, z₁ ≤ 0 →
      embPt P τ + shiftPt P i j q ≠ caseBCurve P i j u m 1 f z₁ := by
    intro q hq τ h1 h2 z₁ hz₁ e
    rcases caseBCurve_cases P i j u m 1 f hst.contact.um hz₁ with ⟨g1, ge⟩ | ⟨n, hn, rfl, ge⟩
    · rw [ge, hsplit q hq, ← add_assoc] at e
      have e' := add_right_cancel e
      rcases eq_or_lt_of_le hq with hq1 | hq2
      · rw [← hq1, show 1 - 1 = 0 from rfl, shiftPt_natZero, add_zero] at e'
        have hon : h.cut.OnCut (f (z₁ + 4 * ((m : ℤ) - u))) := by
          rw [← e']; exact h.onCut_embPt (by omega) (by omega)
        have hz0 := (hst.inC _ (by omega)).2.mp hon
        rw [hz0, hst.f0] at e'
        have := embPt_inj P (by omega) (by omega) e'
        omega
      · have hR := hconf (q - 1) (by omega) τ h1 h2
        rw [e'] at hR
        obtain ⟨-, hvm⟩ := hst.f_closedRight hm (by omega) hR
        omega
    · rw [ge, hsplit q hq, ← add_assoc] at e
      have e' := add_right_cancel e
      rcases eq_or_lt_of_le hq with hq1 | hq2
      · rw [← hq1, show 1 - 1 = 0 from rfl, shiftPt_natZero, add_zero] at e'
        have := embPt_inj P (by omega) (by omega) e'
        omega
      · have hR := hconf (q - 1) (by omega) τ h1 h2
        rw [e'] at hR
        have := (hside.2 (4 * u + n) (by omega) (by omega)).mp hR
        omega
  refine ⟨pf₁.caseB_shape' (by omega) hav.le hb₂1 hb₂2 eb, ?_, ?_⟩
  · -- H2
    intro z hz
    rcases caseBCurve_cases P i j a₂ v t₂ (caseBCurve P i j u m 1 f) hav.le hz with ⟨h1, e⟩ | ⟨n, hn, rfl, e⟩
    · rw [e]
      refine ⟨?_, iff_of_false ((pf₁.sep t₂ (by omega)).2 _ (by omega)) (by omega)⟩
      rcases caseBCurve_cases P i j u m 1 f hst.contact.um (z := z + 4 * ((v : ℤ) - a₂))
          (by omega) with ⟨g1, ge⟩ | ⟨n, hn, -, ge⟩
      · rw [ge, hadd]
        exact hside.1 _ (Or.inr (hst.fq_strictRight (by omega) (by omega)))
      · rw [ge, hadd]
        exact hside.1 _ (h.confinement hm hst hext (1 + t₂) (by omega) (4 * u + n) (by omega)
          (by omega))
    · rw [e]
      refine ⟨hside.1 _ (hconf t₂ (by omega) (4 * a₂ + n) (by omega) (by omega)), ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · refine iff_of_true ?_ (by simp)
        rw [Nat.add_zero, hP2]
        exact h.onCut_embPt (by omega) (by omega)
      · exact iff_of_false (h.claimR2_offCut hm hst hext hL hma hav hJ (by omega) (by omega)
          (by omega)) (by omega)
  · -- H3
    intro q hq
    refine ⟨?_, ?_⟩
    · intro z z' hz hz' e
      rcases caseBCurve_cases P i j a₂ v t₂ (caseBCurve P i j u m 1 f) hav.le hz with ⟨h1, e1⟩ | ⟨n, hn, rfl, e1⟩ <;>
        rcases caseBCurve_cases P i j a₂ v t₂ (caseBCurve P i j u m 1 f) hav.le hz' with ⟨h1', e1'⟩ |
          ⟨n', hn', rfl, e1'⟩ <;>
        rw [e1, e1', add_right_comm] at e <;> have e' := add_right_cancel e
      · exact (pf₁.sep q hq).1 _ _ (by omega) (by omega) e'
      · exact (pf₁.sep q hq).2 (z + 4 * ((v : ℤ) - a₂)) (by omega)
          (by rw [e']; exact h.onCut_embPt (by omega) (by omega))
      · exact blockF1 q hq (4 * a₂ + n) (by omega) (by omega) _ (by omega) e'
      · have hR := hconf q hq (4 * a₂ + n) (by omega) (by omega)
        rw [e'] at hR
        have := (hside.2 (4 * a₂ + n') (by omega) (by omega)).mp hR
        omega
    · intro z hz
      rcases caseBCurve_cases P i j a₂ v t₂ (caseBCurve P i j u m 1 f) hav.le hz with ⟨h1, e1⟩ | ⟨n, hn, rfl, e1⟩
      · rw [e1, hadd]
        exact (pf₁.sep (t₂ + q) (by omega)).2 _ (by omega)
      · rw [e1, hadd]
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · rw [Nat.add_zero]
          exact h.claimR2_startOff hm hst hext hL hext₂ hma hav hJ (by omega)
        · exact h.claimR2_offCut hm hst hext hL hma hav hJ (by omega) (by omega) (by omega)

end Second

section Reset2

open Tile.MRW20.Route Tile.MRW20.TwoWay Tile.MRW20.Init

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

/-- **The completed reset at a partial state** (the direct branch of
`IsShield.caseB_direct_or_claimR`, Q4515 §2 and §3.6).  If, for every forward run `P_{u'..M}`
with no later contact, `E[P_{u'..M}] + P_iP_j` meets `f` only at its start, then the partial
state `(M, f)` completes to an ordinary state or to a special state at `M`. -/
theorem IsShield.reset_of_curve (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (hjk : j < k)
    (h33 : TranslatedRouteInD h) (hR : CommonRoute h) {M s : ℕ} {a : ℤ} {f : ℤ → Point}
    (hps : PartialState h m₀ M s a f) (hiM : i + 1 < M)
    (hcurve : ∀ u', i + 1 ≤ u' → u' ≤ M →
      (∀ n d, u' < n → n ≤ M → i + 1 ≤ d → d ≤ k →
        Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P d) →
      ∀ τ, 4 * u' ≤ τ → τ ≤ 4 * M → ∀ z : ℤ, z ≤ 0 → f z = embPt P τ + shiftPt P i j 1 →
        τ = 4 * u') :
    (∃ u' v', OrdinaryState h m₀ u' M v' s a f) ∨ ∃ u', SpecialState h m₀ u' M s a f := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hP' : ProduciblePath S P := ⟨parent, hP⟩
  have hMk := hps.shape.m_hi
  obtain ⟨br, ar, u', v', hab, hb, hu1, hu'M, hv1, hvk', hrb, hrun, hbam, hc, huniq, hnc⟩ :=
    h.state_contact_data hjk hps hiM
  have hv := contact_ge_succ_j h hP h33 (by omega) hc
  obtain ⟨hcu, hnc', hnot⟩ := run_facts h hbam hab.le hrun hc hv hnc
  have hra : rv (cutRoute h) ar = pathPos P u' := by
    have := hrun 0 (Nat.zero_le _); simpa using this
  set w4 := scale4Position (fwdShift P i j) with hw4
  have hs1 : shiftPt P i j 1 = w4 := shiftPt_one_fwd' P i j
  have hX0 : embPt P (4 * u') + w4 = scale4Position (pathPos P v') := by
    rw [embPt_tile P (by omega), ← hcu, scale4_translatePos]
  have key : ∀ t', 4 * u' ≤ t' → t' ≤ 4 * M → ∀ s', 4 * i + 2 ≤ s' → s' ≤ 4 * k + 2 →
      embPt P s' = embPt P t' + w4 →
      embPt P t' + w4 = scale4Position (pathPos P v') ∨
        (v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t' + w4)) := by
    intro t' ht1 ht2 s' hs1' hs2 he
    rcases trans_core_contact hk hu1 hu'M.le hMk hnc' hnot ht1 ht2 hs1' hs2 he.symm with
      ⟨rfl, -, -, -, -⟩ | ⟨-, hA, hB', hsk, -⟩
    · exact Or.inl hX0
    · have hvk'' : v' = k := pathPos_inj P (by omega) (by omega) (hcu.symm.trans hA)
      exact Or.inr ⟨hvk'', hB', s', by omega, hs2, he⟩
  have cutc : ∀ t', 4 * u' ≤ t' → t' ≤ 4 * M →
      h.cut.OnCut (embPt P t' + w4) →
      embPt P t' + w4 = scale4Position (pathPos P v') ∨
        (v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t' + w4)) := by
    intro t' ht1 ht2 hon
    rcases glueCut_onCut hon with ⟨s', h1, h2, he⟩ | hr | hr
    · exact key t' ht1 ht2 s' h1 h2 he
    · exfalso
      rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at hr
      exact run_misses_south h hP' h33 hb hbam hab.le hMk hrun ht1 ht2 hr
    · exfalso
      rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
      exact trans_misses_north h hu1 hMk ht1 ht2 hr
  have bdry : ∀ t', 4 * u' ≤ t' → t' ≤ 4 * M →
      StateBoundaryPoint P k M f (embPt P t' + w4) →
      embPt P t' + w4 = scale4Position (pathPos P v') ∨
        (v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t' + w4)) := by
    intro t' ht1 ht2 hx
    rcases hx with ⟨z, hz, ez⟩ | ⟨s', h1, h2, he⟩ | hr
    · rw [← hs1] at ez
      have := hcurve u' hu1 hu'M.le hnc' t' ht1 ht2 z hz ez
      subst this
      exact Or.inl hX0
    · exact key t' ht1 ht2 s' (by omega) h2 he
    · exact absurd hr (trans_misses_north h hu1 hMk ht1 ht2)
  have hMv : M ≤ v' := by
    by_contra hlt
    push Not at hlt
    obtain ⟨-, -, hleft, -⟩ := h.stateCut_facts hps
    set κ := h.stateCut hps with hκ
    have hL : κ.StrictLeft (scale4Position (pathPos P v')) := by
      rw [← embPt_tile P (by omega)]; exact hleft _ (by omega) (by omega)
    set N := 4 * (M - u') with hN
    let β : ℕ → Point := fun n => embPt P (4 * u' + n) + w4
    have hstep : ∀ n < N, UnitStep (β n) (β (n + 1)) := by
      intro n hn
      simp only [β]
      apply unitStep_add
      rw [show 4 * u' + (n + 1) = 4 * u' + n + 1 by omega]
      exact embPt_step P (by omega)
    have hoff : ∀ n ≤ N, ¬κ.OnCut (β n) := by
      intro n hn hon
      rcases bdry (4 * u' + n) (by omega) (by omega) ((h.stateCut_onCut_iff hps _).mp hon) with
        e | ⟨hvk'', -, -⟩
      · exact hL.1 (by rw [← e]; exact hon)
      · omega
    have hw := κ.pointParity_walk β N hstep hoff N le_rfl
    have hNpt : β N = f 0 + shiftPt P i j 1 := by
      simp only [β]
      rw [hps.shape.endpoint, show 4 * u' + N = 4 * M by omega, embPt_tile P (by omega), hs1]
    have hR := hps.fw_strictRight_g (z := 0) le_rfl
    rw [← hNpt] at hR
    have h0 : β 0 = scale4Position (pathPos P v') := by simp only [β, add_zero]; exact hX0
    have e1 := hR.2
    rw [hw, h0, hL.2] at e1
    have hz : ∀ x : ZMod 2, x ≠ x + 1 := by decide
    exact hz _ e1
  have hshift : pathPos P v' - pathPos P u' = pathPos P j - pathPos P i := by
    rw [← hcu]
    funext c
    simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
    ring
  have htyped : (pathNode P u').2 = (pathNode P v').2 := by
    obtain ⟨R, hpos, ht1, ht2, -, -⟩ := hR
    have hmem : pathPos P u' ∈ TypedWord.positions R := by
      rw [hpos, ← hra, rv_eq (by omega)]; exact List.getElem_mem _
    obtain ⟨n, hnR, hn1⟩ := List.mem_map.mp hmem
    have e1 := ht1 n hnR u' hu1 (by omega) hn1
    have e2 := ht2 n hnR v' hv hvk' (by
      rw [hn1, ← hcu]
      funext c
      simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
      ring)
    exact e1.symm.trans e2
  have hTE : ∀ x, TransEmb P i j u' M 1 x → ∃ t', 4 * u' ≤ t' ∧ t' ≤ 4 * M ∧
      x = embPt P t' + w4 := by
    rintro x ⟨t', h1, h2, rfl⟩
    exact ⟨t', h1, h2, by rw [hs1]⟩
  by_cases hsp : v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) =
      pathPos P (k + 1)
  · right
    obtain ⟨hvk'', hk1⟩ := hsp
    have hex : ExitHalfPoint P k (scale4Position (pathPos P v')) :=
      ⟨4 * k, le_rfl, by omega, by rw [embPt_tile P (by omega), hvk'']⟩
    refine ⟨u', ⟨hps, hu1, hu'M.le, hMk, by rw [← hvk'']; exact hshift,
      by rw [← hvk'']; exact htyped, ?_, ?_, ?_⟩⟩
    · rw [← hk1]
      funext c
      simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
      ring
    · intro x hx hon
      obtain ⟨t', h1, h2, rfl⟩ := hTE x hx
      rcases cutc t' h1 h2 hon with e | ⟨-, -, hE⟩
      · rw [e]; exact hex
      · exact hE
    · intro x hx hbd
      obtain ⟨t', h1, h2, rfl⟩ := hTE x hx
      rcases bdry t' h1 h2 hbd with e | ⟨-, -, hE⟩
      · rw [e]; exact hex
      · exact hE
  · left
    refine ⟨u', v', hps, ⟨hu1, hu'M.le, hMv, hvk', hshift, htyped, ?_, ?_⟩⟩
    · intro x hx hon
      obtain ⟨t', h1, h2, rfl⟩ := hTE x hx
      rcases cutc t' h1 h2 hon with e | ⟨h1', h2', -⟩
      · exact e
      · exact absurd ⟨h1', h2'⟩ hsp
    · intro x hx hbd
      obtain ⟨t', h1, h2, rfl⟩ := hTE x hx
      rcases bdry t' h1 h2 hbd with e | ⟨h1', h2', -⟩
      · exact e
      · exact absurd ⟨h1', h2'⟩ hsp

/-- **Piece 2 for the second curve** (Q4515 §3.6): with `t ≥ 2` and no contact from `(c, M]`,
a micro point of `E[P_{u'..b₂}] + P_iP_j` (a run with no later contact) on
`caseBCurve P i j c M t f₁` is its start. -/
theorem IsShield.claimR2_curve_trans (h : IsShield S P i j k) {M s₁ : ℕ} {a₁ : ℤ}
    {f₁ : ℤ → Point} (hps : PartialState h m₀ M s₁ a₁ f₁) {c t b₂ : ℕ} (hcM : c ≤ M)
    (ht : 2 ≤ t) (hJ : BlockNoContact P i j k c M)
    (eb : pathPos P c + (t : ℤ) • (pathPos P j - pathPos P i) = pathPos P b₂) (hb₂ : b₂ ≤ k)
    {u' : ℕ} (hu1 : i + 1 ≤ u') (hu'b : u' ≤ b₂)
    (hnc : ∀ n d, u' < n → n ≤ b₂ → i + 1 ≤ d → d ≤ k →
      Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P d)
    {τ : ℕ} (h1 : 4 * u' ≤ τ) (h2 : τ ≤ 4 * b₂) {z : ℤ} (hz : z ≤ 0)
    (e : caseBCurve P i j c M t f₁ z = embPt P τ + shiftPt P i j 1) : τ = 4 * u' := by
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  have hsplit : shiftPt P i j (t : ℤ) = shiftPt P i j ((t - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; omega
  rcases caseBCurve_cases P i j c M t f₁ hcM hz with ⟨hz1, ef⟩ | ⟨n, hn, rfl, ef⟩
  · exfalso
    rw [ef, hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    exact (hps.sep (t - 1) (by omega)).2 (z + 4 * ((M : ℤ) - c)) (by omega)
      (by rw [e']; exact h.onCut_embPt (by omega) (by omega))
  · rw [ef, hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    obtain ⟨-, hτ0, et⟩ := trans_q_contact (i := i) (j := j) (b := c) (m := M) (q := t - 1) hk hMk
      (fun n d hn1 hn2 hd1 hd2 ed => hJ n (t - 1) d hn1 hn2 (by omega) hd1 hd2 ed)
      (σ := 4 * c + n) (τ := τ) (by omega) (by omega) (by omega) (by omega) e'
    obtain ⟨a0, a1⟩ := (transEq_iff P i j _ _ _).mp et
    obtain ⟨b0, b1⟩ := (transEq_iff P i j _ _ _).mp eb
    have htt : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    rw [htt] at a0 a1
    have hcont : Position.translate (fwdShift P i j) (pathPos P (τ / 4)) = pathPos P b₂ := by
      refine position2_ext ?_ ?_ <;>
        simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
      · linear_combination b0 - a0
      · linear_combination b1 - a1
    by_contra hne
    exact hnc (τ / 4) b₂ (by omega) (by omega) (by omega) hb₂ hcont

/-- **Row 36j, `ClaimRContinue`** (Q4492 §1.6; Q4515 §3.3–3.6) from row 33 and the typed common
route.  The second extremal contact `(a₂, t₂, b₂)` over `[u, v]` gives the partial state
`f₂ = caseBCurve P i j a₂ v t₂ f₁` at `b₂ > v` (`claimR2_partialState`), whose completed reset
(`reset_of_curve`, piece 2 by `claimR2_curve_trans`) is ordinary or special. -/
theorem IsShield.claimRContinue_of_route (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (hjk : j < k)
    (hm : IsDominant P i j k m₀) (h33 : TranslatedRouteInD h) (hR : CommonRoute h) :
    ClaimRContinue h m₀ := by
  intro u m v s a f hst hext hmv hL hE
  have hk := h.lt_len
  have hum := hst.u_lt_m
  have hlo := hst.contact.lo
  have hvk := hst.contact.hi
  obtain ⟨b', hb1, hb2, q', hq', d, hd1, hd2, e⟩ : ∃ b', m < b' ∧ b' ≤ v ∧ ∃ q' : ℕ, 2 ≤ q' ∧
      ∃ d, i + 1 ≤ d ∧ d ≤ k ∧
        pathPos P b' + (q' : ℤ) • (pathPos P j - pathPos P i) = pathPos P d := by
    unfold NoHigherContact NoContactFrom at hE
    push Not at hE
    exact hE
  obtain ⟨a₂, t₂, b₂, hext₂⟩ :=
    h.exists_extremal_of_candidate (u := u) (m := v) hvk ⟨by omega, hb2, by omega, hd1, hd2, e⟩
  obtain ⟨hma, hav, ht2, hJ, hvb⟩ := h.claimR2_data hm hst hext hL hb1 hb2 hq' hd1 hd2 e hext₂
  have pf₁ := h.caseB_partialState hm hst hext hmv
  have pf₂ := h.claimR2_partialState hm hst hext hmv hL hext₂ hma hav ht2 hJ
  rcases h.reset_of_curve hP hjk h33 hR pf₂ (by omega)
      (fun u' hu1 hu'b hnc τ h1 h2 z hz ez =>
        h.claimR2_curve_trans pf₁ hav.le ht2 hJ hext₂.cand.2.2.2.2.2 hext₂.cand.2.2.2.2.1
          hu1 hu'b hnc h1 h2 hz ez) with ⟨u', v', hst'⟩ | ⟨u', hsp⟩
  · exact Or.inr (Or.inl ⟨u', b₂, v', _, _, _, hvb, hst'⟩)
  · exact Or.inr (Or.inr ⟨u', b₂, _, _, _, hsp⟩)

end Reset2

/-- **Row 36j, both geometric parts** (`ResetPartsFullStatement`), unconditionally: Lemma A
(`resetDichotomy_of_route`) and Claim R continued (`claimRContinue_of_route`). -/
theorem resetPartsFullStatement : ResetPartsFullStatement Label := by
  intro S _ parent P hP i j k h _ hjk h33 hR m₀ hm
  exact ⟨h.resetDichotomy_of_route hP hjk hm h33 hR, h.claimRContinue_of_route hP hjk hm h33 hR⟩

end MRW20

end Tile



end

theorem solution.{u} {Label : Type u} [DecidableEq Label] :
    ∀ (S : Tile.ATAM.System 2 Label), S.TemperatureOne →
      ∀ (parent : Tile.ATAM.Paths.Node 2 (Tile.ATAM.GluePort Label))
        (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw),
        Tile.ATAM.Paths.SeedAnchored S parent P →
        ∀ (i j k : ℕ) (h : Tile.MRW20.IsShield S P i j k), P.nodes.length = k + 2 → j < k →
          Tile.MRW20.Route.TranslatedRouteInD h → Tile.MRW20.CommonRoute h →
          ∀ (m₀ : ℕ), Tile.MRW20.IsDominant P i j k m₀ →
            Tile.MRW20.ResetDichotomy h m₀ ∧ Tile.MRW20.ClaimRContinue h m₀ :=
  Tile.MRW20.resetPartsFullStatement
