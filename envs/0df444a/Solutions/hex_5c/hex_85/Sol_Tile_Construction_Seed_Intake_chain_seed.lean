-- Prove2me | solution 1 for Tile.Construction.Seed.Intake.chain_seed
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:02:11.320512+00:00
-- url     : https://prove2.me/submissions/11422860-2f33-4ccc-bc4d-48e70c598b01

import Definitions.hex_63.hex_36.Def_Tile_Construction_Intake_LaneExtra
import Definitions.hex_ad.hex_ac.Def_Tile_Geometry_SegmentCorners
import Definitions.hex_bb.hex_4e.Def_Tile_Construction_Chain_RegionOwned
import Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp
import Theorems.hex_e7.hex_38.Thm_Tile_Construction_Seed_Intake_lane_seed

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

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

end Tile.Geometry.Segments



end

-- source: Tile.Geometry.SegmentCorners
section

set_option autoImplicit false

namespace Tile.Geometry.SegmentCorners

open Tile.Geometry.Segments (Pt axisSegment polyFrom polyline InReg)

/-- A cell of a half-open segment between two points of a region lies in the region. -/
theorem axisSegment_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {a b q : Pt}
    (ha : InReg x0 x1 y0 y1 z0 z1 a) (hb : InReg x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : InReg x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Segments.axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨le_trans (le_min a1 b1) h1, le_trans h2 (max_le a2 b2),
    le_trans (le_min a3 b3) h3, le_trans h4 (max_le a4 b4),
    le_trans (le_min a5 b5) h5, le_trans h6 (max_le a6 b6)⟩

theorem polyFrom_inReg {x0 x1 y0 y1 z0 z1 : ℤ} :
    ∀ (a : Pt) (cs : List Pt), InReg x0 x1 y0 y1 z0 z1 a →
      (∀ c ∈ cs, InReg x0 x1 y0 y1 z0 z1 c) → ∀ q ∈ polyFrom a cs, InReg x0 x1 y0 y1 z0 z1 q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact axisSegment_inReg ha hc hq
    · exact polyFrom_inReg c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A polyline lies in every region that holds its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  cases xs with
  | nil => simp [polyline] at hq
  | cons a rest =>
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h q List.mem_cons_self
    · exact polyFrom_inReg a rest (h a List.mem_cons_self)
        (fun d hd => h d (List.mem_cons_of_mem _ hd)) q hq

theorem axisSegment_inBounds {r : Bounds} {a b q : Pt} (ha : InBounds r a) (hb : InBounds r b)
    (hq : q ∈ axisSegment a b) : InBounds r q := by
  unfold InBounds at ha hb ⊢
  exact axisSegment_inReg ha hb hq

theorem polyFrom_pairsIn {rs : List Bounds} : ∀ (a : Pt) (cs : List Pt), PairsIn rs (a :: cs) →
    ∀ q ∈ polyFrom a cs, ∃ r ∈ rs, InBounds r q
  | _, [], _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, h, q, hq => by
    simp only [PairsIn] at h
    obtain ⟨⟨r, hr, ha, hc⟩, hrest⟩ := h
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ⟨r, hr, axisSegment_inBounds ha hc hq⟩
    · exact polyFrom_pairsIn c rest hrest q hq

/-- **A polyline lies in the union of regions that hold its consecutive corner pairs**: every
segment stays in the closed box of its two ends, hence in a region holding both. -/
theorem polyline_pairsIn {rs : List Bounds} :
    ∀ xs : List Pt, PairsIn rs xs → ∀ q ∈ polyline xs, ∃ r ∈ rs, InBounds r q
  | [], _, q, hq => by simp [polyline] at hq
  | [a], h, q, hq => by
    simp only [polyline, polyFrom, List.mem_singleton] at hq
    subst hq
    simp only [PairsIn] at h
    exact h
  | a :: b :: rest, h, q, hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp only [PairsIn] at h
      obtain ⟨⟨r, hr, ha, -⟩, -⟩ := h
      exact ⟨r, hr, ha⟩
    · exact polyFrom_pairsIn a (b :: rest) h q hq

end Tile.Geometry.SegmentCorners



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

export Tile.Geometry.Segments (axisSegment polyline)

end Tile.Checker.SegmentBoxes



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Chain.Data
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline InReg region_of_covers ClipApart)

/-- **The cells of every template are the polyline through its turning points.** -/
theorem cellsK_poly (k : CKind) : cellsK k = polyline (chainTurns k) := by
  cases k <;> decide +kernel

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.TemplateBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplateBoxes

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry Entry.cell cellsK cellsK_poly chainTurns)

open Tile.Geometry.Segments (Pt InBox InReg axisSegment axisSegment_inBox polyFrom polyline)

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

-- source: Tile.Construction.Passes.Lift.ChainStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ChainStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry dec)

/-- Exact whole-tile source provenance of every listed numeric CHAIN
template occurrence, in the original order. Only eight fixed templates are
checked; source membership below is obtained from their constructors. -/
theorem chain_source (k : CKind) (hk : k ≠ .X) :
    (chainTmpl k).map (fun e => GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (dec e).2) =
      (roles k).map faces := by
  cases k <;> first | contradiction | decide +kernel

end Tile.Construction.Passes.Lift.ChainStock



end

-- source: Tile.Construction.Probe.ScheduleIdx
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

theorem keyPos_cellPos (u : Key) : keyPos (cellPos u) = u := by
  rcases u with ⟨x, y, z⟩
  rfl

theorem decode_entry (e : Entry) : moveKey (dec e) = decodeIdx (entryIdx e) := by
  simp [moveKey, dec, Tile.Checker.TreeStock.Stock.decode, ent, entryIdx, decodeIdx,
    Tile.Construction.Prefix.PrefixReader.tileOf, keyPos_cellPos]

theorem entryList_bridge (es : List Entry) :
    (mv es).map moveKey = (es.map entryIdx).map decodeIdx := by
  simp [mv, List.map_map, decode_entry]

theorem chainPiece_bridge (part : CKind × ℤ) :
    (pm part).map moveKey = (chainPieceIdx part).map decodeIdx := by
  rw [show pm part = mv (atL (col part.2) (chainTmpl part.1)) from rfl]
  rw [entryList_bridge]
  simp [chainPieceIdx, atL, entryIdx, atE, Entry.cell,
    addKey, List.map_map]

theorem chainRoute_bridge (parts : List (CKind × ℤ)) :
    (route parts).map moveKey = (chainRouteIdx parts).map decodeIdx := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
      simp only [route, chainRouteIdx, List.map_append]
      rw [chainPiece_bridge, ih]

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Probe.TailScheduleBounds
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

/-- `chainRouteIdx` distributes over list append: it is a `flatMap`. -/
theorem chainRouteIdx_append : ∀ (L1 L2 : List (CKind × ℤ)),
    chainRouteIdx (L1 ++ L2) = chainRouteIdx L1 ++ chainRouteIdx L2
  | [], L2 => by simp [chainRouteIdx]
  | part :: L1, L2 => by
      simp only [List.cons_append, chainRouteIdx, chainRouteIdx_append L1 L2,
        List.append_assoc]

theorem chainTmplP_bound :
    (chainTmpl .P).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 0 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .P e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplF_bound :
    (chainTmpl .F).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .F e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplM_bound :
    (chainTmpl .M).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 31 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .M e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplHE_bound :
    (chainTmpl .HE).all (fun e => decide ((-35:ℤ) ≤ e.1 ∧ e.1 ≤ 0 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .HE e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplQ_bound :
    (chainTmpl .Q).all (fun e => decide ((-32:ℤ) ≤ e.1 ∧ e.1 ≤ 0 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .Q e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplTC_bound :
    (chainTmpl .TC).all (fun e => decide ((-2:ℤ) ≤ e.1 ∧ e.1 ≤ 33 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .TC e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplW_bound :
    (chainTmpl .W).all (fun e => decide ((-2:ℤ) ≤ e.1 ∧ e.1 ≤ 31 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .W e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplHS_bound :
    (chainTmpl .HS).all (fun e => decide ((-3:ℤ) ≤ e.1 ∧ e.1 ≤ -1 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .HS e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

/-- The reset-pieces tail `mtail C` (columns `C .. 0` of `.M`, plus `.HE`
fixed at column `1`) has local `y ≥ 2` and absolute `x ∈ [-3, 32*C+32]`.
The lower end `-3` (attained at `.HE`, column `1`, regardless of `C`) is
the correction to the plan's claimed schedule lower bound. -/
theorem mtail_bound : ∀ (C : ℕ) (e : IdxEntry), e ∈ chainRouteIdx (mtail C) →
    2 ≤ e.1.2.1 ∧ (-3:ℤ) ≤ e.1.1 ∧ e.1.1 ≤ 32 * (C:ℤ) + 32
  | 0, e, he => by
      simp only [mtail, chainRouteIdx, chainPieceIdx, List.append_nil, List.mem_append,
        List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have hb := List.all_eq_true.mp chainTmplM_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        omega
      · have hb := List.all_eq_true.mp chainTmplHE_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        omega
  | i + 1, e, he => by
      simp only [mtail, chainRouteIdx, chainPieceIdx, List.mem_append, List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | he
      · have hb := List.all_eq_true.mp chainTmplM_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · obtain ⟨hy, hxlo, hxhi⟩ := mtail_bound i e he
        push_cast at hxhi ⊢
        exact ⟨hy, hxlo, by omega⟩

/-- The Q6RET periods `qtail c0 K` (`.Q` at columns `c0 .. c0+K`, `.TC` at
`c0+K-1`) have local `y ≥ 2` and absolute `x ∈ [32*c0-34, 32*(c0+K)+1]`. -/
theorem qtail_bound : ∀ (K : ℕ) (c0 : ℤ) (e : IdxEntry), e ∈ chainRouteIdx (qtail c0 K) →
    2 ≤ e.1.2.1 ∧ 32 * c0 - 34 ≤ e.1.1 ∧ e.1.1 ≤ 32 * (c0 + K) + 1
  | 0, c0, e, he => by
      simp only [qtail, chainRouteIdx, chainPieceIdx, List.append_nil, List.mem_append,
        List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have hb := List.all_eq_true.mp chainTmplQ_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · have hb := List.all_eq_true.mp chainTmplTC_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
  | K + 1, c0, e, he => by
      simp only [qtail, chainRouteIdx, chainPieceIdx, List.mem_append, List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | he
      · have hb := List.all_eq_true.mp chainTmplQ_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · obtain ⟨hy, hxlo, hxhi⟩ := qtail_bound K (c0 + 1) e he
        push_cast at hxlo hxhi ⊢
        exact ⟨hy, by omega, by omega⟩

/-- The Q6SEAL periods `wtail c0 K` (`.W` at columns `c0 .. c0-K`, `.HS` at
`c0-K`) have local `y ≥ 2` and absolute `x ∈ [32*(c0-K)-3, 32*c0+31]`. -/
theorem wtail_bound : ∀ (K : ℕ) (c0 : ℤ) (e : IdxEntry), e ∈ chainRouteIdx (wtail c0 K) →
    2 ≤ e.1.2.1 ∧ 32 * (c0 - K) - 3 ≤ e.1.1 ∧ e.1.1 ≤ 32 * c0 + 31
  | 0, c0, e, he => by
      simp only [wtail, chainRouteIdx, chainPieceIdx, List.append_nil, List.mem_append,
        List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have hb := List.all_eq_true.mp chainTmplW_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · have hb := List.all_eq_true.mp chainTmplHS_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
  | K + 1, c0, e, he => by
      simp only [wtail, chainRouteIdx, chainPieceIdx, List.mem_append, List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | he
      · have hb := List.all_eq_true.mp chainTmplW_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · obtain ⟨hy, hxlo, hxhi⟩ := wtail_bound K (c0 - 1) e he
        push_cast at hxlo hxhi ⊢
        exact ⟨hy, by omega, by omega⟩

/-- **The whole Q6SER/Q6RET/Q6SEAL chain's bounding box**, for every `C`,
`M` with `M ≤ C`: `y ≥ 2` and `x ∈ [-3, 32*(C+2)+1]`. This is the base case
(`entryScheduleIdx C M ds 0`) of the schedule induction, and independent of
`ds`/`hlen`. -/
theorem chainIdx_bound (C M : ℕ) (hCM : M ≤ C) (e : IdxEntry) (he : e ∈ chainIdx C M) :
    (2 ≤ e.1.2.1 ∨ e.1.2.2 ≤ -7) ∧ (-3:ℤ) ≤ e.1.1 ∧ e.1.1 ≤ 32 * ((C:ℤ) + 2) + 1 := by
  simp only [chainIdx, chainRouteIdx, chainPieceIdx, chainRouteIdx_append, List.mem_append,
    List.mem_map] at he
  rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hM | hQ | hW
  · have hb := List.all_eq_true.mp chainTmplP_bound t ht
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hxlo, hxhi, hy⟩ := hb
    simp only [addKey, Entry.cell, col]
    exact ⟨Or.inl (by omega), by omega, by omega⟩
  · have hb := List.all_eq_true.mp chainTmplF_bound t ht
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hxlo, hxhi, hy⟩ := hb
    simp only [addKey, Entry.cell, col]
    exact ⟨Or.inl (by omega), by omega, by omega⟩
  · obtain ⟨hy, hxlo, hxhi⟩ := mtail_bound C e hM
    exact ⟨Or.inl hy, by omega, by omega⟩
  · obtain ⟨hy, hxlo, hxhi⟩ := qtail_bound C 2 e hQ
    exact ⟨Or.inl hy, by omega, by omega⟩
  · obtain ⟨hy, hxlo, hxhi⟩ := wtail_bound M C e hW
    have hCM' : (M:ℤ) ≤ (C:ℤ) := by exact_mod_cast hCM
    exact ⟨Or.inl hy, by omega, by omega⟩

end Tile.Construction.Probe.ScheduleIdx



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

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Model.PayloadScale
section

set_option autoImplicit false

namespace Tile.Construction.Model.PayloadScale

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

theorem r5C_le (n : ℕ) : r5C n ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
  unfold r5C; omega

/-- **The `hC` premise**: the payload size is at most the R5 word length. -/
theorem r5C_le_Lz (n : ℕ) : (r5C n : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz n := by
  unfold Tile.Construction.Chain.RetentionHome.Lz; exact_mod_cast r5C_le n

open Tile.Construction.Intake.Lane

open Tile.ATAM Tile.Geometry

open Tile.ATAM.R5Service (Tile3)

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Model.PayloadScale



end

-- source: Tile.Construction.Seed.LaneVacant
section

set_option autoImplicit false

namespace Tile.Construction.Seed.LaneVacant

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.Witness

open Tile.Construction.Intake.Lane

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz vec)

open Tile.Construction.Chain.RetentionSeedLayout

open Tile.Checker.SegmentBoxes (inBoxB inBoxB_iff)

/-- **The residue templates lie in their boxes** (the one check on the literal templates). -/
theorem resCol_inBoxes (b f : Bool) :
    (resCol b f).all (fun c => (resBoxes b f).any fun B => inBoxB B c) = true := by
  cases b <;> cases f <;> decide +kernel

theorem resCol_cover (b f : Bool) :
    Tile.Checker.SegmentBoxes.Cover (resCol b f) (resBoxes b f) := by
  intro c hc
  obtain ⟨B, hB, hcB⟩ := List.any_eq_true.mp (List.all_eq_true.mp (resCol_inBoxes b f) c hc)
  exact ⟨B, hB, hcB⟩

/-- The walls lie at `-3 ≤ x ≤ 1`, `z ≥ -1`, depth at most `122` (`z ≤ 4` at depth `122`), and
miss `(-1, 115, 1)`. -/
theorem wallBoxes_facts (f : Bool) : ∀ B ∈ wallBoxes f, ∀ x y z : ℤ, inBoxB B (x, y, z) = true →
    (-3 ≤ x ∧ x ≤ 1) ∧ -1 ≤ z ∧ y ≤ 122 ∧ (y ≠ 122 ∨ z ≤ 4) ∧ ¬(x = -1 ∧ y = 115 ∧ z = 1) := by
  intro B hB x y z hin
  rw [inBoxB_iff] at hin
  cases f
  · simp only [wallBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> simp only at hin <;> omega
  · simp only [wallBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hin <;> omega

/-- The wall of a later column lies at depth at most `116`. -/
theorem wallBoxes_later : ∀ B ∈ wallBoxes false, ∀ x y z : ℤ, inBoxB B (x, y, z) = true →
    y ≤ 116 := by
  intro B hB x y z hin
  rw [inBoxB_iff] at hin
  simp only [wallBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl <;> simp only at hin <;> omega

/-- The read guards lie at `0 ≤ x ≤ 3`, `0 ≤ z`, depth `113 … 116`. -/
theorem guardBoxes_facts (b : Bool) : ∀ B ∈ guardBoxes b, ∀ x y z : ℤ,
    inBoxB B (x, y, z) = true → (0 ≤ x ∧ x ≤ 3) ∧ 0 ≤ z ∧ 113 ≤ y ∧ y ≤ 116 := by
  intro B hB x y z hin
  rw [inBoxB_iff] at hin
  cases b
  · simp only [guardBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> simp only at hin <;> omega
  · simp only [guardBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> simp only at hin <;> omega

/-- The guard of bit `0` meets `x = 2`, `z = 0` only at depth `116`. -/
theorem guardBoxes_key_false : ∀ B ∈ guardBoxes false, ∀ x y z : ℤ,
    inBoxB B (x, y, z) = true → x = 2 → z = 0 → y = 116 := by
  intro B hB x y z hin
  rw [inBoxB_iff] at hin
  simp only [guardBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl <;> simp only at hin <;> omega

/-- The guard of bit `1` meets `x = 2`, `z = 0` only at depth `114`. -/
theorem guardBoxes_key_true : ∀ B ∈ guardBoxes true, ∀ x y z : ℤ,
    inBoxB B (x, y, z) = true → x = 2 → z = 0 → y = 114 := by
  intro B hB x y z hin
  rw [inBoxB_iff] at hin
  simp only [guardBoxes, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl <;> simp only at hin <;> omega

/-- The riser lies at `x = 3`, `z = 3`, depth `113 … 116`. -/
theorem riserBox_facts (x y z : ℤ) (hin : inBoxB riserBox (x, y, z) = true) :
    x = 3 ∧ z = 3 ∧ 113 ≤ y ∧ y ≤ 116 := by
  rw [inBoxB_iff] at hin
  simp only [riserBox] at hin
  omega

/-- **The coordinate facts of a residue cell**, read off the corners of its box: `|x| ≤ 3`,
`z ≥ -1`, depth at most `122` (`z ≤ 4` at depth `122`), depth at most `116` outside the first
column; at `x = 2`, `z = 0` the depth `114` / `116` is the column's bit; and `(-1, 115, 1)` is
no residue cell. -/
theorem resCol_facts {b f : Bool} {ρ : ℤ × ℤ × ℤ} (h : ρ ∈ resCol b f) :
    (-3 ≤ ρ.1 ∧ ρ.1 ≤ 3) ∧ -1 ≤ ρ.2.2 ∧ ρ.2.1 ≤ 122 ∧ (ρ.2.1 ≠ 122 ∨ ρ.2.2 ≤ 4) ∧
      (f = true ∨ ρ.2.1 ≤ 116) ∧
      (ρ.1 = 2 → ρ.2.2 = 0 → (ρ.2.1 = 114 ∨ ρ.2.1 = 116) → ρ.2.1 = if b then 114 else 116) ∧
      ¬(ρ.1 = -1 ∧ ρ.2.1 = 115 ∧ ρ.2.2 = 1) := by
  obtain ⟨B, hB, hρ⟩ := resCol_cover b f ρ h
  obtain ⟨x, y, z⟩ := ρ
  simp only [resBoxes, List.mem_append, List.mem_singleton] at hB
  simp only
  rcases hB with (hB | hB) | rfl
  · obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := wallBoxes_facts f B hB x y z hρ
    refine ⟨⟨h1, by omega⟩, h3, h4, h5, ?_, fun hx => absurd hx (by omega), h6⟩
    cases f
    · exact Or.inr (wallBoxes_later B hB x y z hρ)
    · exact Or.inl rfl
  · obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := guardBoxes_facts b B hB x y z hρ
    refine ⟨⟨by omega, h2⟩, by omega, by omega, Or.inl (by omega), Or.inr h5, ?_, by omega⟩
    intro hx hz _
    cases b
    · rw [if_neg Bool.false_ne_true]
      exact guardBoxes_key_false B hB x y z hρ hx hz
    · rw [if_pos rfl]
      exact guardBoxes_key_true B hB x y z hρ hx hz
  · obtain ⟨h1, h2, h3, h4⟩ := riserBox_facts x y z hρ
    exact ⟨⟨by omega, by omega⟩, by omega, by omega, Or.inl (by omega), Or.inr h4,
      fun hx => absurd hx (by omega), by omega⟩

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Seed.LaneVacant



end

-- source: Tile.Construction.Chain.RegionOwned
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane (lanePt laneCell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.RetentionNotch (depthOf)

/-- The scale facts: `H = 17h + 170` and `17h ≥ 32L + 501`. -/
theorem scale_facts (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 32 * Lz n + 501 ≤ 17 * hz n ∧ 0 ≤
        Lz n ∧
      0 ≤ hz n := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hW := Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n
  exact ⟨hH, by omega, Lz_nonneg n, hz_nonneg n⟩

variable {SL : Type} [DecidableEq SL] {TT : Type}

end Tile.Construction.Chain.RegionOwned



end

-- source: Tile.Construction.Intake.LaneExtra
section

set_option autoImplicit false

namespace Tile.Construction.Intake.LaneExtra

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Intake.Lane

open Tile.Construction.Seed.LaneVacant

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz vec)

open Tile.Construction.Chain.RetentionSeedLayout

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

open Tile.Construction.Probe.Word (val probeWord rowWord)

@[simp] theorem keyPos_0 (q : Key) : keyPos q 0 = q.1 := rfl

@[simp] theorem keyPos_1 (q : Key) : keyPos q 1 = q.2.1 := rfl

@[simp] theorem keyPos_2 (q : Key) : keyPos q 2 = q.2.2 := rfl

variable {SL : Type}

/-- The cell of a template entry lies on the polyline through the template's turning points
(`Tile.Construction.Chain.Chain.cellsK_poly`). -/
theorem tmpl_cell_mem {K : CKind} {t : ℤ × ℤ × ℤ × ℕ} (ht : t ∈ chainTmpl K) :
    (t.1, t.2.1, t.2.2.1) ∈ Segments.polyline (Tile.Construction.Chain.Chain.chainTurns K) := by
  rw [← Tile.Construction.Chain.Chain.cellsK_poly]
  exact List.mem_map_of_mem ht

/-- The chain templates are polylines through their turning points, so their box is read off
the corners. -/
theorem chainTmpl_box (K : CKind) : (chainTmpl K).all (yzBox 2) = true := by
  have hc : ∀ c ∈ Tile.Construction.Chain.Chain.chainTurns K,
      Segments.InReg (-100) 100 2 30 (-20) 20 c := by
    cases K <;> simp [Tile.Construction.Chain.Chain.chainTurns, Segments.InReg]
  refine List.all_eq_true.mpr fun e he => ?_
  have hr := SegmentCorners.polyline_inReg hc _ (tmpl_cell_mem he)
  unfold Segments.InReg at hr
  obtain ⟨-, -, h3, h4, h5, h6⟩ := hr
  exact decide_eq_true ⟨h3, h4, h5, h6⟩

theorem chainRouteIdx_box : ∀ (L : List (CKind × ℤ)) (e : IdxEntry), e ∈ chainRouteIdx L →
    2 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 30 ∧ -20 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 20
  | [], e, h => by simp [chainRouteIdx] at h
  | part :: L, e, h => by
      simp only [chainRouteIdx, List.mem_append, chainPieceIdx, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · have hb := List.all_eq_true.mp (chainTmpl_box part.1) t ht
        simp only [yzBox, decide_eq_true_eq] at hb
        simp only [addKey, Tile.Construction.Chain.Chain.Entry.cell,
            Tile.Construction.Chain.Chain.col]
        omega
      · exact chainRouteIdx_box L e h

/-- **The residue profile**: every residue cell has `x ≤ 3`, `z ≥ -1`, depth at most `122`
(`z ≤ 4` at depth `122`), and depth at most `116` outside the first column. -/
theorem resCol_profile (b f : Bool) :
    (resCol b f).all (fun ρ => decide (ρ.1 ≤ 3 ∧ -1 ≤ ρ.2.2 ∧ ρ.2.1 ≤ 122 ∧
      (ρ.2.1 ≠ 122 ∨ ρ.2.2 ≤ 4) ∧ (f = true ∨ ρ.2.1 ≤ 116))) = true := by
  refine List.all_eq_true.mpr fun ρ h => decide_eq_true ?_
  obtain ⟨⟨-, h1⟩, h2, h3, h4, h5, -⟩ := Tile.Construction.Seed.LaneVacant.resCol_facts h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem resCol_bounds {b f : Bool} {ρ : ℤ × ℤ × ℤ} (h : ρ ∈ resCol b f) :
    ρ.1 ≤ 3 ∧ -1 ≤ ρ.2.2 ∧ ρ.2.1 ≤ 122 ∧ (ρ.2.1 ≠ 122 ∨ ρ.2.2 ≤ 4) ∧
      (f = true ∨ ρ.2.1 ≤ 116) := by
  have h' := List.all_eq_true.mp (resCol_profile b f) ρ h
  exact of_decide_eq_true h'

/-- The end residue cells have depth at most `115` and `z ≥ -1`. -/
theorem resEnd_bounds {ρ : ℤ × ℤ × ℤ} (h : ρ ∈ resEnd) : ρ.2.1 ≤ 115 ∧ -1 ≤ ρ.2.2 := by
  have hall : resEnd.all (fun ρ => decide (ρ.2.1 ≤ 115 ∧ -1 ≤ ρ.2.2)) = true := by
    decide +kernel
  have h' := List.all_eq_true.mp hall ρ h
  exact of_decide_eq_true h'

theorem allRes_bounds {ρ : ℤ × ℤ × ℤ} (h : ρ ∈ allRes) :
    -1 ≤ ρ.2.2 ∧ ρ.2.1 ≤ 122 ∧ (ρ.2.1 ≠ 122 ∨ ρ.2.2 ≤ 4) := by
  simp only [allRes, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨-, h1, h2, h3, -⟩ := resCol_bounds h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := resCol_bounds h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := resCol_bounds h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := resCol_bounds h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2⟩ := resEnd_bounds h
    exact ⟨h2, by omega, by omega⟩

theorem not_yzHit {t : ℤ × ℤ × ℤ × ℕ} {ρ : ℤ × ℤ × ℤ}
    (h : t.2.1 + 114 ≠ ρ.2.1 ∨ t.2.2.1 ≠ ρ.2.2) : (!yzHit t ρ) = true := by
  unfold yzHit
  rcases h with h | h <;> rw [beq_false_of_ne h] <;> simp

/-- A template cell at depth `y ≥ 9`, below `z = -1`, or at depth `8` above `z = 4`, meets no
residue cell's depth and height. -/
theorem allRes_quiet {t : ℤ × ℤ × ℤ × ℕ}
    (h : 9 ≤ t.2.1 ∨ t.2.2.1 ≤ -2 ∨ (t.2.1 = 8 ∧ 5 ≤ t.2.2.1)) :
    allRes.all (fun ρ => !yzHit t ρ) = true :=
  List.all_eq_true.mpr fun ρ hρ => by
    obtain ⟨h1, h2, h3⟩ := allRes_bounds hρ
    exact not_yzHit (by omega)

theorem tmpl_regions {K : CKind} {rs : List SegmentCorners.Bounds}
    (hK : SegmentCorners.PairsIn rs (Tile.Construction.Chain.Chain.chainTurns K))
        {t : ℤ × ℤ × ℤ × ℕ}
    (ht : t ∈ chainTmpl K) : ∃ r ∈ rs, SegmentCorners.InBounds r (t.1, t.2.1, t.2.2.1) :=
  SegmentCorners.polyline_pairsIn _ hK _ (tmpl_cell_mem ht)

/-- A piece whose corners run, pair by pair, in regions of quiet cells is quiet. -/
theorem quiet_of_regions {K : CKind} {rs : List SegmentCorners.Bounds}
    (hK : SegmentCorners.PairsIn rs (Tile.Construction.Chain.Chain.chainTurns K))
    (hrs : ∀ q : ℤ × ℤ × ℤ, (∃ r ∈ rs, SegmentCorners.InBounds r q) →
      9 ≤ q.2.1 ∨ q.2.2 ≤ -2 ∨ (q.2.1 = 8 ∧ 5 ≤ q.2.2)) : quietK K = true := by
  unfold quietK
  exact List.all_eq_true.mpr fun t ht => allRes_quiet (hrs _ (tmpl_regions hK ht))

/-- A piece whose cells lie at depth `y ≥ 9`, or at depth `y ≥ 8` east of `x = 29` or above
`z = 4`, meets the first residue column only west of it and no other residue cell. -/
theorem fm_of_regions {K : CKind} {rs : List SegmentCorners.Bounds}
    (hK : SegmentCorners.PairsIn rs (Tile.Construction.Chain.Chain.chainTurns K))
    (hrs : ∀ q : ℤ × ℤ × ℤ, (∃ r ∈ rs, SegmentCorners.InBounds r q) →
      9 ≤ q.2.1 ∨ (8 ≤ q.2.1 ∧ 30 ≤ q.1) ∨ (8 ≤ q.2.1 ∧ 5 ≤ q.2.2)) : fmK K = true := by
  unfold fmK
  refine List.all_eq_true.mpr fun t ht => ?_
  have h : 9 ≤ t.2.1 ∨ (8 ≤ t.2.1 ∧ 30 ≤ t.1) ∨ (8 ≤ t.2.1 ∧ 5 ≤ t.2.2.1) :=
    hrs _ (tmpl_regions hK ht)
  rw [Bool.and_eq_true]
  constructor
  · refine List.all_eq_true.mpr fun ρ hρ => not_yzHit ?_
    have hy : ρ.2.1 ≤ 116 := by
      rcases List.mem_append.mp hρ with hρ | hρ
      · rcases List.mem_append.mp hρ with hρ | hρ
        · exact (resCol_bounds hρ).2.2.2.2.resolve_left (by simp)
        · exact (resCol_bounds hρ).2.2.2.2.resolve_left (by simp)
      · have := (resEnd_bounds hρ).1
        omega
    omega
  · refine List.all_eq_true.mpr fun ρ hρ => ?_
    have hb : ρ.1 ≤ 3 ∧ ρ.2.1 ≤ 122 ∧ (ρ.2.1 ≠ 122 ∨ ρ.2.2 ≤ 4) := by
      rcases List.mem_append.mp hρ with hρ | hρ
      · obtain ⟨h1, -, h3, h4, -⟩ := resCol_bounds hρ
        exact ⟨h1, h3, h4⟩
      · obtain ⟨h1, -, h3, h4, -⟩ := resCol_bounds hρ
        exact ⟨h1, h3, h4⟩
    rcases (show (t.2.1 + 114 ≠ ρ.2.1 ∨ t.2.2.1 ≠ ρ.2.2) ∨ ρ.1 < t.1 by omega) with hn | hx
    · rw [not_yzHit hn, Bool.true_or]
    · rw [decide_eq_true hx, Bool.or_true]

theorem quiet_HE : quietK .HE = true :=
  quiet_of_regions (rs := [(-100, 100, 9, 100, -100, 100), (-100, 100, 8, 100, 6, 100)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem quiet_Q : quietK .Q = true :=
  quiet_of_regions (rs := [(-100, 100, 17, 100, -100, 100)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem quiet_TC : quietK .TC = true :=
  quiet_of_regions (rs := [(-100, 100, 9, 100, -100, 100), (-100, 100, -100, 100, -100, -2)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem quiet_W : quietK .W = true :=
  quiet_of_regions (rs := [(-100, 100, 17, 100, -100, 100)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem quiet_HS : quietK .HS = true :=
  quiet_of_regions (rs := [(-100, 100, 17, 100, -100, 100)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem fm_F : fmK .F = true :=
  fm_of_regions
    (rs := [(-100, 100, 9, 100, -100, 100), (30, 100, 8, 100, -100, 100),
      (-100, 100, 8, 100, 5, 100)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem fm_M : fmK .M = true :=
  fm_of_regions
    (rs := [(-100, 100, 9, 100, -100, 100), (30, 100, 8, 100, -100, 100),
      (-100, 100, 8, 100, 5, 100)])
    (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
      Tile.Construction.Chain.Chain.chainTurns])
    (by
      intro q hq
      simp [SegmentCorners.InBounds, Segments.InReg] at hq
      omega)

theorem p_P : pK = true := by
  unfold pK
  refine List.all_eq_true.mpr fun t ht => ?_
  have h : -1 ≤ t.1 ∧ 2 ≤ t.2.1 := by
    have hq := tmpl_regions (rs := [(-1, 100, 2, 100, -100, 100)])
      (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
        Tile.Construction.Chain.Chain.chainTurns]) ht
    simp [SegmentCorners.InBounds, Segments.InReg] at hq
    omega
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true h.1, List.all_eq_true.mpr fun ρ hρ => not_yzHit ?_⟩
  have := (resEnd_bounds hρ).1
  omega

theorem resCol_x (b f : Bool) : (resCol b f).all (fun ρ => decide (ρ.1 ≤ 3)) = true :=
  List.all_eq_true.mpr fun _ h => decide_eq_true (resCol_bounds h).1

theorem mem_allRes_of_col {ρ : ℤ × ℤ × ℤ} {b f : Bool} (h : ρ ∈ resCol b f) : ρ ∈ allRes := by
  cases b <;> cases f <;> simp [allRes, h]

theorem quiet_cell {t : ℤ × ℤ × ℤ × ℕ} (h : allRes.all (fun ρ => !yzHit t ρ) = true)
    (w : List Bool) (u : ℤ) : ¬ ResCell w u (t.2.1 + 114) t.2.2.1 := by
  rintro (⟨j, hj, hmem⟩ | hend)
  · have := List.all_eq_true.mp h _ (mem_allRes_of_col hmem)
    simp [yzHit] at this
  · have := List.all_eq_true.mp h (u - 32 * (w.length : ℤ), t.2.1 + 114, t.2.2.1)
      (by simp [allRes, hend])
    simp [yzHit] at this

theorem fm_cell {t : ℤ × ℤ × ℤ × ℕ}
    (h : (((resCol false false ++ resCol true false ++ resEnd).all fun ρ => !yzHit t ρ) &&
      ((resCol false true ++ resCol true true).all fun ρ => !yzHit t ρ || decide (ρ.1 < t.1))) =
        true)
    (w : List Bool) {c : ℤ} (hc : 0 ≤ c) : ¬ ResCell w (32 * c + t.1) (t.2.1 + 114) t.2.2.1 := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rintro (⟨j, hj, hmem⟩ | hend)
  · by_cases hj0 : j = 0
    · subst hj0
      have hmem' : (32 * c + t.1 - 32 * ((0 : ℕ) : ℤ), t.2.1 + 114, t.2.2.1) ∈
          resCol false true ++ resCol true true := by
        generalize w[0] = b at hmem
        cases b <;> simp_all
      have := List.all_eq_true.mp h2 _ hmem'
      simp [yzHit] at this
      omega
    · have hmem' : (32 * c + t.1 - 32 * (j : ℤ), t.2.1 + 114, t.2.2.1) ∈
          resCol false false ++ resCol true false ++ resEnd := by
        rw [show decide (j = 0) = false by simp [hj0]] at hmem
        generalize w[j] = b at hmem
        cases b <;> simp_all
      have := List.all_eq_true.mp h1 _ hmem'
      simp [yzHit] at this
  · have := List.all_eq_true.mp h1 (32 * c + t.1 - 32 * (w.length : ℤ), t.2.1 + 114, t.2.2.1)
      (by simp [hend])
    simp [yzHit] at this

theorem p_cell {t : ℤ × ℤ × ℤ × ℕ}
    (h : (decide (-1 ≤ t.1) && resEnd.all fun ρ => !yzHit t ρ) = true) (w : List Bool) :
    ¬ ResCell w (32 * (w.length : ℤ) + t.1) (t.2.1 + 114) t.2.2.1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hx, h1⟩ := h
  rintro (⟨j, hj, hmem⟩ | hend)
  · have := List.all_eq_true.mp (resCol_x w[j] (decide (j = 0))) _ hmem
    simp only [decide_eq_true_eq] at this
    have : (j : ℤ) + 1 ≤ w.length := by exact_mod_cast hj
    omega
  · have := List.all_eq_true.mp h1 _ hend
    simp [yzHit] at this

theorem mem_chainRouteIdx : ∀ (L : List (CKind × ℤ)) (e : IdxEntry), e ∈ chainRouteIdx L →
    ∃ part ∈ L, ∃ t ∈ chainTmpl part.1, e.1 = (32 * part.2 + t.1, t.2.1, t.2.2.1)
  | [], e, h => by simp [chainRouteIdx] at h
  | part :: L, e, h => by
      simp only [chainRouteIdx, List.mem_append, chainPieceIdx, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · refine ⟨part, List.mem_cons_self, t, ht, ?_⟩
        simp [addKey, Tile.Construction.Chain.Chain.Entry.cell, Tile.Construction.Chain.Chain.col]
      · obtain ⟨p, hp, t, ht, he⟩ := mem_chainRouteIdx L e h
        exact ⟨p, List.mem_cons_of_mem _ hp, t, ht, he⟩

theorem mtail_parts : ∀ (C : ℕ) (part : CKind × ℤ), part ∈ mtail C →
    (part.1 = .M ∧ 0 ≤ part.2) ∨ part.1 = .HE
  | 0, part, h => by
      simp only [mtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, le_rfl⟩
      · exact Or.inr rfl
  | i + 1, part, h => by
      simp only [mtail, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl ⟨rfl, by positivity⟩
      · exact mtail_parts i part h

theorem qtail_parts : ∀ (k : ℕ) (c : ℤ) (part : CKind × ℤ), part ∈ qtail c k →
    part.1 = .Q ∨ part.1 = .TC
  | 0, c, part, h => by
      simp only [qtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  | k + 1, c, part, h => by
      simp only [qtail, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact qtail_parts k (c + 1) part h

theorem wtail_parts : ∀ (k : ℕ) (c : ℤ) (part : CKind × ℤ), part ∈ wtail c k →
    part.1 = .W ∨ part.1 = .HS
  | 0, c, part, h => by
      simp only [wtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  | k + 1, c, part, h => by
      simp only [wtail, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact wtail_parts k (c - 1) part h

theorem quiet_of (K : CKind) (hK : quietK K = true) {t : ℤ × ℤ × ℤ × ℕ} (ht : t ∈ chainTmpl K)
    (w : List Bool) (u : ℤ) : ¬ ResCell w u (t.2.1 + 114) t.2.2.1 :=
  quiet_cell (List.all_eq_true.mp hK t ht) w u

/-- **No chain cell is a residue cell** of a word of length `C + 2`. -/
theorem chain_not_resCell (C M : ℕ) {w : List Bool} (hw : w.length = C + 2) (e : IdxEntry)
    (he : e ∈ chainIdx C M) : ¬ ResCell w e.1.1 (e.1.2.1 + 114) e.1.2.2 := by
  obtain ⟨part, hp, t, ht, he1⟩ := mem_chainRouteIdx _ e he
  rw [he1]
  simp only
  simp only [List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | rfl | hM | hQ | hW
  · have h := p_cell (List.all_eq_true.mp p_P t ht) w
    rw [hw] at h
    push_cast at h ⊢
    exact h
  · exact fm_cell (List.all_eq_true.mp fm_F t ht) w (by positivity)
  · rcases mtail_parts C part hM with ⟨hk, hc⟩ | hk
    · rw [hk] at ht
      exact fm_cell (List.all_eq_true.mp fm_M t ht) w hc
    · rw [hk] at ht
      exact quiet_of _ quiet_HE ht w _
  · rcases qtail_parts C 2 part hQ with hk | hk <;> rw [hk] at ht
    · exact quiet_of _ quiet_Q ht w _
    · exact quiet_of _ quiet_TC ht w _
  · rcases wtail_parts M C part hW with hk | hk <;> rw [hk] at ht
    · exact quiet_of _ quiet_W ht w _
    · exact quiet_of _ quiet_HS ht w _

end Tile.Construction.Intake.LaneExtra



end

-- source: Tile.Construction.Probe.RegionBounds
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RegionBounds

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.ScheduleIdx

/-- Every chain route move sits at the key of a `chainIdx` entry. -/
theorem walk_key {C M : ℕ} {mv : PhysicalMove 3 Label} (h : mv ∈ walkMoves C M) :
    ∃ e ∈ chainIdx C M, keyPos mv.1 = e.1 := by
  have hb := congrArg (List.map Prod.fst) (chainRoute_bridge ((.P, (C : ℤ) + 2) ::
    (.F, (C : ℤ) + 1) :: (mtail C ++ (qtail 2 C ++ wtail C M))))
  simp only [List.map_map] at hb
  have hmem : keyPos mv.1 ∈ (route ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)))).map (Prod.fst ∘ moveKey) :=
    List.mem_map.mpr ⟨mv, h, rfl⟩
  rw [hb] at hmem
  obtain ⟨e, he, hk⟩ := List.mem_map.mp hmem
  exact ⟨e, he, hk.symm⟩

section Ret

open Tile.Construction.Return.WinnerReturnForced

end Ret

end Tile.Construction.Probe.RegionBounds



end

-- source: Tile.Construction.Native.Writers
section

set_option autoImplicit false

namespace Tile.Construction.Native.Writers

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Chain.RetentionCommit (InStrip InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx chainRouteIdx)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Intake.LaneExtra (keyPos)

/-- Every chain-schedule cell is in the lane box, at chain height `≥ 2`. -/
theorem chain_inBox {n : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n) 0
        (keyPos x.1) ∧ 2 ≤ keyPos x.1 1 := by
  have hM := Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hbound := Tile.Construction.Probe.ScheduleIdx.chainIdx_bound
    (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n) hM x
        hx
  have hxroute : x ∈ chainRouteIdx
      (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts
          (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M
          n)) := by
    simpa [Tile.Construction.Probe.ScheduleIdx.chainIdx,
        Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts] using hx
  have hyz := Tile.Construction.Intake.LaneExtra.chainRouteIdx_box _ x hxroute
  have hscale := Tile.Construction.Chain.RegionOwned.scale_facts n
  refine ⟨⟨Tile.Construction.Model.PayloadScale.r5C_le_Lz n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · omega
  all_goals (simp only [Tile.Construction.Intake.LaneExtra.keyPos_0,
      Tile.Construction.Intake.LaneExtra.keyPos_1,
    Tile.Construction.Intake.LaneExtra.keyPos_2]; omega)

end Tile.Construction.Native.Writers



end

-- source: Tile.Construction.Probe.TailSim
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem zipWith_fst {α β γ δ : Type} (h : α → γ) (g : α → β → δ) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (List.zipWith (fun a b => (h a, g a b)) l1 l2).map Prod.fst = l1.map h
  | [], [], _ => rfl
  | a :: l1, b :: l2, hl => by
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, true_and]
      exact zipWith_fst h g l1 l2 (by simpa using hl)
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

theorem roles_length (k : Tile.Construction.Prefix.Q6serGen.CKind) (hk : k ≠ .X) :
    (Tile.Construction.Prefix.Q6serGen.chainTmpl k).length =
        (Tile.Construction.Passes.Lift.ChainStock.roles k).length := by
  have h := congrArg List.length (Tile.Construction.Passes.Lift.ChainStock.chain_source k hk)
  simpa only [List.length_map] using h

/-- A chain piece has the cells of the numeric piece. -/
theorem pmS_pos (s : Fin 4) (x : Tile.Construction.Prefix.Q6serGen.CKind × ℤ) (hx : x.1 ≠ .X) :
    (pmS s x).map Prod.fst = (Tile.Construction.Chain.Chain.pm x).map Prod.fst := by
  unfold pmS
  rw [zipWith_fst (fun c => cellPos (addCell (col x.2) c))
    (fun _ r => renderS s (Tile.Construction.Passes.Lift.ChainStock.faces r))]
  · simp only [Tile.Construction.Chain.Chain.pm, mv, atL, List.map_map, Function.comp_def]
    rfl
  · rw [List.length_map]
    exact roles_length x.1 hx

theorem routeS_pos (s : Fin 4) :
    ∀ pieces : List (Tile.Construction.Prefix.Q6serGen.CKind × ℤ), (∀ x ∈ pieces, x.1 ≠ .X) →
      (routeS s pieces).map Prod.fst = (Tile.Construction.Chain.Chain.route pieces).map Prod.fst
  | [], _ => rfl
  | x :: r, h => by
      simp only [routeS, Tile.Construction.Chain.Chain.route, List.map_append]
      rw [pmS_pos s x (h x List.mem_cons_self),
        routeS_pos s r (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem mtail_ne_X (n : ℕ) : ∀ x ∈ Tile.Construction.Chain.Chain.mtail n, x.1 ≠ .X := by
  induction n with
  | zero => simp [Tile.Construction.Chain.Chain.mtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih x hx

theorem qtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ Tile.Construction.Chain.Chain.qtail c n,
    x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.qtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c + 1) x hx

theorem wtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ Tile.Construction.Chain.Chain.wtail c n,
    x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.wtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c - 1) x hx

/-- **The structural chain has the cells of the numeric chain.** -/
theorem walkMovesS_pos (s : Fin 4) (n m : ℕ) :
    (walkMovesS s n m).map Prod.fst = (Tile.Construction.Chain.Chain.walkMoves n m).map
        Prod.fst := by
  apply routeS_pos
  intro x hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx | hx
  · simp
  · simp
  · exact mtail_ne_X n x hx
  · exact qtail_ne_X n 2 x hx
  · exact wtail_ne_X m n x hx

end Tile.Construction.Probe.TailSim



end

-- source: Tile.Construction.Seed.Intake
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Intake

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY incoming sideStep)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Seed.LaneVacant (ResCell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem n_facts (n : ℕ) :
    (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 = Lz n := by
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz; omega

theorem fedWord_length (c : ReceiverContext code) :
    (fedWord code hcode hseed c).length = Tile.Construction.Model.PayloadScale.r5C
        code.tiles.length + 2 := by
  unfold fedWord
  rw [(nativeSeedInput code hseed).words_length hcode,
      Tile.Construction.Model.PayloadScale.r5C_add_two]

theorem chain_seed_proof (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    (index : Fin c.chainMoves.length) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.chain index)).1 = none := by
  show (simulator code hcode hseed).seed (c.chainMoves.get index).1 = none
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ c.chainMoves, m = c.chainMoves.get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  simp only [ReceiverContext.C,ReceiverContext.M,Tile.Construction.Intake.ReceiverCube.receiverC_eq,
    Tile.Construction.Intake.ReceiverCube.receiverM_eq] at hmv
  have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS c.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
      (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)).map Prod.fst :=
          List.mem_map_of_mem hmv
  rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
  obtain ⟨e,he,hk⟩ := Tile.Construction.Probe.RegionBounds.walk_key hmv'
  obtain ⟨hbox, hy2⟩ := Tile.Construction.Native.Writers.chain_inBox he
  have hpt : mv.1 = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
    rw [← hk, ← heq]
    funext i
    fin_cases i <;> rfl
  have hCL := n_facts code.tiles.length
  show (simulator code hcode hseed).seed (c.place mv.1) = none
  rw [hpt]
  apply lane_seed c hb
  · exact hbox.x_lo
  · have := hbox.x_hi; omega
  · omega
  · have := hbox.y_hi; have := hbox.hK; omega
  · have := hbox.z_lo; omega
  · have := hbox.z_hi; omega
  · intro _ _
    simpa only [Tile.Construction.Intake.LaneExtra.keyPos_0,
        Tile.Construction.Intake.LaneExtra.keyPos_1, Tile.Construction.Intake.LaneExtra.keyPos_2]
        using
      Tile.Construction.Intake.LaneExtra.chain_not_resCell
          (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
        (Tile.Construction.Model.PayloadScale.r5M code.tiles.length) (fedWord_length c) e he

end

end Tile.Construction.Seed.Intake



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Seed in
open Tile.Construction.Seed.Intake in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY incoming sideStep) in
open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf) in
open Tile.Construction.Chain.RetentionHome (Lz hz) in
open Tile.Construction.Seed.LaneVacant (ResCell) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    (index : Fin c.chainMoves.length),
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.chain index)).1 = none :=
  @Tile.Construction.Seed.Intake.chain_seed_proof
end
