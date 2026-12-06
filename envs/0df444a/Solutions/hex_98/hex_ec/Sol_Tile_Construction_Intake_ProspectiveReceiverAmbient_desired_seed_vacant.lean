-- Prove2me | solution 1 for Tile.Construction.Intake.ProspectiveReceiverAmbient.desired_seed_vacant
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:32:50.052796+00:00
-- url     : https://prove2.me/submissions/c33305ff-f78d-4463-b1ea-128b2bc5fb00

import Theorems.hex_5c.hex_85.Thm_Tile_Construction_Seed_Intake_chain_seed
import Theorems.hex_bc.hex_88.Thm_Tile_Construction_Seed_Intake_q6_seed
import Definitions.hex_63.hex_36.Def_Tile_Construction_Intake_LaneExtra
import Definitions.hex_ad.hex_ac.Def_Tile_Geometry_SegmentCorners
import Definitions.hex_f5.hex_eb.Def_Tile_Construction_Passes_Cbp_Level
import Definitions.hex_bf.hex_b6.Def_Tile_Construction_Probe_TailScheduleBounds
import Definitions.hex_bb.hex_4e.Def_Tile_Construction_Chain_RegionOwned
import Definitions.hex_93.hex_56.Def_Tile_Construction_Return_TemplateTurns
import Definitions.hex_e1.hex_96.Def_Tile_Construction_Probe_RegionBounds
import Definitions.hex_7d.hex_d4.Def_Tile_Construction_Probe_Instance
import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
import Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
import Theorems.hex_e7.hex_38.Thm_Tile_Construction_Seed_Intake_lane_seed
import Theorems.hex_84.hex_64.Thm_Tile_Construction_Probe_TailSchedule_completeScheduleS_positions
import Theorems.hex_7c.hex_98.Thm_Tile_Construction_Seed_Interior_seed_vacant_of_deep
import Theorems.hex_42.hex_50.Thm_Tile_Construction_Intake_ReceiverCube_receiverCube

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

-- source: Tile.Construction.Probe.Word
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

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

/-- Every generation keeps the initial probe word's station count. -/
@[simp] theorem probeRow_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 19 + 6 * ds.length := by
  simp only [probeWord_length, rowWord_length]

end Tile.Construction.Probe.Word



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Return.Generated



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

theorem atE_cell (v : Cell) (e : Entry) : (atE v e).cell = addCell v e.cell := (rfl)

theorem atL_cells (v : Cell) (L : List Entry) :
    (atL v L).map Entry.cell = (L.map Entry.cell).map (addCell v) := by
  simp [atL, List.map_map, Function.comp_def, atE_cell]

theorem bAnchor_eq_aAnchor (m : ℕ) : bAnchor (m : ℤ) = aAnchor m 0 := by
  simp [aAnchor, bAnchor]

open Tile.Geometry.Segments (polyline)

theorem mem_famA (m : ℕ) (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famA m T k ↔ ∃ i : ℕ, i < k ∧ ∃ t ∈ T, c = addCell (aAnchor m i) t
  | 0 => by simp [famA]
  | k + 1 => by
      rw [famA, List.mem_append, mem_famA m T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem mem_famB (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famB T k ↔ ∃ g : ℕ, g < k ∧ ∃ t ∈ T, c = addCell (bAnchor g) t
  | 0 => by simp [famB]
  | k + 1 => by
      rw [famB, List.mem_append, mem_famB T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem aTail_cells (m : ℕ) :
    ∀ k, (aTail m k).map Entry.cell = famA m (aPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [aTail, List.map_append, atL_cells, aTail_cells m k]; rfl

theorem bTail_cells : ∀ k, (bTail k).map Entry.cell = famB (bPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [bTail, List.map_append, atL_cells, bTail_cells k]; rfl

theorem inA_single {m : ℕ} {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (aAnchor m a))) : InA m T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inB_single {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (bAnchor a))) : InB T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inA_fam {m : ℕ} {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famA m T k) :
    InA m T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famA m T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem inB_fam {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famB T k) :
    InB T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famB T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem walk_cells (n m : ℕ) :
    (walk n m ++ [cprimeIn]).map Entry.cell = cellsWA n m ++ cellsWB m := by
  have hb : addCell (bAnchor (m : ℤ)) = addCell (aAnchor m 0) := by rw [bAnchor_eq_aAnchor]
  simp only [walk, cellsWA, cellsWB, List.map_append, atL_cells, aTail_cells, bTail_cells,
    List.map_cons, List.map_nil, hCells, aPCells, astopCells, binCells,
    bPCells, bstopCells, List.append_assoc]
  rw [hb]

theorem mem_cellsWA {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m) :
    InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m astopCells (· = 0) c := by
  simp only [cellsWA, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (inA_single h)
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr (inA_single h))

theorem inB_zero {T : List Cell} {c : Cell} (h : c ∈ T) : InB T (· = 0) c :=
  ⟨0, rfl, c, h, by simp [addCell, bAnchor]⟩

theorem mem_cellsWB {m : ℕ} {c : Cell} (h : c ∈ cellsWB m) :
    InB binCells (· = m) c ∨ InB bPCells (fun a => 0 ≤ a ∧ a < m) c ∨
      InB bstopCells (· = 0) c ∨ InB [cprimeIn.cell] (· = 0) c := by
  simp only [cellsWB, List.mem_append, List.mem_singleton] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (inB_single h)
  · exact Or.inr (Or.inl (inB_fam h))
  · exact Or.inr (Or.inr (Or.inl (inB_zero h)))
  · exact Or.inr (Or.inr (Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))))

end Tile.Construction.Return.WinnerReturnForced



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

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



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

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Source interpolation stays in the endpoint box. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q :=
  Tile.Geometry.Segments.axisSegment_inBox a b q hq

end Tile.Construction.Prefix.PathGeometry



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

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF1o.slots_eq : BF1o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF1o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2o.slots_eq : BF2o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF2o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3o.slots_eq : BF3o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF3o.data_eq).trans (Data.withTable_slots _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Probe.ScheduleIdxKeys
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.Geometry Tile.Construction.Prefix.Q6serGen

theorem pgeom_key (g : Nat) : (pgeom g).map keyPos = pgeomK g := rfl

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Prefix.GeometrySegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

/-- The source waypoints lie in the slab: at most 31 waypoints per flag triple. -/
theorem probeCorners_slab (p b w : Bool) :
    ∀ q ∈ probeCorners p b w, InProbeSlab q := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- The slab is a box, so it contains every source segment between two of its
points. -/
theorem InProbeSlab.of_axisSegment {a b q : ProbePoint}
    (ha : InProbeSlab a) (hb : InProbeSlab b) (hq : q ∈ axisSegment a b) :
    InProbeSlab q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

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

/-- Every cell of every station geometry lies in the slab. -/
theorem pgeom_slab {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 20 ∧ 0 ≤ q 2 ∧ q 2 ≤ 7 := by
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  rw [pgeom_shape_segments] at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨a, c⟩, hac, hr⟩ := List.mem_flatMap.mp hr
  have hpair := List.of_mem_zip hac
  have hslab : InProbeSlab r :=
    InProbeSlab.of_axisSegment (probeCorners_slab p b w a hpair.1)
      (probeCorners_slab p b w c (List.mem_of_mem_tail hpair.2)) hr
  exact hslab

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ResetSegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment polyline)

open Tile.Construction.Prefix.NativeReturn (Pt)

theorem ResetBox.of_axisSegment {x0 x1 y0 y1 z0 z1 : Int} {a b q : Pt}
    (ha : ResetBox x0 x1 y0 y1 z0 z1 a) (hb : ResetBox x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : ResetBox x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

theorem polyline_take_one (ps : List Pt) : (polyline ps).take 1 = ps.take 1 := by
  rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl

/-- A polyline stays in any box holding its waypoints. -/
theorem resetPolyline_box {x0 x1 y0 y1 z0 z1 : Int} {ps : List Pt}
    (h : ∀ c ∈ ps, ResetBox x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline ps, ResetBox x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  have hq' : q ∈ (polyline ps).take 1 ++ (polyline ps).drop 1 := by
    rw [List.take_append_drop]; exact hq
  rw [polyline_take_one, polyline_drop_one_eq_pairSegments] at hq'
  rcases List.mem_append.mp hq' with hq | hq
  · exact h q (List.mem_of_mem_take hq)
  · obtain ⟨⟨a, b⟩, hab, hq⟩ := List.mem_flatMap.mp hq
    have hp := List.of_mem_zip hab
    exact ResetBox.of_axisSegment (h a hp.1) (h b (List.mem_of_mem_tail hp.2)) hq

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

theorem tail_points_box : ∀ q ∈ Tile.Construction.Prefix.Stitch.points .tail,
    ResetBox 0 1 2 8 0 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points, Tile.Construction.Prefix.Stitch.tailCorners]
      at hq
  exact resetPolyline_box (by decide) q (List.mem_of_mem_dropLast hq)

theorem lowerFirst_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerFirst, ResetBox (-1) 1 8 19 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerFirstCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem lowerMiddle_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerMiddle, ResetBox (-1) 1 8 19 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerMiddleCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem west_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .west, ResetBox (-31) (-2) 8 8 5 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points] at hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem head_points_box :
    ∀ q ∈ Tile.Construction.Prefix.ProbeResetLN.points .head, ResetBox (-2) 2 8 25 (-1) 11 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.ProbeResetLN.points,
      Tile.Construction.Prefix.Stitch.headCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem resetTail_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetTail p) :
    31 ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1 ∧ e.2.1 ≤ 8 ∧ 0 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 5 := by
  have hk : resetEntryPt e ∈ (resetTail p).map resetEntryPt := List.mem_map_of_mem he
  rw [resetTail_points, List.mem_append] at hk
  rcases hk with hk | hk
  · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hk
    have hb := (tail_points_box q hq).resetShift 31
    rw [hqe] at hb
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  · have hfork : resetEntryPt e = (31, 8, 5) := List.mem_singleton.mp hk
    have h1 : e.1 = 31 := congrArg Prod.fst hfork
    have h2 : e.2.1 = 8 := congrArg (fun r : Pt => r.2.1) hfork
    have h3 : e.2.2.1 = 5 := congrArg (fun r : Pt => r.2.2) hfork
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem resetLower_cells {p : Parity} {s : Bool} {e : Int × Int × Int × Nat}
    (he : e ∈ (if s then resetLowerFirst p else resetLowerMid p)) :
    30 ≤ e.1 ∧ e.1 ≤ 32 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 9 := by
  cases s
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      entry_box_of_points (resetLowerMid_points p) lowerMiddle_points_box he
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      entry_box_of_points (resetLowerFirst_points p) lowerFirst_points_box he
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩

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

theorem resetHead_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetHead p) :
    -3 ≤ e.1 ∧ e.1 ≤ 1 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := entry_box_of_points (resetHead_points p) head_points_box he
  dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

end Tile.Construction.Prefix.Q6serGen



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

/-- **A polyline lies in every region that contains its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) : ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q :=
  polyline_closed _ (fun a b q ha hb hq => by
    unfold InReg at ha hb ⊢
    unfold InBox at hq
    omega) xs h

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

-- source: Tile.Construction.Return.TemplateTurns
section

set_option autoImplicit false

namespace Tile.Construction.Return.TemplateTurns

open Tile.Construction.Return.Generated (Entry Entry.cell startT ainFork acontT astopT binFork bcontT bstopT)

open Tile.Geometry.Segments (Pt polyline)

/-- **The seven winner-return pieces are the polylines through their turning points.** -/
theorem pieces_poly :
    startT.map Entry.cell = polyline startTurns ∧
    ainFork.map Entry.cell = polyline ainForkTurns ∧
    acontT.map Entry.cell = polyline acontTurns ∧
    astopT.map Entry.cell = polyline astopTurns ∧
    binFork.map Entry.cell = polyline binForkTurns ∧
    bcontT.map Entry.cell = polyline bcontTurns ∧
    bstopT.map Entry.cell = polyline bstopTurns := by
  decide +kernel

theorem startT_poly : startT.map Entry.cell = polyline startTurns := pieces_poly.1

theorem ainFork_poly : ainFork.map Entry.cell = polyline ainForkTurns := pieces_poly.2.1

theorem acontT_poly : acontT.map Entry.cell = polyline acontTurns := pieces_poly.2.2.1

theorem astopT_poly : astopT.map Entry.cell = polyline astopTurns := pieces_poly.2.2.2.1

theorem binFork_poly : binFork.map Entry.cell = polyline binForkTurns := pieces_poly.2.2.2.2.1

theorem bcontT_poly : bcontT.map Entry.cell = polyline bcontTurns := pieces_poly.2.2.2.2.2.1

theorem bstopT_poly : bstopT.map Entry.cell = polyline bstopTurns := pieces_poly.2.2.2.2.2.2

end Tile.Construction.Return.TemplateTurns



end

-- source: Tile.Construction.Probe.Reset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem return_origin (p : Parity) (k : ℕ) : (returnDriver p).origin k = cellPos (col k) := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment axisSegment_inBox polyFrom)

/-- The installed station coordinates are the interpolation of their corners.
This equality preserves the installed slots, including the odd elbow. -/
theorem slotPts_polyline (odd b bp : Bool) :
    slotPts 0 odd b bp = polyline (stationCorners odd b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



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

end Tile.Construction.Probe.RowFrame



end

-- source: Tile.Construction.Select.SlotGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Select.SlotGeometry

open Tile.Geometry Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.Level (toPt slotPts)

open Tile.Construction.Passes.Cbp.Level.Boxes (stationCorners readerCorners storeCorners guideCorners slotPts_polyline)

open Tile.Construction.Passes.Cbp.Elbow (elbowSlots storeMatch saKind elbowKind sbKind)

open Tile.Geometry.Segments (polyline pieceBoxes InReg covers_polyline PointOff)

/-- **The even station slots are the polyline through the even station corners.** -/
theorem even_points (b bp : Bool) :
    (BF.data.slots b bp).map (fun s => toPt s.1) = polyline (stationCorners false b bp) :=
  slotPts_polyline false b bp

/-- **The odd station slots after the elbow are the polyline through the odd corners.** -/
theorem odd_elbow_points (b bp : Bool) :
    (elbowSlots (BF0o.data.slots b bp)).map (fun s => toPt s.1) =
      polyline (stationCorners true b bp) :=
  slotPts_polyline true b bp

theorem mem_points {l : List Slot} {cs : List Segments.Pt}
    (hl : l.map (fun s => toPt s.1) = polyline cs) {x : Slot} (hx : x ∈ l) :
    toPt x.1 ∈ polyline cs := by
  rw [← hl]
  exact List.mem_map_of_mem hx

theorem storeMatch_pos {a b c : Slot} (h : storeMatch a b c = true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 := by
  unfold storeMatch at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1.1.1, of_decide_eq_true h.1.1.1.1.1.1.2⟩

theorem elbowSlots_match {a b c : Slot} {rest : List Slot} (h : storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) =
      (a.1, saKind a.2.1, a.2.2) :: (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
        (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by
  rw [elbowSlots, if_pos h]

theorem elbowSlots_skip {a b c : Slot} {rest : List Slot} (h : ¬ storeMatch a b c = true) :
    elbowSlots (a :: b :: c :: rest) = a :: elbowSlots (b :: c :: rest) := by
  rw [elbowSlots, if_neg h]

/-- **Every raw slot takes its `x` from one elbowed slot and its `y`, `z` from another.**  The
first store triple `SA, SA2, SB` (`SA2 = SA - x`, `SB = SA - x + z`) becomes `SA, SA + z, SB`;
so `SA2 = (SB.x, SA.y, SA.z)`, and every other slot is kept. -/
theorem raw_coords : ∀ (l : List Slot) (x : Slot), x ∈ l →
    ∃ a ∈ elbowSlots l, ∃ c ∈ elbowSlots l, x.1 0 = c.1 0 ∧ x.1 1 = a.1 1 ∧ x.1 2 = a.1 2
  | [], x, hx => absurd hx List.not_mem_nil
  | [_], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | [_, _], x, hx => ⟨x, hx, x, hx, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, x, hx => by
      by_cases h : storeMatch a b c = true
      · obtain ⟨hb, hc⟩ := storeMatch_pos h
        rw [elbowSlots_match h]
        have ha' : (a.1, saKind a.2.1, a.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := List.mem_cons_self
        have hc' : (c.1, sbKind b.2.1 c.2.1, c.2.2) ∈ (a.1, saKind a.2.1, a.2.2) ::
            (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
              (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest := by simp
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, ha', _, ha', rfl, rfl, rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨_, ha', _, hc', ?_, ?_, ?_⟩
          · simp [hb, hc, pos]
          · simp [hb, pos]
          · simp [hb, pos]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, hc', _, hc', rfl, rfl, rfl⟩
        · exact ⟨x, by simp [hx], x, by simp [hx], rfl, rfl, rfl⟩
      · rw [elbowSlots_skip h]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl, rfl⟩
        · obtain ⟨a', ha', c', hc', h0, h1, h2⟩ := raw_coords (b :: c :: rest) x hx
          exact ⟨a', List.mem_cons_of_mem _ ha', c', List.mem_cons_of_mem _ hc', h0, h1, h2⟩

/-- **Every elbowed slot has the `y` of a raw slot** (the elbow cell `SA + z` that of `SA`). -/
theorem elbow_y : ∀ (l : List Slot) (p : Slot), p ∈ elbowSlots l → ∃ q ∈ l, q.1 1 = p.1 1
  | [], p, hp => absurd hp List.not_mem_nil
  | [_], p, hp => ⟨p, hp, rfl⟩
  | [_, _], p, hp => ⟨p, hp, rfl⟩
  | a :: b :: c :: rest, p, hp => by
      by_cases h : storeMatch a b c = true
      · rw [elbowSlots_match h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨a, List.mem_cons_self, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨a, List.mem_cons_self, ?_⟩
          simp [Pi.add_apply, pos]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨c, by simp, rfl⟩
        · exact ⟨p, by simp [hp], rfl⟩
      · rw [elbowSlots_skip h] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, hy⟩ := elbow_y (b :: c :: rest) p hp
          exact ⟨q, List.mem_cons_of_mem _ hq, hy⟩

/-- The even station corners lie in `[-1, 31] × [-1, 19] × [0, 7]`. -/
theorem even_corners (b bp : Bool) :
    ∀ c ∈ stationCorners false b bp, InReg (-1) 31 (-1) 19 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- The odd station corners lie in `[-1, 31] × [-1, 20] × [0, 7]`. -/
theorem odd_corners (b bp : Bool) :
    ∀ c ∈ stationCorners true b bp, InReg (-1) 31 (-1) 20 0 7 c := by
  cases b <;> cases bp <;> simp [stationCorners, readerCorners, storeCorners, guideCorners, InReg]

/-- **Every even slot lies in `[-1, 31] × [-1, 19] × [0, 7]`.** -/
theorem even_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 19 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 :=
  SegmentCorners.polyline_inReg (even_corners b bp) _ (mem_points (even_points b bp) hx)

/-- **Every raw odd slot lies in `[-1, 31] × [-1, 20] × [0, 7]`.** -/
theorem odd_slot_box (b bp : Bool) (x : Slot) (hx : x ∈ BF0o.data.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  obtain ⟨a, ha, c, hc, h0, h1, h2⟩ := raw_coords _ x hx
  have hA := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) ha)
  have hC := SegmentCorners.polyline_inReg (odd_corners b bp) _
    (mem_points (odd_elbow_points b bp) hc)
  simp only [InReg, toPt] at hA hC
  omega

theorem even_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners false false bp) := by
  cases bp <;> decide +kernel

theorem odd_ym1_point (bp : Bool) :
    ((0 : ℤ), (-1 : ℤ), (0 : ℤ)) ∈ polyline (stationCorners true false bp) := by
  cases bp <;> decide +kernel

/-- **An even shape reading `0` has a slot at `y = -1`.** -/
theorem even_ym1 (bp : Bool) : ∃ x ∈ BF.data.slots false bp, x.1 1 = -1 := by
  have h := even_ym1_point bp
  rw [← even_points] at h
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
  refine ⟨x, hx, ?_⟩
  have := congrArg (fun q : Segments.Pt => q.2.1) hxe
  simpa [toPt] using this

/-- **A raw odd shape reading `0` has a slot at `y = -1`.** -/
theorem odd_ym1 (bp : Bool) : ∃ x ∈ BF0o.data.slots false bp, x.1 1 = -1 := by
  have h := odd_ym1_point bp
  rw [← odd_elbow_points] at h
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hy⟩ := elbow_y _ p hp
  refine ⟨q, hq, ?_⟩
  have := congrArg (fun r : Segments.Pt => r.2.1) hpe
  simp only [toPt] at this
  omega

end Tile.Construction.Select.SlotGeometry



end

-- source: Tile.Construction.Chain.LiftOutBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.LiftOutBox

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Choice

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Model.Scale (Pt)

/-- The two shape checks read only the shapes. -/
theorem slotsB_congr {D E : Data} (h : D.slots = E.slots) :
    (slotsBoxB D && slotsYm1B D) = (slotsBoxB E && slotsYm1B E) := by
  unfold slotsBoxB slotsYm1B
  rw [h]

/-- The slot box check from a bound on every slot. -/
theorem slotsBoxB_of {D : Data}
    (h : ∀ b bp : Bool, ∀ x ∈ D.slots b bp,
      -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7) :
    slotsBoxB D = true := by
  unfold slotsBoxB
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  intro b _ bp _ x hx
  exact h b bp x hx

/-- The `y = -1` check from a slot at `y = -1` in each shape reading `0`. -/
theorem slotsYm1B_of {D : Data} (h : ∀ bp : Bool, ∃ x ∈ D.slots false bp, x.1 1 = -1) :
    slotsYm1B D = true := by
  unfold slotsYm1B
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  intro bp _
  exact h bp

/-- The tables of sides `1`, `2`, `3` have the shapes of the side-`0` table of their parity
(`Tile.Construction.Family.SelectStock`), so the check is made on `BF` and `BF0o` only, whose slot
positions are read off the station corners (`Tile.Construction.Select.SlotGeometry`). -/
theorem bfData_slots : bfData.all (fun D => slotsBoxB D && slotsYm1B D) = true := by
  have he :
      (slotsBoxB Tile.Construction.Select.Select.BF.data &&
          slotsYm1B Tile.Construction.Select.Select.BF.data) = true := by
    rw [Bool.and_eq_true]
    refine ⟨slotsBoxB_of fun b bp x hx => ?_, slotsYm1B_of
        Tile.Construction.Select.SlotGeometry.even_ym1⟩
    have := Tile.Construction.Select.SlotGeometry.even_slot_box b bp x hx
    omega
  have ho :
      (slotsBoxB Tile.Construction.Select.Select.BF0o.data &&
          slotsYm1B Tile.Construction.Select.Select.BF0o.data) = true := by
    rw [Bool.and_eq_true]
    exact ⟨slotsBoxB_of Tile.Construction.Select.SlotGeometry.odd_slot_box,
      slotsYm1B_of Tile.Construction.Select.SlotGeometry.odd_ym1⟩
  rw [List.all_eq_true]
  intro D hD
  simp only [bfData, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact he
  · exact ho
  · exact (slotsB_congr BF1e.slots_eq).trans he
  · exact (slotsB_congr BF1o.slots_eq).trans ho
  · exact (slotsB_congr BF2e.slots_eq).trans he
  · exact (slotsB_congr BF2o.slots_eq).trans ho
  · exact (slotsB_congr BF3e.slots_eq).trans he
  · exact (slotsB_congr BF3o.slots_eq).trans ho

theorem slotsBox_mem {D : Data} (hD : slotsBoxB D = true) (b bp : Bool) {x : Slot}
    (hx : x ∈ D.slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  simp only [slotsBoxB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hD
  cases b <;> cases bp
  · exact (by have := hD.1.1 x hx; tauto)
  · exact (by have := hD.1.2 x hx; tauto)
  · exact (by have := hD.2.1 x hx; tauto)
  · exact (by have := hD.2.2 x hx; tauto)

end Tile.Construction.Chain.LiftOutBox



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

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.RowsRegionalComplete

open Tile.Construction.Probe.RowLedger (resetScheduleAt)

theorem placementKey_of_move (S : System 3 Label) (m : PhysicalMove 3 Label) :
    placementKey S (Move.toPlacement S m) = moveKey m := rfl

theorem keyPos_cellPos (u : Key) : keyPos (cellPos u) = u := by
  rcases u with ⟨x, y, z⟩
  rfl

theorem keyPos_translate (v p : Position 3) :
    keyPos (Position.translate v p) = addKey (keyPos v) (keyPos p) := by
  rfl

theorem decode_entry (e : Entry) : moveKey (dec e) = decodeIdx (entryIdx e) := by
  simp [moveKey, dec, Tile.Checker.TreeStock.Stock.decode, ent, entryIdx, decodeIdx,
    Tile.Construction.Prefix.PrefixReader.tileOf, keyPos_cellPos]

theorem entryList_bridge (es : List Entry) :
    (mv es).map moveKey = (es.map entryIdx).map decodeIdx := by
  simp [mv, List.map_map, decode_entry]

theorem stockList_bridge (es : List (Position 3 × ℕ)) :
    (es.map (stock.decode (N := labelCount))).map moveKey =
      (es.map (fun e => (keyPos e.1, e.2))).map decodeIdx := by
  simp [List.map_map, moveKey, Tile.Checker.TreeStock.Stock.decode, decodeIdx,
    Tile.Construction.Prefix.PrefixReader.tileOf]

theorem zip_key (xs : List (Position 3)) (ys : List ℕ) :
    (xs.zip ys).map (fun e => (keyPos e.1, e.2)) =
      (xs.map keyPos).zip ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [ih]

theorem probeTemplate_bridge (p : Parity) (s : PState) (b : Bool) :
    ((probeDriver p).template s b).map moveKey =
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)).map decodeIdx := by
  rw [show (probeDriver p).template s b =
      (ptemplate p s b).map (stock.decode (N := labelCount)) from rfl]
  rw [stockList_bridge]
  simp only [ptemplate, zip_key, pgeom_key]

theorem rowOffsetKey_eq (C M : ℕ) (ds : List Bool) (k : ℕ) :
    keyPos (rowOffset C M ds k) = rowOffsetKey C M ds k := by
  rfl

/-- Coordinate translation commutes with decoding an index-level list. -/
theorem translated_moves (v : Position 3) (es : List (PhysicalMove 3 Label))
    (is : List IdxEntry)
    (h : es.map moveKey = is.map decodeIdx) :
    (es.map (translateMove v)).map moveKey =
      (shiftEntries (keyPos v) is).map decodeIdx := by
  simp only [List.map_map]
  have h' := congrArg
    (List.map (fun e : Key × PhysicalTile 3 Label =>
      (addKey (keyPos v) e.1, e.2))) h
  simpa [List.map_map, Function.comp_def, moveKey, shiftEntries, decodeIdx,
    translateMove, keyPos_translate] using h'

theorem offsetTemplate_bridge (D : Tile.Construction.Passes.Driver.Driver 3 Label)
    (v : Position 3) (template : D.State → Bool → List IdxEntry)
    (h : ∀ s b, (D.template s b).map moveKey = (template s b).map decodeIdx)
    (s : D.State) (b : Bool) :
    ((D.offset v).template s b).map moveKey =
      (shiftEntries (keyPos v) (template s b)).map decodeIdx := by
  change ((D.template s b).map (translateMove v)).map moveKey = _
  exact translated_moves v (D.template s b) (template s b) (h s b)

/-- Generic station and whole-word bridge for any raw-index template. -/
theorem passKeys_bridge (S : System 3 Label) (D : Tile.Construction.Passes.Driver.Driver 3 Label)
    (step : D.State → Bool → D.State)
    (template : D.State → Bool → List IdxEntry) (origin : ℕ → Key)
    (hstep : ∀ s b, D.step s b = step s b)
    (htemplate : ∀ s b, (D.template s b).map moveKey =
      (template s b).map decodeIdx)
    (horigin : ∀ k, keyPos (D.origin k) = origin k)
    (s : D.State) (word : List Bool) :
    (D.passSchedule S s word).map (placementKey S) =
      (passKeys step template origin s word).map decodeIdx := by
  have station (s : D.State) (b : Bool) (k : ℕ) :
      (D.stationSchedule S s b k).map (placementKey S) =
        (shiftEntries (origin k) (template s b)).map decodeIdx := by
    simpa only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
        Tile.Construction.Passes.Driver.Driver.placed,
      List.map_map, Function.comp_def, placementKey_of_move, horigin k] using
      (translated_moves (D.origin k) (D.template s b) (template s b)
        (htemplate s b))
  induction word generalizing s with
  | nil => rfl
  | cons b rest ih =>
      simp only [Tile.Construction.Passes.Driver.Driver.passSchedule_cons, passKeys,
          List.map_append]
      rw [station s b rest.length, hstep s b, ih (step s b)]

theorem probePass_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) (word : List Bool) :
    ((rowDriver C M ds k).passSchedule S pInitial word).map (placementKey S) =
      (probePassIdx (rowParity k) (rowOffsetKey C M ds k) pInitial word).map decodeIdx := by
  let p := rowParity k
  let v := rowOffset C M ds k
  change (((probeDriver p).offset v).passSchedule S pInitial word).map
      (placementKey S) = _
  apply passKeys_bridge S ((probeDriver p).offset v)
    (fun s b => (pdelta s b).2)
    (fun s b => shiftEntries (rowOffsetKey C M ds k)
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
    (fun j => (-32 * (j : ℤ), 0, 0))
  · intro s b
    rfl
  · intro s b
    simpa only [← rowOffsetKey_eq C M ds k] using
      (offsetTemplate_bridge (probeDriver p) v
        (fun s b => (pgeomK (pgeoOf p s b)).zip (pidx p s b))
        (probeTemplate_bridge p) s b)
  · intro j
    rw [Tile.Construction.Passes.Driver.Driver.offset_origin]
    simp [keyPos, Tile.Construction.Passes.Driver.Driver.origin_apply, probeDriver, pos]
    ring

theorem resetColumns_bridge (S : System 3 Label) (p : Parity) (n : ℕ)
    (word : List Bool) :
    ((resetDriver p n).passSchedule S true word).map (placementKey S) =
      (resetColumnsIdx p n true word).map decodeIdx := by
  apply passKeys_bridge S (resetDriver p n)
    (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ))) ((colT p s).map entryIdx))
    (fun j => col j)
  · intro s b
    rfl
  · intro s b
    change (((returnDriver p).offset (cellPos (col (-(n : ℤ))))).template s b).map
      moveKey = _
    simpa only [keyPos_cellPos] using
      (offsetTemplate_bridge (returnDriver p) (cellPos (col (-(n : ℤ))))
        (fun s _ => (colT p s).map entryIdx)
        (by intro t bit; change (mv (colT p t)).map moveKey = _;
            exact entryList_bridge (colT p t)) s b)
  · intro j
    rw [resetDriver, Tile.Construction.Passes.Driver.Driver.offset_origin, return_origin]
    exact keyPos_cellPos (col j)

theorem reset_bridge (S : System 3 Label) (p : Parity) (n : ℕ) :
    (resetSchedule S p n).map (placementKey S) =
      (resetIdx p n).map decodeIdx := by
  have htail : ((tailMoves p).map (Move.toPlacement S)).map (placementKey S) =
      ((resetTail p).map entryIdx).map decodeIdx := by
    simpa only [tailMoves, List.map_map, Function.comp_def,
      placementKey_of_move] using entryList_bridge (resetTail p)
  have hhead : ((headMoves p n).map (Move.toPlacement S)).map (placementKey S) =
      (shiftEntries (col (-(n : ℤ))) ((resetHead p).map entryIdx)).map decodeIdx := by
    have h := entryList_bridge (atL (col (-(n : ℤ))) (resetHead p))
    simpa only [headMoves, List.map_map, Function.comp_def,
      placementKey_of_move, atL, entryIdx, atE, Entry.cell,
      shiftEntries, addKey] using h
  simp only [resetSchedule, resetIdx, List.map_append]
  rw [htail, resetColumns_bridge S p n (resetWord n), hhead]
  rfl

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

theorem chain_bridge (S : System 3 Label) (C M : ℕ) :
    ((walkMoves C M).map (Move.toPlacement S)).map (placementKey S) =
      (chainIdx C M).map decodeIdx := by
  change ((route ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
    (mtail C ++ (qtail 2 C ++ wtail C M)))).map (Move.toPlacement S)).map
    (placementKey S) = _
  simpa only [List.map_map, Function.comp_def, placementKey_of_move, chainIdx] using
    chainRoute_bridge ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)))

theorem translated_placements (S : System 3 Label) (v : Position 3)
    (es : List S.Placement) (is : List IdxEntry)
    (h : es.map (placementKey S) = is.map decodeIdx) :
    (es.map fun pl => (⟨Position.translate v pl.position, pl.tile⟩ : S.Placement)).map
      (placementKey S) =
      (shiftEntries (keyPos v) is).map decodeIdx := by
  have h' := congrArg
    (List.map (fun e : Key × PhysicalTile 3 Label =>
      (addKey (keyPos v) e.1, e.2))) h
  simpa [List.map_map, Function.comp_def, placementKey, shiftEntries, decodeIdx,
    keyPos_translate] using h'

theorem resetAt_bridge (S : System 3 Label) (v : Position 3)
    (p : Parity) (n : ℕ) :
    (resetScheduleAt S v p n).map (placementKey S) =
      (shiftEntries (keyPos v) (resetIdx p n)).map decodeIdx := by
  exact translated_placements S v (resetSchedule S p n) (resetIdx p n)
    (reset_bridge S p n)

theorem round_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) :
    (roundSchedule S C M ds k).map (placementKey S) =
      (roundIdx C M ds k).map decodeIdx := by
  simp only [roundSchedule, roundIdx, List.map_append]
  rw [probePass_bridge S C M ds k]
  rw [resetAt_bridge S (rowOffset C M ds k) (rowParity k) (probeTail ds k).length]
  rw [rowOffsetKey_eq C M ds k]

theorem entrySchedule_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) :
    (entrySchedule S C M ds k).map (placementKey S) =
      (entryScheduleIdx C M ds k).map decodeIdx := by
  induction k with
  | zero => exact chain_bridge S C M
  | succ k ih =>
      simp only [entrySchedule, entryScheduleIdx, List.map_append]
      rw [ih, round_bridge S C M ds k]

/-- The index schedule decodes to precisely the original canonical placement
sequence for every parameter tuple and every system over the pinned labels. -/
theorem completeSchedule_eq_idx (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) :
    (completeSchedule S C M ds).map
        (fun pl => (keyPos pl.position, pl.tile)) =
      (completeScheduleIdx C M ds).map
        (fun e => (e.1, Tile.Construction.Prefix.PrefixReader.tileOf e.2)) := by
  change (completeSchedule S C M ds).map (placementKey S) =
    (completeScheduleIdx C M ds).map decodeIdx
  simp only [completeSchedule, completeScheduleIdx, List.map_append]
  rw [entrySchedule_bridge S C M ds (val ds),
    probePass_bridge S C M ds (val ds)]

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

/-- The first component of a zipped pair comes from the first list. -/
theorem fst_mem_zip {α β : Type*} : ∀ (xs : List α) (ys : List β) (t : α × β),
    t ∈ xs.zip ys → t.1 ∈ xs
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, t, h => by
      rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (fst_mem_zip xs ys t h)

/-- `chainRouteIdx` distributes over list append: it is a `flatMap`. -/
theorem chainRouteIdx_append : ∀ (L1 L2 : List (CKind × ℤ)),
    chainRouteIdx (L1 ++ L2) = chainRouteIdx L1 ++ chainRouteIdx L2
  | [], L2 => by simp [chainRouteIdx]
  | part :: L1, L2 => by
      simp only [List.cons_append, chainRouteIdx, chainRouteIdx_append L1 L2,
        List.append_assoc]

/-- Every entry of a `passKeys` schedule comes from some station index `j`
below the word length and some (unspecified) automaton state and bit, via
the station's own template, shifted by `origin j`. The automaton state and
bit are existentially discharged because every bound used below holds
uniformly over the whole state/bit family. -/
theorem mem_passKeys {State : Type} (step : State → Bool → State)
    (template : State → Bool → List IdxEntry) (origin : ℕ → Key) :
    ∀ (s : State) (word : List Bool) (e : IdxEntry),
      e ∈ passKeys step template origin s word →
      ∃ j, j < word.length ∧ ∃ s' b, ∃ t ∈ template s' b, e = (addKey (origin j) t.1, t.2)
  | _, [], _, h => by simp [passKeys] at h
  | s, b :: rest, e, h => by
      simp only [passKeys, List.mem_append] at h
      rcases h with h | h
      · simp only [shiftEntries, List.mem_map] at h
        obtain ⟨t, ht, rfl⟩ := h
        exact ⟨rest.length, by simp only [List.length_cons]; omega, s, b, t, ht, rfl⟩
      · obtain ⟨j, hj, s', b', t, ht, he⟩ := mem_passKeys step template origin (step s b) rest e h
        exact ⟨j, by simp only [List.length_cons]; omega, s', b', t, ht, he⟩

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

theorem resetTail_bound (p : Parity) :
    (resetTail p).all (fun e => decide ((31:ℤ) ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, h3, -, -, -⟩ := resetTail_cells he
    exact decide_eq_true ⟨h1, h2, by omega⟩

/-- The column piece (lower path, west chain, middle fork) lies in the box of its source
paths (`Tile.Construction.Prefix.ResetSegments`). -/
theorem colT_cells {p : Parity} {s : Bool} {e : Entry} (he : e ∈ colT p s) :
    -1 ≤ e.1 ∧ e.1 ≤ 32 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 9 := by
  simp only [colT, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetLower_cells he
    exact ⟨by omega, h2, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetWest_cells he
    exact ⟨by omega, by omega, h3, by omega, by omega, by omega⟩
  · obtain ⟨h1, h2, h3⟩ := resetMfork_cells he
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem colT_bound (p : Parity) (s : Bool) :
    (colT p s).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, h3, -, -, -⟩ := colT_cells he
    exact decide_eq_true ⟨h1, h2, by omega⟩

theorem resetHead_bound (p : Parity) :
    (resetHead p).all (fun e => decide ((-3:ℤ) ≤ e.1 ∧ e.1 ≤ 1 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, h3, -, -, -⟩ := resetHead_cells he
    exact decide_eq_true ⟨h1, h2, by omega⟩

/-- Every probe-station key lies in the station slab of its source waypoints
(`Q6serGen.pgeom_slab`): local `x ∈ [-1, 31]`, `y ∈ [-1, 20]`, `z ∈ [0, 7]`. -/
theorem pgeomK_slab {g : Nat} {e} (he : e ∈ pgeomK g) :
    -1 ≤ e.1 ∧ e.1 ≤ 31 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 20 ∧ 0 ≤ e.2.2 ∧ e.2.2 ≤ 7 := by
  unfold pgeomK at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact Tile.Construction.Prefix.Q6serGen.pgeom_slab hq

/-- Every probe-station geometry has local `x ∈ [-1, 31]` and local `z ≤ 7`. -/
theorem pgeomK_bound (g : Nat) :
    (pgeomK g).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 31 ∧ e.2.2 ≤ 7)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, -, -, -, h6⟩ := pgeomK_slab he
    exact decide_eq_true ⟨h1, h2, h6⟩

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

/-- Every entry of a probe pass has `z ≤ v.2.2 + 7` and `x` within the
row's own window below and `31` above the pass frame `v`. -/
theorem probePassIdx_bound (p : Parity) (v : Key) (s0 : PState) (word : List Bool)
    (e : IdxEntry) (he : e ∈ probePassIdx p v s0 word) :
    e.1.2.2 ≤ v.2.2 + 7 ∧ v.1 - 32 * (word.length : ℤ) + 31 ≤ e.1.1 ∧ e.1.1 ≤ v.1 + 31 := by
  have he' : e ∈ passKeys (fun s b => (pdelta s b).2)
      (fun s b => shiftEntries v ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
      (fun k => ((-32 * (k:ℤ), 0, 0) : Key)) s0 word := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ := mem_passKeys _ _ _ s0 word e he'
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hg := fst_mem_zip _ _ u hu
  have hb := List.all_eq_true.mp (pgeomK_bound (pgeoOf p s' b')) u.1 hg
  simp only [decide_eq_true_eq] at hb
  obtain ⟨hxlo, hxhi, hz⟩ := hb
  simp only [addKey]
  refine ⟨by omega, by omega, by omega⟩

/-- The column pieces `resetColumnsIdx p n true (List.replicate (n+1) false)`
have local `y ≥ 2` and absolute `x ∈ [-32*n-1, 32]`. -/
theorem resetColumnsIdx_bound (p : Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetColumnsIdx p n true (List.replicate (n + 1) false)) :
    2 ≤ e.1.2.1 ∧ -32 * (n:ℤ) - 1 ≤ e.1.1 ∧ e.1.1 ≤ 32 := by
  have he' : e ∈ passKeys (fun _ _ => false)
      (fun s _ => shiftEntries (col (-(n:ℤ))) ((colT p s).map entryIdx))
      (fun k => col k) true (List.replicate (n + 1) false) := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ true (List.replicate (n + 1) false) e he'
  simp only [List.length_replicate] at hj
  simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at ht
  obtain ⟨w, hw, rfl⟩ := ht
  have hb := List.all_eq_true.mp (colT_bound p s') w hw
  simp only [decide_eq_true_eq] at hb
  obtain ⟨hxlo, hxhi, hy⟩ := hb
  simp only [addKey, col, entryIdx, Entry.cell]
  refine ⟨by omega, by omega, by omega⟩

/-- **The whole row-to-row reset's bounding box**, for any parity and any
station count `n`: local `y ≥ 2` and absolute `x ∈ [-32*n-3, 32]`. -/
theorem resetIdx_bound (p : Parity) (n : ℕ) (e : IdxEntry) (he : e ∈ resetIdx p n) :
    2 ≤ e.1.2.1 ∧ -32 * (n:ℤ) - 3 ≤ e.1.1 ∧ e.1.1 ≤ 32 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨w, hw, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_bound p) w hw
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hxlo, hxhi, hy⟩ := hb
    simp only [entryIdx, Entry.cell]
    exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨hy, hxlo, hxhi⟩ := resetColumnsIdx_bound p n e hCols
    exact ⟨hy, by omega, by omega⟩
  · simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at hHead
    obtain ⟨w, hw, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_bound p) w hw
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hxlo, hxhi, hy⟩ := hb
    simp only [addKey, col, entryIdx, Entry.cell]
    exact ⟨by omega, by omega, by omega⟩

/-- Under the machine/word-length coupling, every row's frame origin sits at
absolute column `C + 1`, regardless of the row index `k`. -/
theorem rowOffsetKey_x (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) :
    (rowOffsetKey C M ds k).1 = 32 * ((C:ℤ) + 1) := by
  have h := tail_length_of_coupling M ds hlen k
  have h' : ((probeTail ds k).length : ℤ) = (M:ℤ) + 1 := by exact_mod_cast h
  simp only [rowOffsetKey]
  rw [h']
  ring

/-- **One probe row's bounding box**, under the coupling `hlen`: absolute
`z ≤ -7` (uniformly, no disjunction needed) and `x ∈ [32*(C-M)-1,
32*(C+1)+31]`. -/
theorem probeRow_bound (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (e : IdxEntry)
    (he : e ∈ probePassIdx (rowParity k) (rowOffsetKey C M ds k) pInitial
      (probeWord (rowWord ds k))) :
    e.1.2.2 ≤ (-7:ℤ) ∧ 32 * ((C:ℤ) - M) - 1 ≤ e.1.1 ∧ e.1.1 ≤ 32 * ((C:ℤ) + 1) + 31 := by
  have hwlen := row_length_of_coupling M ds hlen k
  have hb := probePassIdx_bound (rowParity k) (rowOffsetKey C M ds k) pInitial
    (probeWord (rowWord ds k)) e he
  rw [hwlen] at hb
  have hx := rowOffsetKey_x C M ds hlen k
  have hz : (rowOffsetKey C M ds k).2.2 = (-14:ℤ) := by simp [rowOffsetKey]
  obtain ⟨h1, h2, h3⟩ := hb
  rw [hz] at h1
  rw [hx] at h2 h3
  push_cast at h2 h3
  exact ⟨by omega, by omega, by omega⟩

/-- **One row-generation's bounding box** (probe pass plus its trailing
reset), under `hCM` and `hlen`: same window as `schedCell_bounds` below. -/
theorem roundIdx_bound (C M : ℕ) (ds : List Bool) (hCM : M ≤ C)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (e : IdxEntry)
    (he : e ∈ roundIdx C M ds k) :
    (2 ≤ e.1.2.1 ∨ e.1.2.2 ≤ -7) ∧ (-3:ℤ) ≤ e.1.1 ∧ e.1.1 ≤ 32 * ((C:ℤ) + 2) + 1 := by
  simp only [roundIdx, List.mem_append] at he
  rcases he with hProbe | hReset
  · obtain ⟨hz, hxlo, hxhi⟩ := probeRow_bound C M ds hlen k e hProbe
    have hCM' : (M:ℤ) ≤ (C:ℤ) := by exact_mod_cast hCM
    exact ⟨Or.inr hz, by omega, by omega⟩
  · simp only [shiftEntries, List.mem_map] at hReset
    obtain ⟨u, hu, rfl⟩ := hReset
    have hn := tail_length_of_coupling M ds hlen k
    have hb := resetIdx_bound (rowParity k) (probeTail ds k).length u hu
    obtain ⟨hy, hxlo, hxhi⟩ := hb
    have hn' : ((probeTail ds k).length : ℤ) = (M:ℤ) + 1 := by exact_mod_cast hn
    have hx := rowOffsetKey_x C M ds hlen k
    have hy0 : (rowOffsetKey C M ds k).2.1 = 17 * ((k:ℤ) + 1) := by simp [rowOffsetKey]
    have hCM' : (M:ℤ) ≤ (C:ℤ) := by exact_mod_cast hCM
    have hk0 : (0:ℤ) ≤ (k:ℤ) := by exact_mod_cast Nat.zero_le k
    simp only [addKey]
    rw [hn'] at hxlo
    exact ⟨Or.inl (by omega), by omega, by omega⟩

/-- The chain plus every round up to (not including) generation `kk`. -/
theorem entryScheduleIdx_bound (C M : ℕ) (ds : List Bool) (hCM : M ≤ C)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    ∀ (kk : ℕ) (e : IdxEntry), e ∈ entryScheduleIdx C M ds kk →
      (2 ≤ e.1.2.1 ∨ e.1.2.2 ≤ -7) ∧ (-3:ℤ) ≤ e.1.1 ∧ e.1.1 ≤ 32 * ((C:ℤ) + 2) + 1
  | 0, e, he => chainIdx_bound C M hCM e he
  | kk + 1, e, he => by
      simp only [entryScheduleIdx, List.mem_append] at he
      rcases he with h | h
      · exact entryScheduleIdx_bound C M ds hCM hlen kk e h
      · exact roundIdx_bound C M ds hCM hlen kk e h

/-- **Main result (step 3).** For every `C`, `M`, `ds` with `M ≤ C` and the
machine/word-length coupling `hlen`, every `SchedCell` satisfies the local
disjunction `y ≥ 2 ∨ z ≤ -7` and the x-window `[-3, 32*(C+2)+1]`. The upper
end matches the plan; the lower end corrects it from `32*(C-M)-1` to the
tight constant `-3` (see the file docstring). -/
theorem schedCell_bounds (C M : ℕ) (ds : List Bool) (hCM : M ≤ C)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (q : Key) (hq : SchedCell C M ds q) :
    (2 ≤ q.2.1 ∨ q.2.2 ≤ -7) ∧ (-3:ℤ) ≤ q.1 ∧ q.1 ≤ 32 * ((C:ℤ) + 2) + 1 := by
  simp only [SchedCell, completeScheduleIdx, List.mem_map, List.mem_append] at hq
  obtain ⟨e, he, rfl⟩ := hq
  rcases he with h | h
  · exact entryScheduleIdx_bound C M ds hCM hlen (val ds) e h
  · obtain ⟨hz, hxlo, hxhi⟩ := probeRow_bound C M ds hlen (val ds) e h
    have hCM' : (M:ℤ) ≤ (C:ℤ) := by exact_mod_cast hCM
    exact ⟨Or.inr hz, by omega, by omega⟩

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

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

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

-- source: Tile.Construction.Intake.Lane
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Lane

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 SpatialOwner)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.Witness

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

/-- A lane cell inside the receiver cube lies in the receiver's block. -/
theorem laneCell_blockIndex (n : ℕ) (e : Edge) {q : Position 3}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) (lanePt n e.2 q)) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (laneCell n e q) =
        slice.embed (destination e) :=
  Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ h

variable {SL : Type} [DecidableEq SL]

section Cube

/-- Rotation by a side keeps a point with all coordinates in `(-H, H)` in the
cube. -/
theorem inCube_rotSide_of_bounds {H X Y Z : ℤ} (hX : -H < X ∧ X < H) (hY : -H < Y ∧ Y < H)
    (hZ : -H < Z ∧ Z < H) (s : Side) : InCube H (rotSide s (X, Y, Z)) := by
  fin_cases s <;> simp only [InCube, rotSide] <;> omega

variable {TL : Type} [DecidableEq TL] {U : System 3 SL} {n C Mw : ℕ}

end Cube

end

end Tile.Construction.Intake.Lane

namespace Tile.Construction.Intake.Lane

end Tile.Construction.Intake.Lane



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

open Tile.Construction.Intake.Lane (lanePt laneCell laneCell_blockIndex inCube_rotSide_of_bounds)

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

/-- A lane-box cell is placed inside the destination cube. -/
theorem box_inCube {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (s : Side) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (lanePt n s q) := by
  obtain ⟨hH, hhL, hL, hh⟩ := scale_facts n
  have := hb.hC; have := hb.hK; have := hb.x_lo; have := hb.x_hi; have := hb.y_lo
  have := hb.y_hi; have := hb.z_lo; have := hb.z_hi
  unfold lanePt
  apply inCube_rotSide_of_bounds <;> (try simp only [gX, gY]) <;> constructor <;> omega

/-- **`recv_home`**: a lane-box cell lies in the destination's block. -/
theorem deep_home {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (e : Edge) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (laneCell n e q) =
        slice.embed (destination e) :=
  laneCell_blockIndex n e (box_inCube hb e.2)

/-- **Depth of a deep lane cell**: at least `123` from every face. -/
theorem deep_depth {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (hy : 9 ≤ q 1)
    (s : Side) (f : Fin 4) : 123 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n) f
        (lanePt n s q) := by
  obtain ⟨hH, hhL, hL, hh⟩ := scale_facts n
  have := hb.hC; have := hb.hK; have := hb.x_lo; have := hb.x_hi
  have := hb.y_hi
  rw [hH]
  unfold lanePt
  fin_cases s <;> fin_cases f <;> simp only [depthOf, rotSide, gX, gY] <;> omega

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

theorem resetTail_box (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetTail p).all (yzBox 2) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := Tile.Construction.Prefix.Q6serGen.resetTail_cells he
    exact decide_eq_true ⟨h3, by omega, by omega, by omega⟩

theorem resetHead_box (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetHead p).all (yzBox 2) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := Tile.Construction.Prefix.Q6serGen.resetHead_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem colT_box (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : Bool) :
    (Tile.Construction.Probe.Reset.colT p s).all (yzBox 2) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := colT_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem pgeomK_box (g : ℕ) :
    (pgeomK g).all (fun q => decide (-1 ≤ q.2.1 ∧ q.2.1 ≤ 30 ∧ -20 ≤ q.2.2 ∧ q.2.2 ≤ 20)) = true :=
  List.all_eq_true.mpr fun q hq => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := pgeomK_slab hq
    exact decide_eq_true ⟨h3, by omega, by omega, by omega⟩

theorem probePassIdx_yz (p : Tile.Construction.Prefix.Q6serGen.Parity) (v : Key)
    (s0 : Tile.Construction.Prefix.Q6serGen.PState)
    (word : List Bool) (e : IdxEntry) (he : e ∈ probePassIdx p v s0 word) :
    v.2.1 - 1 ≤ e.1.2.1 ∧ e.1.2.1 ≤ v.2.1 + 30 ∧ v.2.2 - 20 ≤ e.1.2.2 ∧
      e.1.2.2 ≤ v.2.2 + 20 := by
  have he' : e ∈ passKeys (fun s b => (Tile.Construction.Prefix.Q6serGen.pdelta s b).2)
      (fun s b => shiftEntries v ((pgeomK (Tile.Construction.Prefix.Q6serGen.pgeoOf p s b)).zip
          (Tile.Construction.Prefix.Q6serGen.pidx p s b)))
      (fun k => ((-32 * (k:ℤ), 0, 0) : Key)) s0 word := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ := mem_passKeys _ _ _ s0 word e he'
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hg := fst_mem_zip _ _ u hu
  have hb := List.all_eq_true.mp (pgeomK_box (Tile.Construction.Prefix.Q6serGen.pgeoOf p s' b')) u.1
      hg
  simp only [decide_eq_true_eq] at hb
  simp only [addKey]
  omega

theorem resetIdx_yz (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetIdx p n) :
    2 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 30 ∧ -20 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 20 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨w, hw, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_box p) w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [entryIdx, Tile.Construction.Chain.Chain.Entry.cell]
    omega
  · have he' : e ∈ passKeys (fun _ _ => false)
        (fun s _ => shiftEntries (Tile.Construction.Chain.Chain.col (-(n:ℤ)))
          ((Tile.Construction.Probe.Reset.colT p s).map entryIdx))
        (fun k => Tile.Construction.Chain.Chain.col k) true (List.replicate (n + 1) false) := hCols
    obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
      mem_passKeys _ _ _ true (List.replicate (n + 1) false) e he'
    simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at ht
    obtain ⟨w, hw, rfl⟩ := ht
    have hb := List.all_eq_true.mp (colT_box p s') w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [addKey, Tile.Construction.Chain.Chain.col, entryIdx,
        Tile.Construction.Chain.Chain.Entry.cell]
    omega
  · simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at hHead
    obtain ⟨w, hw, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_box p) w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [addKey, Tile.Construction.Chain.Chain.col, entryIdx,
        Tile.Construction.Chain.Chain.Entry.cell]
    omega

theorem roundIdx_yz (C M : ℕ) (ds : List Bool) (k : ℕ) (e : IdxEntry)
    (he : e ∈ roundIdx C M ds k) :
    17 * ((k : ℤ) + 1) - 1 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * ((k : ℤ) + 1) + 30 ∧
      -34 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 6 := by
  have hy : (rowOffsetKey C M ds k).2.1 = 17 * ((k:ℤ) + 1) := by simp [rowOffsetKey]
  have hz : (rowOffsetKey C M ds k).2.2 = -14 := by simp [rowOffsetKey]
  simp only [roundIdx, List.mem_append] at he
  rcases he with h | h
  · have hb := probePassIdx_yz _ _ _ _ e h
    rw [hy, hz] at hb
    omega
  · simp only [shiftEntries, List.mem_map] at h
    obtain ⟨u, hu, rfl⟩ := h
    have hb := resetIdx_yz _ _ u hu
    simp only [addKey, hy, hz]
    omega

theorem mem_entryScheduleIdx (C M : ℕ) (ds : List Bool) :
    ∀ (kk : ℕ) (e : IdxEntry), e ∈ entryScheduleIdx C M ds kk →
      e ∈ chainIdx C M ∨ ∃ k < kk, e ∈ roundIdx C M ds k
  | 0, e, he => Or.inl he
  | kk + 1, e, he => by
      simp only [entryScheduleIdx, List.mem_append] at he
      rcases he with h | h
      · rcases mem_entryScheduleIdx C M ds kk e h with h' | ⟨k, hk, h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨k, by omega, h'⟩
      · exact Or.inr ⟨kk, by omega, h⟩

/-- **Every cell of the PROBE6 chronology** is a chain cell, or sits at a probe
row `k ≤ val ds`: `y ∈ [17(k+1)-1, 17(k+1)+30]`, `z ∈ [-34, 6]`. -/
theorem completeSchedule_cases (C M : ℕ) (ds : List Bool) (e : IdxEntry)
    (he : e ∈ completeScheduleIdx C M ds) :
    e ∈ chainIdx C M ∨ ∃ k ≤ val ds, 17 * ((k : ℤ) + 1) - 1 ≤ e.1.2.1 ∧
      e.1.2.1 ≤ 17 * ((k : ℤ) + 1) + 30 ∧ -34 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 6 := by
  simp only [completeScheduleIdx, List.mem_append] at he
  rcases he with h | h
  · rcases mem_entryScheduleIdx C M ds _ e h with h' | ⟨k, hk, h'⟩
    · exact Or.inl h'
    · exact Or.inr ⟨k, by omega, roundIdx_yz C M ds k e h'⟩
  · have hy : (rowOffsetKey C M ds (val ds)).2.1 = 17 * (((val ds : ℕ) : ℤ) + 1) := by
      simp [rowOffsetKey]
    have hz : (rowOffsetKey C M ds (val ds)).2.2 = -14 := by simp [rowOffsetKey]
    have hb := probePassIdx_yz _ _ _ _ e h
    rw [hy, hz] at hb
    exact Or.inr ⟨val ds, le_rfl, by omega⟩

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

open Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

section Ret

open Tile.Construction.Return.WinnerReturnForced

theorem boxB_mem {xl xh yl yh zl zh : ℤ} {L : List Cell} (h : boxB xl xh yl yh zl zh L = true)
    {c : Cell} (hc : c ∈ L) :
    xl ≤ c.1 ∧ c.1 ≤ xh ∧ yl ≤ c.2.1 ∧ c.2.1 ≤ yh ∧ zl ≤ c.2.2 ∧ c.2.2 ≤ zh :=
  of_decide_eq_true (List.all_eq_true.mp h c hc)

/-- A cell of a polyline lies in a box once the turning points do
(`Tile.Construction.Chain.TemplateBoxes.polyline_inReg`). -/
theorem inBox_of_poly {xl xh yl yh zl zh : ℤ} {xs : List Segments.Pt}
    (h : ∀ c ∈ xs, Segments.InReg xl xh yl yh zl zh c) {c : Cell}
    (hc : c ∈ Segments.polyline xs) :
    decide (xl ≤ c.1 ∧ c.1 ≤ xh ∧ yl ≤ c.2.1 ∧ c.2.1 ≤ yh ∧ zl ≤ c.2.2 ∧ c.2.2 ≤ zh) = true :=
  decide_eq_true (Tile.Construction.Chain.TemplateBoxes.polyline_inReg h c hc)

theorem box_h : boxB (-2) 49 8 39 1 12 hCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [hCells, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.startT_poly,
    Tile.Construction.Return.TemplateTurns.ainFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.startTurns,
          Tile.Construction.Return.TemplateTurns.ainForkTurns, Segments.InReg]) hc

theorem box_aP : boxB (-2) 31 8 8 4 12 aPCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [aPCells, aPeriod, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.acontT_poly,
    Tile.Construction.Return.TemplateTurns.ainFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.acontTurns,
          Tile.Construction.Return.TemplateTurns.ainForkTurns, Segments.InReg]) hc

theorem box_astop : boxB (-2) (-1) 3 8 6 12 astopCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [astopCells, Tile.Construction.Return.TemplateTurns.astopT_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.astopTurns, Segments.InReg])
      hc

theorem box_bin : boxB (-2) 1 2 4 (-1) 12 binCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [binCells, Tile.Construction.Return.TemplateTurns.binFork_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.binForkTurns,
      Segments.InReg]) hc

theorem box_bP : boxB (-2) 1 2 20 (-1) 12 bPCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [bPCells, bPeriod, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.bcontT_poly,
    Tile.Construction.Return.TemplateTurns.binFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.bcontTurns,
          Tile.Construction.Return.TemplateTurns.binForkTurns, Segments.InReg]) hc

theorem box_bstop : boxB (-2) 1 (-4) 5 (-1) 12 bstopCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [bstopCells, Tile.Construction.Return.TemplateTurns.bstopT_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.bstopTurns, Segments.InReg])
      hc

theorem box_cprime : boxB (-3) (-3) (-4) (-4) 12 12
    [Tile.Construction.Return.Generated.cprimeIn.cell] =
    true := by
  simp [boxB, Tile.Construction.Return.Generated.cprimeIn,
      Tile.Construction.Return.Generated.Entry.cell]

/-- Every RET template cell (walk and `C'` entry), with horizontal parameter
`n` and vertical parameter `m`, lies in `[-3, 32n+49] × [-4, 17m+39] × [-1, 12]`. -/
theorem retTemplate_bounds {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m ++ cellsWB m) :
    -3 ≤ c.1 ∧ c.1 ≤ 32 * (n : ℤ) + 49 ∧ -4 ≤ c.2.1 ∧ c.2.1 ≤ 17 * (m : ℤ) + 39 ∧
      -1 ≤ c.2.2 ∧ c.2.2 ≤ 12 := by
  have hm : (0 : ℤ) ≤ m := by positivity
  rcases List.mem_append.mp h with h | h
  · rcases mem_cellsWA h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_h hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
    · have := boxB_mem box_aP hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
    · have := boxB_mem box_astop hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
  · rcases mem_cellsWB h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ |
        ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_bin hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_bP hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_bstop hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_cprime hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega

end Ret

end Tile.Construction.Probe.RegionBounds



end

-- source: Tile.Construction.Return.CdNativeJ
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdNativeJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime

open Tile.Construction.Passes.Out.BtermLiftJ (Pt dv mv P GoodStep GoodRoute walk blk)

theorem head_geom : headC.Nodup ∧ (∀ c ∈ headC, -3 ≤ c.1 ∧ c.1 ≤ -1 ∧ c.2.2 ≤ 0) ∧
    konnC ∉ headC ∧ cC ∉ headC ∧ sC ∉ headC ∧ (∀ c ∈ headC, c ∉ perC) ∧
    (∀ c ∈ headC, c ∉ tailC) := by
  decide

theorem per_geom : perC.Nodup ∧ ∀ c ∈ perC, -33 ≤ c.1 ∧ c.1 ≤ -1 ∧ 3 ≤ c.2.1 ∧ c.2.2 ≤ 0 ∧
    (c.1 = -33 → c.2.2 = 0) ∧ (c.1 = -1 → c.2.2 = -1) := by
  decide

theorem tail_geom : tailC.Nodup ∧ ∀ c ∈ tailC, c.1 = -1 ∧ 1 ≤ c.2.1 ∧ c.2.1 ≤ 2 ∧ c.2.2 = 0 := by
  decide

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem persM_fst : ∀ k, (persM k).map Prod.fst = (persC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [persM, persC, List.map_append, List.map_append, persM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (k : ℕ) : (routeM k).map Prod.fst = (cellsK k).map P := by
  simp only [routeM, cellsK, tailM, List.map_append, persM_fst, List.map_map]
  rfl

theorem mem_persC {c : Pt} : ∀ {k : ℕ}, c ∈ persC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ perC, c = c0 + sh j
  | 0, h => by simp [persC] at h
  | k + 1, h => by
    rw [persC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_persC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

section Transport

variable {La L' : Type} [DecidableEq La] [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

end Transport

section Joint

variable {L' : Type} [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

theorem routeM_eq (k : ℕ) : routeM k = bodyM k ++ [toMove (sh 0) gateEntry] := by
  simp [routeM, bodyM, tailM]

theorem routeJ_append (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    routeJ f ρ k ++ [gateJ f ρ] = (routeM k).map (mapM ρ f) := by
  simp [routeJ, gateJ, routeM_eq]

theorem routeJ_cells (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst = (cellsK k).map fun c => ρ (P c) := by
  rw [routeJ_append]
  have h := congrArg (List.map ρ) (routeM_fst k)
  simp only [List.map_map, Function.comp_def] at h ⊢
  simpa [mapM] using h

end Joint

noncomputable section

section Native

open Tile.Simulation Tile.Blocks

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Passes.Choice (Entry)

open Tile.ATAM.R5Service (Macro)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem cellsK_z (k : ℕ) : ∀ c ∈ cellsK k, c.2.2 ≤ 0 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have := (head_geom.2.1 h hh).2.2
    obtain ⟨x, y, z⟩ := h
    simpa [sh] using this
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, -, -, c0, hc0, rfl⟩ := mem_persC hc
    have := (per_geom.2 c0 hc0).2.2.2.1
    obtain ⟨x, y, z⟩ := c0
    simpa [sh] using this
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have := (tail_geom.2 t ht).2.2.2
    obtain ⟨x, y, z⟩ := t
    simp [sh] at this ⊢
    omega

theorem gate_mem_cellsK (k : ℕ) : ((-1, 1, 0) : Pt) + sh 0 ∈ cellsK k := by
  refine List.mem_append_right _ (List.mem_append_right _ ?_)
  exact List.mem_map_of_mem (f := (· + sh 0)) (by decide : ((-1, 1, 0) : Pt) ∈ tailC)

/-- The entries of the native C′/D′ schedule sit at C′/D′ cells. -/
theorem cdSched_cell {f : PhysicalTile 3 Port → PhysicalTile 3 String}
    {ρ : Position 3 → Position 3} {k : ℕ} {e : Entry 3 String} (he : e ∈ cdSchedJ f ρ k) :
    ∃ c ∈ cellsK k, e.1.1 = ρ (P c) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  have : m.1 ∈ (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst :=
    List.mem_map_of_mem (List.mem_append_left _ hm)
  rw [routeJ_cells] at this
  obtain ⟨c, hc, h⟩ := List.mem_map.mp this
  exact ⟨c, hc, h.symm⟩

theorem cdFull_cell {f : PhysicalTile 3 Port → PhysicalTile 3 String}
    {ρ : Position 3 → Position 3} {k : ℕ} {e : Entry 3 String} (he : e ∈ cdFullJ f ρ k) :
    ∃ c ∈ cellsK k, e.1.1 = ρ (P c) := by
  rcases List.mem_append.mp he with he | he
  · exact cdSched_cell he
  · rw [List.mem_singleton] at he
    subst he
    exact ⟨_, gate_mem_cellsK k, rfl⟩

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn bstopT)

end Native

end

end Tile.Construction.Return.CdNativeJ



end

-- source: Tile.Construction.Return.RetResidue
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice (Entry)

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Race (Race55Source.zp)

open Tile.Construction.Native.QT (rhoPow)

section Spelling

end Spelling

section Lane

open Tile.Construction.Family.FamNativeIntake (AffineFrame laneFrame)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem rotSide_vertical (d : Side) : rotSide d ((0, 0, -14) : Tile.Construction.Model.Scale.Pt) =
    (0, 0, -14) := by
  fin_cases d <;> rfl

/-- The lane's linear part for side `s` is the tile rotation of frame `2`. -/
theorem lane_rotP (s : Side) :
    (rhoPow ((opp s : Fin 4) : ℕ)).rotatePosition = rotP 2 s := by
  funext p
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [rotP, rhoPow, Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
        QuarterTurn.rotatePosition, opp]

end Lane

section Readers

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {L : Type} [DecidableEq L] {U : System 3 L}

end Readers

end Tile.Construction.Return.RetResidue



end

-- source: Tile.Construction.Native.ZoneTable
section

open Tile.Construction.Return.CdNativeJ (cdFullJ cellsK cdOff cdFull_cell mem_persC head_geom per_geom tail_geom sh)

set_option autoImplicit false

namespace Tile.Construction.Native.ZoneTable

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.Footprint (chainLegs ChainLeg kindBox stdBox dlyBox)

open Tile.Construction.Race (Race55Source.zp Race55Source.zm)

section Centre

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Centre

open Tile.Construction.Chain.Footprint (params yF T1 T31 T32 T33 chain0 chain1 chain3)

open Tile.Construction.Chain.RetentionCommit (InStrip recv dirOf)

open Tile.Construction.Model.ServiceInstallLayout (incoming destination destination_incoming)

section Selected2

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- The C′/D′ cells of entry station `k` have `x ≤ 32k - 1`. -/
theorem cellsK_x (k : ℕ) : ∀ c ∈ cellsK k, c.1 ≤ 32 * (k : ℤ) - 1 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have := (head_geom.2.1 h hh).2.1
    obtain ⟨x, y, z⟩ := h
    simp [sh] at this ⊢
    omega
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, -, hj, c0, hc0, rfl⟩ := mem_persC hc
    have := (per_geom.2 c0 hc0).2.1
    obtain ⟨x, y, z⟩ := c0
    simp [sh] at this ⊢
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have := (tail_geom.2 t ht).1
    obtain ⟨x, y, z⟩ := t
    simp [sh] at this ⊢
    omega

end Selected2

section Carried

open Tile.Construction.Prefix.ReaderRetFrame (qFrame)

open Tile.Construction.Model.PayloadScale (r5C)

open Tile.Construction.Model.ServiceInstallLayout (opp)

variable {SL : Type} [DecidableEq SL] {U : System 3 SL}

end Carried

section TailCells

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- `apexOff` stays in `x ∈ [-18, 0]`, `y ∈ [-37, -1]`. -/
theorem apexOff_bounds (k : Fin 55) :
    -18 ≤ apexOff k 0 ∧ apexOff k 0 ≤ 0 ∧ -37 ≤ apexOff k 1 ∧ apexOff k 1 ≤ -1 := by
  obtain ⟨k, hk⟩ := k
  unfold apexOff
  by_cases h : k ≤ 18 <;> simp [h] <;> omega

end TailCells

end Tile.Construction.Native.ZoneTable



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

-- source: Tile.Construction.Intake.ProbeTailInTailNative
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProbeTailInTailNative

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Tile3)

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word (val rowWord probeWord)

open Tile.Construction.Probe.RowFrame (rowParity probeTail)

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Seed.MacroSeedWord (seedProbe)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Model.Scale (Pt rot)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

/-- One fixed chain template per constructor case, including the exit X. -/
theorem chainTmpl_yz (k : CKind) :
    (chainTmpl k).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 55 ∧
        (-64 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 64)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box k e he
    refine decide_eq_true ?_
    cases k <;>
      simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
          Tile.Construction.Chain.TemplateBoxes.chainLo,
        Tile.Construction.Chain.TemplateBoxes.chainHi, Tile.Construction.Chain.Chain.Entry.cell]
            at h <;>
      omega

theorem resetTail_yz (p : Parity) :
    (resetTail p).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 32)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := resetTail_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem colT_yz (p : Parity) (s : Bool) :
    (colT p s).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 32)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := colT_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem resetHead_yz (p : Parity) :
    (resetHead p).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 32)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := resetHead_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

/-- The eight probe geometries; all other geometry indices are empty. -/
theorem pgeomK_yz (g : ℕ) :
    (pgeomK g).all (fun q => decide
      ((-1 : ℤ) ≤ q.2.1 ∧ q.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ q.2.2 ∧ q.2.2 ≤ 32)) = true :=
  List.all_eq_true.mpr fun q hq => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := pgeomK_slab hq
    exact decide_eq_true ⟨h3, by omega, by omega, by omega⟩

/-- Column translations do not change either y or z. -/
theorem chainRouteIdx_yz :
    ∀ (parts : List (CKind × ℤ)) (e : IdxEntry),
      e ∈ chainRouteIdx parts →
      0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 55 ∧
        (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64
  | [], e, he => by simp [chainRouteIdx] at he
  | part :: parts, e, he => by
      simp only [chainRouteIdx, List.mem_append] at he
      rcases he with he | he
      · simp only [chainPieceIdx, List.mem_map] at he
        obtain ⟨t, ht, rfl⟩ := he
        have hb := List.all_eq_true.mp (chainTmpl_yz part.1) t ht
        simp only [decide_eq_true_eq] at hb
        simpa only [addKey, col, Entry.cell, zero_add] using hb
      · exact chainRouteIdx_yz parts e he

theorem chainIdx_yz (C M : ℕ) (e : IdxEntry)
    (he : e ∈ chainIdx C M) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 55 ∧
      (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64 := by
  unfold chainIdx at he
  exact chainRouteIdx_yz _ e he

/-- The arbitrary station-origin x shift is irrelevant to these bounds. -/
theorem probePassIdx_yz (p : Parity) (v : Key) (s : PState)
    (word : List Bool) (e : IdxEntry)
    (he : e ∈ probePassIdx p v s word) :
    v.2.1 - 1 ≤ e.1.2.1 ∧ e.1.2.1 ≤ v.2.1 + 38 ∧
      v.2.2 - 32 ≤ e.1.2.2 ∧ e.1.2.2 ≤ v.2.2 + 32 := by
  change e ∈ passKeys (fun s b => (pdelta s b).2)
    (fun s b => shiftEntries v
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
    (fun j => (-32 * (j : ℤ), 0, 0)) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (pgeomK_yz (pgeoOf p s' b'))
    u.1 (fst_mem_zip _ _ u hu)
  simp only [decide_eq_true_eq] at hb
  simp only [addKey]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- This works for any state and word, not just the reset's replicated word. -/
theorem resetColumnsIdx_yz (p : Parity) (n : ℕ) (s : Bool)
    (word : List Bool) (e : IdxEntry)
    (he : e ∈ resetColumnsIdx p n s word) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 38 ∧
      (-32 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 32 := by
  change e ∈ passKeys (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ)))
      ((colT p s).map entryIdx))
    (fun j => col j) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (colT_yz p s') u hu
  simp only [decide_eq_true_eq] at hb
  simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

theorem resetIdx_yz (p : Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetIdx p n) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 38 ∧
      (-32 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 32 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨u, hu, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_yz p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [entryIdx, Entry.cell] using hb
  · exact resetColumnsIdx_yz p n true (List.replicate (n + 1) false) e hCols
  · simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at hHead
    obtain ⟨u, hu, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_yz p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

/-- A row begins at y = 17*(k+1), z = -14. No length coupling is needed. -/
theorem probeRow_yz (C M : ℕ) (ds : List Bool) (k : ℕ) (e : IdxEntry)
    (he : e ∈ probePassIdx (rowParity k) (rowOffsetKey C M ds k)
      pInitial (probeWord (rowWord ds k))) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * (k : ℤ) + 55 ∧
      (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64 := by
  have hb := probePassIdx_yz (rowParity k) (rowOffsetKey C M ds k)
    pInitial (probeWord (rowWord ds k)) e he
  simp only [rowOffsetKey] at hb
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem roundIdx_yz (C M : ℕ) (ds : List Bool) (k : ℕ) (e : IdxEntry)
    (he : e ∈ roundIdx C M ds k) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * (k : ℤ) + 55 ∧
      (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64 := by
  simp only [roundIdx, List.mem_append] at he
  rcases he with hProbe | hReset
  · exact probeRow_yz C M ds k e hProbe
  · simp only [shiftEntries, List.mem_map] at hReset
    obtain ⟨u, hu, rfl⟩ := hReset
    have hb := resetIdx_yz (rowParity k) (probeTail ds k).length u hu
    simp only [addKey, rowOffsetKey]
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem entryScheduleIdx_yz (C M : ℕ) (ds : List Bool) :
    ∀ (k : ℕ) (e : IdxEntry), e ∈ entryScheduleIdx C M ds k →
      0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * (k : ℤ) + 55 ∧
        (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64
  | 0, e, he => by
      simpa only [Nat.cast_zero, mul_zero, zero_add] using chainIdx_yz C M e he
  | k + 1, e, he => by
      simp only [entryScheduleIdx, List.mem_append] at he
      rcases he with h | h
      · obtain ⟨hy0, hy1, hz0, hz1⟩ := entryScheduleIdx_yz C M ds k e h
        exact ⟨hy0, by omega, hz0, hz1⟩
      · obtain ⟨hy0, hy1, hz0, hz1⟩ := roundIdx_yz C M ds k e h
        exact ⟨hy0, by omega, hz0, hz1⟩

/-- The missing y upper bound, together with both y/z lower bounds. -/
theorem schedCell_yz (C M : ℕ) (ds : List Bool) (q : Key)
    (hq : SchedCell C M ds q) :
    0 ≤ q.2.1 ∧ q.2.1 ≤ 17 * (val ds : ℤ) + 55 ∧
      (-64 : ℤ) ≤ q.2.2 ∧ q.2.2 ≤ 64 := by
  simp only [SchedCell, completeScheduleIdx, List.mem_map, List.mem_append] at hq
  obtain ⟨e, he, rfl⟩ := hq
  rcases he with h | h
  · exact entryScheduleIdx_yz C M ds (val ds) e h
  · exact probeRow_yz C M ds (val ds) e h

/-- Transport physical-schedule membership without evaluating that schedule. -/
theorem schedCell_of_complete_mem (S : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (C M : ℕ) (ds : List Bool) {pl : S.Placement}
    (hpl : pl ∈ Tile.Construction.Probe.RowsRegionalComplete.completeSchedule S C M ds) :
    SchedCell C M ds (keyPos pl.position) := by
  have hm : (keyPos pl.position, pl.tile) ∈
      (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule S C M ds).map
        (fun p => (keyPos p.position, p.tile)) :=
    List.mem_map.mpr ⟨pl, hpl, rfl⟩
  rw [completeSchedule_eq_idx S C M ds] at hm
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
  change keyPos pl.position ∈ (completeScheduleIdx C M ds).map Prod.fst
  exact List.mem_map.mpr ⟨e, he, congrArg Prod.fst heq⟩

theorem seedProbe_coupling (n : ℕ) :
    (probeWord (rowWord (seedProbe n) 0)).length = r5M n + 2 := by
  simp only [Tile.Construction.Probe.Word.probeRow_length,
      Tile.Construction.Seed.MacroSeedWord.seedProbe,
    Tile.Construction.Model.Params.paddedBitsLE_length, Tile.Construction.Model.PayloadScale.r5M]
  omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Intake.ProbeTailInTailNative



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Native.ClaimFactsS4
section

open Tile.Construction.Return.CdNativeJ (cellsK)

open Tile.Construction.Return.CdNativeJ (cellsK cdOff headC perC tailC persC sh mem_persC head_geom per_geom tail_geom cdFullJ cdFull_cell)

set_option autoImplicit false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.ClaimFactsS4

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 Family Cursor JobMode Slot)

open Tile.Construction.Family.FamNativeSelected2

open Tile.Construction.Race (Race55Source.zp)

section Own

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming destination_incoming opp gX gY)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Chain.RegionOwned (InLaneBox)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Passes.Out.BtermLiftJ (P Pt)

open Tile.Construction.Labels.CDprime (Port)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode}

/-- The `y`/`z` extent of the fixed C′/D′ pieces (five fixed local pieces; `decide` on them as in
`Tile.Construction.Return.CdNativeJ.head_geom`). -/
theorem head_yz : ∀ c ∈ headC, -8 ≤ c.2.1 ∧ c.2.1 ≤ 77 ∧ -35 ≤ c.2.2 := by decide

theorem per_yz : ∀ c ∈ perC, c.2.1 ≤ 77 ∧ -35 ≤ c.2.2 := by decide

/-- **The C′/D′ cells of station `k`**: `x ∈ [-3, 32k-1]`, `y ∈ [-8, 77]`, `z ∈ [-35, 0]`. -/
theorem cellsK_box (k : ℕ) : ∀ c ∈ cellsK k,
    -3 ≤ c.1 ∧ c.1 ≤ 32 * (k : ℤ) - 1 ∧ -8 ≤ c.2.1 ∧ c.2.1 ≤ 77 ∧ -35 ≤ c.2.2 ∧ c.2.2 ≤ 0 := by
  intro c hc
  have hx := Tile.Construction.Native.ZoneTable.cellsK_x k c hc
  have hz0 := Tile.Construction.Return.CdNativeJ.cellsK_z k c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have h1 := (head_geom.2.1 h hh)
    have h2 := head_yz h hh
    obtain ⟨x, y, z⟩ := h
    simp [sh] at h1 h2 hx hz0 ⊢
    omega
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hjk, c0, hc0, rfl⟩ := mem_persC hc
    have h1 := per_geom.2 c0 hc0
    have h2 := per_yz c0 hc0
    obtain ⟨x, y, z⟩ := c0
    simp [sh] at h1 h2 hx hz0 ⊢
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have h1 := tail_geom.2 t ht
    obtain ⟨x, y, z⟩ := t
    simp [sh] at h1 hx hz0 ⊢
    omega

end Own

end Tile.Construction.Native.ClaimFactsS4



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Normalize the seed-state projection at an abstract system first, so
specialization never unfolds the concrete native manifest. -/
theorem seedState_raw (system : System 3 String) : system.seedState.val = system.seed := rfl

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Seed.Receiver
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Receiver

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

include hcode hseed

/-- The decoded target seed shows the seed tile at the seed origin. -/
theorem target_seed_origin :
    (code.system hcode).seed (nativeSeedInput code hseed).origin =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  rw [CanonicalTargetCode.system_seed]
  unfold CanonicalTargetCode.decodeSeed
  rw [(nativeSeedInput code hseed).seed_eq]
  simp [Tile.Construction.Seed.CodeBuilderSeedInput.Input.origin,
      Tile.Construction.Seed.CodeBuilderSeedInput.Input.tileId]

end

end Tile.Construction.Seed.Receiver



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Seed.Interior
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Interior

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The target seed block is decoded in every producible state. -/
theorem origin_decoded (st : (simulator code hcode hseed).State)
    (hst : (simulator code hcode hseed).Producible st) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        (nativeSeedInput code hseed).origin =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  have hsub := System.Produces.isSubconfiguration (simulator code hcode hseed) hst
  have hmono := Representation.represented_mono (representation code hcode hseed)
    Tile.Construction.Encoding.GridLayout.slice hsub
  apply hmono
  have hseedrep := Tile.Construction.Platform.Construction.seed_represented code hcode hseed 0 []
  change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed).seed = (code.system hcode).seed at hseedrep
  rw [Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.seedState_raw, hseedrep]
  exact Tile.Construction.Seed.Receiver.target_seed_origin code hcode hseed

/-- An undecoded block of a producible state is not the seed block. -/
theorem ne_origin_of_undecoded {st : (simulator code hcode hseed).State}
    (hst : (simulator code hcode hseed).Producible st) {y : Position 2}
    (hy : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        st.1 y = none) :
    y ≠ (nativeSeedInput code hseed).origin := by
  rintro rfl
  rw [origin_decoded st hst] at hy
  cases hy

end

end Tile.Construction.Seed.Interior



end

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

/-- A quarter turn keeps a symmetric horizontal bound and the z coordinate. -/
theorem rotate_bounds (r : QuarterTurn) (p : Position 3) (B : ℤ)
    (h0 : -B ≤ p 0 ∧ p 0 ≤ B) (h1 : -B ≤ p 1 ∧ p 1 ≤ B) :
    (-B ≤ r.rotatePosition p 0 ∧ r.rotatePosition p 0 ≤ B) ∧
      (-B ≤ r.rotatePosition p 1 ∧ r.rotatePosition p 1 ≤ B) ∧
        r.rotatePosition p 2 = p 2 := by
  cases r <;> simp [QuarterTurn.rotatePosition] <;> omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every cell of the complete numeric P5 chronology (chain, all continuing
generations and the terminal row) has coarse chain-frame bounds
(`Tile.Construction.Probe.TailScheduleBounds.schedCell_bounds`,
`Tile.Construction.Intake.ProbeTailInTailNative.schedCell_yz`). -/
theorem complete_bounds (n : ℕ) {p : Position 3}
    (hp : p ∈ (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule
        Tile.Construction.Probe.Instance.probeSystem
      (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe n)).map
        (·.position)) :
    (-100 ≤ p 0 ∧ p 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 60) ∧
      (-100 ≤ p 1 ∧ p 1 ≤ 17 * Tile.Construction.Chain.RetentionHome.hz n + 100) ∧
          (-100 ≤ p 2 ∧ p 2 ≤ 100) := by
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hp
  have hcell := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_of_complete_mem _ _ _ _ hpl
  have hb := Tile.Construction.Probe.ScheduleIdx.schedCell_bounds _ _ _
      (Tile.Construction.Model.PayloadScale.r5M_le_r5C n)
    (Tile.Construction.Intake.ProbeTailInTailNative.seedProbe_coupling n) _ hcell
  have hyz := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_yz _ _ _ _ hcell
  rw [Tile.Construction.Intake.TailRuns.val_seedProbe] at hyz
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two n
  simp only [Tile.Construction.Probe.ScheduleIdx.keyPos] at hb hyz
  unfold Tile.Construction.Chain.RetentionHome.Lz Tile.Construction.Chain.RetentionHome.hz
  push_cast [← hC]
  omega

/-- Each continuing generation lies inside every later entry schedule. -/
theorem round_sub_entry (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) :
    ∀ j k, k < j → ∀ pl ∈ Tile.Construction.Probe.TailSchedule.roundScheduleS S s C M ds k,
      pl ∈ Tile.Construction.Probe.TailSchedule.entryScheduleS S s C M ds j
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | j + 1, k, h => by
    intro pl hpl
    simp only [Tile.Construction.Probe.TailSchedule.entryScheduleS, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Or.inl (round_sub_entry S s C M ds j k h pl hpl)
    · exact Or.inr hpl

/-- A structural complete-schedule position is a coarse lane point. -/
theorem completeS_bounds (n : ℕ) (S : System 3 String) (s : Fin 4) {p : Position 3}
    (hp : p ∈ (Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe n)).map (·.position)) :
    (-100 ≤ p 0 ∧ p 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 60) ∧
      (-100 ≤ p 1 ∧ p 1 ≤ 17 * Tile.Construction.Chain.RetentionHome.hz n + 100) ∧
          (-100 ≤ p 2 ∧ p 2 ≤ 100) := by
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions S
      Tile.Construction.Probe.Instance.probeSystem] at hp
  exact complete_bounds n hp

/-- A probe row at most the terminal generation is part of the complete chronology. -/
theorem probe_mem_completeS (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) (k : ℕ)
    (hk : k < Tile.Construction.Probe.Word.val ds + 1) (pl : S.Placement)
    (hpl : pl ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS s C M ds k).passSchedule S
      Tile.Construction.Prefix.ProbeState.State.head (Tile.Construction.Probe.Word.probeWord
          (Tile.Construction.Probe.Word.rowWord ds k))) :
    pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s C M ds := by
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
  · refine List.mem_append_left _ (round_sub_entry S s C M ds _ k h pl ?_)
    unfold Tile.Construction.Probe.TailSchedule.roundScheduleS
    exact List.mem_append_left _ hpl
  · exact List.mem_append_right _ hpl

/-- A reset below the terminal generation is part of the complete chronology. -/
theorem reset_mem_completeS (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) (k : ℕ)
    (hk : k < Tile.Construction.Probe.Word.val ds) (pl : S.Placement)
    (hpl : pl ∈ Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS S
        (Tile.Construction.Probe.RowFrame.rowOffset C M ds k) s
      (Tile.Construction.Probe.RowFrame.rowParity k) (Tile.Construction.Probe.RowFrame.probeTail ds
          k).length) :
    pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s C M ds := by
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  refine List.mem_append_left _ (round_sub_entry S s C M ds _ k hk pl ?_)
  unfold Tile.Construction.Probe.TailSchedule.roundScheduleS
  exact List.mem_append_right _ hpl

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- `Tile.Construction.Return.RetResidue.retLane_claim` with the explicit race centre. -/
theorem retLane_claim_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n) (hm : (m : ℤ) = hz n)
    (b : Position 2) (s : Fin 4) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ (claimPos (M + 1) m) =
      at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14) := by
  show Tile.Construction.Intake.Lane.laneCell n (incoming b s) _ = _
  unfold Tile.Construction.Intake.Lane.laneCell Tile.Construction.Intake.Lane.lanePt
  rw [(destination_incoming b s).1]
  congr 1
  rw [← Tile.Construction.Return.RetResidue.rotSide_vertical (incoming b s).2]
  congr 1
  simp only [claimPos, retBase, Position.translate, cellPos, addCell, aAnchor, claimCell,
    claimEntry, Entry.cell, gX, gY, Pi.add_apply, Tile.Construction.Return.Generated.pos,
    Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; push_cast; linarith
  · simp only; linarith
  · simp only; norm_num

/-- `Tile.Construction.Return.RetResidue.retLane_eq_retFrame` with the explicit race centre. -/
theorem retLane_eq_retFrame_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n)
    (hm : (m : ℤ) = hz n) (b : Position 2) (s : Fin 4) (p : Position 3) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ p =
      (retFrame (at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14)) 2 s
          (M + 1) m).ρ p := by
  have hp : p = Position.translate (p - claimPos (M + 1) m) (claimPos (M + 1) m) := by
    simp [Position.translate]
  conv_lhs => rw [hp, (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).lin,
      retLane_claim_at n hC hm b s]
  show Position.translate ((Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L
      (p - claimPos (M + 1) m)) _ =
    Position.translate _ (rotP 2 s p - rotP 2 s (claimPos (M + 1) m))
  have hL : (Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L = rotP 2 s :=
      Tile.Construction.Return.RetResidue.lane_rotP s
  rw [hL]
  have hadd := rotP_add 2 s (p - claimPos (M + 1) m) (claimPos (M + 1) m)
  rw [sub_add_cancel] at hadd
  rw [hadd]
  simp only [Position.translate]
  abel

/-- Every native RET walk cell in the RET lane frame is a lane-box point
(`Tile.Construction.Probe.RegionBounds.retTemplate_bounds`; the box half of
`R5RetCdStars.ret_laneBox`). -/
theorem ret_walk_inBox (n : ℕ) (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.Scale.heightR5 n)
      (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
          (Tile.Construction.Model.PayloadScale.r5M n))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  have hc : en.cell ∈ cellsWA (Tile.Construction.Model.PayloadScale.r5M n + 1)
      (Tile.Construction.Model.Scale.heightR5 n) ++
      cellsWB (Tile.Construction.Model.Scale.heightR5 n) := by
    rw [← walk_cells]
    exact List.mem_map_of_mem (List.mem_append_left _ hen)
  have hb := Tile.Construction.Probe.RegionBounds.retTemplate_bounds hc
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  push_cast at hb
  have c0 := Tile.Construction.Return.Generated.cellPos_zero en.cell
  have c1 := Tile.Construction.Return.Generated.cellPos_one en.cell
  have c2 := Tile.Construction.Return.Generated.cellPos_two en.cell
  refine ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c0, c1, c2] <;>
    omega

theorem hC_r5 (n : ℕ) : ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 2 = Lz n := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

/-- Every C′/D′ cell (with B_GATE) in the RET lane frame is a lane-box point
(`Tile.Construction.Native.ClaimFactsS4.cellsK_box`; the box half of `R5RetCdStars.cd_laneBox`). -/
theorem cd_point_inBox (n : ℕ) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c ∈ Tile.Construction.Return.CdNativeJ.cellsK
        (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.Scale.heightR5 n)
      (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
          (Tile.Construction.Model.PayloadScale.r5M n))
        (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
            (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M
            n))
          (Tile.Construction.Passes.Out.BtermLiftJ.P c))) := by
  have hb := Tile.Construction.Native.ClaimFactsS4.cellsK_box
      (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n) c hc
  have hk : ((Tile.Construction.Model.PayloadScale.r5C n -
      Tile.Construction.Model.PayloadScale.r5M n : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M n =
      Tile.Construction.Model.PayloadScale.r5C n := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C n)
    exact_mod_cast this
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  have hh : (0 : ℤ) ≤ hz n := Tile.Construction.Model.ServiceInstallLayout.hz_nonneg n
  obtain ⟨x, y, z⟩ := c
  refine ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
      Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Checker.TreeStock.pos] at hb ⊢ <;>
    unfold hz at hh <;> omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Select.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Select.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube (receiverC_eq receiverM_eq receiverHeight_eq context_centre rotate_bounds translate_centre_eq_at)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A displacement within the cube half-width keeps the centre's block. -/
theorem blockIndex_translate_centre_wide (n : ℕ) (q v : Position 3)
    (h0 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 0 ∧ v 0 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h1 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 1 ∧ v 1 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h2 : -100 ≤ v 2 ∧ v 2 ≤ 100) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Position.translate v (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
            (Tile.Construction.Model.Repr.centerOff n))) =
      q := by
  rw [translate_centre_eq_at]
  apply Tile.Construction.Chain.RetentionCommit.blockIndex_at
  obtain ⟨hH, -, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  rw [hH]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega

/-- **A SELECT-frame point of the SELECT/dispatch local box is in the receiver cube.** -/
theorem select_point_cube (context : ReceiverContext code) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -100 ≤ u 1 ∧ u 1 ≤ 34 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) +
        180)
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((context.selectFrame hcode hseed).place u) =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  set w : Position 3 :=
    Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
        receiverM code.tiles.length) + 0 -
      Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
          (receiverHeight code.tiles.length) +
        u with hw
  have heq : (context.selectFrame hcode hseed).place u =
      Position.translate (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w)
        (context.centre hcode hseed) := by
    rw [selectFrame_place, hw]
    simp only [Position.translate, map_add, map_sub]
    abel
  have hCM := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have hA := (Tile.Construction.Model.Scale.scaleR5_closed_form code.tiles.length).1
  have e0 : w 0 = -(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 +
      u 0 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e1 : w 1 = -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 +
      u 1 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e2 : w 2 = 14 + u 2 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
  obtain ⟨-, hsc, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  have hC2 := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  unfold Tile.Construction.Chain.RetentionHome.Lz at hsc
  have hhz : Tile.Construction.Chain.RetentionHome.hz code.tiles.length =
      (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) := rfl
  have hrb := rotate_bounds (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) w
    (17 * Tile.Construction.Chain.RetentionHome.hz code.tiles.length + 150)
    ⟨by rw [e0]; push_cast [← hC2] at hsc; omega, by rw [e0]; omega⟩
    ⟨by rw [e1]; omega, by rw [e1]; omega⟩
  rw [heq, context_centre]
  apply blockIndex_translate_centre_wide
  · exact hrb.1
  · exact hrb.2.1
  · have hz2 : (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w) 2 = w 2 := hrb.2.2
    rw [hz2, e2]
    omega

/-- Every slot of an even CBP row lies in `[-1,31]×[-1,20]×[0,7]`. -/
theorem even_slot_box (side : Fin 4) (odd : Bool) (hodd : odd = false) (b bp : Bool)
    {x : Tile.Construction.Select.Select.Slot}
    (hx : x ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  subst hodd
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false ∈
      Tile.Construction.Chain.LiftOutBox.bfData := by
    show Tile.Construction.Family.Select.evenData side ∈ _
    fin_cases side <;> simp [Tile.Construction.Family.Select.evenData,
        Tile.Construction.Chain.LiftOutBox.bfData]
  have hB := List.all_eq_true.mp Tile.Construction.Chain.LiftOutBox.bfData_slots _ hD
  simp only [Bool.and_eq_true] at hB
  exact Tile.Construction.Chain.LiftOutBox.slotsBox_mem hB.1 b bp hx

/-- **Every anchored SELECT station lies in its receiver's cube.** -/
theorem selectCube : Tile.Construction.Labels.EnvelopeInduction.SelectCube code hcode hseed := by
  rintro role ⟨context, hw, -, hodd, hframe⟩
  have hs : role.word.sender = context.receiver := by rw [hw]; rfl
  rw [hs]
  have hbits : role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hw]; exact selectWord_length context
  have hcol : role.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq role.column.isLt hbits
  have hloc : role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + role.station.localPosition := by
    unfold SelectStationRole.localPosition
    rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ role.column.isLt]
    rfl
  have hx := even_slot_box role.side role.odd hodd role.trace.row.b role.trace.row.bp
    (x := role.station.sourceSlot) (List.getElem_mem _)
  obtain ⟨x0, x1, y0, y1, z0, z1⟩ := hx
  have hl : role.station.localPosition = role.station.sourceSlot.1 := rfl
  unfold SelectStationRole.position
  rw [hframe, hloc, hl]
  apply select_point_cube
  · simp only [Pi.add_apply, Matrix.cons_val_zero]; omega
  · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; omega
  · simp only [Pi.add_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; omega

end Tile.Construction.Select.Cube



end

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

/-- The APEX rotation `rotP 2 s` on a flat offset is the lane turn `rotSide (opp s)`. -/
theorem rotP_flat (s : Fin 4) (a : Position 3) (ha : a 2 = 0) :
    ((Tile.Construction.Return.RetNativeJ.rotP 2 s a 0,
        Tile.Construction.Return.RetNativeJ.rotP 2 s a 1, Tile.Construction.Return.RetNativeJ.rotP 2
        s a 2 - 14) :
        Tile.Construction.Model.Scale.Pt) = rotSide (opp s) (a 0, a 1, -14) := by
  fin_cases s <;>
    simp [Tile.Construction.Return.RetNativeJ.rotP, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
      QuarterTurn.rotatePosition, opp, rotSide, ha]

/-- The claim site is the centred point `(0,0,-14)`. -/
theorem claim_at (context : ReceiverContext code) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (0, 0, -14) :=
  context_centre_at context

/-- Members of `I(c)` are intake roles. -/
theorem isIntake_of_mem (context : ReceiverContext code) (r : ReceiverRole hcode hseed context)
    (h : r ∈ intakeRoles hcode hseed context) : IsIntake r := by
  cases r with
  | ret index =>
    exfalso
    unfold intakeRoles resetRolesAt at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at h
    rcases h with (((⟨_, _, h⟩ | ⟨_, h⟩) | ⟨row, h⟩) | ⟨_, h⟩) | h
    · cases h
    · cases h
    · split_ifs at h <;> simp_all
    · cases h
    · cases h
  | cd index =>
    exfalso
    unfold intakeRoles resetRolesAt at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at h
    rcases h with (((⟨_, _, h⟩ | ⟨_, h⟩) | ⟨row, h⟩) | ⟨_, h⟩) | h
    · cases h
    · cases h
    · split_ifs at h <;> simp_all
    · cases h
    · cases h
  | _ => trivial

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Progress.PreEntryDeep
section

set_option autoImplicit false

namespace Tile.Construction.Progress.PreEntryDeep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Seed.Interior

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A deep lane point (`InLaneBox`, height `≥ 9`) of the context's own incoming
lane is `Deep`. -/
theorem lane_deep_place (context : ReceiverContext code) {C K : ℕ} {q : Position 3}
    (hb : Tile.Construction.Chain.RegionOwned.InLaneBox code.tiles.length C K q) (hy : 9 ≤ q 1) :
    Deep code.tiles.length (context.place q) := by
  intro f
  unfold ReceiverContext.place
  rw [Tile.Construction.Chain.RegionOwned.deep_home hb]
  unfold Tile.Construction.Intake.Lane.laneCell
  rw [Tile.Construction.Model.ServiceModel.centred_at]
  have := Tile.Construction.Chain.RegionOwned.deep_depth hb hy
      (Tile.Construction.Model.ServiceInstallLayout.incoming context.receiver
    context.side).2 f
  omega

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- Every native RET walk cell in the RET lane frame has chain height `≥ 9`. -/
theorem ret_walk_high (n : ℕ) (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n)) :
    9 ≤ (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n))
        (Tile.Construction.Return.Generated.cellPos en.cell)) 1 := by
  have hc : en.cell ∈ cellsWA (Tile.Construction.Model.PayloadScale.r5M n + 1)
      (Tile.Construction.Model.Scale.heightR5 n) ++
      cellsWB (Tile.Construction.Model.Scale.heightR5 n) := by
    rw [← walk_cells]
    exact List.mem_map_of_mem (List.mem_append_left _ hen)
  have hb := Tile.Construction.Probe.RegionBounds.retTemplate_bounds hc
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  push_cast at hb
  have c1 := Tile.Construction.Return.Generated.cellPos_one en.cell
  simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c1]
  omega

/-- Every C′/D′ cell in the RET lane frame has chain height `≥ 9`. -/
theorem cd_point_high (n : ℕ) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c ∈ Tile.Construction.Return.CdNativeJ.cellsK
        (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n)) :
    9 ≤ (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n))
        (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
            (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M
            n))
          (Tile.Construction.Passes.Out.BtermLiftJ.P c))) 1 := by
  have hb := Tile.Construction.Native.ClaimFactsS4.cellsK_box
      (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n) c hc
  have hk : ((Tile.Construction.Model.PayloadScale.r5C n -
      Tile.Construction.Model.PayloadScale.r5M n : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M n =
      Tile.Construction.Model.PayloadScale.r5C n := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C n)
    exact_mod_cast this
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  have hh : (0 : ℤ) ≤ hz n := Tile.Construction.Model.ServiceInstallLayout.hz_nonneg n
  obtain ⟨x, y, z⟩ := c
  simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
    Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Checker.TreeStock.pos] at hb ⊢
  omega

/-- Every RET site is deep. -/
theorem ret_deep (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    Deep code.tiles.length
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.ret index)).1 := by
  show Deep _ ((context.retMoves hcode hseed).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.retMoves hcode hseed, m =
      (context.retMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.retMoves at hm
  simp only [schedR, mv, List.map_map, List.mem_map] at hm
  obtain ⟨en,hen,rfl⟩ := hm
  simp only [Function.comp_apply, Tile.Construction.Passes.Choice.mapMoveR, decodeEntry]
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq] at hen ⊢
  unfold ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact lane_deep_place context (ret_walk_inBox _ en hen) (ret_walk_high _ en hen)

/-- Every CD site is deep. -/
theorem cd_deep (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) :
    Deep code.tiles.length
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 := by
  show Deep _ ((context.cdMoves hcode hseed).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.cdMoves hcode hseed, m =
      (context.cdMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.cdMoves at hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨c,hc,hpos⟩ := Tile.Construction.Return.CdNativeJ.cdFull_cell he
  rw [hpos]
  simp only [ReceiverContext.cdWidth, ReceiverContext.C, ReceiverContext.M, receiverC_eq,
    receiverM_eq] at hc ⊢
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact lane_deep_place context (cd_point_inBox _ c hc) (cd_point_high _ c hc)

end Ret

end

end Tile.Construction.Progress.PreEntryDeep



end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at claim_at rotP_flat)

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

/-- The claim (decoder centre) is the lane point `(32L+17, 17h+56, -14)`. -/
theorem claim_lane (context : ReceiverContext code) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      context.place ![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] := by
  rw [claim_at, place_eq_at]
  have h : ((gX code.tiles.length +
      (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 0 + 1,
      gY code.tiles.length +
        (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 1 - 1,
      (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 2) :
        Tile.Construction.Model.Scale.Pt) = (0, 0, -14) := by
    simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  rw [h, Tile.Construction.Return.RetResidue.rotSide_vertical]

/-- An APEX tile is the lane point `(a₀+32L+17, a₁+17h+56, -14)`. -/
theorem apex_lane (context : ReceiverContext code) (index : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.apex index)).1 =
      context.place ![Tile.Construction.Intake.TailConcrete.apexOff index 0 + 32 *
          Lz code.tiles.length + 17,
        Tile.Construction.Intake.TailConcrete.apexOff index 1 + 17 * hz code.tiles.length + 56,
            -14] := by
  show Position.translate (context.centre hcode hseed)
    (Tile.Construction.Return.RetNativeJ.rotP 2 context.side
        (Tile.Construction.Intake.TailConcrete.apexOff index)) = _
  have hz0 : Tile.Construction.Intake.TailConcrete.apexOff index 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  rw [Position.translate, add_comm, ← Position.translate, context_centre,
    translate_centre_eq_at, rotP_flat context.side _ hz0, place_eq_at]
  congr 2
  simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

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

-- source: Tile.Construction.Select.Clearance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Clearance

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands Tile.Construction.Seed.Interior

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- SELECT's local origin is lane point `(0,17,0)`. -/
theorem selectFrame_lane (context : ReceiverContext code) (u : Position 3) :
    (context.selectFrame hcode hseed).place u =
      context.place (Position.translate ![0,17,0] u) := by
  have htie : ((2 : Fin 4).val + context.side.val) % 4 = (2 + context.side).val := by
    rw [Fin.val_add]
  have hrot : QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val)
      u =
      Tile.Construction.Return.RetNativeJ.rotP 2 context.side u :=
    (Tile.Construction.Return.CdCoherence.rotP_tie 2 context.side (2 + context.side) htie u).symm
  have heq : (context.selectFrame hcode hseed).place u =
      context.cdPlace hcode hseed u := by
    unfold ReceiverContext.selectFrame Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
      ReceiverContext.cdPlace
    simp only
    rw [hrot]
    unfold ReceiverContext.retFrame Tile.Construction.Return.RetNativeJ.retFrame
    simp only [Position.translate, add_zero, Tile.Construction.Return.RetNativeJ.rotP_add]
    abel
  rw [heq]
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    exact_mod_cast Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C
        code.tiles.length)
  show context.place _ = _
  congr 1
  funext i
  fin_cases i <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Checker.TreeStock.pos] <;>
    omega

/-- The local coordinates of an anchored even station, before the lane translation. -/
theorem station_local_bounds (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) :
    -1 ≤ role.localPosition 0 ∧
    role.localPosition 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        63 ∧
    -1 ≤ role.localPosition 1 ∧ role.localPosition 1 ≤ 20 ∧
    0 ≤ role.localPosition 2 ∧ role.localPosition 2 ≤ 7 := by
  obtain ⟨hw, -, hodd, -⟩ := hr
  have hbits : role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hw]; exact Tile.Construction.Select.Cube.selectWord_length context
  have hcol : role.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq role.column.isLt hbits
  have hloc : role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + role.station.localPosition := by
    unfold SelectStationRole.localPosition
    rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ role.column.isLt]
    rfl
  have hx := Tile.Construction.Select.Cube.even_slot_box role.side role.odd hodd
    role.trace.row.b role.trace.row.bp (x := role.station.sourceSlot) (List.getElem_mem _)
  have hl : role.station.localPosition = role.station.sourceSlot.1 := rfl
  rw [hloc, hl]
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  omega

/-- Every anchored station is its own incoming lane point, at height 16--37. -/
theorem station_lane (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) :
    role.position = context.place (Position.translate ![0,17,0] role.localPosition) := by
  unfold SelectStationRole.position
  rw [hr.2.2.2, selectFrame_lane]

/-- Every anchored even SELECT station is strictly deeper than 122. -/
theorem station_deep (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) : Deep code.tiles.length role.position := by
  rw [station_lane context role hr]
  obtain ⟨x0,x1,y0,y1,z0,z1⟩ := station_local_bounds context role hr
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz code.tiles.length
  have hh : (0 : ℤ) ≤ hz code.tiles.length := Tile.Construction.Model.ServiceInstallLayout.hz_nonneg
      _
  refine Tile.Construction.Progress.PreEntryDeep.lane_deep_place
    (C := Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
        (K := Tile.Construction.Model.Scale.heightR5 code.tiles.length)
    context ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ <;>
    simp only [Position.translate_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    (try unfold hz at hh) <;> omega

end

end Tile.Construction.Select.Clearance



end

-- source: Tile.Construction.Seed.Intake
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Intake

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim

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

/-- A complete P5 chronology cell (CHAIN, PROBE rows, resets) is seed-vacant on a nonseed lane. -/
theorem complete_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    {pl : (simulator code hcode hseed).Placement}
    (hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS (simulator code hcode hseed)
        c.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) :
    (simulator code hcode hseed).seed (c.place pl.position) = none := by
  have hp : pl.position ∈ (Tile.Construction.Probe.TailSchedule.completeScheduleS
      (simulator code hcode hseed) c.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)).map (·.position) :=
          List.mem_map_of_mem hmem
  obtain ⟨hx,hy,hz⟩ := Tile.Construction.Intake.ReceiverCube.completeS_bounds _ _ _ hp
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _
      Tile.Construction.Probe.Instance.probeSystem] at hp
  obtain ⟨pl', hpl', hpe⟩ := List.mem_map.mp hp
  have hcell := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_of_complete_mem _ _ _ _
      hpl'
  obtain ⟨e, he, hek⟩ := List.mem_map.mp hcell
  have h0 : e.1.1 = pl.position 0 := by rw [hek, ← hpe]; rfl
  have h1 : e.1.2.1 = pl.position 1 := by rw [hek, ← hpe]; rfl
  have h2 : e.1.2.2 = pl.position 2 := by rw [hek, ← hpe]; rfl
  have hCL := n_facts code.tiles.length
  rcases Tile.Construction.Intake.LaneExtra.completeSchedule_cases _ _ _ e he with
      hc | ⟨k, hk, hy0, hy1, hz0, hz1⟩
  · have hyz := Tile.Construction.Intake.ProbeTailInTailNative.chainIdx_yz _ _ e hc
    apply lane_seed c hb
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · intro _ _
      rw [← h0, ← h1, ← h2]
      exact Tile.Construction.Intake.LaneExtra.chain_not_resCell _ _ (fedWord_length c) e hc
  · apply lane_seed c hb
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · intro _ h8
      omega

theorem probe_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    (row : Fin (c.height+1)) (index : Fin (c.probeMoves hcode hseed row).length) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.probe row index)).1 = none := by
  show (simulator code hcode hseed).seed ((c.probeMoves hcode hseed row).get index).1 = none
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ c.probeMoves hcode hseed row,
      m = (c.probeMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow : row.val < Tile.Construction.Probe.Word.val c.fields.ds + 1 := by
    have h := row.isLt
    simp only [ReceiverContext.height, Tile.Construction.Intake.ReceiverCube.receiverHeight_eq] at h
    rw [c.probe_eq, Tile.Construction.Intake.ReceiverCube.receiverProbe_eq,
        Tile.Construction.Intake.TailRuns.val_seedProbe]
    exact h
  have hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS
      (simulator code hcode hseed) c.side
      c.C c.M c.fields.ds :=
    Tile.Construction.Intake.ReceiverCube.probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
  rw [show c.C = Tile.Construction.Model.PayloadScale.r5C _ from
      Tile.Construction.Intake.ReceiverCube.receiverC_eq _,
    show c.M = Tile.Construction.Model.PayloadScale.r5M _ from
        Tile.Construction.Intake.ReceiverCube.receiverM_eq _, c.probe_eq,
    Tile.Construction.Intake.ReceiverCube.receiverProbe_eq] at hmem
  exact complete_seed c hb hmem

theorem reset_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    (row : Fin c.height) (index : Fin (c.resetMoves hcode hseed row).length) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.reset row index)).1 = none := by
  show (simulator code hcode hseed).seed ((c.resetMoves hcode hseed row).get index).1 = none
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ c.resetMoves hcode hseed row,
      m = (c.resetMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.resetMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow := row.isLt
  simp only
      [ReceiverContext.C, ReceiverContext.M, Tile.Construction.Intake.ReceiverCube.receiverC_eq,
    Tile.Construction.Intake.ReceiverCube.receiverM_eq, c.probe_eq,
        Tile.Construction.Intake.ReceiverCube.receiverProbe_eq] at hpl
  simp only [ReceiverContext.height, Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
      at hrow
  rw [← Tile.Construction.Intake.TailRuns.val_seedProbe] at hrow
  exact complete_seed c hb (Tile.Construction.Intake.ReceiverCube.reset_mem_completeS _ _ _ _ _ _
      hrow pl hpl)

theorem apex_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin) (index : Fin 55) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.apex index)).1 = none := by
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane]
  have hoff := Tile.Construction.Native.ZoneTable.apexOff_bounds index
  obtain ⟨-, -, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  apply lane_seed c hb <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> (try intro _ _) <;> omega

theorem claim_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) .claim).1 = none := by
  rw [Tile.Construction.Intake.OwnIntakeRet.claim_lane]
  obtain ⟨-, -, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  apply lane_seed c hb <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> (try intro _ _) <;> omega

end

end Tile.Construction.Seed.Intake



end

-- source: Tile.Construction.Intake.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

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

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Apex

end

end Tile.Construction.Intake.Sites



end

-- source: Tile.Construction.Intake.DesiredTakeContinuation
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DesiredTakeContinuation

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Intake.Chain Tile.Construction.Progress.ColoredOneStep

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem chosen_roles_native (c : ReceiverContext code) (take : SelectStationRole)
    (hrole : ScriptRole hcode hseed c take) :
    ∀ r ∈ Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take,
        ScriptRole hcode hseed c r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj⟩ := List.mem_flatMap.mp hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj.2
    simpa only [ScriptRole, Tile.Construction.Progress.CaseEntrySf.prefixStation] using hrole
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    simpa only [ScriptRole, Tile.Construction.Progress.CaseEntrySf.currentStation] using hrole

open Tile.Construction.Progress.CaseClaimNoEntry

theorem receiverRoles_moves (c : ReceiverContext code) :
    (receiverRoles (hcode := hcode) (hseed := hseed) c).map ReceiverRole.move =
      intakeScript hcode hseed c ++ c.retMoves hcode hseed ++ c.cdMoves hcode hseed := by
  simp only [receiverRoles, List.map_append, intakeScript]
  rw [Tile.Construction.Intake.Sites.map_get_comp (c.retMoves hcode hseed)
    ReceiverRole.ret ReceiverRole.move (fun _ => rfl),
    Tile.Construction.Intake.Sites.map_get_comp (c.cdMoves hcode hseed)
    ReceiverRole.cd ReceiverRole.move (fun _ => rfl)]

theorem receiverRoles_cases (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hr : r ∈ receiverRoles (hcode := hcode) (hseed := hseed) c) :
    r ∈ intakeRoles hcode hseed c ∨ IsRetCd r := by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact Or.inl hr
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact Or.inr trivial
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact Or.inr trivial

theorem desiredList_eq (c : ReceiverContext code) (take : SelectStationRole) :
    desiredList (hcode := hcode) (hseed := hseed) c take =
      (receiverRoles (hcode := hcode) (hseed := hseed) c).map ReceiverRole.move ++
        entryScript (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take) := by
  rw [receiverRoles_moves]
  simp only [desiredList, List.append_assoc]

end

end Tile.Construction.Intake.DesiredTakeContinuation



end

-- source: Tile.Construction.Intake.ProspectiveReceiverAmbient
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveReceiverAmbient

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Invariant.RootOwnership Tile.Construction.Seed.Interior

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- The literal seed misses every intake role of a prospective context
whose sender is outside the initialized seed block. -/
theorem seed_intake_vacant (cert : LineageCertificate code hcode hseed G alpha)
    (c : ReceiverContext code) (hy : alpha.1 c.receiver=none)
    (hsender : (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver
        c.side).1≠(nativeSeedInput code hseed).origin)
    (r : ReceiverRole hcode hseed c)
        (hr : r ∈ Tile.Construction.Progress.CaseHeadNoClaim.intakeRoles hcode hseed c) :
    (simulator code hcode hseed).seed r.move.1=none := by
  have hyR : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice G.1 c.receiver=none := by
    rw [cert.decode_eq]; exact hy
  have hb := ne_origin_of_undecoded cert.history.producible hyR
  have hi := Tile.Construction.Intake.Bands.isIntake_of_mem c r hr
  cases r with
  | q6 column index =>
    exact Tile.Construction.Seed.Intake.q6_seed c hb (fun hf => False.elim (hsender hf.1)) column
        index
  | chain index => exact Tile.Construction.Seed.Intake.chain_seed c hb index
  | probe row index => exact Tile.Construction.Seed.Intake.probe_seed c hb row index
  | reset row index => exact Tile.Construction.Seed.Intake.reset_seed c hb row index
  | apex index => exact Tile.Construction.Seed.Intake.apex_seed c hb index
  | claim => exact Tile.Construction.Seed.Intake.claim_seed c hb
  | ret index => exact hi.elim
  | cd index => exact hi.elim

/-- Every desired receiver/SELECT move is seed-vacant on this nonseed
incoming edge; no actual registration of the context is used. -/
theorem desired_seed_vacant_proof (cert : LineageCertificate code hcode hseed G alpha)
    (c : ReceiverContext code) (hy : alpha.1 c.receiver=none)
    (hsender : (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver
        c.side).1≠(nativeSeedInput code hseed).origin)
    (take : SelectStationRole) (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
        c take) :
    ∀ a ∈ Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed) c take,
      (simulator code hcode hseed).seed a.1=none := by
  have hyR : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice G.1 c.receiver=none := by
    rw [cert.decode_eq]; exact hy
  have hb := ne_origin_of_undecoded cert.history.producible hyR
  rw [Tile.Construction.Intake.DesiredTakeContinuation.desiredList_eq]
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    rcases Tile.Construction.Intake.DesiredTakeContinuation.receiverRoles_cases c r hr with
        hi | hret
    · exact seed_intake_vacant cert c hy hsender r hi
    · cases r with
      | ret index =>
          exact seed_vacant_of_deep hb (Tile.Construction.Intake.ReceiverCube.receiverCube c
              (.ret index))
            (Tile.Construction.Progress.PreEntryDeep.ret_deep c index)
      | cd index =>
          exact seed_vacant_of_deep hb (Tile.Construction.Intake.ReceiverCube.receiverCube c
              (.cd index))
            (Tile.Construction.Progress.PreEntryDeep.cd_deep c index)
      | _ => exact hret.elim
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    have hn := Tile.Construction.Intake.DesiredTakeContinuation.chosen_roles_native c take htake r
        hr
    have hc := Tile.Construction.Select.Cube.selectCube r ⟨c,hn⟩
    have hs : r.word.sender=c.receiver := by rw [hn.1]; rfl
    rw [hs] at hc
    exact seed_vacant_of_deep hb hc (Tile.Construction.Select.Clearance.station_deep c r hn)

end

end Tile.Construction.Intake.ProspectiveReceiverAmbient



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.ProspectiveReceiverAmbient in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Invariant.RootOwnership in
open Tile.Construction.Seed.Interior in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} (cert : LineageCertificate code hcode hseed G alpha)
    (c : ReceiverContext code) (hy : alpha.1 c.receiver=none)
    (hsender : (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver
        c.side).1≠(nativeSeedInput code hseed).origin)
    (take : SelectStationRole) (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
        c take),
    ∀ a ∈ Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed) c take,
      (simulator code hcode hseed).seed a.1=none :=
  @Tile.Construction.Intake.ProspectiveReceiverAmbient.desired_seed_vacant_proof
end
