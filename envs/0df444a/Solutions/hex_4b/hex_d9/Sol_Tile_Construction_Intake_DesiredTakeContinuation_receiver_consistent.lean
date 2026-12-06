-- Prove2me | solution 1 for Tile.Construction.Intake.DesiredTakeContinuation.receiver_consistent
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:38:56.809888+00:00
-- url     : https://prove2.me/submissions/a8bbaf8c-52cd-4cc2-ba1c-9b29b49cb8f6

import Theorems.hex_3b.hex_ae.Thm_Tile_Construction_Intake_OwnIntakeRet_q6_hit
import Definitions.hex_63.hex_36.Def_Tile_Construction_Intake_LaneExtra
import Definitions.hex_05.hex_e9.Def_Tile_Construction_Intake_TailRuns
import Definitions.hex_7d.hex_d4.Def_Tile_Construction_Probe_Instance
import Theorems.hex_84.hex_64.Thm_Tile_Construction_Probe_TailSchedule_completeScheduleS_positions
import Definitions.hex_bf.hex_b6.Def_Tile_Construction_Probe_TailScheduleBounds
import Definitions.hex_bb.hex_4e.Def_Tile_Construction_Chain_RegionOwned
import Definitions.hex_93.hex_56.Def_Tile_Construction_Return_TemplateTurns
import Definitions.hex_e1.hex_96.Def_Tile_Construction_Probe_RegionBounds
import Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
import Theorems.hex_d0.hex_70.Thm_Tile_Construction_Intake_DesiredTakeContinuation_retCd_ne_intake
import Theorems.hex_0c.hex_b0.Thm_Tile_Construction_Intake_ReceiverCube_q6Piece_bounds
import Theorems.hex_74.hex_32.Thm_Tile_Construction_Prefix_ReaderChainVacancy_delivered_misses_initialVacNeed
import Theorems.hex_fc.hex_d0.Thm_Tile_Construction_Intake_Sites_p5_ne_apex
import Theorems.hex_73.hex_29.Thm_Tile_Construction_Intake_Sites_p5_nodup
import Theorems.hex_01.hex_5b.Thm_Tile_Construction_Intake_Sites_q6_nodup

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

end Tile.Geometry.SegmentCorners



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

theorem addCell_injective (v : Cell) : Function.Injective (addCell v) := by
  intro a b h
  simp only [addCell, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem atL_cells (v : Cell) (L : List Entry) :
    (atL v L).map Entry.cell = (L.map Entry.cell).map (addCell v) := by
  simp [atL, List.map_map, Function.comp_def, atE_cell]

theorem bAnchor_eq_aAnchor (m : ℕ) : bAnchor (m : ℤ) = aAnchor m 0 := by
  simp [aAnchor, bAnchor]

open Tile.Geometry.Segments (polyline)

/-- **The installed templates are their rules**: the one comparison with the generated entries
(cells of the seven templates, the RET_START rows, the claim and C' entry cells, and the first
entries of the four continuation templates), as one Boolean of equality tests. -/
theorem templates_rule_check :
    (startT.map Entry.cell == polyline startCorners && startT.map Entry.row == startRows &&
      ainFork.map Entry.cell == polyline ainCorners &&
      acontT.map Entry.cell == polyline acontCorners &&
      astopT.map Entry.cell == polyline astopCorners &&
      binFork.map Entry.cell == polyline binCorners &&
      bcontT.map Entry.cell == polyline bcontCorners &&
      bstopT.map Entry.cell == polyline bstopCorners &&
      claimEntry.cell == ((49, 39, 0) : Cell) && cprimeIn.cell == ((-3, -4, 12) : Cell) &&
      acontT.head? == some (atE (32, 0, 0) aContExit) && astopT.head? == some aStopExit &&
      bcontT.head? == some (atE (0, 17, 0) bContExit) && bstopT.head? == some bStopExit) =
      true := by
  decide +kernel

/-- The rule comparison as propositions. -/
theorem templates_rule :
    startT.map Entry.cell = polyline startCorners ∧ startT.map Entry.row = startRows ∧
    ainFork.map Entry.cell = polyline ainCorners ∧
    acontT.map Entry.cell = polyline acontCorners ∧
    astopT.map Entry.cell = polyline astopCorners ∧
    binFork.map Entry.cell = polyline binCorners ∧
    bcontT.map Entry.cell = polyline bcontCorners ∧
    bstopT.map Entry.cell = polyline bstopCorners ∧
    claimEntry.cell = (49, 39, 0) ∧ cprimeIn.cell = (-3, -4, 12) ∧
    acontT.head? = some (atE (32, 0, 0) aContExit) ∧ astopT.head? = some aStopExit ∧
    bcontT.head? = some (atE (0, 17, 0) bContExit) ∧ bstopT.head? = some bStopExit := by
  have h := templates_rule_check
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem startT_cells : startT.map Entry.cell = polyline startCorners := templates_rule.1

theorem ainFork_cells : ainFork.map Entry.cell = polyline ainCorners := templates_rule.2.2.1

theorem acontT_cells : acontT.map Entry.cell = polyline acontCorners := templates_rule.2.2.2.1

theorem astopT_cells : astopT.map Entry.cell = polyline astopCorners :=
  templates_rule.2.2.2.2.1

theorem binFork_cells : binFork.map Entry.cell = polyline binCorners :=
  templates_rule.2.2.2.2.2.1

theorem bcontT_cells : bcontT.map Entry.cell = polyline bcontCorners :=
  templates_rule.2.2.2.2.2.2.1

theorem bstopT_cells : bstopT.map Entry.cell = polyline bstopCorners :=
  templates_rule.2.2.2.2.2.2.2.1

theorem claimEntry_cell : claimEntry.cell = (49, 39, 0) := templates_rule.2.2.2.2.2.2.2.2.1

theorem cprimeIn_cell : cprimeIn.cell = (-3, -4, 12) := templates_rule.2.2.2.2.2.2.2.2.2.1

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

theorem sepA_sound (m : ℕ) {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepA bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    addCell (aAnchor m a) p ≠ addCell (aAnchor m b) q := by
  intro heq
  simp only [addCell, aAnchor, Prod.mk.injEq] at heq
  obtain ⟨hx, hy, hz⟩ := heq
  have hy' : p.2.1 = q.2.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.1 - q.1 = 32 * (b - a) := by omega
  have hmod : (p.1 - q.1) % 32 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.1 - q.1) / 32 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hy', hz', hmod, hdiv, hbad] at hh

theorem sepB_sound {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepB bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    addCell (bAnchor a) p ≠ addCell (bAnchor b) q := by
  intro heq
  simp only [addCell, bAnchor, Prod.mk.injEq] at heq
  obtain ⟨hx, hy, hz⟩ := heq
  have hx' : p.1 = q.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.2.1 - q.2.1 = 17 * (b - a) := by omega
  have hmod : (p.2.1 - q.2.1) % 17 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.2.1 - q.2.1) / 17 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hx', hz', hmod, hdiv, hbad] at hh

theorem neA {m : ℕ} {T1 T2 : List Cell} {O1 O2 : ℤ → Prop} {bad : ℤ → Bool}
    (h : sepA bad T1 T2 = true) (hO : ∀ a b, O1 a → O2 b → bad (b - a) = true)
    {c d : Cell} (hc : InA m T1 O1 c) (hd : InA m T2 O2 d) : c ≠ d := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  obtain ⟨b, hb, y, hy, rfl⟩ := hd
  exact sepA_sound m h hx hy (hO a b ha hb)

theorem neB {T1 T2 : List Cell} {O1 O2 : ℤ → Prop} {bad : ℤ → Bool}
    (h : sepB bad T1 T2 = true) (hO : ∀ a b, O1 a → O2 b → bad (b - a) = true)
    {c d : Cell} (hc : InB T1 O1 c) (hd : InB T2 O2 d) : c ≠ d := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  obtain ⟨b, hb, y, hy, rfl⟩ := hd
  exact sepB_sound h hx hy (hO a b ha hb)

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

theorem nodup_famA (m : ℕ) {T : List Cell} (hT : T.Nodup)
    (hsep : sepA (fun d => decide (d ≠ 0)) T T = true) : ∀ k, (famA m T k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      rw [famA, List.nodup_append]
      refine ⟨hT.map (addCell_injective _), nodup_famA m hT hsep k, ?_⟩
      intro c hc d hd
      exact neA hsep (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inA_single hc) (inA_fam hd)

theorem nodup_famB {T : List Cell} (hT : T.Nodup)
    (hsep : sepB (fun d => decide (d ≠ 0)) T T = true) : ∀ k, (famB T k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      rw [famB, List.nodup_append]
      refine ⟨hT.map (addCell_injective _), nodup_famB hT hsep k, ?_⟩
      intro c hc d hd
      exact neB hsep (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inB_single hc) (inB_fam hd)

theorem hCells_eq : hCells = hCellsR := by
  rw [hCells, hCellsR, List.map_append, startT_cells, ainFork_cells]

theorem aPCells_eq : aPCells = aPCellsR := by
  rw [aPCells, aPCellsR, aPeriod, List.map_append, acontT_cells, ainFork_cells]

theorem astopCells_eq : astopCells = astopCellsR := astopT_cells

theorem binCells_eq : binCells = binCellsR := binFork_cells

theorem bPCells_eq : bPCells = bPCellsR := by
  rw [bPCells, bPCellsR, bPeriod, List.map_append, bcontT_cells, binFork_cells]

theorem bstopCells_eq : bstopCells = bstopCellsR := bstopT_cells

theorem claimCell_eqR : claimCell = claimCellR := claimEntry_cell

theorem cprimeIn_cellR : cprimeIn.cell = cprimeCellR := cprimeIn_cell

theorem chk_nodup :
    hCells.Nodup ∧ aPCells.Nodup ∧ astopCells.Nodup ∧ binCells.Nodup ∧ bPCells.Nodup ∧
      bstopCells.Nodup := by
  have h : hCellsR.Nodup ∧ aPCellsR.Nodup ∧ astopCellsR.Nodup ∧ binCellsR.Nodup ∧
      bPCellsR.Nodup ∧ bstopCellsR.Nodup := by
    decide +kernel
  rw [hCells_eq, aPCells_eq, astopCells_eq, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

/-- The route-A pair checks (`true`: every offset; otherwise the offsets that
occur). -/
theorem chk_sepA :
    sepA (fun _ => true) [claimCell] [saNext] = true ∧
    sepA (fun _ => true) [claimCell] [caCell] = true ∧
    sepA (fun _ => true) [claimCell] hCells = true ∧
    sepA (fun _ => true) [claimCell] aPCells = true ∧
    sepA (fun _ => true) [claimCell] astopCells = true ∧
    sepA (fun d => decide (d ≠ 0)) [saNext] [saNext] = true ∧
    sepA (fun _ => true) [saNext] [caCell] = true ∧
    sepA (fun _ => true) [saNext] hCells = true ∧
    sepA (fun _ => true) [saNext] aPCells = true ∧
    sepA (fun d => decide (d ≤ 0)) [saNext] astopCells = true ∧
    sepA (fun _ => true) [caCell] hCells = true ∧
    sepA (fun d => decide (0 ≤ d)) [caCell] aPCells = true ∧
    sepA (fun _ => true) [caCell] astopCells = true ∧
    sepA (fun d => decide (d < 0)) hCells aPCells = true ∧
    sepA (fun _ => true) hCells astopCells = true ∧
    sepA (fun d => decide (d ≠ 0)) aPCells aPCells = true ∧
    sepA (fun _ => true) aPCells astopCells = true := by
  have h : sepA (fun _ => true) [claimCellR] [saNext] = true ∧
      sepA (fun _ => true) [claimCellR] [caCell] = true ∧
      sepA (fun _ => true) [claimCellR] hCellsR = true ∧
      sepA (fun _ => true) [claimCellR] aPCellsR = true ∧
      sepA (fun _ => true) [claimCellR] astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≠ 0)) [saNext] [saNext] = true ∧
      sepA (fun _ => true) [saNext] [caCell] = true ∧
      sepA (fun _ => true) [saNext] hCellsR = true ∧
      sepA (fun _ => true) [saNext] aPCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≤ 0)) [saNext] astopCellsR = true ∧
      sepA (fun _ => true) [caCell] hCellsR = true ∧
      sepA (fun d => Decidable.decide (0 ≤ d)) [caCell] aPCellsR = true ∧
      sepA (fun _ => true) [caCell] astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d < 0)) hCellsR aPCellsR = true ∧
      sepA (fun _ => true) hCellsR astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≠ 0)) aPCellsR aPCellsR = true ∧
      sepA (fun _ => true) aPCellsR astopCellsR = true := by
    decide +kernel
  rw [hCells_eq, aPCells_eq, astopCells_eq, claimCell_eqR]
  exact h

/-- The route-B pair checks. -/
theorem chk_sepB :
    sepB (fun d => decide (d ≠ 0)) [sbNext] [sbNext] = true ∧
    sepB (fun _ => true) [sbNext] [cbCell] = true ∧
    sepB (fun _ => true) [sbNext] binCells = true ∧
    sepB (fun _ => true) [sbNext] bPCells = true ∧
    sepB (fun d => decide (d ≤ 0)) [sbNext] bstopCells = true ∧
    sepB (fun _ => true) [sbNext] [cprimeIn.cell] = true ∧
    sepB (fun _ => true) [cbCell] binCells = true ∧
    sepB (fun d => decide (0 ≤ d)) [cbCell] bPCells = true ∧
    sepB (fun _ => true) [cbCell] bstopCells = true ∧
    sepB (fun _ => true) [cbCell] [cprimeIn.cell] = true ∧
    sepB (fun d => decide (d < 0)) binCells bPCells = true ∧
    sepB (fun _ => true) binCells bstopCells = true ∧
    sepB (fun _ => true) binCells [cprimeIn.cell] = true ∧
    sepB (fun d => decide (d ≠ 0)) bPCells bPCells = true ∧
    sepB (fun d => decide (d ≤ 0)) bPCells bstopCells = true ∧
    sepB (fun _ => true) bPCells [cprimeIn.cell] = true ∧
    sepB (fun _ => true) bstopCells [cprimeIn.cell] = true := by
  have h : sepB (fun d => Decidable.decide (d ≠ 0)) [sbNext] [sbNext] = true ∧
      sepB (fun _ => true) [sbNext] [cbCell] = true ∧
      sepB (fun _ => true) [sbNext] binCellsR = true ∧
      sepB (fun _ => true) [sbNext] bPCellsR = true ∧
      sepB (fun d => Decidable.decide (d ≤ 0)) [sbNext] bstopCellsR = true ∧
      sepB (fun _ => true) [sbNext] [cprimeCellR] = true ∧
      sepB (fun _ => true) [cbCell] binCellsR = true ∧
      sepB (fun d => Decidable.decide (0 ≤ d)) [cbCell] bPCellsR = true ∧
      sepB (fun _ => true) [cbCell] bstopCellsR = true ∧
      sepB (fun _ => true) [cbCell] [cprimeCellR] = true ∧
      sepB (fun d => Decidable.decide (d < 0)) binCellsR bPCellsR = true ∧
      sepB (fun _ => true) binCellsR bstopCellsR = true ∧
      sepB (fun _ => true) binCellsR [cprimeCellR] = true ∧
      sepB (fun d => Decidable.decide (d ≠ 0)) bPCellsR bPCellsR = true ∧
      sepB (fun d => Decidable.decide (d ≤ 0)) bPCellsR bstopCellsR = true ∧
      sepB (fun _ => true) bPCellsR [cprimeCellR] = true ∧
      sepB (fun _ => true) bstopCellsR [cprimeCellR] = true := by
    decide +kernel
  rw [cprimeIn_cellR, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

/-- The band checks: every route-A template cell except ASTOP has `y ≥ 8`;
route-B templates stay at `y ≤ 5` (periods: `y ≤ 21`, one pitch lower). -/
theorem chk_band :
    ([claimCell, saNext, caCell] ++ hCells ++ aPCells).all
      (fun c => decide (8 ≤ c.2.1)) = true ∧
    ([sbNext] ++ bPCells).all (fun c => decide (c.2.1 ≤ 21)) = true ∧
    ([cbCell, cprimeIn.cell] ++ binCells ++ bstopCells).all (fun c => decide (c.2.1 ≤ 5)) =
        true := by
  have h : ([claimCellR, saNext, caCell] ++ hCellsR ++ aPCellsR).all
        (fun c => Decidable.decide (8 ≤ c.2.1)) = true ∧
      ([sbNext] ++ bPCellsR).all (fun c => Decidable.decide (c.2.1 ≤ 21)) = true ∧
      ([cbCell, cprimeCellR] ++ binCellsR ++ bstopCellsR).all
        (fun c => Decidable.decide (c.2.1 ≤ 5)) = true := by
    decide +kernel
  rw [cprimeIn_cellR, hCells_eq, aPCells_eq, binCells_eq, bPCells_eq, bstopCells_eq,
    claimCell_eqR]
  exact h

/-- ASTOP (at `a_0 = b_m`) against every route-B template: only the B periods at
the lower anchors `b_g`, `g < m`, can share a column with it, and they do not. -/
theorem chk_sepAstop :
    sepB (fun _ => true) astopCells [sbNext] = true ∧
    sepB (fun _ => true) astopCells [cbCell] = true ∧
    sepB (fun _ => true) astopCells binCells = true ∧
    sepB (fun d => decide (d < 0)) astopCells bPCells = true ∧
    sepB (fun _ => true) astopCells bstopCells = true ∧
    sepB (fun _ => true) astopCells [cprimeIn.cell] = true := by
  have h : sepB (fun _ => true) astopCellsR [sbNext] = true ∧
      sepB (fun _ => true) astopCellsR [cbCell] = true ∧
      sepB (fun _ => true) astopCellsR binCellsR = true ∧
      sepB (fun d => Decidable.decide (d < 0)) astopCellsR bPCellsR = true ∧
      sepB (fun _ => true) astopCellsR bstopCellsR = true ∧
      sepB (fun _ => true) astopCellsR [cprimeCellR] = true := by
    decide +kernel
  rw [cprimeIn_cellR, astopCells_eq, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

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

theorem mem_blockersA {n m : ℕ} {c : Cell} (h : c ∈ blockersA n m) :
    InA m [claimCell] (· = n) c ∨ InA m [saNext] (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m [caCell] (· = 0) c := by
  simp only [blockersA, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact Or.inl ⟨(n : ℤ), rfl, claimCell, List.mem_singleton_self _, h⟩
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr ⟨0, rfl, caCell, List.mem_singleton_self _, h⟩)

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

theorem mem_blockersB {m : ℕ} {c : Cell} (h : c ∈ blockersB m) :
    InB [sbNext] (fun a => 0 ≤ a ∧ a < m) c ∨ InB [cbCell] (· = 0) c := by
  simp only [blockersB, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact Or.inl (inB_fam h)
  · exact Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))

theorem bandA {m : ℕ} {T : List Cell} {O : ℤ → Prop} {c : Cell}
    (hT : ∀ x ∈ T, 8 ≤ x.2.1) (hc : InA m T O c) : 17 * (m : ℤ) + 8 ≤ c.2.1 := by
  obtain ⟨a, -, x, hx, rfl⟩ := hc
  have := hT x hx
  simp only [addCell, aAnchor]
  omega

theorem bandB {m : ℕ} {T : List Cell} {O : ℤ → Prop} {c : Cell} (Y : ℤ)
    (hT : ∀ x ∈ T, x.2.1 ≤ Y) (hO : ∀ a, O a → 17 * a + Y ≤ 17 * (m : ℤ) + 5)
    (hc : InB T O c) : c.2.1 ≤ 17 * (m : ℤ) + 5 := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  have h1 := hT x hx
  have h2 := hO a ha
  simp only [addCell, bAnchor]
  omega

theorem band_all {L : List Cell} {P : Cell → Prop} [DecidablePred P]
    (h : L.all (fun c => decide (P c)) = true) : ∀ x ∈ L, P x := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- Every route-A cell (walk or blocker) other than an ASTOP cell lies at
`y ≥ 17 m + 8`. -/
theorem band_groupA {n m : ℕ} {c : Cell}
    (h : c ∈ blockersA n m ∨ InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c) :
    17 * (m : ℤ) + 8 ≤ c.2.1 := by
  have hb := band_all chk_band.1
  rcases h with h | h | h
  · rcases mem_blockersA h with h | h | h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
  · exact bandA (fun x hx => hb x (by simp [hx])) h
  · exact bandA (fun x hx => hb x (by simp [hx])) h

/-- Every route-B cell (walk, C' entry or blocker) lies at `y ≤ 17 m + 5`. -/
theorem band_groupB {m : ℕ} {c : Cell} (h : c ∈ blockersB m ∨ c ∈ cellsWB m) :
    c.2.1 ≤ 17 * (m : ℤ) + 5 := by
  have h21 := band_all chk_band.2.1
  have h5 := band_all chk_band.2.2
  rcases h with h | h
  · rcases mem_blockersB h with h | h
    · exact bandB 21 (fun x hx => h21 x (by simp at hx; simp [hx]))
        (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp at hx; simp [hx]))
        (fun a ha => by omega) h
  · rcases mem_cellsWB h with h | h | h | h
    · exact bandB 5 (fun x hx => h5 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 21 (fun x hx => h21 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp at hx; simp [hx])) (fun a ha => by omega) h

/-- ASTOP, at the anchor `a_0 = b_m`, avoids every route-B cell (`chk_sepAstop`). -/
theorem astop_ne {m : ℕ} {c d : Cell} (hc : InA m astopCells (· = 0) c)
    (hd : d ∈ blockersB m ∨ d ∈ cellsWB m) : c ≠ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := chk_sepAstop
  have hc' : InB astopCells (· = (m : ℤ)) c := by
    obtain ⟨a, rfl, x, hx, rfl⟩ := hc
    exact ⟨m, rfl, x, hx, by rw [bAnchor_eq_aAnchor]⟩
  rcases hd with hd | hd
  · rcases mem_blockersB hd with hd | hd
    · exact neB h1 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h2 (fun _ _ _ _ => rfl) hc' hd
  · rcases mem_cellsWB hd with hd | hd | hd | hd
    · exact neB h3 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h4 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc' hd
    · exact neB h5 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h6 (fun _ _ _ _ => rfl) hc' hd

theorem cross_ne {n m : ℕ} {c d : Cell} (hc : c ∈ blockersA n m ∨ c ∈ cellsWA n m)
    (hd : d ∈ blockersB m ∨ d ∈ cellsWB m) : c ≠ d := by
  have hc' : (c ∈ blockersA n m ∨ InA m hCells (· = n) c ∨
      InA m aPCells (fun a => 0 ≤ a ∧ a < n) c) ∨ InA m astopCells (· = 0) c := by
    rcases hc with hc | hc
    · exact Or.inl (Or.inl hc)
    · rcases mem_cellsWA hc with h | h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  rcases hc' with hc' | hc'
  · intro heq
    have h1 := band_groupA hc'
    have h2 := band_groupB hd
    rw [heq] at h1
    omega
  · exact astop_ne hc' hd

theorem sepAA {n m : ℕ} {c d : Cell} (hc : c ∈ blockersA n m) (hd : d ∈ cellsWA n m) : c ≠ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := chk_sepA
  rcases mem_blockersA hc with hc | hc | hc <;> rcases mem_cellsWA hd with hd | hd | hd
  · exact neA h3 (fun _ _ _ _ => rfl) hc hd
  · exact neA h4 (fun _ _ _ _ => rfl) hc hd
  · exact neA h5 (fun _ _ _ _ => rfl) hc hd
  · exact neA h8 (fun _ _ _ _ => rfl) hc hd
  · exact neA h9 (fun _ _ _ _ => rfl) hc hd
  · exact neA h10 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neA h11 (fun _ _ _ _ => rfl) hc hd
  · exact neA h12 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neA h13 (fun _ _ _ _ => rfl) hc hd

theorem nodup_blockersA (n m : ℕ) : (blockersA n m).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := chk_sepA
  rw [blockersA, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ⟨nodup_famA m (List.nodup_singleton _) h6 n, List.nodup_singleton _, ?_⟩⟩
  · intro hmem
    rw [List.mem_append] at hmem
    have hc : InA m [claimCell] (· = n) (addCell (aAnchor m n) claimEntry.cell) :=
      ⟨n, rfl, claimCell, List.mem_singleton_self _, rfl⟩
    rcases hmem with h | h
    · exact neA h1 (fun _ _ _ _ => rfl) hc (inA_fam h) rfl
    · rw [List.mem_singleton] at h
      exact neA h2 (fun _ _ _ _ => rfl) hc ⟨0, rfl, caCell, List.mem_singleton_self _, h⟩ rfl
  · intro c hc d hd
    rw [List.mem_singleton] at hd
    exact neA h7 (fun _ _ _ _ => rfl) (inA_fam hc) ⟨0, rfl, caCell, List.mem_singleton_self _, hd⟩

theorem nodup_cellsWA (n m : ℕ) : (cellsWA n m).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h14, h15, h16, h17⟩ := chk_sepA
  obtain ⟨nH, nP, nS, -⟩ := chk_nodup
  rw [cellsWA, List.nodup_append, List.nodup_append]
  refine ⟨⟨nH.map (addCell_injective _), nodup_famA m nP h16 n, ?_⟩,
    nS.map (addCell_injective _), ?_⟩
  · intro c hc d hd
    exact neA h14 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
      (inA_single hc) (inA_fam hd)
  · intro c hc d hd
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact neA h15 (fun _ _ _ _ => rfl) (inA_single hc) (inA_single hd)
    · exact neA h17 (fun _ _ _ _ => rfl) (inA_fam hc) (inA_single hd)

theorem sepBB {m : ℕ} {c d : Cell} (hc : c ∈ blockersB m) (hd : d ∈ cellsWB m) : c ≠ d := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := chk_sepB
  rcases mem_blockersB hc with hc | hc <;> rcases mem_cellsWB hd with hd | hd | hd | hd
  · exact neB h3 (fun _ _ _ _ => rfl) hc hd
  · exact neB h4 (fun _ _ _ _ => rfl) hc hd
  · exact neB h5 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neB h6 (fun _ _ _ _ => rfl) hc hd
  · exact neB h7 (fun _ _ _ _ => rfl) hc hd
  · exact neB h8 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neB h9 (fun _ _ _ _ => rfl) hc hd
  · exact neB h10 (fun _ _ _ _ => rfl) hc hd

theorem nodup_blockersB (m : ℕ) : (blockersB m).Nodup := by
  obtain ⟨h1, h2, -⟩ := chk_sepB
  rw [blockersB, List.nodup_append]
  refine ⟨nodup_famB (List.nodup_singleton _) h1 m, List.nodup_singleton _, ?_⟩
  intro c hc d hd
  rw [List.mem_singleton] at hd
  exact neB h2 (fun _ _ _ _ => rfl) (inB_fam hc)
    (inB_zero (by rw [hd]; exact List.mem_singleton_self _))

theorem nodup_cellsWB (m : ℕ) : (cellsWB m).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13, h14, h15, h16, h17⟩ := chk_sepB
  obtain ⟨-, -, -, nB, nP, nS⟩ := chk_nodup
  rw [cellsWB, List.nodup_append, List.nodup_append, List.nodup_append]
  have hX : ∀ {c}, c ∈ [cprimeIn.cell] → InB [cprimeIn.cell] (· = 0) c := fun h => inB_zero h
  refine ⟨⟨⟨nB.map (addCell_injective _), nodup_famB nP h14 m, ?_⟩, nS, ?_⟩,
    List.nodup_singleton _, ?_⟩
  · intro c hc d hd
    exact neB h11 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
      (inB_single hc) (inB_fam hd)
  · intro c hc d hd
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact neB h12 (fun _ _ _ _ => rfl) (inB_single hc) (inB_zero hd)
    · exact neB h15 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inB_fam hc) (inB_zero hd)
  · intro c hc d hd
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact neB h13 (fun _ _ _ _ => rfl) (inB_single hc) (hX hd)
    · exact neB h16 (fun _ _ _ _ => rfl) (inB_fam hc) (hX hd)
    · exact neB h17 (fun _ _ _ _ => rfl) (inB_zero hc) (hX hd)

/-- **The blockers and the cells of the walk (with the C' entry) are pairwise
distinct.** -/
theorem nodup_all (n m : ℕ) :
    (blockers n m ++ (walk n m ++ [cprimeIn]).map Entry.cell).Nodup := by
  rw [walk_cells, blockers, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨nodup_blockersA n m, nodup_blockersB m, ?_⟩,
    ⟨nodup_cellsWA n m, nodup_cellsWB m, ?_⟩, ?_⟩
  · intro c hc d hd
    exact cross_ne (Or.inl hc) (Or.inl hd)
  · intro c hc d hd
    exact cross_ne (Or.inr hc) (Or.inr hd)
  · intro c hc d hd
    rw [List.mem_append] at hc hd
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact sepAA hc hd
    · exact cross_ne (Or.inl hc) (Or.inr hd)
    · exact (cross_ne (Or.inr hd) (Or.inl hc)).symm
    · exact sepBB hc hd

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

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

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem P_injective : Function.Injective P := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [P] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

end Tile.Construction.Passes.Out.BtermLiftJ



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

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

/-- Every placement of a pass lies in the `cutVacant` of its entry cut. -/
theorem passSchedule_mem_cutVacant {d : ℕ} {L : Type*} [DecidableEq L]
    (D : Driver d L) (S : System d L) (s : D.State) (b : Bool) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ D.passSchedule S s (b :: w)) :
    pl.position ∈ D.cutVacant s b w := by
  obtain ⟨t, ht, m, hm, rfl⟩ := (D.mem_passSchedule S s (b :: w) pl).mp hpl
  refine Finset.mem_union_left _ (mem_listUnion.mpr ⟨t, ht, ?_⟩)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem hm))

/-- The probe pass of row `k` lies in the initial reserve when `k ≤ val ds`. -/
theorem probe_mem_reserve (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (k : ℕ) (hk : k ≤ val ds) (pl : S.Placement)
    (hpl : pl ∈ (rowDriver C M ds k).passSchedule S pInitial
      (probeWord (rowWord ds k))) :
    pl.position ∈ initialVacantReserve S C M ds := by
  rw [probeWord_eq_cons_tail] at hpl
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, ?_, ?_⟩)
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  · exact passSchedule_mem_cutVacant _ S _ _ _ pl hpl

/-- The reset of row `k` lies in the initial reserve when `k < val ds`. -/
theorem reset_mem_reserve (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (k : ℕ) (hk : k < val ds) (pl : S.Placement)
    (hpl : pl ∈ resetScheduleAt S (rowOffset C M ds k) (rowParity k)
      (probeTail ds k).length) :
    pl.position ∈ initialVacantReserve S C M ds := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, ?_, ?_⟩)
  · exact Finset.mem_range.mpr hk
  · exact Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_map_of_mem hpl))

/-- Every placement of the chronological prefix up to row `k ≤ val ds`
writes an initial vacancy. -/
theorem entrySchedule_mem_initialVacNeed (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) :
    ∀ k, k ≤ val ds → ∀ pl ∈ entrySchedule S C M ds k,
      pl.position ∈ initialVacNeed S C M ds
  | 0, _, pl, hpl => by
      simp only [entrySchedule, List.mem_map] at hpl
      obtain ⟨m, hm, rfl⟩ := hpl
      refine Finset.mem_union_left _ (List.mem_toFinset.mpr ?_)
      exact List.mem_map.mpr ⟨m, List.mem_append_left _ hm, rfl⟩
  | k + 1, hk, pl, hpl => by
      simp only [entrySchedule, roundSchedule, List.mem_append] at hpl
      rcases hpl with hpl | hpl | hpl
      · exact entrySchedule_mem_initialVacNeed S C M ds k (by omega) pl hpl
      · exact Finset.mem_union_right _
          (probe_mem_reserve S C M ds k (by omega) pl hpl)
      · exact Finset.mem_union_right _
          (reset_mem_reserve S C M ds k (by omega) pl hpl)

/-- Every placement of the complete schedule writes an initial vacancy. -/
theorem completeSchedule_mem_initialVacNeed (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (pl : S.Placement) (hpl : pl ∈ completeSchedule S C M ds) :
    pl.position ∈ initialVacNeed S C M ds := by
  simp only [completeSchedule, List.mem_append] at hpl
  rcases hpl with hpl | hpl
  · exact entrySchedule_mem_initialVacNeed S C M ds (val ds) le_rfl pl hpl
  · exact Finset.mem_union_right _
      (probe_mem_reserve S C M ds (val ds) le_rfl pl hpl)

end Tile.Construction.Prefix.ProbeTailSchedVacNeed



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

-- source: Tile.Construction.Return.CdNativeJ
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdNativeJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime

open Tile.Construction.Passes.Out.BtermLiftJ (Pt dv mv P P_injective GoodStep GoodRoute walk blk)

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

theorem eq_add_sh {c c' : Pt} {k k' : ℕ} (h : c + sh k = c' + sh k') :
    c.1 + 32 * (k : ℤ) = c'.1 + 32 * (k' : ℤ) ∧ c.2.1 = c'.2.1 ∧ c.2.2 = c'.2.2 := by
  obtain ⟨a, b, z⟩ := c
  obtain ⟨a', b', z'⟩ := c'
  simp only [sh, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h
  exact ⟨by omega, h.2.1, h.2.2⟩

theorem nodup_shift (l : List Pt) (s : Pt) (h : l.Nodup) : (l.map (· + s)).Nodup :=
  h.map (add_left_injective s)

/-- Two period cells at anchors `k > j` never meet. -/
theorem per_sep {c c' : Pt} (hc : c ∈ perC) (hc' : c' ∈ perC) {j k : ℕ} (hjk : j < k) :
    c + sh k ≠ c' + sh j := by
  intro h
  obtain ⟨e1, -, e3⟩ := eq_add_sh h
  obtain ⟨b1, b2, -, -, b5, -⟩ := per_geom.2 c hc
  obtain ⟨b1', b2', -, -, -, b6'⟩ := per_geom.2 c' hc'
  have hjk' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk
  have f1 := b5 (by omega)
  have f2 := b6' (by omega)
  omega

/-- A head cell at anchor `k` never meets a period cell at anchor `j ≤ k`. -/
theorem head_per_sep {h c : Pt} (hh : h ∈ headC) (hc : c ∈ perC) {j k : ℕ} (hjk : j ≤ k) :
    h + sh k ≠ c + sh j := by
  intro he
  rcases Nat.lt_or_ge j k with hjk' | hjk'
  · obtain ⟨e1, -, -⟩ := eq_add_sh he
    obtain ⟨h1, h2, -⟩ := head_geom.2.1 h hh
    obtain ⟨b1, b2, -⟩ := per_geom.2 c hc
    have : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk'
    omega
  · have hjk2 : j = k := le_antisymm hjk hjk'
    subst hjk2
    have := add_right_cancel he
    subst this
    exact head_geom.2.2.2.2.2.1 h hh hc

/-- A head cell never meets a tail cell. -/
theorem head_tail_sep {h t : Pt} (hh : h ∈ headC) (ht : t ∈ tailC) (k : ℕ) :
    h + sh k ≠ t + sh 0 := by
  intro he
  by_cases hk : k = 0
  · subst hk
    have := add_right_cancel he
    subst this
    exact head_geom.2.2.2.2.2.2 h hh ht
  · obtain ⟨e1, -, -⟩ := eq_add_sh he
    obtain ⟨h1, h2, -⟩ := head_geom.2.1 h hh
    obtain ⟨t1, -⟩ := tail_geom.2 t ht
    have : (1 : ℤ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    push_cast at e1
    omega

/-- A period cell never meets a tail cell. -/
theorem per_tail_sep {c t : Pt} (hc : c ∈ perC) (ht : t ∈ tailC) (j : ℕ) :
    c + sh j ≠ t + sh 0 := by
  intro he
  obtain ⟨-, e2, -⟩ := eq_add_sh he
  obtain ⟨-, -, b3, -⟩ := per_geom.2 c hc
  obtain ⟨-, -, t3, -⟩ := tail_geom.2 t ht
  omega

theorem persC_nodup : ∀ k, (persC k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [persC]
    refine (nodup_shift _ _ per_geom.1).append (persC_nodup k) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, hj, c', hc', he⟩ := mem_persC hb
    exact per_sep hc hc' (Nat.lt_succ_of_le hj) he

/-- **The route visits distinct cells** (the gate included), for every `k`. -/
theorem cellsK_nodup (k : ℕ) : (cellsK k).Nodup := by
  have hH := nodup_shift _ (sh k) head_geom.1
  have hT := nodup_shift _ (sh 0) tail_geom.1
  have hPT : (persC k ++ tailC.map (· + sh 0)).Nodup := by
    refine (persC_nodup k).append hT ?_
    intro a ha hb
    obtain ⟨j, -, -, c, hc, rfl⟩ := mem_persC ha
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hb
    exact per_tail_sep hc ht j he.symm
  refine hH.append hPT ?_
  intro a ha hb
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨j, -, hj, c, hc, he⟩ := mem_persC hb
    exact head_per_sep hh hc hj he
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp hb
    exact head_tail_sep hh ht k he.symm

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

theorem offN_eq (k : Fin 55) : offN k.val = apexOff k := by
  unfold offN apexOff
  by_cases h : k.val ≤ 18
  · simp [h]
  · simp [h, k.isLt]

/-- The bridge cells (and the centre) are distinct. -/
theorem offN_inj {a b : ℕ} (ha : a ≤ 55) (hb : b ≤ 55) (h : offN a = offN b) : a = b := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  unfold offN at h0 h1
  split_ifs at h0 h1 <;> simp_all <;> omega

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

-- source: Tile.Construction.Native.GateFibre4
section

open Tile.Construction.Return.CdNativeJ (gateTile cellsK cdOff headC perC tailC persC mem_persC)

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Native.GateFibre4

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Return.RetNativeJ (rotD refRet retRows)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Labels.CDprime (Port sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (P Pt)

section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

section Gate

end Gate

section Apart

open Tile.Construction.Return.WinnerReturnForced (walk cellsWA cellsWB binCells bPCells bstopCells addCell aAnchor bAnchor famB mem_cellsWA inB_single inB_fam inB_zero)

open Tile.Construction.Probe.RegionBounds (boxB_mem box_h box_aP box_astop box_bin box_bP box_bstop)

open Tile.Construction.Return.Generated (cellPos cprimeIn)

/-- **Every RET walk cell has `x ≥ -2` and `-1 ≤ z ≤ 12`** (template boxes of
`Tile.Construction.Probe.RegionBounds`; the C′ entry `(-3, -4, 12)` is not a walk cell). -/
theorem walk_bounds {n m : ℕ} {en : Tile.Construction.Return.Generated.Entry}
    (hen : en ∈ walk n m) : -2 ≤ en.cell.1 ∧ -1 ≤ en.cell.2.2 ∧ en.cell.2.2 ≤ 12 := by
  have h := Tile.Construction.Return.WinnerReturnForced.walk_cells n m
  have hW : cellsWA n m ++ cellsWB m = (cellsWA n m ++ (binCells.map (addCell (bAnchor m)) ++
      famB bPCells m ++ bstopCells)) ++ [cprimeIn.cell] := by
    simp only [cellsWB, List.append_assoc]
  rw [hW, List.map_append, List.map_cons, List.map_nil] at h
  have h2 := List.append_cancel_right h
  have hc : en.cell ∈ (walk n m).map
      Tile.Construction.Return.Generated.Entry.cell := List.mem_map_of_mem hen
  rw [h2] at hc
  have hm : (0 : ℤ) ≤ m := by positivity
  rcases List.mem_append.mp hc with hc | hc
  · rcases mem_cellsWA hc with ⟨a, ha, x, hx, he⟩ | ⟨a, ha, x, hx, he⟩ | ⟨a, ha, x, hx, he⟩
    · have := boxB_mem box_h hx
      rw [he]; simp only [addCell, aAnchor]; omega
    · have := boxB_mem box_aP hx
      rw [he]; simp only [addCell, aAnchor]; omega
    · have := boxB_mem box_astop hx
      rw [he]; simp only [addCell, aAnchor]; omega
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨a, -, x, hx, he⟩ := inB_single hc
        have := boxB_mem box_bin hx
        rw [he]; simp only [addCell, bAnchor]; omega
      · obtain ⟨a, -, x, hx, he⟩ := inB_fam hc
        have := boxB_mem box_bP hx
        rw [he]; simp only [addCell, bAnchor]; omega
    · obtain ⟨a, -, x, hx, he⟩ := inB_zero hc
      have := boxB_mem box_bstop hx
      rw [he]; simp only [addCell, bAnchor]; omega

/-- The first five C′ cells sit at `z = -2`, `x = -3`; every other head cell has `z ≥ -1`
(fixed local piece). -/
theorem head_low : ∀ c ∈ headC, -1 ≤ c.2.2 ∨ (c.2.2 = -2 ∧ c.1 = -3) := by decide

/-- Every D′ period cell has `z ≥ -1` (fixed local piece). -/
theorem per_low : ∀ c ∈ perC, -1 ≤ c.2.2 := by decide

/-- **The C′/D′ cells of station `k`** have `z ≥ -1`, or `z = -2` at `x = 32k - 3`. -/
theorem cellsK_low (k : ℕ) :
    ∀ c ∈ cellsK k, -1 ≤ c.2.2 ∨ (c.2.2 = -2 ∧ c.1 = 32 * (k : ℤ) - 3) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have := head_low h hh
    obtain ⟨x, y, z⟩ := h
    simp [Tile.Construction.Return.CdNativeJ.sh] at this ⊢
    omega
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, -, -, c0, hc0, rfl⟩ := mem_persC hc
    have := per_low c0 hc0
    obtain ⟨x, y, z⟩ := c0
    simp [Tile.Construction.Return.CdNativeJ.sh] at this ⊢
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have := (Tile.Construction.Return.CdNativeJ.tail_geom.2 t ht).2.2.2
    obtain ⟨x, y, z⟩ := t
    simp [Tile.Construction.Return.CdNativeJ.sh] at this ⊢
    omega

open Tile.Construction.Model.ServiceInstallLayout (incoming destination_incoming opp gX gY)

open Tile.Construction.Intake.Lane (laneCell lanePt)

end Apart

section Recv

open Tile.Construction.Return.Generated (inventoryTileAt)

end Recv

end

end Tile.Construction.Native.GateFibre4

end



end

-- source: Tile.Construction.Native.ApexGeometryReduction
section

set_option autoImplicit false

namespace Tile.Construction.Native.ApexGeometryReduction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.IntakeSeparation (apexLocal)

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Model.ServiceInstallLayout (incoming)

open Tile.Construction.Prefix.ReaderRetFrame (qFrame)

open Tile.Construction.Native.ProbeTailLawU (refP5)

/-- Existing scale arithmetic supplies this bound uniformly, including n=0. -/
theorem native_height_lower (n : ℕ) : 16 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have h := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  change Tile.Construction.Model.Scale.passRows n + 16 ≤
      Tile.Construction.Model.Scale.heightR5 n at h
  omega

end Tile.Construction.Native.ApexGeometryReduction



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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every structural CHAIN move is a lane-box point (`walkMovesS_pos`,
`walk_key`, `Tile.Construction.Native.Writers.chain_inBox`). -/
theorem walk_inBox (n : ℕ) (s : Fin 4) {mv : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (h : mv ∈ Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS s
        (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n) 0
        mv.1 := by
  have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS s
      (Tile.Construction.Model.PayloadScale.r5C n)
      (Tile.Construction.Model.PayloadScale.r5M n)).map Prod.fst := List.mem_map_of_mem h
  rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
  obtain ⟨e,he,hk⟩ := Tile.Construction.Probe.RegionBounds.walk_key hmv'
  have hbox := (Tile.Construction.Native.Writers.chain_inBox he).1
  have hpt : mv.1 = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
    rw [← hk, ← heq]
    funext i
    fin_cases i <;> rfl
  rw [hpt]
  exact hbox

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

theorem hC_r5 (n : ℕ) : ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 2 = Lz n := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

/-- The source station origin of column `j` is `32 j` east of the first station. -/
theorem q6_station_coords (L j : ℕ) (hj : j < L) (p : Position 3) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 0 =
        p 0 + 32 * j ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 1 =
        p 1 ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 2 =
        p 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = j + 1 + k := ⟨L - j - 1, by omega⟩
  have e1 : j + 1 + k - 1 = j + k := by omega
  have e2 : j + k - j = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp [Tile.Construction.Prefix.PrefixReader.q6serDriver, Tile.Checker.TreeStock.pos] <;> ring

end Q6

end

end Tile.Construction.Intake.ReceiverCube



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

/-- The centre is in no turned band. -/
theorem centre_not_band (k : Fin 4) (u : Tile.Construction.Model.Scale.Pt) (hu : Band u) :
    ((0, 0, -14) : Tile.Construction.Model.Scale.Pt) ≠ rotSide k u := by
  obtain ⟨ux, uy, uz⟩ := u
  obtain ⟨hu1, hu2⟩ := hu
  simp only at hu1 hu2
  fin_cases k <;> simp [rotSide] <;> omega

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

/-- A lane point with `q₀ ≤ 32L+17` and `q₁ < 17h+56` is in the turned band. -/
theorem lane_band (context : ReceiverContext code) (q : Position 3)
    (hx : q 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz code.tiles.length + 17)
    (hy : q 1 < 17 * Tile.Construction.Chain.RetentionHome.hz code.tiles.length + 56) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
          context.receiver)
        (rotSide (opp context.side) u) := by
  refine ⟨_, ⟨?_, ?_⟩, place_eq_at context q⟩ <;> simp only [gX, gY] <;> omega

theorem q6_band (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.q6 column index)).1 =
        at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧ ((context.q6Moves column).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.q6Moves column, m = (context.q6Moves column).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩,⟨z0,z1⟩⟩ := q6Piece_bounds context.original.bits context.word_eq
    context.fields.fields_length column.val column.isLt hmv
  obtain ⟨c0,c1,c2⟩ := q6_station_coords context.original.bits.length column.val column.isLt mv.1
  have hlen : context.original.bits.length = Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length + 2 := by
    rw [context.word_eq, ← receiverC_eq]
    exact context.fields.full_length
  have hcol := column.isLt
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  obtain ⟨-, -, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  apply lane_band
  · rw [c0]; unfold Tile.Construction.Chain.RetentionHome.Lz; push_cast [← hC]; omega
  · rw [c1]; omega

theorem chain_band (context : ReceiverContext code) (index : Fin context.chainMoves.length) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.chain index)).1 =
        at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧ (context.chainMoves.get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.chainMoves, m = context.chainMoves.get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq] at hmv
  have hbox := walk_inBox _ _ hmv
  have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS context.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)).map
        Prod.fst := List.mem_map_of_mem hmv
  rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
  obtain ⟨e,he,hk⟩ := Tile.Construction.Probe.RegionBounds.walk_key hmv'
  have hpt : mv.1 = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
    rw [← hk, ← heq]
    funext i
    fin_cases i <;> rfl
  have hb := Tile.Construction.Probe.ScheduleIdx.chainIdx_bound _ _
      (Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length)
    e he
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  obtain ⟨-, hLh, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  have hy := hbox.y_hi
  apply lane_band
  · rw [hpt, Tile.Construction.Intake.LaneExtra.keyPos_0]; unfold
      Tile.Construction.Chain.RetentionHome.Lz; push_cast [← hC]; omega
  · push_cast at hy; omega

/-- A complete-chronology position is in the band rectangle `q₀ ≤ 32L+1`, `q₁ ≤ 17h+55`
(`schedCell_bounds`, `schedCell_yz`). -/
theorem complete_band (n : ℕ) {p : Position 3}
    (hp : p ∈ (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule
        Tile.Construction.Probe.Instance.probeSystem
      (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe n)).map
        (·.position)) :
    p 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 1 ∧ p 1 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 55 := by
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

theorem completeS_band (n : ℕ) (S : System 3 String) (s : Fin 4) {p : Position 3}
    (hp : p ∈ (Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe n)).map (·.position)) :
    p 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 1 ∧ p 1 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 55 := by
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions S
      Tile.Construction.Probe.Instance.probeSystem] at hp
  exact complete_band n hp

theorem probe_band (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.probe row index)).1 =
        at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      ((context.probeMoves hcode hseed row).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.probeMoves hcode hseed row,
      m = (context.probeMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow : row.val < Tile.Construction.Probe.Word.val context.fields.ds + 1 := by
    have h := row.isLt
    simp only [ReceiverContext.height, receiverHeight_eq] at h
    rw [context.probe_eq, receiverProbe_eq, Tile.Construction.Intake.TailRuns.val_seedProbe]
    exact h
  have hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS
      (simulator code hcode hseed) context.side
      context.C context.M context.fields.ds :=
    probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
  rw [show context.C = Tile.Construction.Model.PayloadScale.r5C _ from receiverC_eq _,
    show context.M = Tile.Construction.Model.PayloadScale.r5M _ from receiverM_eq _,
        context.probe_eq,
    receiverProbe_eq] at hmem
  obtain ⟨hx,hy⟩ := completeS_band _ _ _ (List.mem_map_of_mem hmem)
  exact lane_band context _ (by omega) (by omega)

theorem reset_band (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.reset row index)).1 =
        at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      ((context.resetMoves hcode hseed row).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.resetMoves hcode hseed row,
      m = (context.resetMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.resetMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow := row.isLt
  simp only [ReceiverContext.C, ReceiverContext.M, receiverC_eq, receiverM_eq, context.probe_eq,
    receiverProbe_eq] at hpl
  simp only [ReceiverContext.height, receiverHeight_eq] at hrow
  rw [← Tile.Construction.Intake.TailRuns.val_seedProbe] at hrow
  have hmem := reset_mem_completeS _ _ _ _ _ _ hrow pl hpl
  obtain ⟨hx,hy⟩ := completeS_band _ _ _ (List.mem_map_of_mem hmem)
  exact lane_band context _ (by omega) (by omega)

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

theorem apex_band (context : ReceiverContext code) (index : Fin 55) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.apex index)).1 =
        at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      Position.translate (context.centre hcode hseed)
    (Tile.Construction.Return.RetNativeJ.rotP 2 context.side
        (Tile.Construction.Intake.TailConcrete.apexOff index)) = _
  have hoff := Tile.Construction.Native.ZoneTable.apexOff_bounds index
  have hz : Tile.Construction.Intake.TailConcrete.apexOff index 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  refine ⟨(Tile.Construction.Intake.TailConcrete.apexOff index 0,
      Tile.Construction.Intake.TailConcrete.apexOff index 1, -14),
    ⟨?_, ?_⟩, ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · rw [Position.translate, add_comm, ← Position.translate, context_centre,
      translate_centre_eq_at, rotP_flat context.side _ hz]

/-- **Every non-claim intake role is in its side's turned band.** -/
theorem intake_band (context : ReceiverContext code) (r : ReceiverRole hcode hseed context)
    (hi : IsIntake r) (hnc : ¬IsClaim r) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      r.move.1 = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
          context.receiver)
        (rotSide (opp context.side) u) := by
  cases r with
  | q6 column index => exact q6_band context column index
  | chain index => exact chain_band context index
  | probe row index => exact probe_band context row index
  | reset row index => exact reset_band context row index
  | apex index => exact apex_band context index
  | claim => exact (hnc trivial).elim
  | ret index => exact hi.elim
  | cd index => exact hi.elim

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

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at at_inj claim_at rotP_flat)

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

theorem place_coords (context : ReceiverContext code) {q q' : Position 3}
    (h : context.place q = context.place q') : q 0 = q' 0 ∧ q 1 = q' 1 ∧ q 2 = q' 2 := by
  have := place_inj context h
  subst this
  exact ⟨rfl, rfl, rfl⟩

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

/-- A RET site is the lane point of a native RET walk cell. -/
theorem ret_site (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    ∃ en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length),
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret index)).1 =
        context.place (Position.translate
          (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
              (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
          (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  show ∃ en ∈ _, ((context.retMoves hcode hseed).get index).1 = _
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
  exact ⟨en, hen, rfl⟩

/-- A CD site is the lane point of a C′/D′ cell. -/
theorem cd_site (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) :
    ∃ c ∈ Tile.Construction.Return.CdNativeJ.cellsK (Tile.Construction.Model.PayloadScale.r5C
        code.tiles.length -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length),
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 =
        context.place (Position.translate
          (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
              (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
          (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
              (Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
            Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
                (Tile.Construction.Passes.Out.BtermLiftJ.P c))) := by
  show ∃ c ∈ _, ((context.cdMoves hcode hseed).get index).1 = _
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
  exact ⟨c, hc, rfl⟩

theorem height_pos (n : ℕ) : 1 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have := Tile.Construction.Native.ApexGeometryReduction.native_height_lower n
  omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Intake.Functional
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Functional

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

/-- The apex offset is injective on `Fin 55`. -/
theorem apex_index_inj (k l : Fin 55)
    (h : Tile.Construction.Intake.TailConcrete.apexOff k =
        Tile.Construction.Intake.TailConcrete.apexOff l) : k = l := by
  have hn : Tile.Construction.Intake.TailRuns.offN k.val =
      Tile.Construction.Intake.TailRuns.offN l.val := by
    rw [Tile.Construction.Intake.TailRuns.offN_eq k, Tile.Construction.Intake.TailRuns.offN_eq l]
    exact h
  exact Fin.ext (Tile.Construction.Intake.TailRuns.offN_inj (Nat.le_of_lt k.isLt)
      (Nat.le_of_lt l.isLt) hn)

/-- **Q6 misses every APEX site.** -/
theorem q6_ne_apex (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) (k : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.q6 column index)).1 ≠
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.apex k)).1 := by
  show ((context.q6Moves column).get index).1 ≠
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
      (.apex k)).1
  intro h
  obtain ⟨m, hm, hmeq⟩ : ∃ m ∈ context.q6Moves column,
      m = (context.q6Moves column).get index := ⟨_, List.get_mem _ _, rfl⟩
  rw [← hmeq] at h
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane] at h
  have hq := Tile.Construction.Intake.OwnIntakeRet.place_inj context h
  have h1 := congrFun hq 1
  obtain ⟨-, c1, -⟩ := q6_station_coords context.original.bits.length column.val
    column.isLt mv.1
  obtain ⟨-, ⟨-, hh⟩, -⟩ := q6Piece_bounds context.original.bits context.word_eq
    context.fields.fields_length column.val column.isLt hmv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1
  rw [c1] at h1
  have hb := Tile.Construction.Native.ZoneTable.apexOff_bounds k
  have hz1 : (1 : ℤ) ≤ hz code.tiles.length := by
    rw [Tile.Construction.Chain.RetentionHome.hz]
    exact_mod_cast Tile.Construction.Intake.OwnIntakeRet.height_pos code.tiles.length
  omega

/-- **Q6 misses the claim site.** -/
theorem q6_ne_claim (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.q6 column index)).1 ≠
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        .claim).1 := by
  show ((context.q6Moves column).get index).1 ≠
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
      .claim).1
  intro h
  obtain ⟨m, hm, hmeq⟩ : ∃ m ∈ context.q6Moves column,
      m = (context.q6Moves column).get index := ⟨_, List.get_mem _ _, rfl⟩
  rw [← hmeq] at h
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Intake.OwnIntakeRet.claim_lane] at h
  have hq := Tile.Construction.Intake.OwnIntakeRet.place_inj context h
  have h1 := congrFun hq 1
  obtain ⟨-, c1, -⟩ := q6_station_coords context.original.bits.length column.val
    column.isLt mv.1
  obtain ⟨-, ⟨-, hh⟩, -⟩ := q6Piece_bounds context.original.bits context.word_eq
    context.fields.fields_length column.val column.isLt hmv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1
  rw [c1] at h1
  have hz1 : (1 : ℤ) ≤ hz code.tiles.length := by
    rw [Tile.Construction.Chain.RetentionHome.hz]
    exact_mod_cast Tile.Construction.Intake.OwnIntakeRet.height_pos code.tiles.length
  omega

/-- **The APEX family misses the claim site.** -/
theorem apex_ne_claim (context : ReceiverContext code) (k : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.apex k)).1 ≠
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        .claim).1 := by
  intro h
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane,
      Tile.Construction.Intake.OwnIntakeRet.claim_lane] at h
  have hq := Tile.Construction.Intake.OwnIntakeRet.place_inj context h
  have h1 := congrFun hq 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1
  have hb := Tile.Construction.Native.ZoneTable.apexOff_bounds k
  omega

end

end Tile.Construction.Intake.Functional



end

-- source: Tile.Construction.Return.RetCdFunctional
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetCdFunctional

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.OwnIntakeRet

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

section Ret

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

theorem cellPos_injective : Function.Injective Tile.Construction.Return.Generated.cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [cellPos_zero, cellPos_zero] at h0
  rw [cellPos_one, cellPos_one] at h1
  rw [cellPos_two, cellPos_two] at h2
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only at h0 h1 h2
  rw [h0, h1, h2]

/-- RET sites are pairwise distinct. -/
theorem ret_pos_nodup (context : ReceiverContext code) :
    ((context.retMoves hcode hseed).map Prod.fst).Nodup := by
  unfold ReceiverContext.retMoves
  simp only [schedR, mv, List.map_map]
  have hall := nodup_all (context.retWidth) (context.height)
  rw [List.nodup_append] at hall
  have hw : ((walk context.retWidth context.height).map Entry.cell).Nodup := by
    have h := hall.2.1
    rw [List.map_append] at h
    exact (List.nodup_append.mp h).1
  have hinj : Function.Injective fun c : Tile.Construction.Return.Generated.Cell =>
      (context.retFrame hcode hseed).ρ (cellPos c) :=
    (context.retFrame hcode hseed).inj.comp cellPos_injective
  have heq : (walk context.retWidth context.height).map
      (Prod.fst ∘ Tile.Construction.Passes.Choice.mapMoveR (context.retFrame hcode hseed).ρ
        (Tile.Construction.Return.RetResidue.fS 2 context.side) ∘ decodeEntry) =
      ((walk context.retWidth context.height).map Entry.cell).map
        (fun c => (context.retFrame hcode hseed).ρ (cellPos c)) := by
    simp only [List.map_map]
    rfl
  rw [heq]
  exact hw.map hinj

/-- A RET site is no CD site. -/
theorem ret_ne_cd (context : ReceiverContext code)
    (i : Fin (context.retMoves hcode hseed).length) (j : Fin (context.cdMoves hcode hseed).length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret i)).1 ≠
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd j)).1 := by
  obtain ⟨en, hen, he⟩ := ret_site context i
  obtain ⟨c, hc, hc'⟩ := cd_site context j
  rw [he, hc']
  intro h
  obtain ⟨h0, -, h2⟩ := place_coords context h
  have hw := Tile.Construction.Native.GateFibre4.walk_bounds hen
  have hlow := Tile.Construction.Native.GateFibre4.cellsK_low _ c hc
  have c0 := Tile.Construction.Return.Generated.cellPos_zero en.cell
  have c2 := Tile.Construction.Return.Generated.cellPos_two en.cell
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length)
    exact_mod_cast this
  obtain ⟨x, y, z⟩ := c
  simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
      Tile.Construction.Passes.Out.BtermLiftJ.P,
    Tile.Checker.TreeStock.pos, c0, c2] at h0 h2 hlow
  omega

end Ret

section Cd

open Tile.Construction.Return.CdNativeJ

theorem cdPlace_injective (context : ReceiverContext code) :
    Function.Injective (context.cdPlace hcode hseed) := by
  intro a b h
  unfold ReceiverContext.cdPlace at h
  have := (context.retFrame hcode hseed).inj h
  simpa [Position.translate] using this

/-- CD sites are pairwise distinct. -/
theorem cd_pos_nodup (context : ReceiverContext code) :
    ((context.cdMoves hcode hseed).map Prod.fst).Nodup := by
  unfold ReceiverContext.cdMoves
  have h1 : (cdFullJ (Tile.Construction.Native.BoardS.nativeCd context.side)
      (context.cdPlace hcode hseed)
      context.cdWidth).map Prod.fst =
      routeJ (Tile.Construction.Native.BoardS.nativeCd context.side) (context.cdPlace hcode hseed)
          context.cdWidth ++
        [gateJ (Tile.Construction.Native.BoardS.nativeCd context.side)
            (context.cdPlace hcode hseed)] := by
    simp [cdFullJ, cdSchedJ, List.map_map, Function.comp_def]
  rw [h1, routeJ_cells]
  exact (cellsK_nodup _).map ((cdPlace_injective context).comp
      Tile.Construction.Passes.Out.BtermLiftJ.P_injective)

end Cd

end

end Tile.Construction.Return.RetCdFunctional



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

open Tile.Construction.Native.ProbeTailLawU (refP5)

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

theorem intakeRoles_eq (c : ReceiverContext code) :
    intakeRoles hcode hseed c =
      q6Roles hcode hseed c ++ (p5Roles hcode hseed c ++
          (apexRoles hcode hseed c ++ [.claim])) := by
  unfold intakeRoles q6Roles p5Roles apexRoles
  simp only [List.append_assoc]

theorem mem_q6Roles {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hr : r ∈ q6Roles hcode hseed c) :
    ∃ column index, r = .q6 column index := by
  unfold q6Roles at hr
  obtain ⟨column, -, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨index, -, rfl⟩ := List.mem_map.mp hr
  exact ⟨column, index, rfl⟩

theorem p5_not_claim {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hr : r ∈ p5Roles hcode hseed c) : ¬IsClaim r := by
  intro hcl
  cases r with
  | claim =>
    unfold p5Roles resetRolesAt at hr
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨_, h⟩ | ⟨row, h⟩
    · cases h
    · split_ifs at h <;> simp_all
  | _ => exact hcl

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

/-- A P5 site is the lane point of a numeric complete-schedule cell. -/
theorem p5_local (c : ReceiverContext code) {r : ReceiverRole hcode hseed c}
    (hr : r ∈ p5Roles hcode hseed c) :
    ∃ pl ∈ Tile.Construction.Probe.RowsRegionalComplete.completeSchedule refP5 c.C c.M c.fields.ds,
      r.move.1 = c.place pl.position := by
  have hm : r.move ∈ (p5Roles hcode hseed c).map ReceiverRole.move := List.mem_map_of_mem hr
  rw [p5_move] at hm
  obtain ⟨pl, hpl, he⟩ := List.mem_map.mp hm
  have hp := List.mem_map_of_mem (f := fun pl : (simulator code hcode hseed).Placement =>
    pl.position) hpl
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _ refP5] at hp
  obtain ⟨pl0, hpl0, hpos⟩ := List.mem_map.mp hp
  refine ⟨pl0, hpl0, ?_⟩
  rw [← he]
  show c.place pl.position = c.place pl0.position
  rw [hpos]

/-- A Q6 site is the lane point of a cell of the Q6SER schedule on the delivered word. -/
theorem q6_local (c : ReceiverContext code) (column : Fin c.original.bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove} (hm : m ∈ c.q6Moves column) :
    ∃ pl ∈ Tile.Construction.Prefix.ReaderChainMaterial.qSchedule refP5
        (receiverC code.tiles.length) c.original.bits,
      m.1 = c.place pl.position := by
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨pl, hpl, hplpos⟩ := Tile.Construction.Intake.OwnIntakeRet.q6_hit refP5
      (receiverC code.tiles.length)
    c.original.bits c.word_eq c.fields.fields_length column.val column.isLt hmv
  obtain ⟨c0,c1,c2⟩ := q6_station_coords c.original.bits.length column.val column.isLt mv.1
  have hlen : c.original.bits.length = receiverC code.tiles.length + 2 := by
    rw [c.word_eq]
    exact c.fields.full_length
  have hcol := column.isLt
  refine ⟨pl, hpl, ?_⟩
  show c.place _ = _
  congr 1
  rw [hplpos]
  have hsub : ((c.original.bits.length - (column.val + 1) : ℕ) : ℤ) =
      (receiverC code.tiles.length : ℤ) + 1 - column.val := by
    rw [Nat.cast_sub (by omega)]; push_cast; omega
  have e0 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((c.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 0 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        c.original.bits.length column.val) mv.1 0 := by
    rw [c0, hsub]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
    ring
  have e1 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((c.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 1 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        c.original.bits.length column.val) mv.1 1 := by
    rw [c1]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
  have e2 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((c.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 2 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        c.original.bits.length column.val) mv.1 2 := by
    rw [c2]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
  funext i
  fin_cases i
  · exact e0.symm
  · exact e1.symm
  · exact e2.symm

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Apex

theorem q6_ne_p5 (c : ReceiverContext code) {r r' : ReceiverRole hcode hseed c}
    (hr : r ∈ q6Roles hcode hseed c) (hr' : r' ∈ p5Roles hcode hseed c) :
    r.move.1 ≠ r'.move.1 := by
  obtain ⟨column, index, rfl⟩ := mem_q6Roles hr
  obtain ⟨pl, hpl, hpos⟩ := q6_local c column (List.get_mem (c.q6Moves column) index)
  obtain ⟨pl', hpl', hpos'⟩ := p5_local c hr'
  intro h
  change ((c.q6Moves column).get index).1 = _ at h
  rw [hpos, hpos'] at h
  have hx := place_inj c h
  have hdis := Tile.Construction.Prefix.ReaderChainVacancy.delivered_misses_initialVacNeed refP5
    (receiverC code.tiles.length) (receiverM code.tiles.length)
    c.fields.d0 c.fields.d1 c.fields.mark c.fields.counter0 c.fields.fields c.fields.body
    c.fields.ds c.fields.fields_length c.fields.full_length c.fields.probe_length
  have hq : pl.position ∈ Tile.Construction.Prefix.ReaderChainMaterial.qCells refP5
      (receiverC code.tiles.length)
      c.fields.word := by
    rw [← c.word_eq]
    unfold Tile.Construction.Prefix.ReaderChainMaterial.qCells
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hpl)
  have hv := Tile.Construction.Prefix.ProbeTailSchedVacNeed.completeSchedule_mem_initialVacNeed
      refP5 c.C c.M c.fields.ds pl' hpl'
  rw [← hx] at hv
  exact Finset.disjoint_left.mp hdis hq hv

theorem ne_claim (c : ReceiverContext code) (r : ReceiverRole hcode hseed c) (hi : IsIntake r)
    (hnc : ¬IsClaim r) :
    r.move.1 ≠ (ReceiverRole.claim : ReceiverRole hcode hseed c).move.1 := by
  intro hmove
  obtain ⟨u, hu, hp⟩ := Tile.Construction.Intake.Bands.intake_band c r hi hnc
  rw [Tile.Construction.Intake.Bands.claim_at, hp] at hmove
  exact Tile.Construction.Intake.Bands.centre_not_band (opp c.side) u hu
    (Tile.Construction.Intake.Bands.at_inj _ _ hmove).symm

theorem apex_nodup (c : ReceiverContext code) :
    ((apexRoles hcode hseed c).map (fun r => r.move.1)).Nodup := by
  unfold apexRoles
  rw [List.map_map]
  refine List.Nodup.map (fun k l h => ?_) (List.nodup_finRange 55)
  change (ReceiverRole.apex k : ReceiverRole hcode hseed c).move.1 =
    (ReceiverRole.apex l : ReceiverRole hcode hseed c).move.1 at h
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane,
      Tile.Construction.Intake.OwnIntakeRet.apex_lane] at h
  have hq := place_inj c h
  apply Tile.Construction.Intake.Functional.apex_index_inj
  have hk2 : Tile.Construction.Intake.TailConcrete.apexOff k 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  have hl2 : Tile.Construction.Intake.TailConcrete.apexOff l 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  have h0 := congrFun hq 0
  have h1 := congrFun hq 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1
  funext i
  fin_cases i
  · show Tile.Construction.Intake.TailConcrete.apexOff k 0 =
      Tile.Construction.Intake.TailConcrete.apexOff l 0
    omega
  · show Tile.Construction.Intake.TailConcrete.apexOff k 1 =
      Tile.Construction.Intake.TailConcrete.apexOff l 1
    omega
  · show Tile.Construction.Intake.TailConcrete.apexOff k 2 =
      Tile.Construction.Intake.TailConcrete.apexOff l 2
    rw [hk2, hl2]

/-- **The sites of `I(c)` are pairwise distinct.** -/
theorem sites_nodup (c : ReceiverContext code) :
    ((intakeRoles hcode hseed c).map (fun r => r.move.1)).Nodup := by
  have hin : ∀ r ∈ p5Roles hcode hseed c, IsIntake r := fun r hr =>
    Tile.Construction.Intake.Bands.isIntake_of_mem c r (by
      rw [intakeRoles_eq]
      exact List.mem_append_right _ (List.mem_append_left _ hr))
  rw [intakeRoles_eq]
  simp only [List.map_append]
  refine List.nodup_append.mpr ⟨q6_nodup c, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨p5_nodup c, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨apex_nodup c, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      unfold apexRoles at hr
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr
      exact Tile.Construction.Intake.Functional.apex_ne_claim c k
    · intro a ha b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      rw [← List.map_append] at hb
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp hr' with hr' | hr'
      · unfold apexRoles at hr'
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr'
        exact p5_ne_apex c hr k
      · rw [List.mem_singleton] at hr'
        subst hr'
        exact ne_claim c r (hin r hr) (p5_not_claim hr)
  · intro a ha b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rw [← List.map_append, ← List.map_append] at hb
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact q6_ne_p5 c hr hr'
    · obtain ⟨column, index, rfl⟩ := mem_q6Roles hr
      rcases List.mem_append.mp hr' with hr' | hr'
      · unfold apexRoles at hr'
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr'
        exact Tile.Construction.Intake.Functional.q6_ne_apex c column index k
      · rw [List.mem_singleton] at hr'
        subst hr'
        exact Tile.Construction.Intake.Functional.q6_ne_claim c column index

/-- Two intake roles at one site are the same role. -/
theorem role_eq_of_site (c : ReceiverContext code) {r r' : ReceiverRole hcode hseed c}
    (hr : r ∈ intakeRoles hcode hseed c) (hr' : r' ∈ intakeRoles hcode hseed c)
    (h : r.move.1 = r'.move.1) : r = r' :=
  List.inj_on_of_nodup_map (sites_nodup c) hr hr' h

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

open Tile.Construction.Progress.CaseClaimNoEntry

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

theorem retCd_functional (c : ReceiverContext code) (r r' : ReceiverRole hcode hseed c)
    (hr : IsRetCd r) (hr' : IsRetCd r') (hp : r.move.1 = r'.move.1) :
    r.move.2 = r'.move.2 := by
  cases r with
  | ret i =>
    cases r' with
    | ret j => exact congrArg Prod.snd (List.inj_on_of_nodup_map
        (Tile.Construction.Return.RetCdFunctional.ret_pos_nodup c) (List.get_mem _ i)
            (List.get_mem _ j) hp)
    | cd j => exact absurd hp (Tile.Construction.Return.RetCdFunctional.ret_ne_cd c i j)
    | _ => exact hr'.elim
  | cd i =>
    cases r' with
    | ret j => exact absurd hp.symm (Tile.Construction.Return.RetCdFunctional.ret_ne_cd c j i)
    | cd j => exact congrArg Prod.snd (List.inj_on_of_nodup_map
        (Tile.Construction.Return.RetCdFunctional.cd_pos_nodup c) (List.get_mem _ i)
            (List.get_mem _ j) hp)
    | _ => exact hr'.elim
  | _ => exact hr.elim

theorem receiver_consistent_proof (c : ReceiverContext code) :
    SiteConsistent ((receiverRoles (hcode := hcode) (hseed := hseed) c).map ReceiverRole.move) := by
  intro a ha b hb hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
  rcases receiverRoles_cases c r hr with hr | hr
  · rcases receiverRoles_cases c r' hr' with hr' | hr'
    · have he := Tile.Construction.Intake.Sites.role_eq_of_site c hr hr' hp
      exact congrArg (fun r => r.move.2) he
    · exact False.elim (retCd_ne_intake c r' r hr'
        (Tile.Construction.Intake.Bands.isIntake_of_mem c r hr) hp.symm)
  · rcases receiverRoles_cases c r' hr' with hr' | hr'
    · exact False.elim (retCd_ne_intake c r r' hr
        (Tile.Construction.Intake.Bands.isIntake_of_mem c r' hr') hp)
    · exact retCd_functional c r r' hr hr' hp

end

end Tile.Construction.Intake.DesiredTakeContinuation



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.DesiredTakeContinuation in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Progress.CaseEntry in
open Tile.Construction.Progress.CaseHeadNoClaim in
open Tile.Construction.Intake.Chain in
open Tile.Construction.Progress.ColoredOneStep in
open Tile.Construction.Progress.CaseClaimNoEntry in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (c : ReceiverContext code),
    SiteConsistent ((receiverRoles (hcode := hcode) (hseed := hseed) c).map ReceiverRole.move) :=
  @Tile.Construction.Intake.DesiredTakeContinuation.receiver_consistent_proof
end
