-- Prove2me | solution 1 for Tile.Construction.Return.KeyedReturnLinks.fup_seam
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T21:12:57.443856+00:00
-- url     : https://prove2.me/submissions/42db18ff-1b97-438b-9129-f37e69d59585

import Definitions.hex_0b.hex_27.Def_Tile_Construction_Passes_Fup_G4Faces
import Theorems.hex_5a.hex_a4.Thm_Tile_Construction_Passes_Fup_G4Codec_enc0_spec
import Definitions.hex_94.hex_15.Def_Tile_Construction_Return_OrderedMerge_grp
import Definitions.hex_aa.hex_e6.Def_Tile_Construction_Passes_Fup_TypedRows
import Theorems.hex_30.hex_87.Thm_Tile_Construction_Passes_Fup_Tables_stationTable_head
import Definitions.hex_90.hex_7e.Def_Tile_Construction_Transport_TrunkTraces_part2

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

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Checker.TreeStock
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

variable (N : ℕ)

variable {N}

namespace Stock

variable (s : Stock)

/-- Case analysis over the six directions of the cubic grid. -/
theorem dir_cases (P : Direction 3 → Prop) (h1 : P xm) (h2 : P xp) (h3 : P ym) (h4 : P yp)
    (h5 : P zm) (h6 : P zp) : ∀ d, P d := by
  rintro ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

variable {s}

variable (s)

variable {s}

variable (s)

variable {s}

end Stock

end Tile.Checker.TreeStock



end

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

end Tile.Construction.Family.SelectKeyedRoute



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem tile_face_opp (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e).opposite = (t e.opposite).map (label j) := by
  rw [← turnJ_opp, tile_face]

end Tile.Construction.Family.OwnedFrame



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

/-- Neighbours are unit steps. -/
theorem nbr_P (c : Pt) (d : Direction 3) : nbr (P c) d = P (mv c d) := by
  obtain ⟨a, s⟩ := d
  funext i
  simp only [nbr, Position.translate, Direction.step, P, mv, dv]
  fin_cases a <;> cases s <;> fin_cases i <;>
    simp [AxisSign.coefficient, add_comm]

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Fup.G4Codec
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)

open Tile.Construction.Passes.Lift.Lft1Control (step)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)

open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs)

open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs routeLabs)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP)

/-- A non-launch label in pass `j` is `pass j` of it. -/
theorem passLab_of (j : Fin 9) (x : FLab) (hl : isLaunch x = false) : passLab j x = .pass j x := by
  rcases x with g | ⟨p, k, l⟩
  · rfl
  · cases l <;> first | rfl | (cases hl)

end Tile.Construction.Passes.Fup.G4Codec



end

-- source: Tile.Construction.Passes.Fup.G4Rows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Rows

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch passLab_of parityBit enc0_spec)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Length (templates0_length)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem getD_eq' {α : Type} (L : List α) (s : ℕ) (d : α) : L.getD s d = (L[s]?).getD d := by
  rw [List.getD_eq_getElem?_getD]

theorem getD_of_lt {α : Type} (L : List α) (d : α) (s : ℕ) (h : s < L.length) : L.getD s d =
    L[s] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_map_opt {α β : Type} (f : α → β) (L : List (Option α)) (i : ℕ) :
    (L.map (Option.map f)).getD i none = (L.getD i none).map f := by
  rw [getD_eq', getD_eq', List.getElem?_map]
  cases L[i]? with
  | none => rfl
  | some a => rfl

theorem mem_of_getD_some {α : Type} (L : List (Option α)) (i : ℕ) (x : α)
    (h : L.getD i none = some x) :
    some x ∈ L := by
  rw [getD_eq'] at h
  cases hL : L[i]? with
  | none =>
    rw [hL] at h
    simp at h
  | some y =>
    rw [hL, Option.getD_some] at h
    rw [← h]
    exact List.mem_of_getElem? hL

/-- Entry `n i + r` of a `flatMap` of lists of length `n` is entry `r` of block `i`. -/
theorem getElem?_flatMap_const {α β : Type} (n : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = n) :
    ∀ (L : List α) (i r : ℕ), r < n → (L.flatMap f)[n * i + r]? = L[i]?.bind fun a => (f a)[r]?
  | [], _, _, _ => by simp
  | a :: L, 0, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_left (by
          rw [hf, Nat.mul_zero, Nat.zero_add]; exact hr)]
      simp
  | a :: L, i + 1, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.left_distrib]; omega), hf,
        show n * (i + 1) + r - n = n * i + r by rw [Nat.left_distrib]; omega,
        getElem?_flatMap_const n f hf L i r hr]
      simp

theorem finRange9 : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide +kernel

theorem finRange9_get : ∀ (j : ℕ) (hj : j < 9), (List.finRange 9)[j]? = some ⟨j, hj⟩
  | 0, _ => by rw [finRange9]; rfl
  | 1, _ => by rw [finRange9]; rfl
  | 2, _ => by rw [finRange9]; rfl
  | 3, _ => by rw [finRange9]; rfl
  | 4, _ => by rw [finRange9]; rfl
  | 5, _ => by rw [finRange9]; rfl
  | 6, _ => by rw [finRange9]; rfl
  | 7, _ => by rw [finRange9]; rfl
  | 8, _ => by rw [finRange9]; rfl
  | _ + 9, h => absurd h (by omega)

/-- **The fields of an encoded row are its face codes.** -/
theorem tileRowsG_get? (s : ℕ) (h : s < 7886) :
    tileRowsG[s]? = some ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4, codeG s 5⟩ := by
  have h' : s < stockRowsT.length := by rw [stockRowsT_length]; exact h
  unfold tileRowsG
  rw [List.getElem?_map, List.getElem?_eq_getElem h', ← getD_of_lt stockRowsT [] s h'] <;> rfl

/-- Row `876 j + r` of the FUP rows is template `r` in pass `j`. -/
theorem fupRows_get (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    fupRows[876 * j + r]? = (templates0[r]?).map fun t => t.map (Option.map (passLab ⟨j, hj⟩)) := by
  rw [fupRows_eq, getElem?_flatMap_const 876 passBlock passBlock_length (List.finRange 9) j r hr,
    finRange9_get j hj, Option.bind_some]
  unfold passBlock
  rw [List.getElem?_map]

theorem stockRowsT_pass (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    stockRowsT.getD (876 * j + r) [] = (templates0.getD r []).map
        (Option.map (passLab ⟨j, hj⟩)) := by
  have hlt : 876 * j + r < fupRows.length := by rw [fupRows_length]; omega
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  rw [getD_eq' stockRowsT, getD_eq' templates0, stockRowsT_def, List.getElem?_append_left hlt,
    fupRows_get j hj r hr, List.getElem?_eq_getElem hr'] <;> rfl

theorem stockRowsT_fan (k : ℕ) :
    stockRowsT.getD (7884 + k) [] = [fanRowT .even, fanRowT .odd].getD k [] := by
  have hle : fupRows.length ≤ 7884 + k := by rw [fupRows_length]; omega
  rw [getD_eq' stockRowsT, getD_eq' [fanRowT .even, fanRowT .odd], stockRowsT_def,
    List.getElem?_append_right hle, fupRows_length, Nat.add_sub_cancel_left]

theorem stockRowsT_out (s : ℕ) (hs : 7886 ≤ s) : stockRowsT.getD s [] = [] :=
  List.getD_eq_default _ _ (by rw [stockRowsT_length]; exact hs)

/-- **The labels of a pass row**: pass `j` of the template's labels. -/
theorem labG_pass (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) :
    labG (876 * j + r) i = (tlab r i).map (passLab ⟨j, hj⟩) := by
  unfold labG faceAt tlab
  rw [stockRowsT_pass j hj r hr, getD_map_opt]

theorem tlab_occ (r i : ℕ) (hr : r < 876) (x : FLab) (h : tlab r i = some x) :
    OccF x templates0 := by
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  show ∃ row ∈ templates0, some x ∈ row
  refine ⟨templates0.getD r [], ?_, mem_of_getD_some _ i x h⟩
  rw [getD_of_lt templates0 [] r hr']
  exact List.getElem_mem hr'

theorem nextLab_lt (j : ℕ) (hj : j < 8) (p : Parity) :
    nextLab ⟨j, by omega⟩ p = .pass ⟨j + 1, by omega⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (show j + 1 < 9 by omega) h

theorem nextLab_zero (p : Parity) : nextLab 0 p = .pass ⟨1, by decide⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (by decide) h

theorem nextLab_last (p : Parity) : nextLab ⟨8, by decide⟩ p = .fan p.flip := by
  unfold nextLab
  split
  · rename_i h
    exact absurd h (by decide)
  · rfl

theorem enc0_lu_lt (q : Parity) : enc0 (luLab q) < 876 := by
  cases q <;> decide +kernel

theorem K_nonlaunch (x : FLab) (hl : isLaunch x = false) : enc (passLab 0 x) = enc0 x := by
  rw [passLab_of 0 x hl]
  show 876 * (0 : Fin 9).val + enc0 x = enc0 x
  have h0 : ((0 : Fin 9) : ℕ) = 0 := rfl
  omega

theorem K_launch (p : Parity) (k : RouteKey) :
    enc (passLab 0 (.inr (p, k, .launch))) = 876 + enc0 (luLab p.flip) := by
  show enc (nextLab 0 p) = 876 + enc0 (luLab p.flip)
  rw [nextLab_zero]
  show 876 * 1 + enc0 (luLab p.flip) = 876 + enc0 (luLab p.flip)
  omega

/-- **The pass-`0` code of a face**: blank, a non-launch label (`enc0 x + 1 ≤ 876`), or a launch,
which carries pass `1`'s LU code (`877 + enc0 (luLab p.flip)`). -/
theorem c0_cases (r i : ℕ) (hr : r < 876) :
    (tlab r i = none ∧ c0 r i = 0) ∨
    (∃ x, tlab r i = some x ∧ isLaunch x = false ∧ c0 r i = enc0 x + 1 ∧ enc0 x < 876) ∨
    (∃ (p : Parity) (k : RouteKey), tlab r i = some (.inr (p, k, .launch)) ∧
      c0 r i = 877 + enc0 (luLab p.flip)) := by
  cases ht : tlab r i with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    unfold c0
    rw [ht] <;> rfl
  | some x =>
    right
    cases hl : isLaunch x with
    | false =>
      left
      have hs := enc0_spec x (tlab_occ r i hr x ht) hl
      refine ⟨x, rfl, hl, ?_, hs.1⟩
      unfold c0
      rw [ht]
      show enc (passLab 0 x) + 1 = enc0 x + 1
      rw [K_nonlaunch x hl]
    | true =>
      right
      rcases x with g | ⟨p, k, l⟩
      · cases hl
      · cases l
        all_goals try (cases hl; done)
        refine ⟨p, k, rfl, ?_⟩
        unfold c0
        rw [ht]
        show enc (passLab 0 (.inr (p, k, .launch))) + 1 = 877 + enc0 (luLab p.flip)
        rw [K_launch p k]
        omega

theorem c0_le (r i : ℕ) (hr : r < 876) : c0 r i ≤ 1752 := by
  rcases c0_cases r i hr with ⟨-, h⟩ | ⟨x, -, -, h, hlt⟩ | ⟨p, k, -, h⟩
  · omega
  · omega
  · have := enc0_lu_lt p.flip
    omega

/-- **A pass row carries the pass-`0` code shifted by `876` per pass** (except a launch face in the
last pass). -/
theorem codeG_shift (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) (h : j < 8 ∨ c0 r i ≤ 876) :
    codeG (876 * j + r) i = if c0 r i = 0 then 0 else c0 r i + 876 * j := by
  have hL : codeG (876 * j + r) i = portCode ((tlab r i).map (passLab ⟨j, hj⟩)) := by
    unfold codeG
    rw [labG_pass j hj r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨ht, h0⟩ | ⟨x, ht, hl, h0, -⟩ | ⟨p, k, ht, h0⟩
  · rw [ht, if_pos h0] <;> rfl
  · have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (passLab ⟨j, hj⟩ x) + 1 = enc0 x + 1 + 876 * j
    rw [passLab_of ⟨j, hj⟩ x hl]
    show 876 * j + enc0 x + 1 = enc0 x + 1 + 876 * j
    omega
  · have hj8 : j < 8 := by omega
    have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (nextLab ⟨j, hj⟩ p) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    rw [nextLab_lt j hj8 p]
    show 876 * (j + 1) + enc0 (luLab p.flip) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    omega

/-- Pass `0` reads its own codes. -/
theorem codeG_base (r i : ℕ) (hr : r < 876) : codeG r i = c0 r i := by
  have h := codeG_shift 0 (by decide) r i hr (Or.inl (by decide))
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h]
  split_ifs with h0 <;> omega

/-- A launch face in the last pass carries FAN's launch code. -/
theorem codeG_last_launch (r i : ℕ) (hr : r < 876) (hl : 877 ≤ c0 r i) :
    7885 ≤ codeG (876 * 8 + r) i ∧ codeG (876 * 8 + r) i ≤ 7886 := by
  have hL : codeG (876 * 8 + r) i = portCode ((tlab r i).map (passLab ⟨8, by decide⟩)) := by
    unfold codeG
    rw [labG_pass 8 (by omega) r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨-, h0⟩ | ⟨x, -, -, h0, hlt⟩ | ⟨p, k, ht, -⟩
  · omega
  · omega
  · rw [ht]
    show 7885 ≤ enc (nextLab ⟨8, by decide⟩ p) + 1 ∧ enc (nextLab ⟨8, by decide⟩ p) + 1 ≤ 7886
    rw [nextLab_last p]
    cases p <;> decide

/-- FAN's launch rows carry blank faces and FAN codes only. -/
theorem fanRow_code (p : Parity) : ∀ i : ℕ,
    portCode ((fanRowT p).getD i none) = 0 ∨
      (7885 ≤ portCode ((fanRowT p).getD i none) ∧ portCode ((fanRowT p).getD i none) ≤ 7888)
  | 0 => by cases p <;> decide
  | 1 => by cases p <;> decide
  | 2 => by cases p <;> decide
  | 3 => by cases p <;> decide
  | 4 => by cases p <;> decide
  | 5 => by cases p <;> decide
  | i + 6 => by
      rw [List.getD_eq_default _ _ (show (fanRowT p).length ≤ i + 6 by show 6 ≤ i + 6; omega)]
      left
      rfl

theorem codeG_fan (k i : ℕ) (hk : k < 2) :
    codeG (7884 + k) i = 0 ∨ (7885 ≤ codeG (7884 + k) i ∧ codeG (7884 + k) i ≤ 7888) := by
  unfold codeG labG faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact fanRow_code .even i
  · exact fanRow_code .odd i

/-- **A stock row's code, from its pass and template.** -/
theorem codeG_decomp (s e : ℕ) (hs : s < 7884) :
    (c0 (s % 876) e = 0 ∧ codeG s e = 0) ∨
    (c0 (s % 876) e ≠ 0 ∧ (s / 876 < 8 ∨ c0 (s % 876) e ≤ 876) ∧
      codeG s e = c0 (s % 876) e + 876 * (s / 876)) ∨
    (s / 876 = 8 ∧ 877 ≤ c0 (s % 876) e ∧ 7885 ≤ codeG s e ∧ codeG s e ≤ 7886) := by
  have hr : s % 876 < 876 := Nat.mod_lt _ (by decide)
  have hj : s / 876 < 9 := by omega
  have hdm : 876 * (s / 876) + s % 876 = s := Nat.div_add_mod s 876
  by_cases hc : s / 876 < 8 ∨ c0 (s % 876) e ≤ 876
  · have h := codeG_shift (s / 876) hj (s % 876) e hr hc
    rw [hdm] at h
    by_cases h0 : c0 (s % 876) e = 0
    · left
      exact ⟨h0, by rw [h, if_pos h0]⟩
    · right
      left
      exact ⟨h0, hc, by rw [h, if_neg h0]⟩
  · right
    right
    have h8 : s / 876 = 8 := by omega
    have hl : 877 ≤ c0 (s % 876) e := by omega
    have h := codeG_last_launch (s % 876) e hr hl
    rw [show 876 * 8 + s % 876 = s by omega] at h
    exact ⟨h8, hl, h.1, h.2⟩

/-- Every face code is below `7889` (the codes `0 … 7888` of `Label = Fin 7888` plus blank). -/
theorem codeG_lt (s i : ℕ) : codeG s i < 7889 := by
  by_cases hs : s < 7884
  · rcases codeG_decomp s i hs with ⟨-, h⟩ | ⟨-, hc, h⟩ | ⟨-, -, -, h⟩
    · omega
    · have := c0_le (s % 876) i (Nat.mod_lt _ (by decide))
      omega
    · omega
  · by_cases hs' : s < 7886
    · have h := codeG_fan (s - 7884) i (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · have h0 : ([] : List (Option FupLab)).getD i none = none :=
        List.getD_eq_default _ _ (by simp)
      unfold codeG labG faceAt
      rw [stockRowsT_out s (by omega), h0]
      show 0 < 7889
      decide

end Tile.Construction.Passes.Fup.G4Rows



end

-- source: Tile.Construction.Passes.Fup.G4Faces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Faces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Length (stationTiles_length stationL_length_even stationL_length_odd stationBitDep_length_even stationBitDep_length_odd routeTiles_length)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_shift codeG_base bucketG getD_of_lt tlab_occ enc0_lu_lt)

theorem templates0_eq : templates0 = allT.map faces := by
  unfold allT
  rw [List.map_append] <;> rfl

theorem len_s0e : (stationTiles .even false).length = 142 := by
  rw [stationTiles_length, stationL_length_even]

theorem len_s0o : (stationTiles .odd false).length = 146 := by
  rw [stationTiles_length, stationL_length_odd]

theorem tilesP_length_even : (tilesP .even).length = 433 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0e, stationBitDep_length_even, routeTiles_length]
    <;> omega

theorem tilesP_length_odd : (tilesP .odd).length = 443 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0o, stationBitDep_length_odd, routeTiles_length]
    <;> omega

theorem allT_length : allT.length = 876 := by
  unfold allT
  rw [List.length_append, tilesP_length_even, tilesP_length_odd] <;> omega

theorem tlab_eq (r i : ℕ) (hr : r < allT.length) : tlab r i = (faces allT[r]).getD i none := by
  unfold tlab
  have h' : r < (allT.map faces).length := by rw [List.length_map]; exact hr
  rw [templates0_eq, getD_of_lt (allT.map faces) [] r h', List.getElem_map]

end Tile.Construction.Passes.Fup.G4Faces



end

-- source: Tile.Construction.Passes.Fup.StockBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem faceCode_injective : Function.Injective faceCode := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact False.elim (Nat.noConfusion hab)
  | some x =>
    cases b with
    | none => exact False.elim (Nat.noConfusion hab)
    | some y =>
      apply congrArg some
      exact Fin.ext (Nat.add_right_cancel hab)

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.G4Contact
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Contact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (written)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag dirG Ent ents annotate parentC relabel inLab stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR dirR EntR annotateR eT eLo eW eH allE luE inLabR TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL dirFL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 stationTiles routeTiles tileBitDep faces passLab nextLab)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec dec0 isLaunch passLab_of)

open Tile.Construction.Passes.Fup.G4Rows (tileRowsG tileRowsG_length codeG labG_pass tlab tlab_occ luLab enc0_lu_lt portCode)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT allT_length tlab_eq)

theorem faces_idx (t : PhysicalTile 3 FLab) (d : Direction 3) :
    (faces t).getD (Tile.Construction.Passes.Fup.Check.idx d) none = t d :=
  Stock.dir_cases (fun d => (faces t).getD (Tile.Construction.Passes.Fup.Check.idx d) none = t d)
      rfl rfl rfl rfl rfl rfl d

end Tile.Construction.Passes.Fup.G4Contact



end

-- source: Tile.Construction.Passes.Fup.TypedRows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces passLab)

open Tile.Construction.Passes.Fup.G4Rows (portCode luLab)

open Tile.Construction.Passes.Fup.G4Codec (isLaunch)

open Tile.Construction.Passes.Fup.G4Length (stationBitDep_length_even stationBitDep_length_odd templates0_length)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT templates0_eq len_s0e len_s0o tilesP_length_even)

open Tile.Construction.Passes.Fup.G4Anchor (keyT rk afdC)

open Tile.Construction.Passes.Fup.TypedTables (rowOf entOf stationT firstT segT headT)

theorem s0e_lt (i : ℕ) (h : i < 142) :
    (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep)[i]? =
      (stationTiles .even false)[i]? :=
  List.getElem?_append_left (by rw [len_s0e]; exact h)

theorem s0o_lt (i : ℕ) (h : i < 146) :
    (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep)[i]? =
      (stationTiles .odd false)[i]? :=
  List.getElem?_append_left (by rw [len_s0o]; exact h)

theorem allT_even (i : ℕ) (h : i < 433) : allT[i]? = (tilesP .even)[i]? :=
  List.getElem?_append_left (by rw [tilesP_length_even]; exact h)

theorem allT_odd (i : ℕ) : allT[433 + i]? = (tilesP .odd)[i]? := by
  unfold allT
  rw [List.getElem?_append_right (by rw [tilesP_length_even]; exact Nat.le_add_right 433 i),
    tilesP_length_even, Nat.add_sub_cancel_left]

/-- `allT` at an odd offset, with the index given as an equation (no numeral is unfolded). -/
theorem allT_odd' (i k : ℕ) (h : k = 433 + i) : allT[k]? = (tilesP .odd)[i]? := by
  subst h
  exact allT_odd i

theorem tilesP_station0 (p : Parity) (i : ℕ)
    (h : i < (stationTiles p false ++ (stationTiles p true).filter tileBitDep).length) :
    (tilesP p)[i]? = (stationTiles p false ++ (stationTiles p true).filter tileBitDep)[i]? :=
  List.getElem?_append_left h

theorem len_e01 : (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep).length =
    208 := by
  rw [List.length_append, len_s0e, stationBitDep_length_even]

theorem len_o01 : (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep).length =
    218 := by
  rw [List.length_append, len_s0o, stationBitDep_length_odd]

theorem allT_launch : ∀ p : Parity, allT[launchIdx p]? = (stationTiles p false)[0]?
  | .even => by
    show allT[0]? = _
    rw [allT_even 0 (by decide),
      tilesP_station0 .even 0 (by rw [len_e01]; decide), s0e_lt 0 (by decide)]
  | .odd => by
    show allT[433]? = _
    rw [allT_odd' 0 433 (by omega),
      tilesP_station0 .odd 0 (by rw [len_o01]; decide), s0o_lt 0 (by decide)]

end Tile.Construction.Passes.Fup.TypedRows



end

-- source: Tile.Construction.Passes.Fup.StockG
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StockG

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Fup.G4Rows (codeG labG faceAt portCode codeG_lt stockRowsT_out tileRowsG tileRowsG_get? tileRowsG_length bucketG)

open Tile.Construction.Passes.Fup.G4Faces (oppI recvG RowShiftG)

theorem faceCode_decodePort (c : ℕ) (h : c < 7889) : faceCode (decodePort c) = c := by
  cases c with
  | zero => rfl
  | succ n =>
    simp only [decodePort, dif_pos (show n < 7888 by omega)]
    rfl

theorem codeG_out (s i : ℕ) (hs : 7886 ≤ s) : codeG s i = 0 := by
  unfold codeG labG
  rw [stockRowsT_out s hs]
  cases i <;> rfl

/-- **The stock code of row `s` on `d` is the generator's code.** -/
theorem fcode_eq_codeG (s : ℕ) (d : Direction 3) : fcode s d = codeG s (idx d) := by
  unfold fcode inventoryTileAt tileRowArray
  rw [List.getElem?_toArray]
  by_cases hs : s < 7886
  · rw [tileRows, tileRowsG_get? s hs, Option.getD_some]
    unfold TileRow.toPhysical mk idx
    try dsimp only
    split_ifs <;> exact faceCode_decodePort _ (codeG_lt _ _)
  · rw [List.getElem?_eq_none (by rw [tileRows, tileRowsG_length]; omega),
      Option.getD_none, codeG_out s _ (by omega)]
    unfold TileRow.toPhysical mk blankTileRow
    try dsimp only
    split_ifs <;> rfl

end Tile.Construction.Passes.Fup.StockG



end

-- source: Tile.Construction.Passes.Fup.TemplateTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TemplateTables

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (directions)

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR TR LoR WR HR MoveR)

open Tile.Construction.Passes.Fup.TypedTables (rowOf entOf)

open Tile.Construction.Passes.Fup.TypedRows (launchIdx allT_launch)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_base codeG_shift codeG_decomp codeG_fan bucketG tlab_occ enc0_lu_lt)

open Tile.Construction.Passes.Fup.G4Faces (allT allT_length tlab_eq recvG)

open Tile.Construction.Passes.Fup.G4Contact (faces_idx)

open Tile.Construction.Passes.Fup.Check (idx)

theorem launch_zm (q : Parity) :
    ((stationTiles q false)[0]?).map (fun t => t zm) = some (some (luLab q)) := by
  cases q <;> decide +kernel

/-- The LU tile carries the LU input on `zm`. -/
theorem tlab_launch (q : Parity) : tlab (launchIdx q) 4 = some (luLab q) := by
  have h876 : launchIdx q < 876 := by cases q <;> decide
  have hl : launchIdx q < allT.length := by
    rw [allT_length]
    exact h876
  rw [tlab_eq _ _ hl]
  have h := allT_launch q
  rw [List.getElem?_eq_getElem hl] at h
  have h2 := launch_zm q
  rw [← h, Option.map_some] at h2
  rw [← Option.some.inj h2]
  exact faces_idx _ zm

end Tile.Construction.Passes.Fup.TemplateTables



end

-- source: Tile.Construction.Passes.Fup.FanTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases c0_le codeG codeG_shift codeG_decomp labG_pass nextLab_last stockRowsT_fan bucketG)

open Tile.Construction.Passes.Fup.G4Faces (recvG)

open Tile.Construction.Passes.Fup.G4Rows (luLab codeG_base tlab_occ enc0_lu_lt codeG_fan)

open Tile.Construction.Passes.Fup.G4Codec (enc0 enc0_spec)

open Tile.Construction.Passes.Fup.TemplateTables (tlab_launch)

open Tile.Construction.Passes.Fup.TypedRows (launchIdx)

open Tile.Construction.Passes.Fup.StockG (fcode_eq_codeG)

open Tile.Construction.Passes.Fup.TypedTables (rowOf)

open Tile.Construction.Passes.Fup.G4Codec (parityBit)

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Checker.FiniteSingletonTrace (directions indexBucket)

/-- A row whose face code is `c + 1` carries label `c` on that face. -/
theorem inventoryTileAt_of_code {s : ℕ} {d : Direction 3} {c : Label}
    (h : codeG s (idx d) = c.val + 1) : inventoryTileAt s d = some c :=
  @faceCode_injective (inventoryTileAt s d) (some c) ((fcode_eq_codeG s d).trans h)

/-- Pass `0`'s LU row carries the LU input on `zm`. -/
theorem lu_zm_code (q : Parity) : codeG (launchIdx q) 4 = enc0 (luLab q) + 1 := by
  have hlt : launchIdx q < 876 := by cases q <;> decide
  have hlu := tlab_launch q
  rw [codeG_base _ 4 hlt]
  rcases c0_cases _ 4 hlt with ⟨h0, -⟩ | ⟨x, hx, -, hc', -⟩ | ⟨p', k', hx, -⟩
  · rw [hlu] at h0
    cases h0
  · rw [hlu] at hx
    cases hx
    exact hc'
  · rw [hlu] at hx
    cases hx

/-- Pass `0`'s LU rows carry the LU inputs on `zm`. -/
theorem lu_zm (q : Parity) :
    inventoryTileAt (launchIdx q) zm = some ⟨enc0 (luLab q), by have := enc0_lu_lt q; omega⟩ :=
  inventoryTileAt_of_code (d := zm) (lu_zm_code q)

end Tile.Construction.Passes.Fup.FanTables



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

theorem refSys_tileSet : refSys.tileSet = refStock := rfl

theorem bond_pos_iff (a : GluePort Port) (p : Port) :
    0 < refSys.glue.interactionLaw.strength a (some p) ↔ a = some p := by
  cases a with
  | none => simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = p
    · subst h
      simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPh]
    · simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

/-- **The receivers of a producing face are exactly the port's receiver**
(no stock enumeration: `face_spec` decides every candidate by its face). -/
theorem recv_out (t : RT) (d : Direction 3) (p : Port) (ht : tileOf t d = some p)
    (hd : d = (inDir p).opposite) :
    incomingTiles refSys (tileOf t) d = {tileOf (recvR p)} := by
  ext u
  rw [mem_incomingTiles, Finset.mem_singleton, ht, bond_pos_iff, refSys_tileSet]
  constructor
  · rintro ⟨hu, hf⟩
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.mp hu
    rcases face_spec t' _ p hf with ⟨rfl, -⟩ | h
    · rfl
    · rw [hd, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨tileOf_mem _, ?_⟩
    rw [hd, Direction.opposite_opposite]
    exact recv_face p

/-- A blank face admits nothing. -/
theorem recv_blank (t : PhysicalTile 3 Port) (d : Direction 3) (ht : t d = none) :
    incomingTiles refSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < refSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

theorem GoodRoute.mono {B B' : Finset (Position 3)} (hB : B ⊆ B') :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → GoodRoute S B' pred ms
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, a :: b :: rest, ⟨⟨out, h1, h2, h3⟩, hr⟩ =>
    ⟨⟨out, h1, h2, fun e he => (h3 e he).imp_right (Or.imp_left (fun h => hB h))⟩,
      GoodRoute.mono hB a.1 (b :: rest) hr⟩

/-- **Good routes glue at a shared move**: a good route ending in `b`, and a
good route starting at `b` behind the last cell of the first, form one. -/
theorem GoodRoute.append {B : Finset (Position 3)} :
    ∀ (A : List (PhysicalMove 3 L)) (pred q : Position 3) (b : PhysicalMove 3 L)
      (C : List (PhysicalMove 3 L)),
      GoodRoute S B pred (A ++ [b]) → GoodRoute S B q (b :: C) →
      (A = [] → q = pred) → (∀ A0 x, A = A0 ++ [x] → q = x.1) →
      GoodRoute S B pred (A ++ b :: C)
  | [], _, q, b, C, _, h2, hq, _ => by
    rw [hq rfl] at h2; exact h2
  | [a], _, q, b, C, h1, h2, _, hl => by
    have hq := hl [] a rfl
    subst hq
    exact ⟨h1.1, h2⟩
  | a :: a' :: A, pred, q, b, C, h1, h2, _, hl => by
    refine ⟨h1.1, ?_⟩
    have := GoodRoute.append (a' :: A) a.1 q b C h1.2 h2 (by simp) (by
      intro A0 x hA
      exact hl (a :: A0) x (by rw [hA]; rfl))
    exact this

end Good

theorem mv_add (c s : Pt) (d : Direction 3) : mv (c + s) d = mv c d + s := by
  simp only [mv]; abel

theorem stepB_sound (Bl : List Pt) (pred : Pt) (a b : Pt × RT) (s : Pt)
    (h : stepB Bl pred a b = true) :
    GoodStep refSys (blk s Bl) (P (pred + s)) (toMove s a) (toMove s b) := by
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp h
  cases hp : tileOf a.2 d with
  | none => rw [hp] at hd; exact absurd hd (by simp)
  | some p =>
    rw [hp] at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
    obtain ⟨⟨⟨hdir, hrecv⟩, hcell⟩, hall⟩ := hd
    refine ⟨d, ?_, ?_, fun e he => ?_⟩
    · simp only [toMove]; rw [nbr_P, mv_add, hcell]
    · simp only [toMove]; rw [recv_out a.2 d p hp hdir, hrecv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
      simp only [toMove]
      rcases this with ((h1 | h2) | h3) | h4
      · exact absurd h1 he
      · exact Or.inr (Or.inr (recv_blank _ _ h2))
      · left; rw [nbr_P, mv_add, h3]
      · right; left
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h4)

theorem routeB_sound (Bl : List Pt) (s : Pt) :
    ∀ (pred : Pt) (xs : List (Pt × RT)), routeB Bl pred xs = true →
      GoodRoute refSys (blk s Bl) (P (pred + s)) (xs.map (toMove s))
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | pred, a :: b :: rest, h => by
    simp only [routeB, Bool.and_eq_true] at h
    exact ⟨stepB_sound Bl pred a b s h.1, routeB_sound Bl s a.1 (b :: rest) h.2⟩

/-- The tail (after the `bterm` head) into the first lower path: checked
against the guide cell above the first fork. -/
theorem tail_checked :
    routeB [(0, 8, 6)] (0, 2, 0) (tailPiece ++ [((0, 8, 4), .role (.lower .first 0))]) = true := by
  decide

/-- A segment followed by another segment: its fork's upper branch is blocked
by the guide cell `(-32, 8, 6)`. -/
theorem seg_checked_cont (ph : Phase) :
    routeB [(-32, 8, 6)] (0, 8, 5)
      (segPiece ph ++ [((-32, 8, 4), .role (.lower .middle 0))]) = true := by
  cases ph <;> decide

/-- The last segment, followed by the head: its fork's lower branch is blocked
by the head guard `(-32, 8, 4)`. -/
theorem seg_checked_last (ph : Phase) :
    routeB [(-32, 8, 4)] (0, 8, 5) (segPiece ph ++ [((-32, 8, 6), .role (.head 0))]) = true := by
  cases ph <;> decide

/-- The head path, ending with LIFT_1's LU. -/
theorem head_checked : routeB [] (0, 8, 5) (headPiece ++ [luEntry]) = true := by
  decide

theorem segPiece_cons (ph : Phase) :
    segPiece ph = ((0, 8, 4), .role (.lower ph 0)) :: (segPiece ph).tail := by
  cases ph <;> rfl

theorem headPiece_cons : headPiece = ((0, 8, 6), .role (.head 0)) :: headPiece.tail := rfl

theorem toMove_shift (y z : ℤ) (t : RT) (k : ℕ) :
    toMove (sh (k + 1)) ((-32, y, z), t) = toMove (sh k) ((0, y, z), t) := by
  simp only [toMove, sh]
  congr 2
  ext <;> simp <;> ring

theorem getLast_map_append {α β : Type} (f : α → β) (l : List α) (a : α) :
    ∀ A0 x, (l ++ [a]).map f = A0 ++ [x] → x = f a := by
  intro A0 x h
  rw [List.map_append, List.map_singleton] at h
  have := (List.append_inj' h rfl).2
  simp at this
  exact this.symm

theorem blk_sub {s : Pt} {Bl : List Pt} {B : Finset (Position 3)}
    (h : ∀ c ∈ Bl, P (c + s) ∈ B) : blk s Bl ⊆ B := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact h c hc

theorem segsM_headM_cons (k : ℕ) : ∃ C, segsM k ++ headM =
    (if k = 0 then toMove (sh 0) ((0, 8, 6), .role (.head 0))
      else toMove (sh k) ((0, 8, 4), .role (.lower .middle 0))) :: C := by
  cases k with
  | zero => exact ⟨_, by rw [segsM, List.nil_append, headM, headPiece_cons]; rfl⟩
  | succ k =>
    refine ⟨((segPiece .middle).tail).map (toMove (sh (k + 1))) ++ segsM k ++ headM, ?_⟩
    rw [if_neg (Nat.succ_ne_zero k), segsM]
    conv_lhs => rw [segPiece_cons]
    simp only [List.cons_append, List.map_cons, List.append_assoc]

/-- **One segment in front of a good remainder**: segment `k + 1` (either
phase), then the good remainder behind fork `k`.  The fork of segment `k + 1`
is blocked upward by `(32 k - 1, 8, 6)` if `k ≥ 1`, downward by the head guard
`(-1, 8, 4)` if `k = 0`. -/
theorem good_seg_step (ph : Phase) (k : ℕ) (B : Finset (Position 3))
    (hB6 : 1 ≤ k → P ((0, 8, 6) + sh k) ∈ B) (hB4 : k = 0 → P ((0, 8, 4) + sh 0) ∈ B)
    (hrest : GoodRoute refSys B (P ((0, 8, 5) + sh k)) (segsM k ++ headM)) :
    GoodRoute refSys B (P ((0, 8, 5) + sh (k + 1)))
      ((segPiece ph).map (toMove (sh (k + 1))) ++ (segsM k ++ headM)) := by
  obtain ⟨C, hC⟩ := segsM_headM_cons k
  rw [hC] at hrest ⊢
  refine GoodRoute.append _ _ (P ((0, 8, 5) + sh k)) _ _ ?_ hrest (by simp [segPiece]) ?_
  · by_cases hk : k = 0
    · subst hk
      have h := routeB_sound _ (sh 1) _ _ (seg_checked_last ph)
      rw [List.map_append, List.map_singleton, toMove_shift 8 6 _ 0] at h
      rw [if_pos rfl]
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hB4 rfl using 2
      simp [sh]
    · have h := routeB_sound _ (sh (k + 1)) _ _ (seg_checked_cont ph)
      rw [List.map_append, List.map_singleton, toMove_shift 8 4 _ k] at h
      rw [if_neg hk]
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hB6 (Nat.one_le_iff_ne_zero.mpr hk) using 2
      simp only [sh]
      ext <;> simp <;> ring
  · intro A0 x hx
    rw [segPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    simp only [toMove, sh]
    congr 1
    ext <;> simp <;> ring

/-- The middle segments `k, …, 1` and the head are a good route behind the
fork of segment `k`. -/
theorem good_segs (B : Finset (Position 3)) (hB4 : P ((0, 8, 4) + sh 0) ∈ B) :
    ∀ k : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ k → P ((0, 8, 6) + sh j) ∈ B) →
      GoodRoute refSys B (P ((0, 8, 5) + sh k)) (segsM k ++ headM)
  | 0, _ => by
    have h := routeB_sound [] (sh 0) _ _ head_checked
    exact GoodRoute.mono (blk_sub (by simp)) _ _ h
  | k + 1, hB6 => by
    rw [segsM, List.append_assoc]
    exact good_seg_step .middle k B (fun hk => hB6 k hk (Nat.le_succ k)) (fun _ => hB4)
      (good_segs B hB4 k fun j h1 h2 => hB6 j h1 (Nat.le_succ_of_le h2))

theorem mem_blockers (m : ℕ) (c : Pt) : P c ∈ blockers m ↔ c ∈ blockersL m := by
  simp only [blockers, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', h⟩
    exact P_injective h ▸ hc'
  · intro h
    exact ⟨c, h, rfl⟩

/-- **The keyed return is a good route of the reference system** behind the
station's handoff head, against the blockers. -/
theorem good_route (m : ℕ) : GoodRoute refSys (blockers m) (P (headCell m)) (routeM m) := by
  have hB4 : P ((0, 8, 4) + sh 0) ∈ blockers m := by
    rw [mem_blockers]; simp [blockersL]
  have hB6 : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → P ((0, 8, 6) + sh j) ∈ blockers m := by
    intro j h1 h2
    rw [mem_blockers]
    simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range]
    right; right
    exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
  have hfirst := good_seg_step .first m (blockers m) (fun h => hB6 m h (Nat.le_succ m))
    (fun _ => hB4) (good_segs _ hB4 m fun j h1 h2 => hB6 j h1 (Nat.le_succ_of_le h2))
  rw [routeM]
  have hcons : (segPiece .first).map (toMove (sh (m + 1))) ++ (segsM m ++ headM) =
      toMove (sh (m + 1)) ((0, 8, 4), .role (.lower .first 0)) ::
        (((segPiece .first).tail).map (toMove (sh (m + 1))) ++ (segsM m ++ headM)) := by
    conv_lhs => rw [segPiece_cons]
    rfl
  rw [hcons] at hfirst ⊢
  refine GoodRoute.append _ _ (P ((0, 8, 5) + sh (m + 1))) _ _ ?_ hfirst (by simp [tailPiece]) ?_
  · have h := routeB_sound _ (sh (m + 1)) _ _ tail_checked
    rw [List.map_append, List.map_singleton] at h
    refine GoodRoute.mono (blk_sub ?_) _ _ h
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact hB6 (m + 1) (by omega) le_rfl
  · intro A0 x hx
    rw [tailPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    rfl

section Joint

variable {L' : Type} [DecidableEq L']

theorem routeM_eq (m : ℕ) : routeM m = bodyM m ++ [toMove (sh 0) luEntry] := by
  simp [routeM, bodyM, headM]

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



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

/-- **Frame transport of a face match**: two raw tiles meeting with one label on the faces
`e`/`-e`, placed by a native frame with the frozen frame of its turn, are positively linked. -/
theorem frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile f.turn ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile f.turn tb) := by
  refine sLink_of_port (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) ?_
      (Tile.Construction.Frames.Frozen.label f.turn l) ?_ ?_
  · show Position.translate _ (f.place pb) = f.place pa
    rw [← place_step, hpos]
  · show Tile.Construction.Frames.Frozen.tile f.turn tb
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, hb]; rfl
  · show Tile.Construction.Frames.Frozen.tile f.turn ta
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, ha]; rfl

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Align.PaceJ
section

set_option autoImplicit false

namespace Tile.Construction.Align.PaceJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

section Sequence

theorem passParity_succ (p₀ : Bool) (i : ℕ) : passParity p₀ (i + 1) = !passParity p₀ i := rfl

end Sequence

namespace BFTableJ

variable (T : BFTable)

end BFTableJ

section Rows

open BFTableJ

end Rows

section SeamRetRow

open Tile.Construction.Passes.Out.BtermLiftJ (P sh luEntry luTile toMove tileOf)

open Tile.Construction.Family.SelectKeyedRoute (Port sourceFaces)

end SeamRetRow

end Tile.Construction.Align.PaceJ



end

-- source: Tile.Construction.Return.KeyedReturnLinks
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)

open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

/-- A good step of the reference system is a port step (its bonds are port equality). -/
theorem portStep_of_good {B : Finset (Position 3)} {pred : Position 3}
    {a b : PhysicalMove 3 Port}
    (h : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep
      Tile.Construction.Passes.Out.BtermLiftJ.refSys B pred a b) : PortStep a b := by
  obtain ⟨out, h1, h2, -⟩ := h
  have hm : b.2 ∈ incomingTiles Tile.Construction.Passes.Out.BtermLiftJ.refSys a.2 out := by
    rw [h2]; exact Finset.mem_singleton_self _
  rw [mem_incomingTiles] at hm
  obtain ⟨p, hb, ha, -⟩ :=
    (GluePhysics.bond_pos_iff Tile.Construction.Passes.Out.BtermLiftJ.refPh _ _).mp hm.2
  exact ⟨out, p, h1, ha, hb⟩

theorem portChain_of_good {B : Finset (Position 3)} :
    ∀ (pred : Position 3) (l : List (PhysicalMove 3 Port)),
      Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute
        Tile.Construction.Passes.Out.BtermLiftJ.refSys B pred l → PortChain l
  | _, [], _ => fun _ h => absurd h (by simp)
  | _, [_], _ => fun _ h => absurd h (by simp)
  | _, a :: b :: rest, ⟨hs, hr⟩ => by
    intro i h
    cases i with
    | zero => exact portStep_of_good hs
    | succ i =>
      have := portChain_of_good a.1 (b :: rest) hr i
        (by simp only [List.length_cons] at h ⊢; omega)
      simpa using this

theorem PortChain.last {l : List (PhysicalMove 3 Port)} {x : PhysicalMove 3 Port}
    (h : PortChain (l ++ [x])) (i : Nat) (hi : i + 1 = l.length) :
    PortStep (l[i]'(by omega)) x := by
  have := h i (by rw [List.length_append, List.length_singleton]; omega)
  rw [List.getElem_append_left (by omega)] at this
  have hx : (l ++ [x])[i + 1]'(by rw [List.length_append, List.length_singleton]; omega) = x := by
    rw [List.getElem_append_right (by omega)]
    simp [hi]
  rw [hx] at this
  exact this

/-- The keyed return with its LU is a port chain. -/
theorem route_chain (m : Nat) : PortChain (Tile.Construction.Passes.Out.BtermLiftJ.routeM m) :=
  portChain_of_good _ _ (Tile.Construction.Passes.Out.BtermLiftJ.good_route m)

/-- **The last body cell launches the LU**: its `+z` face is `launch`, toward `(-1,18,1)`. -/
theorem body_last (m : Nat) (i : Nat) (hi : i + 1 =
    (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).length) :
    nbr ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)[i]'(by omega)).1
        Tile.Construction.Family.SelectKeyedRoute.zp =
      Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 18, 1) +
          Tile.Construction.Passes.Out.BtermLiftJ.sh 0) ∧
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)[i]'(by omega)).2
        Tile.Construction.Family.SelectKeyedRoute.zp = some Port.launch := by
  have hr := route_chain m
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq] at hr
  obtain ⟨out, p, h1, h2, h3⟩ := hr.last i hi
  have h3' : Tile.Construction.Passes.Out.BtermLiftJ.luTile out.opposite = some p := h3
  unfold Tile.Construction.Passes.Out.BtermLiftJ.luTile at h3'
  split_ifs at h3' with hd
  have hout : out = Tile.Construction.Family.SelectKeyedRoute.zp := by
    rw [← Direction.opposite_opposite out, hd]; rfl
  subst hout
  refine ⟨h1, ?_⟩
  rw [h2, ← Option.some.inj h3']

theorem placed_returnMoves {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start)
        (f : NativeFrame) :
    placed f exit.returnMoves = (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (word.bits.length - 1)).map
      fun m => (f.place m.1, Tile.Construction.Frames.Frozen.tile
                  (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
            m.2)) := by
  simp only [placed, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves,
    List.map_map]
  rfl

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

end Spell

theorem shift_place (f : NativeFrame) (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold NativeFrame.shift NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem getElem_zero_of_eq {α : Type} {l : List α} {y : α} {rest : List α} (h : l = y :: rest)
    (hl : 0 < l.length) : l[0]'hl = y := by
  subst h; rfl

theorem getElem_map_eq {α β : Type} {l' : List β} {l : List α} {g : α → β} (e : l' = l.map g)
    (i : Nat) (h : i < l'.length) :
    l'[i]'h = g (l[i]'(by subst e; simpa using h)) := by
  subst e; simp

/-- **The last return cell launches**: for any tile `tb` whose `-z` face is the spelled launch,
the last placed return cell links `tb` at `(-1,18,1)` of the return frame. -/
theorem return_launch {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (tb : PhysicalTile 3 String)
    (htb : tb Tile.Construction.Family.SelectKeyedRoute.zm =
      some (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd exit.key))
    (i : Nat) (hi : i + 1 = (placed f exit.returnMoves).length) :
    SLink ((placed f exit.returnMoves)[i]'(by omega))
      (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0, 18, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh 0)),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
            tb) := by
  have hlen : (placed f exit.returnMoves).length =
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1)).length := by
    rw [placed_returnMoves, List.length_map]
  rw [getElem_map_eq (placed_returnMoves exit f) i]
  obtain ⟨h1, h2⟩ := body_last (word.bits.length - 1) i (by omega)
  have := frame_sLink f
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).1
    (Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 18, 1) +
        Tile.Construction.Passes.Out.BtermLiftJ.sh 0))
    (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
      ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).2) tb
    Tile.Construction.Family.SelectKeyedRoute.zm
    (by rw [← h1]; exact nbr_nbr_opposite _ Tile.Construction.Family.SelectKeyedRoute.zp)
    (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd exit.key) htb
    (show (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
      ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).2)
        Tile.Construction.Family.SelectKeyedRoute.zp = _ by rw [GlueLift.liftTile_apply, h2]; rfl)
  rw [hT] at this
  exact this

theorem parAt_succ : ∀ (p : Bool) (k : Nat),
    Tile.Construction.Passes.Fup.Stage.parAt p (k + 1) =
        !Tile.Construction.Passes.Fup.Stage.parAt p k
  | p, 0 => rfl
  | p, k + 1 => by
    show Tile.Construction.Passes.Fup.Stage.parAt (!p) (k + 1) =
        !Tile.Construction.Passes.Fup.Stage.parAt (!p) k
    exact parAt_succ (!p) k

theorem passParity_eq_parAt (p : Bool) :
    ∀ k : Nat, Tile.Construction.Align.PaceJ.passParity p k =
        Tile.Construction.Passes.Fup.Stage.parAt p (k + 1)
  | 0 => rfl
  | k + 1 => by
    rw [Tile.Construction.Align.PaceJ.passParity_succ, passParity_eq_parAt p k]
    exact (parAt_succ p (k + 1)).symm

/-- The first FUP pass has the parity opposite to the last dispatch phase. -/
theorem fupParity_zero (root : Root) :
    root.fupParity 0 = !root.phaseParity root.content.n := by
  show Tile.Construction.Passes.Fup.Stage.parAt root.parity (root.content.n + 2) = _
  rw [parAt_succ, Root.phaseParity, passParity_eq_parAt]

/-- The first entry of the first FUP station reading `1`: the LU `(-1,1,1)`. -/
theorem fup_first (p : Bool) :
    (Tile.Construction.Passes.Fup.Tables.stationTable 0 p true).head? =
      some ((-1), 1, 1, if p then 433 else 0) := by
  rw [Tile.Construction.Passes.Fup.Tables.stationTable_head 0 p true]
  cases p <;> rfl

/-- The FUP.1 LU's `-z` label is the FUP-key launch of the opposite parity. -/
theorem fup_lu (side : Fin 4) (p : Bool) :
    (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)
      (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt (if p then 433 else 0)))
        Tile.Construction.Family.SelectKeyedRoute.zm =
      some (Tile.Construction.Family.SelectKeyedRoute.launchSpell side (!p) .fup) := by
  rw [GlueLift.liftTile_apply]
  cases p
  · have h : Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
        (if false = true then 433 else 0) Tile.Construction.Family.SelectKeyedRoute.zm =
          some ⟨3, by decide⟩ :=
      Tile.Construction.Passes.Fup.FanTables.lu_zm .even
    rw [h]
    fin_cases side <;> decide +kernel
  · have h : Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
        (if true = true then 433 else 0) Tile.Construction.Family.SelectKeyedRoute.zm =
          some ⟨434, by decide⟩ :=
      Tile.Construction.Passes.Fup.FanTables.lu_zm .odd
    rw [h]
    fin_cases side <;> decide +kernel

theorem outerFrame_eq (side : Fin 4) : Tile.Construction.Passes.Fup.String.outerFrame side =
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := by
  fin_cases side <;> rfl

theorem stationOrigin_zero {L : Type} (D : Tile.Construction.Passes.Driver.Driver 3 L) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.stationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

/-- **(3') FUP seam**: the last cell of the keyed return of the last phase links the LU
`(-1,1,1)` of column `0` of the first FUP pass (frame shifted `(0,17,0)`, parity flipped; the
FUP-key launch is the FUP.1 LU's `-z` label). -/
theorem fup_seam_proof (root : Root) (phase : Fin (root.content.n + 1))
    (hlast : phase.val = root.content.n)
    (c : Fin (root.fupWord 0).bits.length) (hc : c.val = 0) (i : Nat)
    (hi : i + 1 = (placed (root.phaseFrame phase.val)
      (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves).length)
    (h0 : 0 < (placed (root.fupFrame 0) (SourcePiece.fupStation root 0 c).moves).length) :
    SLink ((placed (root.phaseFrame phase.val)
        (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves)[i]'(by omega))
      ((placed (root.fupFrame 0) (SourcePiece.fupStation root 0 c).moves)[0]'h0) := by
  have hb : ∀ (k : Nat) (hk : k < (root.fupWord 0).bits.length), k = 0 →
      (root.fupWord 0).bits[k]'hk = true := by
    rintro k hk rfl; rfl
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp (fup_first (root.fupParity 0))
  obtain ⟨tl, hl⟩ : ∃ tl, placed (root.fupFrame 0) (SourcePiece.fupStation root 0 c).moves =
      ((root.fupFrame 0).place (Position.translate
          (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
            (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity 0))
                (root.fupWord 0).bits.length c.val)
          (Tile.Construction.Passes.Fup.PieceGenerated.cellPos ((-1), 1, 1))),
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile root.side
          (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
            (if root.fupParity 0 then 433 else 0))) :: tl := by
    refine ⟨?_, ?_⟩
    rotate_left
    show List.map _ (List.map _ (Tile.Construction.Passes.Fup.Tables.stationTable 0
      (root.fupParity 0) ((root.fupWord 0).bits[c.val]'c.isLt))) = _
    rw [hb c.val c.isLt hc, hrest]
    rfl
  rw [getElem_zero_of_eq hl]
  have hpos : (root.fupFrame 0).place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity 0)) (root.fupWord 0).bits.length
            c.val)
      (Tile.Construction.Passes.Fup.PieceGenerated.cellPos ((-1), 1, 1))) =
      (root.phaseFrame phase.val).place (Tile.Construction.Passes.Out.BtermLiftJ.P
        ((0, 18, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh 0)) := by
    rw [hc, stationOrigin_zero]
    simp only [Root.fupFrame, Root.fupFirstFrame, Root.phaseFrame, shift_place]
    congr 1
    funext axis
    fin_cases axis <;>
      simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh,
        Position.translate, Tile.Checker.TreeStock.pos, Tile.Construction.Passes.Fup.Stage.ofsAt,
            hlast] <;> omega
  rw [hpos]
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile
  rw [outerFrame_eq]
  refine return_launch (phaseExit root phase) (root.phaseFrame phase.val) root.frame_eq _ ?_ i hi
  have hkey : (phaseExit root phase).key = .fup := by
    show root.phaseKey phase.val = _
    have := root.chosen.isLt
    simp only [Root.phaseKey, hlast]
    split_ifs <;> first | rfl | omega
  rw [fup_lu, hkey, fupParity_zero, Bool.not_not, hlast]

end Tile.Construction.Return.KeyedReturnLinks



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Return in
open Tile.Construction.Return.KeyedReturnLinks in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile) in
open Tile.Construction.Intake.DeliveryLinks in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece) in
open Tile.Construction.Family.SelectKeyedRoute (Port Key Role) in
open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit) in
open Tile.Construction.Native.CommonSelectSourceDecoder (StateName) in
theorem solution :
    ∀ (root : Root) (phase : Fin (root.content.n + 1))
    (hlast : phase.val = root.content.n)
    (c : Fin (root.fupWord 0).bits.length) (hc : c.val = 0) (i : Nat)
    (hi : i + 1 = (placed (root.phaseFrame phase.val)
      (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves).length)
    (h0 : 0 < (placed (root.fupFrame 0) (SourcePiece.fupStation root 0 c).moves).length),
    SLink ((placed (root.phaseFrame phase.val)
        (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves)[i]'(by omega))
      ((placed (root.fupFrame 0) (SourcePiece.fupStation root 0 c).moves)[0]'h0) :=
  @Tile.Construction.Return.KeyedReturnLinks.fup_seam_proof
end
