-- Prove2me | solution 1 for Tile.Construction.Passes.Fup.RestrictAnchorCert.generated_anchor_nodup
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:30:23.765456+00:00
-- url     : https://prove2.me/submissions/7b91a403-4d7f-452f-9d7d-c076b0fc0ca5

import Definitions.hex_36.hex_c7.Def_Tile_Construction_Passes_Fup_G4Anchor
import Definitions.hex_db.hex_68.Def_Tile_Construction_Passes_Fup_PieceGenerated
import Definitions.hex_0b.hex_27.Def_Tile_Construction_Passes_Fup_G4Faces
import Theorems.hex_5a.hex_a4.Thm_Tile_Construction_Passes_Fup_G4Codec_enc0_spec
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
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
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Fup.IdentityTiles
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityTiles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lft1Control (step written)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag' relabel stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL idS)

open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles)

theorem rtL_eq (p : Parity) : rtL p = routeLab p := by
  funext l
  change (if l = .resetStart then Sum.inl (tag' p idS false (step idS false) .reset)
      else Sum.inr (tagR p .D l)) =
    (if l = .resetStart then Sum.inl (tag' p idS false idS .reset) else Sum.inr (tagR p .D l))
  rw [step_idS]

theorem routeTiles_eq (p : Parity) : routeTiles p = idRouteTiles p := by
  unfold routeTiles idRouteTiles
  rw [rtL_eq]

end Tile.Construction.Passes.Fup.IdentityTiles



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

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_shift bucketG getD_of_lt tlab_occ)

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

-- source: Tile.Construction.Passes.Fup.G4Anchor
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Anchor

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles tileBitDep faces passLab)

open Tile.Construction.Passes.Fup.IdentityTiles (idStationTiles idRouteTiles stationTiles_eq routeTiles_eq)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 codeG labG faceAt portCode tileRowsG tileRowsG_length tileRowsG_get? stockRowsT_fan codeG_shift codeG_last_launch)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT allT_length tlab_eq)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Fup.RestrictCodeCore (anchorCode)

theorem rk_le (i : ℕ) : rk i ≤ 5 := by
  unfold rk
  split_ifs <;> omega

theorem anchorCode_eq (c : ℕ → ℕ) :
    anchorCode ⟨c 0, c 1, c 2, c 3, c 4, c 5⟩ = 7889 * rk (afdC c) + c (afdC c) := by
  unfold anchorCode afdC
  simp only [bne_iff_ne, ne_eq]
  split_ifs <;> simp [rk] <;> omega

theorem afdC_congr (c c' : ℕ → ℕ) (h : ∀ i, c i = 0 ↔ c' i = 0) : afdC c = afdC c' := by
  unfold afdC
  simp only [ne_eq, h]

theorem tileRowsG_getElem (s : ℕ) (h : s < tileRowsG.length) :
    tileRowsG[s] = ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4, codeG s 5⟩ := by
  have h1 := tileRowsG_get? s (by rw [tileRowsG_length] at h; exact h)
  rw [List.getElem?_eq_getElem h] at h1
  exact Option.some.inj h1

theorem pairOK_spec {p : Parity} {A B : List (PhysicalTile 3 FLab)} (h : pairOK p A B = true) :
    (∀ t ∈ A ++ B, anchorOK p t = true) ∧ ((A ++ B).map keyT).Nodup := by
  unfold pairOK at h
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem idAn_e01 : pairOK .even (idStationTiles .even false)
    ((idStationTiles .even true).filter tileBitDep) = true := by
  decide +kernel

theorem idAn_e0R : pairOK .even (idStationTiles .even false) (idRouteTiles .even) = true := by
  decide +kernel

theorem idAn_e1R : pairOK .even ((idStationTiles .even true).filter tileBitDep)
    (idRouteTiles .even) = true := by
  decide +kernel

theorem idAn_o01 : pairOK .odd (idStationTiles .odd false)
    ((idStationTiles .odd true).filter tileBitDep) = true := by
  decide +kernel

theorem idAn_o0R : pairOK .odd (idStationTiles .odd false) (idRouteTiles .odd) = true := by
  decide +kernel

theorem idAn_o1R : pairOK .odd ((idStationTiles .odd true).filter tileBitDep)
    (idRouteTiles .odd) = true := by
  decide +kernel

theorem an_e01 : pairOK .even (stationTiles .even false)
    ((stationTiles .even true).filter tileBitDep) = true := by
  rw [stationTiles_eq, stationTiles_eq]
  exact idAn_e01

theorem an_e0R : pairOK .even (stationTiles .even false) (routeTiles .even) = true := by
  rw [stationTiles_eq, routeTiles_eq]
  exact idAn_e0R

theorem an_e1R : pairOK .even ((stationTiles .even true).filter tileBitDep)
    (routeTiles .even) = true := by
  rw [stationTiles_eq, routeTiles_eq]
  exact idAn_e1R

theorem an_o01 : pairOK .odd (stationTiles .odd false)
    ((stationTiles .odd true).filter tileBitDep) = true := by
  rw [stationTiles_eq, stationTiles_eq]
  exact idAn_o01

theorem an_o0R : pairOK .odd (stationTiles .odd false) (routeTiles .odd) = true := by
  rw [stationTiles_eq, routeTiles_eq]
  exact idAn_o0R

theorem an_o1R : pairOK .odd ((stationTiles .odd true).filter tileBitDep)
    (routeTiles .odd) = true := by
  rw [stationTiles_eq, routeTiles_eq]
  exact idAn_o1R

theorem pieces_anchorOK {p : Parity} {S0 S1 R : List (PhysicalTile 3 FLab)}
    (h01 : pairOK p S0 S1 = true)
    (h0R : pairOK p S0 R = true) : ∀ t ∈ (S0 ++ S1) ++ R, anchorOK p t = true := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact (pairOK_spec h01).1 t h
  · exact (pairOK_spec h0R).1 t (List.mem_append_right _ h)

theorem pieces_nodup {p : Parity} {S0 S1 R : List (PhysicalTile 3 FLab)}
    (h01 : pairOK p S0 S1 = true)
    (h0R : pairOK p S0 R = true) (h1R : pairOK p S1 R = true) :
        (((S0 ++ S1) ++ R).map keyT).Nodup := by
  have n01 := (pairOK_spec h01).2
  have n0R := (pairOK_spec h0R).2
  have n1R := (pairOK_spec h1R).2
  rw [List.map_append] at n0R n1R ⊢
  refine List.nodup_append.mpr ⟨n01, (List.nodup_append.mp n0R).2.1, ?_⟩
  intro a ha b hb
  rw [List.map_append, List.mem_append] at ha
  rcases ha with ha | ha
  · exact (List.nodup_append.mp n0R).2.2 a ha b hb
  · exact (List.nodup_append.mp n1R).2.2 a ha b hb

theorem even_anchorOK : ∀ t ∈ tilesP .even, anchorOK .even t = true := pieces_anchorOK an_e01 an_e0R

theorem odd_anchorOK : ∀ t ∈ tilesP .odd, anchorOK .odd t = true := pieces_anchorOK an_o01 an_o0R

theorem allT_nodup : (allT.map keyT).Nodup := by
  have he : ((tilesP .even).map keyT).Nodup := pieces_nodup an_e01 an_e0R an_e1R
  have ho : ((tilesP .odd).map keyT).Nodup := pieces_nodup an_o01 an_o0R an_o1R
  unfold allT
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨he, ho, ?_⟩
  intro a ha b hb hab
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hb
  have h1 := even_anchorOK t ht
  have h2 := odd_anchorOK t' ht'
  unfold anchorOK at h1 h2
  rw [decide_eq_true_eq] at h1 h2
  simp only [loA, hiA] at h1 h2
  have r1 := rk_le (afdC (codeT t))
  have r2 := rk_le (afdC (codeT t'))
  unfold keyT at hab
  omega

theorem c0_fun (r : ℕ) (hl : r < allT.length) : c0 r = codeT allT[r] := by
  funext i
  unfold c0 codeT
  rw [tlab_eq r i hl]

theorem key0_eq (r : ℕ) (hl : r < allT.length) : key0 r = keyT allT[r] := by
  unfold key0 keyT
  rw [c0_fun r hl]

theorem anchor_range (r : ℕ) (hr : r < 876) : 1 ≤ c0 r (afdC (c0 r)) ∧ c0 r (afdC (c0 r)) ≤
    876 := by
  have hl : r < allT.length := by rw [allT_length]; exact hr
  rw [c0_fun r hl]
  have hmem : allT[r] ∈ tilesP .even ++ tilesP .odd := List.getElem_mem hl
  rcases List.mem_append.mp hmem with h | h
  · have h1 := even_anchorOK _ h
    unfold anchorOK at h1
    rw [decide_eq_true_eq] at h1
    simp only [loA, hiA] at h1
    omega
  · have h1 := odd_anchorOK _ h
    unfold anchorOK at h1
    rw [decide_eq_true_eq] at h1
    simp only [loA, hiA] at h1
    omega

/-- **The 876 pass-`0` keys are distinct.** -/
theorem key0_inj (r r' : ℕ) (hr : r < 876) (hr' : r' < 876) (h : key0 r = key0 r') : r = r' := by
  have hl : r < allT.length := by rw [allT_length]; exact hr
  have hl' : r' < allT.length := by rw [allT_length]; exact hr'
  rw [key0_eq r hl, key0_eq r' hl'] at h
  have hinj := List.nodup_iff_injective_get.mp allT_nodup
  have hfin := @hinj ⟨r, by rw [List.length_map]; exact hl⟩ ⟨r', by rw [List.length_map]; exact hl'⟩
    (by simp only [List.get_eq_getElem, List.getElem_map]; exact h)
  exact congrArg Fin.val hfin

/-- A pass row has the zero pattern of its template. -/
theorem codeG_zero_iff (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) :
    codeG (876 * j + r) i = 0 ↔ c0 r i = 0 := by
  by_cases hc : j < 8 ∨ c0 r i ≤ 876
  · rw [codeG_shift j hj r i hr hc]
    split_ifs with h0 <;> constructor <;> intro _ <;> omega
  · have h8 : j = 8 := by omega
    subst h8
    have := codeG_last_launch r i hr (by omega)
    constructor <;> intro _ <;> omega

theorem anchorG_pass (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    anchorG (876 * j + r) = key0 r + 876 * j := by
  have hz : ∀ i, codeG (876 * j + r) i = 0 ↔ c0 r i = 0 := fun i => codeG_zero_iff j hj r i hr
  have ha := anchor_range r hr
  unfold anchorG
  rw [anchorCode_eq (codeG (876 * j + r)), afdC_congr _ _ hz,
    codeG_shift j hj r _ hr (Or.inr ha.2), if_neg (show c0 r (afdC (c0 r)) ≠ 0 by omega)]
  unfold key0
  omega

theorem anchorG_fan (k : ℕ) (hk : k < 2) : anchorG (7884 + k) = 2 * 7889 + 7885 + k := by
  unfold anchorG codeG labG faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide

/-- **The anchors of the encoded stock rows are pairwise distinct.** -/
theorem anchorG_inj (s t : ℕ) (hs : s < 7886) (ht : t < 7886) (h : anchorG s = anchorG t) : s =
    t := by
  have pass : ∀ u, u < 7884 → anchorG u = key0 (u % 876) + 876 * (u / 876) ∧
      7889 * rk (afdC (c0 (u % 876))) + 1 ≤ key0 (u % 876) ∧
      key0 (u % 876) ≤ 7889 * rk (afdC (c0 (u % 876))) + 876 ∧ rk (afdC (c0 (u % 876))) ≤ 5 := by
    intro u hu
    have hr : u % 876 < 876 := Nat.mod_lt _ (by decide)
    have ha := anchor_range (u % 876) hr
    have hdm : 876 * (u / 876) + u % 876 = u := Nat.div_add_mod u 876
    refine ⟨?_, ?_, ?_, rk_le _⟩
    · have h1 := anchorG_pass (u / 876) (by omega) (u % 876) hr
      rwa [hdm] at h1
    · unfold key0
      omega
    · unfold key0
      omega
  by_cases hs' : s < 7884 <;> by_cases ht' : t < 7884
  · obtain ⟨h1, h2, h3, h4⟩ := pass s hs'
    obtain ⟨h5, h6, h7, h8⟩ := pass t ht'
    have ha : s / 876 ≤ 8 := by omega
    have hb : t / 876 ≤ 8 := by omega
    -- equal anchors have equal ranks: the windows `[7889 R + 1, 7889 R + 7884]` of different ranks
    -- are apart
    have hR : rk (afdC (c0 (s % 876))) = rk (afdC (c0 (t % 876))) := by
      rcases Nat.lt_trichotomy (rk (afdC (c0 (s % 876)))) (rk (afdC (c0 (t % 876)))) with
          hlt | heq | hgt
      · exfalso
        have h9 : 7889 * rk (afdC (c0 (s % 876))) + 7889 ≤ 7889 * rk (afdC (c0 (t % 876))) := by
            omega
        omega
      · exact heq
      · exfalso
        have h9 : 7889 * rk (afdC (c0 (t % 876))) + 7889 ≤ 7889 * rk (afdC (c0 (s % 876))) := by
            omega
        omega
    rw [hR] at h2 h3
    have hq : s / 876 = t / 876 := by omega
    have hk : key0 (s % 876) = key0 (t % 876) ∧ s / 876 = t / 876 := ⟨by omega, hq⟩
    have hr := key0_inj _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hk.1
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := pass s hs'
    have h5 := anchorG_fan (t - 7884) (by omega)
    rw [show 7884 + (t - 7884) = t by omega] at h5
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := pass t ht'
    have h5 := anchorG_fan (s - 7884) (by omega)
    rw [show 7884 + (s - 7884) = s by omega] at h5
    omega
  · have h5 := anchorG_fan (s - 7884) (by omega)
    have h6 := anchorG_fan (t - 7884) (by omega)
    rw [show 7884 + (s - 7884) = s by omega] at h5
    rw [show 7884 + (t - 7884) = t by omega] at h6
    omega

/-- **`PassDriverFupAnchorGen.generated_anchor_nodup'` on the encoded stock.** -/
theorem generatedG_anchor_nodup : (tileRowsG.map anchorCode).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro a b h
  simp only [List.get_eq_getElem, List.getElem_map] at h
  have ha : a.val < tileRowsG.length := by simpa using a.isLt
  have hb : b.val < tileRowsG.length := by simpa using b.isLt
  rw [tileRowsG_getElem a.val ha, tileRowsG_getElem b.val hb] at h
  rw [tileRowsG_length] at ha hb
  exact Fin.ext (anchorG_inj a.val b.val ha hb h)

end Tile.Construction.Passes.Fup.G4Anchor



end

-- source: Tile.Construction.Passes.Fup.RestrictAnchorCert
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RestrictAnchorCert

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.RestrictCodeCore

theorem generated_anchor_nodup_proof : (tileRows.map anchorCode).Nodup :=
  Tile.Construction.Passes.Fup.G4Anchor.generatedG_anchor_nodup

end Tile.Construction.Passes.Fup.RestrictAnchorCert



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fup in
open Tile.Construction.Passes.Fup.RestrictAnchorCert in
open Tile.Construction.Passes.Fup.PieceGenerated in
open Tile.Construction.Passes.Fup.RestrictCodeCore in
theorem solution :
    (tileRows.map anchorCode).Nodup :=
  @Tile.Construction.Passes.Fup.RestrictAnchorCert.generated_anchor_nodup_proof
end
