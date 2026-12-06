-- Prove2me | solution 1 for Tile.Construction.Passes.Fup.RouteTables.prefixTable_head
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:35:04.688211+00:00
-- url     : https://prove2.me/submissions/24c16213-7b5a-4cef-b732-20a4bdc88a11

import Definitions.hex_0b.hex_27.Def_Tile_Construction_Passes_Fup_G4Faces
import Definitions.hex_aa.hex_e6.Def_Tile_Construction_Passes_Fup_TypedRows
import Definitions.hex_c3.hex_17.Def_Tile_Construction_Passes_Fup_RouteTables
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
import Aesop.Search.Queue
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz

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

-- source: Tile.Construction.Passes.Fup.TypedTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedTables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 templatesP stationTiles routeTiles tileBitDep faces)

theorem rowOf_lt (t : PhysicalTile 3 FLab) (h : faces t ∈ templates0) :
    rowOf t < templates0.length :=
  List.findIdx_lt_length_of_exists ⟨faces t, h, decide_eq_true rfl⟩

/-- **The link**: a tile of the pass sits at its row. -/
theorem rowOf_link (t : PhysicalTile 3 FLab) (h : faces t ∈ templates0) :
    templates0[rowOf t]? = some (faces t) := by
  have hl := rowOf_lt t h
  unfold rowOf at hl ⊢
  rw [List.getElem?_eq_getElem hl]
  exact congrArg some (of_decide_eq_true (List.findIdx_getElem (w := hl)))

end Tile.Construction.Passes.Fup.TypedTables



end

-- source: Tile.Construction.Passes.Fup.G4Faces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Faces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch)

open Tile.Construction.Passes.Fup.G4Length (stationTiles_length stationL_length_even stationL_length_odd stationBitDep_length_even stationBitDep_length_odd routeTiles_length)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 luLab codeG bucketG)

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

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 codeG labG faceAt portCode tileRowsG tileRowsG_length)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Fup.RestrictCodeCore (anchorCode)

theorem rk_le (i : ℕ) : rk i ≤ 5 := by
  unfold rk
  split_ifs <;> omega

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

end Tile.Construction.Passes.Fup.G4Anchor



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

open Tile.Construction.Passes.Fup.G4Anchor (keyT rk afdC allT_nodup)

open Tile.Construction.Passes.Fup.TypedTables (rowOf rowOf_lt rowOf_link entOf stationT firstT segT headT)

theorem templates0_nodup : templates0.Nodup := by
  rw [templates0_eq]
  exact List.Nodup.of_map keyF (by rw [List.map_map]; exact allT_nodup)

/-- **The offset rule**: a tile with the faces of template tile `k` sits at row `k`. -/
theorem rowOf_eq {t u : PhysicalTile 3 FLab} (k : ℕ) (hu : allT[k]? = some u)
    (hf : faces u = faces t) :
    rowOf t = k := by
  have hget : templates0[k]? = some (faces t) := by
    rw [templates0_eq, List.getElem?_map, hu, ← hf]
    rfl
  have hk : k < templates0.length := by
    refine Nat.lt_of_not_le fun hc => ?_
    rw [List.getElem?_eq_none hc] at hget
    cases hget
  have hmem : faces t ∈ templates0 := List.mem_of_getElem? hget
  have hl := rowOf_lt t hmem
  have h1 := rowOf_link t hmem
  rw [List.getElem?_eq_getElem hl] at h1
  rw [List.getElem?_eq_getElem hk] at hget
  have e1 := Option.some.inj h1
  have e2 := Option.some.inj hget
  have hpw := List.pairwise_iff_getElem.mp templates0_nodup
  rcases Nat.lt_trichotomy (rowOf t) k with hlt | heq | hgt
  · exact absurd (e1.trans e2.symm) (hpw _ _ hl hk hlt)
  · exact heq
  · exact absurd (e2.trans e1.symm) (hpw _ _ hk hl hgt)

theorem entCk_spec {α : Type} (g : α → FLab) (dx x y z : ℤ) (k : ℕ)
    (o : Option (Position 3 × PhysicalTile 3 α)) (h : entCk g dx x y z o allT[k]? = true) :
    o.map (entOf dx g) = some (x, y, z, k) := by
  match o, hu : allT[k]?, h with
  | some m, some u, h =>
    simp only [entCk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1, h2⟩, hf⟩ := h
    show some (m.1 0 + dx, m.1 1, m.1 2, rowOf (relabel g m.2)) = some (x, y, z, k)
    rw [h0, h1, h2, rowOf_eq k hu hf.symm]
  | none, _, h => exact absurd h Bool.false_ne_true
  | some _, none, h => exact absurd h Bool.false_ne_true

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

theorem len_e01 : (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep).length =
    208 := by
  rw [List.length_append, len_s0e, stationBitDep_length_even]

theorem len_o01 : (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep).length =
    218 := by
  rw [List.length_append, len_s0o, stationBitDep_length_odd]

theorem tilesP_route (p : Parity) :
    (tilesP p)[(stationTiles p false ++ (stationTiles p true).filter tileBitDep).length]? =
      (routeTiles p)[0]? := by
  unfold tilesP
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]

theorem allT_reset : ∀ p : Parity, allT[resetIdx p]? = (routeTiles p)[0]?
  | .even => by
    show allT[208]? = _
    rw [allT_even 208 (by decide), ← tilesP_route .even, len_e01]
  | .odd => by
    show allT[651]? = _
    rw [allT_odd' 218 651 (by omega), ← tilesP_route .odd, len_o01]

/-- One comparison per parity: the tail's head sits at `(0,2,0)` in its frame. -/
theorem resetCk (p : Parity) :
    entCk (rtL p) (-31) 0 2 0 TR[0]? (routeTiles p)[0]? = true := by
  cases p <;> decide +kernel

theorem firstT_head (p : Parity) :
    (firstT p)[0]? = some ((0 : ℤ), (2 : ℤ), (0 : ℤ), resetIdx p) := by
  unfold firstT
  rw [List.getElem?_map]
  exact entCk_spec _ _ _ _ _ _ _ (by rw [allT_reset]; exact resetCk p)

end Tile.Construction.Passes.Fup.TypedRows



end

-- source: Tile.Construction.Passes.Fup.Tables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Tables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.TypedRows (firstT_head)

theorem shiftEntries_zero : ∀ l : List Entry, shiftEntries 0 l = l
  | [] => rfl
  | e :: l => congrArg (e :: ·) (shiftEntries_zero l)

theorem shiftEntries_eq_map (n : ℕ) (l : List Entry) :
    shiftEntries n l = l.map (shiftEntry n) := (rfl)

theorem head?_shiftEntries (n : ℕ) (l : List Entry) :
    (shiftEntries n l).head? = l.head?.map (shiftEntry n) := by
  rw [shiftEntries_eq_map, List.head?_map]

theorem firstTable_shift (j : Fin 9) (p : Bool) :
    firstTable j p = shiftEntries (876 * j.val) (firstTable 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem resetRow_shift (j : Fin 9) (p : Bool) : resetRow j p = resetRow 0 p + 876 * j.val := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem firstTable_head_one : ∀ p : Bool,
    (firstTable 0 p).head? = some ((0 : ℤ), (2 : ℤ), (0 : ℤ), resetRow 0 p) := by
  intro p
  rw [List.head?_eq_getElem?]
  cases p
  · exact firstT_head .even
  · exact firstT_head .odd

/-- The final exit's row is the head of the generated return piece `first`,
whose own frame is anchored at `(0,2,0)`: `(0,2,0) + (31,0,0) = (31,2,0)`. -/
theorem firstTable_head : ∀ (j : Fin 9) (p : Bool),
    (firstTable j p).head? = some ((0 : ℤ), (2 : ℤ), (0 : ℤ), resetRow j p) := by
  intro j p
  rw [firstTable_shift j p, head?_shiftEntries, firstTable_head_one p, resetRow_shift j p]
  rfl

end Tile.Construction.Passes.Fup.Tables



end

-- source: Tile.Construction.Passes.Fup.RouteTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Tables

theorem shiftEntries_map_shiftX (n : ℕ) (dx : ℤ) (l : List Entry) :
    (shiftEntries n l).map (shiftX dx) = shiftEntries n (l.map (shiftX dx)) := by
  rw [shiftEntries_eq_map, shiftEntries_eq_map, List.map_map, List.map_map]
  rfl

theorem prefixTable_shift (j : Fin 9) (p : Bool) :
    prefixTable j p = shiftEntries (876 * j.val) (prefixTable 0 p) := by
  unfold prefixTable
  rw [firstTable_shift j p, shiftEntries_map_shiftX]

theorem prefixTable_head_one : ∀ p : Bool,
    (prefixTable 0 p).head? = some ((31 : ℤ), (2 : ℤ), (0 : ℤ), resetRow 0 p) := by
  intro p
  unfold prefixTable
  rw [List.head?_map, firstTable_head 0 p]
  rfl

theorem prefixTable_head_proof : ∀ (j : Fin 9) (p : Bool),
    (prefixTable j p).head? = some ((31 : ℤ), (2 : ℤ), (0 : ℤ), resetRow j p) := by
  intro j p
  rw [prefixTable_shift j p, head?_shiftEntries, prefixTable_head_one p, resetRow_shift j p]
  rfl

end Tile.Construction.Passes.Fup.RouteTables



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fup in
open Tile.Construction.Passes.Fup.RouteTables in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Fup.PieceGenerated in
open Tile.Construction.Passes.Fup.Tables in
theorem solution :
    ∀ (j : Fin 9) (p : Bool),
    (prefixTable j p).head? = some ((31 : ℤ), (2 : ℤ), (0 : ℤ), resetRow j p) :=
  @Tile.Construction.Passes.Fup.RouteTables.prefixTable_head_proof
end
