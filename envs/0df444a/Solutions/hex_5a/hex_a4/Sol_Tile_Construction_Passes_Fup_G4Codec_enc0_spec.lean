-- Prove2me | solution 1 for Tile.Construction.Passes.Fup.G4Codec.enc0_spec
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:29:59.515828+00:00
-- url     : https://prove2.me/submissions/3d676481-5b46-420d-846b-f253d69a8389

import Definitions.hex_de.hex_3a.Def_Tile_Construction_Passes_Fup_G4Codec
import Definitions.hex_05.hex_35.Def_Tile_Construction_Passes_Fup_IdentityTiles
import Definitions.hex_9a.hex_fd.Def_Tile_Construction_Passes_Lift_PaintLiftGeom_grp
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Data.String.Basic
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

-- source: Tile.Construction.Passes.Fup.G4CensusReturn
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J

theorem occ_nil_iff (l : LL) : Occ l [] ↔ False := by
  constructor
  · rintro ⟨_, h, _⟩
    cases h
  · intro h
    exact h.elim

theorem occT_nil_iff (l : LL) : OccT l [] ↔ False := by
  constructor
  · rintro ⟨_, h, _⟩
    cases h
  · intro h
    exact h.elim

theorem occ_cons_iff (l : LL) (m : MoveL) (ms : List MoveL) :
    Occ l (m :: ms) ↔ (∃ e, m.2 e = some l) ∨ Occ l ms := by
  constructor
  · rintro ⟨m', hm', e, he⟩
    rcases List.mem_cons.mp hm' with rfl | hm'
    · exact Or.inl ⟨e, he⟩
    · exact Or.inr ⟨m', hm', e, he⟩
  · rintro (⟨e, he⟩ | ⟨m', hm', e, he⟩)
    · exact ⟨m, List.mem_cons.mpr (Or.inl rfl), e, he⟩
    · exact ⟨m', List.mem_cons.mpr (Or.inr hm'), e, he⟩

theorem occT_cons_iff (l : LL) (t : PhysicalTile 3 LL) (ts : List (PhysicalTile 3 LL)) :
    OccT l (t :: ts) ↔ (∃ e, t e = some l) ∨ OccT l ts := by
  constructor
  · rintro ⟨t', ht', e, he⟩
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact Or.inl ⟨e, he⟩
    · exact Or.inr ⟨t', ht', e, he⟩
  · rintro (⟨e, he⟩ | ⟨t', ht', e, he⟩)
    · exact ⟨t, List.mem_cons.mpr (Or.inl rfl), e, he⟩
    · exact ⟨t', List.mem_cons.mpr (Or.inr ht'), e, he⟩

theorem occ_append_iff (l : LL) (A B : List MoveL) : Occ l (A ++ B) ↔ Occ l A ∨ Occ l B := by
  constructor
  · rintro ⟨m, hm, e, he⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact Or.inl ⟨m, hm, e, he⟩
    · exact Or.inr ⟨m, hm, e, he⟩
  · rintro (⟨m, hm, e, he⟩ | ⟨m, hm, e, he⟩)
    · exact ⟨m, List.mem_append.mpr (Or.inl hm), e, he⟩
    · exact ⟨m, List.mem_append.mpr (Or.inr hm), e, he⟩

theorem before_snd (m : MoveL) (g : LL) (up : Bool) :
    (beforeBridgeL m g up).2 = setFaceL m.2 (if up then yp else ym) (some (.shear g 0)) := rfl

theorem faces6_mem (t : PhysicalTile 3 LL) (e : Direction 3) : t e ∈ faces6 t :=
  Tile.Checker.TreeStock.Stock.dir_cases (fun e => t e ∈ faces6 t) (by simp [faces6])
      (by simp [faces6]) (by simp [faces6])
    (by simp [faces6]) (by simp [faces6]) (by simp [faces6]) e

theorem faces6_exists (t : PhysicalTile 3 LL) (o : Option LL) (h : o ∈ faces6 t) :
    ∃ e, t e = o := by
  simp only [faces6, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨xm, rfl⟩, ⟨xp, rfl⟩, ⟨ym, rfl⟩, ⟨yp, rfl⟩, ⟨zm, rfl⟩, ⟨zp, rfl⟩]

end Tile.Construction.Passes.Fup.G4CensusReturn



end

-- source: Tile.Construction.Passes.Fup.G4CensusStation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Fup.G4CensusReturn

theorem occT_labs (l : LL) (ts : List (PhysicalTile 3 LL)) : OccT l ts ↔ l ∈ labsOf ts := by
  unfold labsOf
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, e, he⟩
    exact ⟨t, ht, List.mem_filterMap.mpr ⟨t e, faces6_mem t e, he⟩⟩
  · rintro ⟨t, ht, hm⟩
    obtain ⟨o, ho, hro⟩ := List.mem_filterMap.mp hm
    obtain ⟨e, rfl⟩ := faces6_exists t o ho
    exact ⟨t, ht, e, hro⟩

end Tile.Construction.Passes.Fup.G4CensusStation



end

-- source: Tile.Construction.Passes.Fup.G4CensusRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ

theorem occR_labs (l : LR) (ms : List MoveR) : OccR l ms ↔ l ∈ labsR ms := by
  unfold labsR
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, e, he⟩
    refine ⟨m, hm, List.mem_filterMap.mpr ⟨m.2 e, ?_, he⟩⟩
    exact Tile.Checker.TreeStock.Stock.dir_cases
      (fun e => m.2 e ∈ [m.2 xm, m.2 xp, m.2 ym, m.2 yp, m.2 zm, m.2 zp])
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) e
  · rintro ⟨m, hm, hl⟩
    obtain ⟨o, ho, hro⟩ := List.mem_filterMap.mp hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨m, hm, xm, hro⟩, ⟨m, hm, xp, hro⟩, ⟨m, hm, ym, hro⟩, ⟨m, hm, yp, hro⟩,
      ⟨m, hm, zm, hro⟩, ⟨m, hm, zp, hro⟩]

theorem census_of_checkR (ms : List MoveR) (L : List LR) (h : censusCheckR ms L = true) (l : LR) :
    OccR l ms ↔ l ∈ L := by
  unfold censusCheckR at h
  rw [Bool.and_eq_true] at h
  obtain ⟨ha, hb⟩ := h
  rw [occR_labs]
  constructor
  · intro hm
    have := List.all_eq_true.mp ha l hm
    simpa using this
  · intro hm
    have := List.all_eq_true.mp hb l hm
    simpa using this

theorem route_census (l : LR) : OccR l routeMoves ↔ l ∈ routeLabs :=
  census_of_checkR _ _ (by decide +kernel) l

end Tile.Construction.Passes.Fup.G4CensusRoute



end

-- source: Tile.Construction.Passes.Fup.G4CensusShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Fup.G4CensusReturn

open Tile.Construction.Passes.Fup.G4CensusStation

/-- The seven bridge tiles carry exactly `shear g 0..7`. -/
theorem bridgeMoves_occ (a b : MoveL) (g : LL) (up : Bool) (l : LL) :
    Occ l (bridgeMovesL a b g up) ↔ l ∈ shearOf g := by
  unfold shearOf
  rw [List.mem_map]
  constructor
  · rintro ⟨m, hm, e, he⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
    change bridgeTileL g up k e = some l at he
    have hk := k.isLt
    simp only [bridgeTileL] at he
    split_ifs at he
    all_goals first
      | (injection he with he; exact ⟨k.val, List.mem_range.mpr (by omega), he⟩)
      | (injection he with he; exact ⟨k.val + 1, List.mem_range.mpr (by omega), he⟩)
      | cases he
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    by_cases h7 : k < 7
    · refine ⟨_, List.mem_map.mpr ⟨⟨k, h7⟩, List.mem_finRange _, rfl⟩,
        (if up then (if k = 0 then ym else zm) else (if k = 0 then yp else zp)), ?_⟩
      first
        | simp [bridgeTileL]
        | (cases up <;> by_cases hk0 : k = 0 <;> simp [bridgeTileL, hk0])
    · have hk7 : k = 7 := by omega
      subst hk7
      refine ⟨_, List.mem_map.mpr ⟨⟨6, by decide⟩, List.mem_finRange _, rfl⟩,
        (if up then zp else zm), ?_⟩
      cases up
      · first | rfl | simp [bridgeTileL] | (simp [bridgeTileL]; decide)
      · first | rfl | simp [bridgeTileL] | (simp [bridgeTileL]; decide)

theorem or_shuffle {A S O B : Prop} : (A ∨ (S ∨ (O ∨ B))) ↔ ((A ∨ O) ∨ (S ∨ B)) := by
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rintro ((h | h) | (h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-- **The shear, symbolically, for every label**: a label occurs in the sheared moves iff it occurs
on an erased tile or is a bridge label of a crossing (induction over `shearGoL`). -/
theorem shearGo_all (l : LL) (rest : List MoveL) :
    ∀ (oldPrev sp : MoveL) (a : Option MoveL), sp.2 = stage1 a oldPrev →
      (Occ l (shearGoL oldPrev sp rest) ↔
        OccT l (segT a none (oldPrev :: rest)) ∨ l ∈ bridgeLabs (oldPrev :: rest)) := by
  induction rest with
  | nil =>
      intro oldPrev sp a hsp
      have h1 : shearGoL oldPrev sp [] = [sp] := rfl
      have h2 : segT a none [oldPrev] = [stage1 a oldPrev] := rfl
      have h3 : bridgeLabs [oldPrev] = [] := rfl
      rw [h1, h2, h3, occ_cons_iff, occT_cons_iff, occ_nil_iff, occT_nil_iff, hsp]
      simp only [or_false, List.mem_nil_iff]
  | cons cur rest ih =>
      intro oldPrev sp a hsp
      have hseg : segT a none (oldPrev :: cur :: rest) =
          eraseTile (a, oldPrev, some cur) :: segT (some oldPrev) none (cur :: rest) := rfl
      have hbr : bridgeLabs (oldPrev :: cur :: rest) =
          crossLabs oldPrev cur ++ bridgeLabs (cur :: rest) := rfl
      rw [hseg, hbr, occT_cons_iff, List.mem_append]
      by_cases hu : crossesUpL oldPrev cur = true
      · have hs : shearGoL oldPrev sp (cur :: rest) =
            beforeBridgeL sp (crossedGlueL oldPrev true) true ::
              (bridgeMovesL sp (shiftedL cur) (crossedGlueL oldPrev true) true ++
                shearGoL cur (afterBridgeL (shiftedL cur) (crossedGlueL oldPrev true) true)
                    rest) := by
          simp only [shearGoL, List.cons_append]
          rw [if_pos hu]
        have ht : eraseTile (a, oldPrev, some cur) =
            (beforeBridgeL sp (crossedGlueL oldPrev true) true).2 := by
          show stage2 oldPrev (stage1 a oldPrev) (some cur) = _
          simp only [stage2]
          rw [if_pos hu, before_snd, before_snd, hsp]
        have hi : (afterBridgeL (shiftedL cur) (crossedGlueL oldPrev true) true).2 =
            stage1 (some oldPrev) cur := by
          simp only [stage1]
          rw [if_pos hu]
          rfl
        have hc : crossLabs oldPrev cur = shearOf (crossedGlueL oldPrev true) := by
          unfold crossLabs
          rw [if_pos hu]
        rw [hs, occ_cons_iff, occ_append_iff, ih cur _ (some oldPrev) hi, ht, bridgeMoves_occ, hc]
        exact or_shuffle
      · by_cases hd : crossesDownL oldPrev cur = true
        · have hs : shearGoL oldPrev sp (cur :: rest) =
              beforeBridgeL sp (crossedGlueL oldPrev false) false ::
                (bridgeMovesL sp (shiftedL cur) (crossedGlueL oldPrev false) false ++
                  shearGoL cur (afterBridgeL (shiftedL cur) (crossedGlueL oldPrev false) false)
                    rest) := by
            simp only [shearGoL, List.cons_append]
            rw [if_neg hu, if_pos hd]
          have ht : eraseTile (a, oldPrev, some cur) =
              (beforeBridgeL sp (crossedGlueL oldPrev false) false).2 := by
            show stage2 oldPrev (stage1 a oldPrev) (some cur) = _
            simp only [stage2]
            rw [if_neg hu, if_pos hd, before_snd, before_snd, hsp]
          have hi : (afterBridgeL (shiftedL cur) (crossedGlueL oldPrev false) false).2 =
              stage1 (some oldPrev) cur := by
            simp only [stage1]
            rw [if_neg hu, if_pos hd]
            rfl
          have hc : crossLabs oldPrev cur = shearOf (crossedGlueL oldPrev false) := by
            unfold crossLabs
            rw [if_neg hu, if_pos hd]
          rw [hs, occ_cons_iff, occ_append_iff, ih cur _ (some oldPrev) hi, ht, bridgeMoves_occ, hc]
          exact or_shuffle
        · have hs : shearGoL oldPrev sp (cur :: rest) = sp :: shearGoL cur (shiftedL cur) rest := by
            simp only [shearGoL]
            rw [if_neg hu, if_neg hd]
          have ht : eraseTile (a, oldPrev, some cur) = sp.2 := by
            show stage2 oldPrev (stage1 a oldPrev) (some cur) = _
            simp only [stage2]
            rw [if_neg hu, if_neg hd, hsp]
          have hi : (shiftedL cur).2 = stage1 (some oldPrev) cur := by
            simp only [stage1]
            rw [if_neg hu, if_neg hd]
            rfl
          have hc : crossLabs oldPrev cur = [] := by
            unfold crossLabs
            rw [if_neg hu, if_neg hd]
          rw [hs, occ_cons_iff, ih cur _ (some oldPrev) hi, ht, hc, List.mem_nil_iff, false_or]
          exact or_assoc.symm

theorem shear_all (l : LL) (ms : List MoveL) :
    Occ l (shearMovesL ms) ↔ OccT l (segT none none ms) ∨ l ∈ bridgeLabs ms := by
  cases ms with
  | nil =>
      show Occ l [] ↔ OccT l [] ∨ l ∈ ([] : List LL)
      rw [occ_nil_iff, occT_nil_iff, List.mem_nil_iff, or_false]
  | cons first rest =>
      show Occ l (shearGoL first (shiftedL first) rest) ↔ _
      exact shearGo_all l rest first (shiftedL first) none rfl

theorem occ_labsAll (l : LL) (ms : List MoveL) : Occ l (shearMovesL ms) ↔ l ∈ labsAll ms := by
  rw [shear_all, occT_labs, labsAll, List.mem_append]

theorem census_all_of_check (ms : List MoveL) (L : List LL) (h : censusAll ms L = true) (l : LL) :
    Occ l (shearMovesL ms) ↔ l ∈ L := by
  unfold censusAll at h
  rw [Bool.and_eq_true] at h
  obtain ⟨ha, hb⟩ := h
  rw [occ_labsAll]
  constructor
  · intro hm
    have := List.all_eq_true.mp ha l hm
    simpa using this
  · intro hm
    have := List.all_eq_true.mp hb l hm
    simpa using this

theorem census_all_even_false (l : LL) :
    Occ l (stationL .even false false) ↔ l ∈ stationAllLabs .even false :=
  census_all_of_check (stationPieceL .even false false) _ (by decide +kernel) l

theorem census_all_even_true (l : LL) :
    Occ l (stationL .even true true) ↔ l ∈ stationAllLabs .even true :=
  census_all_of_check (stationPieceL .even true true) _ (by decide +kernel) l

theorem census_all_odd_false (l : LL) :
    Occ l (stationL .odd false false) ↔ l ∈ stationAllLabs .odd false :=
  census_all_of_check (stationPieceL .odd false false) _ (by decide +kernel) l

theorem census_all_odd_true (l : LL) :
    Occ l (stationL .odd true true) ↔ l ∈ stationAllLabs .odd true :=
  census_all_of_check (stationPieceL .odd true true) _ (by decide +kernel) l

/-- **The station census, every label, every shape.** -/
theorem census_all (p : Parity) (b : Bool) (l : LL) :
    Occ l (stationL p b b) ↔ l ∈ stationAllLabs p b := by
  cases p <;> cases b
  exacts [census_all_even_false l, census_all_even_true l, census_all_odd_false l,
    census_all_odd_true l]

end Tile.Construction.Passes.Fup.G4CensusShear



end

-- source: Tile.Construction.Passes.Fup.G4LabCensus
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4LabCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity LL MoveL stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templatesP templates0 stationTiles routeTiles faces bitDep tileBitDep)

open Tile.Construction.Passes.Fup.G4CensusReturn (Occ)

open Tile.Construction.Passes.Fup.G4CensusShear (stationAllLabs census_all)

open Tile.Construction.Passes.Fup.G4CensusRoute (OccR routeLabs routeMoves route_census)

theorem faces_mem {α : Type} (t : PhysicalTile 3 α) (e : Direction 3) : t e ∈ faces t :=
  Stock.dir_cases (fun e => t e ∈ faces t) (by simp [faces]) (by simp [faces]) (by simp [faces])
    (by simp [faces]) (by simp [faces]) (by simp [faces]) e

theorem mem_faces {α : Type} (t : PhysicalTile 3 α) (x : α) : some x ∈ faces t ↔ ∃ e, t e =
    some x := by
  constructor
  · intro h
    simp only [faces, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h | h | h | h
    all_goals first | exact ⟨_, h.symm⟩ | exact ⟨_, h⟩
  · rintro ⟨e, he⟩
    rw [← he]
    exact faces_mem t e

theorem occF_map_faces (x : FLab) (ts : List (PhysicalTile 3 FLab)) :
    OccF x (ts.map faces) ↔ ∃ t ∈ ts, ∃ e, t e = some x := by
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact ⟨t, ht, (mem_faces t x).mp hx⟩
  · rintro ⟨t, ht, hx⟩
    exact ⟨faces t, List.mem_map.mpr ⟨t, ht, rfl⟩, (mem_faces t x).mpr hx⟩

theorem occF_append (x : FLab) (A B : List (List (Option FLab))) :
    OccF x (A ++ B) ↔ OccF x A ∨ OccF x B := by
  constructor
  · rintro ⟨r, hr, hx⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact Or.inl ⟨r, hr, hx⟩
    · exact Or.inr ⟨r, hr, hx⟩
  · rintro (⟨r, hr, hx⟩ | ⟨r, hr, hx⟩)
    · exact ⟨r, List.mem_append.mpr (Or.inl hr), hx⟩
    · exact ⟨r, List.mem_append.mpr (Or.inr hr), hx⟩

theorem relabel_some {α β : Type} (f : α → β) (t : PhysicalTile 3 α) (e : Direction 3) (x : β) :
    Tile.Construction.Passes.Lift.Lift1J.relabel f t e = some x ↔ ∃ l, t e = some l ∧ f l = x := by
  show Option.map f (t e) = some x ↔ _
  cases h : t e with
  | none => simp
  | some l => simp

/-- A label of a station tile is a tagged label of the station. -/
theorem occ_stationTiles (p : Parity) (b : Bool) (x : FLab) :
    (∃ t ∈ stationTiles p b, ∃ e, t e = some x) ↔ ∃ l, Occ l (stationL p b b) ∧ stL p b l = x := by
  unfold stationTiles
  constructor
  · rintro ⟨t, ht, e, he⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    obtain ⟨l, hl, rfl⟩ := (relabel_some _ _ _ _).mp he
    exact ⟨l, ⟨m, hm, e, hl⟩, rfl⟩
  · rintro ⟨l, ⟨m, hm, e, hl⟩, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, e, (relabel_some _ _ _ _).mpr ⟨l, hl, rfl⟩⟩

/-- A label of a route tile is a tagged label of the route. -/
theorem occ_routeTiles (p : Parity) (x : FLab) :
    (∃ t ∈ routeTiles p, ∃ e, t e = some x) ↔ ∃ l, OccR l routeMoves ∧ rtL p l = x := by
  unfold routeTiles
  constructor
  · rintro ⟨t, ht, e, he⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
    obtain ⟨l, hl, rfl⟩ := (relabel_some _ _ _ _).mp he
    exact ⟨l, ⟨m, hm, e, hl⟩, rfl⟩
  · rintro ⟨l, ⟨m, hm, e, hl⟩, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, e, (relabel_some _ _ _ _).mpr ⟨l, hl, rfl⟩⟩

/-- A tile carrying a bit-dependent label is kept by the filter of `templatesP`. -/
theorem tileBitDep_of (t : PhysicalTile 3 FLab) (e : Direction 3) (x : FLab) (he : t e = some x)
    (hx : bitDep x = true) : tileBitDep t = true := by
  unfold tileBitDep
  rw [List.any_eq_true]
  refine ⟨t e, faces_mem t e, ?_⟩
  rw [he]
  exact hx

theorem stL_eq_tag (p : Parity) (b : Bool) (l : LL) :
    stL p b l = .inl (Tile.Construction.Passes.Lift.Lift1J.tag' p
        Tile.Construction.Passes.Fup.TemplateTables.idS b
        Tile.Construction.Passes.Fup.TemplateTables.idS l) := by
  change Sum.inl (Tile.Construction.Passes.Lift.Lift1J.tag' p
      Tile.Construction.Passes.Fup.TemplateTables.idS b
    (Tile.Construction.Passes.Lift.Lft1Control.step Tile.Construction.Passes.Fup.TemplateTables.idS
        b) l) = _
  rw [Tile.Construction.Passes.Fup.IdentityTiles.step_idS]

/-- A label whose shape-`1` tag is not bit-dependent has the same tag in shape `0`. -/
theorem stL_nonDep (p : Parity) (l : LL) (hb : bitDep (stL p true l) = false) :
    stL p false l = stL p true l := by
  rw [stL_eq_tag, stL_eq_tag]
  rw [stL_eq_tag] at hb
  cases l <;> first
    | rfl
    | exact absurd hb (by simp [Tile.Construction.Passes.Lift.Lift1J.tag', bitDep])

/-- A label of station `1` whose tag is not bit-dependent is a label of station `0`. -/
theorem mem_false_of_nonDep (p : Parity) (l : LL) (hl : l ∈ stationAllLabs p true)
    (hb : bitDep (stL p true l) = false) : l ∈ stationAllLabs p false := by
  rw [stL_eq_tag] at hb
  cases l
  case lo nxt n =>
    cases p <;>
      simpa [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
          Tile.Construction.Passes.Fup.G4CensusStation.readerLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.storeLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.returnLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.loLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.guideLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.forkLabs,
        Tile.Construction.Passes.Fup.G4CensusShear.stationShearLabs,
            Tile.Construction.Passes.Fup.G4CensusShear.shearOf] using hl
  case ln e =>
    cases p <;>
      simpa [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
          Tile.Construction.Passes.Fup.G4CensusStation.readerLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.storeLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.returnLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.loLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.guideLabs,
            Tile.Construction.Passes.Fup.G4CensusStation.forkLabs,
        Tile.Construction.Passes.Fup.G4CensusShear.stationShearLabs,
            Tile.Construction.Passes.Fup.G4CensusShear.shearOf] using hl
  case bi =>
    simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.readerLabs]
  case cp =>
    simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.readerLabs]
  case branch c =>
    cases c <;> simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.readerLabs]
  case guide g =>
    cases g <;> simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.guideLabs]
  case reset =>
    simp [stationAllLabs, Tile.Construction.Passes.Fup.G4CensusStation.stationLabs,
        Tile.Construction.Passes.Fup.G4CensusStation.forkLabs]
  all_goals exact absurd hb (by simp [Tile.Construction.Passes.Lift.Lift1J.tag', bitDep])

theorem nonDep_sub (p : Parity) (l : LL) (hl : l ∈ stationAllLabs p true)
    (hb : bitDep (stL p true l) = false) :
    ∃ l' ∈ stationAllLabs p false, stL p false l' = stL p true l :=
  ⟨l, mem_false_of_nonDep p l hl hb, stL_nonDep p l hb⟩

theorem mem_flabsP_A (p : Parity) (l : LL) (hl : l ∈ stationAllLabs p false) :
    stL p false l ∈ flabsP p := by
  unfold flabsP
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))

theorem mem_flabsP_B (p : Parity) (l : LL) (hl : l ∈ stationAllLabs p true)
    (hb : bitDep (stL p true l) = true) : stL p true l ∈ flabsP p := by
  unfold flabsP
  exact List.mem_append_left _
    (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, hl, rfl⟩, hb⟩))

theorem mem_flabsP_C (p : Parity) (l : LR) (hl : l ∈ routeLabs) : rtL p l ∈ flabsP p := by
  unfold flabsP
  exact List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩)

/-- **The census of the pass-`0` templates of parity `p`.** -/
theorem templates_census (p : Parity) (x : FLab) : OccF x (templatesP p) ↔ x ∈ flabsP p := by
  unfold templatesP
  rw [occF_map_faces]
  constructor
  · rintro ⟨t, ht, e, he⟩
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨l, hl, rfl⟩ := (occ_stationTiles p false x).mp ⟨t, ht, e, he⟩
        exact mem_flabsP_A p l ((census_all p false l).mp hl)
      · obtain ⟨ht, -⟩ := List.mem_filter.mp ht
        obtain ⟨l, hl, rfl⟩ := (occ_stationTiles p true x).mp ⟨t, ht, e, he⟩
        have hl' := (census_all p true l).mp hl
        cases hb : bitDep (stL p true l)
        · obtain ⟨l', hl'', heq⟩ := nonDep_sub p l hl' hb
          rw [← heq]
          exact mem_flabsP_A p l' hl''
        · exact mem_flabsP_B p l hl' hb
    · obtain ⟨l, hl, rfl⟩ := (occ_routeTiles p x).mp ⟨t, ht, e, he⟩
      exact mem_flabsP_C p l ((route_census l).mp hl)
  · intro hx
    unfold flabsP at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        obtain ⟨t, ht, e, he⟩ :=
          (occ_stationTiles p false _).mpr ⟨l, (census_all p false l).mpr hl, rfl⟩
        exact ⟨t, List.mem_append_left _ (List.mem_append_left _ ht), e, he⟩
      · obtain ⟨hx, hb⟩ := List.mem_filter.mp hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        obtain ⟨t, ht, e, he⟩ :=
          (occ_stationTiles p true _).mpr ⟨l, (census_all p true l).mpr hl, rfl⟩
        exact ⟨t, List.mem_append_left _
          (List.mem_append_right _ (List.mem_filter.mpr ⟨ht, tileBitDep_of t e _ he hb⟩)), e, he⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      obtain ⟨t, ht, e, he⟩ := (occ_routeTiles p _).mpr ⟨l, (route_census l).mpr hl, rfl⟩
      exact ⟨t, List.mem_append_right _ ht, e, he⟩

/-- **The census of all pass-`0` templates.** -/
theorem templates0_census (x : FLab) : OccF x templates0 ↔ x ∈ flabsP .even ++ flabsP .odd := by
  unfold templates0
  rw [occF_append, templates_census, templates_census, List.mem_append]

end Tile.Construction.Passes.Fup.G4LabCensus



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

open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP templates0_census mem_flabsP_A mem_flabsP_B mem_flabsP_C)

theorem unrank1_rank1 (n h : ℕ) (hn : n ≠ h) : unrank1 (rank1 n h) h = n := by
  unfold rank1 unrank1
  split_ifs <;> omega

theorem rank1_lt (n h t : ℕ) (hn : n ≤ t) (hne : n ≠ h) (ht : h ≤ t) : rank1 n h < t := by
  unfold rank1
  split_ifs <;> omega

theorem unrank2_rank2 (n h1 h2 : ℕ) (hn1 : n ≠ h1) (hn2 : n ≠ h2) (h12 : h1 < h2) :
    unrank2 (rank2 n h1 h2) h1 h2 = n := by
  unfold rank2 unrank2 rank1 unrank1
  split_ifs <;> omega

theorem rank2_lt (n t h1 h2 : ℕ) (hn : n < t) (hne1 : n ≠ h1) (hne2 : n ≠ h2) (h12 : h1 < h2)
    (h2t : h2 < t) : rank2 n h1 h2 < t - 2 := by
  unfold rank2 rank1
  split_ifs <;> omega

theorem preBridge_eq (p : Parity) (b : Bool) :
    preBridge p b = nStore p + northTop b + nTerm p + (returnCount p b - 2) := rfl

theorem sizeP_eq (p : Parity) : sizeP p = routeOff p + 224 := by
  cases p <;> decide

theorem base_size (p : Parity) : baseP p + sizeP p ≤ 876 := by
  cases p <;> decide

theorem rdr_le_route (p : Parity) : rdrSize p ≤ routeOff p := by
  change rdrSize p ≤ rdrSize p + prvSize p false + prvSize p true
  omega

theorem prvOff_add (p : Parity) (b : Bool) : prvOff p b + prvSize p b ≤ routeOff p := by
  cases b
  · change rdrSize p + prvSize p false ≤ rdrSize p + prvSize p false + prvSize p true
    omega
  · change rdrSize p + prvSize p false + prvSize p true ≤ rdrSize p + prvSize p false + prvSize
      p true
    omega

/-- The two return holes lie inside the return range, the bridge hole first. -/
theorem holes_lt (p : Parity) (b : Bool) :
    returnBridgeHole p b < returnShearHole p b ∧ returnShearHole p b < returnCount p b ∧
      2 ≤ returnCount p b := by
  cases p <;> cases b <;> decide

theorem northShear_le (b : Bool) : northShear b ≤ northTop b := by
  cases b <;> decide

theorem routeOf_tail (r : ℕ) (h : r < 12) : routeOf r = .tailEdge r := by
  rw [routeOf, if_pos h]

theorem routeOf_west (r : ℕ) (h1 : 12 ≤ r) (h2 : r < 41) : routeOf r = .westEdge (r - 12) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_pos h2]

theorem routeOf_lowerT (r : ℕ) (h1 : 41 ≤ r) (h2 : r < 85) : routeOf r = .lowerEdge true
  (unrank2 (r - 41) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_pos h2]

theorem routeOf_lowerF (r : ℕ) (h1 : 85 ≤ r) (h2 : r < 129) : routeOf r = .lowerEdge false
  (unrank2 (r - 85) 10 35) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_pos h2]

theorem routeOf_head (r : ℕ) (h1 : 129 ≤ r) (h2 : r < 178) : routeOf r = .headEdge (unrank1 (r -
  129) 11) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_pos h2]

theorem routeOf_shLT10 (r : ℕ) (h1 : 178 ≤ r) (h2 : r < 186) : routeOf r = .shear (.lowerEdge
  true 10) (r - 178) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_pos h2]

theorem routeOf_shLT35 (r : ℕ) (h1 : 186 ≤ r) (h2 : r < 194) : routeOf r = .shear (.lowerEdge
  true 35) (r - 186) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega), if_pos h2]

theorem routeOf_shLF10 (r : ℕ) (h1 : 194 ≤ r) (h2 : r < 202) : routeOf r = .shear (.lowerEdge
  false 10) (r - 194) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_pos h2]

theorem routeOf_shLF35 (r : ℕ) (h1 : 202 ≤ r) (h2 : r < 210) : routeOf r = .shear (.lowerEdge
  false 35) (r - 202) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_pos h2]

theorem routeOf_shH (r : ℕ) (h1 : 210 ≤ r) (h2 : r < 218) : routeOf r = .shear (.headEdge 11) (r
  - 210) := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega), if_pos h2]

theorem routeOf_218 (r : ℕ) (h : r = 218) : routeOf r = .lowerStart true := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_pos h]

theorem routeOf_219 (r : ℕ) (h : r = 219) : routeOf r = .lowerStart false := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_pos h]

theorem routeOf_220 (r : ℕ) (h : r = 220) : routeOf r = .tailFork := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega), if_pos h]

theorem routeOf_221 (r : ℕ) (h : r = 221) : routeOf r = .upperStart := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_pos h]

theorem routeOf_222 (r : ℕ) (h : r = 222) : routeOf r = .westArrive := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_pos h]

theorem routeOf_westIn (r : ℕ) (h : 223 ≤ r) : routeOf r = .westIn := by
  rw [routeOf, if_neg (show ¬ r < 12 by omega), if_neg (show ¬ r < 41 by omega), if_neg (show ¬
    r < 85 by omega),
    if_neg (show ¬ r < 129 by omega), if_neg (show ¬ r < 178 by omega), if_neg (show ¬ r < 186
      by omega),
    if_neg (show ¬ r < 194 by omega), if_neg (show ¬ r < 202 by omega), if_neg (show ¬ r < 210
      by omega),
    if_neg (show ¬ r < 218 by omega), if_neg (show ¬ r = 218 by omega), if_neg (show ¬ r = 219
      by omega),
    if_neg (show ¬ r = 220 by omega), if_neg (show ¬ r = 221 by omega), if_neg (show ¬ r = 222
      by omega)]

theorem dec0_base (p : Parity) (r : ℕ) (hr : r < sizeP p) : dec0 (baseP p + r) = decP p r := by
  cases p
  · have h : 0 + r < 433 := by
      have h' : r < 433 := hr
      omega
    change (if 0 + r < 433 then decP .even (0 + r) else decP .odd (0 + r - 433)) = decP .even r
    rw [if_pos h, Nat.zero_add]
  · have h : ¬ (433 + r < 433) := by omega
    change (if 433 + r < 433 then decP .even (433 + r) else decP .odd (433 + r - 433)) = decP .odd r
    rw [if_neg h, Nat.add_sub_cancel_left]

theorem decP_rdr (p : Parity) (r : ℕ) (hr : r < rdrSize p) :
    decP p r = .inl (.rdr p idS (rdrOf p r)) := by
  unfold decP
  rw [if_pos hr]

theorem decP_prv (p : Parity) (b : Bool) (i : ℕ) (hi : i < prvSize p b) :
    decP p (prvOff p b + i) = .inl (.prv p idS b (prvOf p b i)) := by
  have e2 : prvOff p true = rdrSize p + prvSize p false := rfl
  have e3 : routeOff p = rdrSize p + prvSize p false + prvSize p true := rfl
  cases b
  · have e1 : prvOff p false = rdrSize p := rfl
    unfold decP
    split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]
  · unfold decP
    split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]

theorem decP_route (p : Parity) (i : ℕ) : decP p (routeOff p + i) = .inr (p, .D, routeOf i) := by
  have e2 : prvOff p true = rdrSize p + prvSize p false := rfl
  have e3 : routeOff p = rdrSize p + prvSize p false + prvSize p true := rfl
  unfold decP
  split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]

theorem good_of_decP (p : Parity) (x : FLab) (i : ℕ) (hi : i < sizeP p) (he : enc0 x = baseP p + i)
    (hd : decP p i = x) : Good x := by
  refine ⟨?_, ?_⟩
  · rw [he]
    have := base_size p
    omega
  · rw [he, dec0_base p i hi, hd]

theorem good_rdr (p : Parity) (l : LL) (h1 : rdrIdx p l < rdrSize p) (h2 : rdrOf p (rdrIdx p l)
  = l) :
    Good (.inl (.rdr p idS l)) := by
  have hs := sizeP_eq p
  have hr := rdr_le_route p
  refine good_of_decP p _ (rdrIdx p l) (by omega) rfl ?_
  rw [decP_rdr p _ h1, h2]

theorem good_prv (p : Parity) (b : Bool) (l : LL) (h1 : prvIdx p b l < prvSize p b)
    (h2 : prvOf p b (prvIdx p b l) = l) : Good (.inl (.prv p idS b l)) := by
  have hs := sizeP_eq p
  have ho := prvOff_add p b
  refine good_of_decP p _ (prvOff p b + prvIdx p b l) (by omega) rfl ?_
  rw [decP_prv p b _ h1, h2]

theorem good_route (p : Parity) (l : LR) (h1 : routeIdx l < 224) (h2 : routeOf (routeIdx l) = l) :
    Good (.inr (p, .D, l)) := by
  have hs := sizeP_eq p
  refine good_of_decP p _ (routeOff p + routeIdx l) (by omega) rfl ?_
  rw [decP_route p _, h2]

theorem step_idS (b : Bool) : step idS b = idS := by
  exact Tile.Construction.Passes.Lift.CopyFamily.identity_step b

theorem stL_eq (p : Parity) (b : Bool) (l : LL) : stL p b l = .inl (tag' p idS b idS l) := by
  change Sum.inl (tag' p idS b (step idS b) l) = _
  rw [step_idS]

theorem rtL_ne (p : Parity) (l : LR) (h : l ≠ .resetStart) : rtL p l = .inr (tagR p .D l) := by
  unfold rtL
  rw [if_neg h]

theorem prvOf_north (p : Parity) (b : Bool) (k : ℕ) (hk : k < northTop b) :
    prvOf p b (nStore p + k) = .northPath (unrank1 k (northShear b)) := by
  unfold prvOf
  split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]

theorem prvOf_return (p : Parity) (b : Bool) (k : ℕ) (hk : k < returnCount p b - 2) :
    prvOf p b (nStore p + northTop b + nTerm p + k) =
      .returnPath (unrank2 k (returnBridgeHole p b) (returnShearHole p b)) := by
  have hpb := preBridge_eq p b
  unfold prvOf
  split_ifs <;> first
    | omega
    | rw [show nStore p + northTop b + nTerm p + k - nStore p - northTop b - nTerm p = k by omega]

theorem prvOf_shearN (p : Parity) (b : Bool) (k : ℕ) (hk : k < 8) :
    prvOf p b (preBridge p b + 4 + k) = .shear (.northPath (northShear b)) k := by
  have hpb := preBridge_eq p b
  unfold prvOf
  split_ifs <;> first
    | omega
    | rw [show preBridge p b + 4 + k - preBridge p b - 4 = k by omega]

theorem prvOf_shearR (p : Parity) (b : Bool) (k : ℕ) :
    prvOf p b (preBridge p b + 12 + k) = .shear (.returnPath (returnShearHole p b)) k := by
  have hpb := preBridge_eq p b
  unfold prvOf
  split_ifs <;> first
    | omega
    | rw [show preBridge p b + 12 + k - preBridge p b - 12 = k by omega]

theorem good_north (p : Parity) (b : Bool) (n : ℕ) (hn : n < northTop b + 1) (hne : n ≠
  northShear b) :
    Good (stL p b (.northPath n)) := by
  rw [stL_eq]
  change Good (.inl (.prv p idS b (.northPath n)))
  have hs := northShear_le b
  have hr : rank1 n (northShear b) < northTop b := rank1_lt n _ _ (by omega) hne hs
  have hpb := preBridge_eq p b
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  refine good_prv p b _ ?_ ?_
  · change nStore p + rank1 n (northShear b) < prvSize p b
    omega
  · change prvOf p b (nStore p + rank1 n (northShear b)) = _
    rw [prvOf_north p b _ hr, unrank1_rank1 n _ hne]

theorem good_returnPath (p : Parity) (b : Bool) (n : ℕ) (hn : n < returnCount p b)
    (h1 : n ≠ returnBridgeHole p b) (h2 : n ≠ returnShearHole p b) : Good (stL p b (.returnPath
      n)) := by
  rw [stL_eq]
  change Good (.inl (.prv p idS b (.returnPath n)))
  obtain ⟨hh1, hh2, -⟩ := holes_lt p b
  have hk := rank2_lt n (returnCount p b) _ _ hn h1 h2 hh1 hh2
  have hpb := preBridge_eq p b
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  refine good_prv p b _ ?_ ?_
  · change nStore p + northTop b + nTerm p + rank2 n (returnBridgeHole p b) (returnShearHole p b) <
      prvSize p b
    omega
  · change prvOf p b (nStore p + northTop b + nTerm p +
      rank2 n (returnBridgeHole p b) (returnShearHole p b)) = _
    rw [prvOf_return p b _ hk, unrank2_rank2 n _ _ h1 h2 hh1]

theorem good_shearN (p : Parity) (b : Bool) (k : ℕ) (hk : k < 8) :
    Good (stL p b (.shear (.northPath (northShear b)) k)) := by
  rw [stL_eq]
  change Good (.inl (.prv p idS b (.shear (.northPath (northShear b)) k)))
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  refine good_prv p b _ ?_ ?_
  · change preBridge p b + 4 + k < prvSize p b
    omega
  · change prvOf p b (preBridge p b + 4 + k) = _
    exact prvOf_shearN p b k hk

theorem good_shearR (p : Parity) (b : Bool) (k : ℕ) (hk : k < 8) :
    Good (stL p b (.shear (.returnPath (returnShearHole p b)) k)) := by
  rw [stL_eq]
  change Good (.inl (.prv p idS b (.shear (.returnPath (returnShearHole p b)) k)))
  have hps : prvSize p b = preBridge p b + 4 + 16 := rfl
  refine good_prv p b _ ?_ ?_
  · change preBridge p b + 12 + k < prvSize p b
    omega
  · change prvOf p b (preBridge p b + 12 + k) = _
    exact prvOf_shearR p b k

theorem good_guideEdge (p : Parity) (b : Bool) (i : Fin 62) : Good (stL p b (.guide (.edge i)))
  := by
  rw [stL_eq]
  change Good (.inl (.rdr p idS (.guide (.edge i))))
  have hi := i.isLt
  have hs : rdrSize p = lo0 p + 15 + 62 := rfl
  refine good_rdr p _ ?_ ?_
  · change lo0 p + 15 + i.val < rdrSize p
    omega
  · change rdrOf p (lo0 p + 15 + i.val) = _
    unfold rdrOf
    split_ifs with h1 h2
    · omega
    · omega
    · have hv : (lo0 p + 15 + i.val - lo0 p - 15) % 62 = i.val := by omega
      exact congrArg (fun j => LL.guide (GuidePort.edge j)) (Fin.ext hv)

/-- A station reader is coded by its reader index. -/
theorem good_reader_roundtrip
    (p : Parity) (b : Bool) (l t : LL)
    (ht : tag' p idS b idS l = .rdr p idS t)
    (hi : rdrIdx p t < rdrSize p)
    (hr : rdrOf p (rdrIdx p t) = t) :
    Good (stL p b l) := by
  rw [stL_eq, ht]
  exact good_rdr p t hi hr

/-- A station-private label is coded by its private index. -/
theorem good_private_roundtrip
    (p : Parity) (b : Bool) (l : LL)
    (ht : tag' p idS b idS l = .prv p idS b l)
    (hi : prvIdx p b l < prvSize p b)
    (hr : prvOf p b (prvIdx p b l) = l) :
    Good (stL p b l) := by
  rw [stL_eq, ht]
  exact good_prv p b l hi hr

/-- The decoder reads either station-facing low label at its canonical slot. -/
theorem good_low_index (p : Parity) (b next : Bool) (n : ℕ)
    (hi : loIdx p n < lo0 p)
    (hr : loOf p (loIdx p n) = n) :
    Good (stL p b (.lo next n)) := by
  refine good_reader_roundtrip p b _ (.lo false n) ?_ ?_ ?_
  · cases next <;> rfl
  · change loIdx p n < rdrSize p
    simp only [rdrSize]
    omega
  · change rdrOf p (loIdx p n) = .lo false n
    simp [rdrOf, hi, hr]

theorem good_low_zero (p : Parity) (b next : Bool) :
    Good (stL p b (.lo next 0)) := by
  exact good_low_index p b next 0
    (by cases p <;> decide) (by cases p <;> rfl)

theorem good_low_three (p : Parity) (b next : Bool) :
    Good (stL p b (.lo next 3)) := by
  exact good_low_index p b next 3
    (by cases p <;> decide) (by cases p <;> rfl)

theorem good_low_even (b next : Bool) (n : ℕ) (hn : n < 4) :
    Good (stL .even b (.lo next n)) := by
  exact good_low_index .even b next n
    (by simpa [loIdx, lo0] using hn) (by rfl)

/-- Every fixed reader constructor round-trips through its generated slot. -/
theorem good_fixedReader (p : Parity) (b : Bool) (i : Fin 15) :
    Good (stL p b (fixOf i.val)) := by
  have ht : tag' p idS b idS (fixOf i.val) = .rdr p idS (fixOf i.val) := by
    fin_cases i <;> rfl
  have hi : rdrIdx p (fixOf i.val) = lo0 p + i.val := by
    fin_cases i <;> rfl
  refine good_reader_roundtrip p b _ _ ht ?_ ?_
  · rw [hi]
    have h := i.isLt
    unfold rdrSize
    omega
  · rw [hi]
    have hn : ¬ (lo0 p + i.val < lo0 p) := by omega
    have hm := i.isLt
    simp only [rdrOf, if_neg hn, Nat.add_sub_cancel_left, if_pos hm]

/-- Only the odd parity has the additional store edge. -/
theorem store_index_roundtrip (p : Parity) (e : StoreEdge)
    (he : p = .odd ∨ e ≠ .saSa2) :
    storeIdx p e < nStore p ∧
      storeOf p (storeIdx p e) = e := by
  cases p <;> cases e <;> simp_all [storeIdx, storeOf, nStore]

theorem good_store_edge (p : Parity) (b : Bool)
    (e : StoreEdge) (he : p = .odd ∨ e ≠ .saSa2) :
    Good (stL p b (.store e)) := by
  obtain ⟨hi, hr⟩ := store_index_roundtrip p e he
  refine good_private_roundtrip p b (.store e) rfl ?_ ?_
  · change storeIdx p e < prvSize p b
    have hs : prvSize p b =
      nStore p + northTop b + nTerm p +
        (returnCount p b - 2) + 4 + 16 := rfl
    rw [hs]
    omega
  · change prvOf p b (storeIdx p e) = .store e
    simp [prvOf, hi, hr]

/-- The terminal labels occupy the block following the north path. -/
theorem prvOf_term (p : Parity) (b : Bool) (k : ℕ)
    (hk : k < nTerm p) :
    prvOf p b (nStore p + northTop b + k) = termOf p k := by
  have h₁ : ¬ (nStore p + northTop b + k < nStore p) := by omega
  have h₂ : ¬ (nStore p + northTop b + k - nStore p < northTop b) := by omega
  have heq : nStore p + northTop b + k - nStore p -
      northTop b = k := by omega
  simp only [prvOf, if_neg h₁, if_neg h₂, heq, if_pos hk]

theorem term_index (p : Parity) (b : Bool) (k : ℕ)
    (hk : k < nTerm p) :
    prvIdx p b (termOf p k) = nStore p + northTop b + k := by
  cases p <;> cases b
  all_goals
    simp only [nTerm] at hk
    interval_cases k <;> rfl

theorem good_term_slot (p : Parity) (b : Bool) (k : ℕ)
    (hk : k < nTerm p) :
    Good (stL p b (termOf p k)) := by
  have hi := term_index p b k hk
  have ht : tag' p idS b idS (termOf p k) =
      .prv p idS b (termOf p k) := by
    cases p with
    | even =>
        by_cases h : k < 2 <;> simp [termOf, h, tag']
    | odd => rfl
  refine good_private_roundtrip p b (termOf p k) ht ?_ ?_
  · rw [hi]
    have hs : prvSize p b =
      nStore p + northTop b + nTerm p +
        (returnCount p b - 2) + 4 + 16 := rfl
    rw [hs]
    omega
  · rw [hi]
    exact prvOf_term p b k hk

/-- The four bridge labels are the two slot indices and two bits. -/
theorem good_bridge (p : Parity) (b : Bool)
    (k : Fin 2) (o : Bool) :
    Good (stL p b (.bridge k o)) := by
  refine good_private_roundtrip p b (.bridge k o) rfl ?_ ?_
  · change preBridge p b + 2 * k.val + bit o < prvSize p b
    have hk := k.isLt
    have ho : bit o ≤ 1 := by cases o <;> decide
    change preBridge p b + 2 * k.val + bit o <
      preBridge p b + 4 + 16
    omega
  · fin_cases k <;> cases o <;> cases p <;> cases b <;> rfl

theorem good_return_zero (p : Parity) (b : Bool) :
    Good (stL p b (.returnPath 0)) := by
  obtain ⟨h₁, h₂, -⟩ := holes_lt p b
  have hpos : 0 < returnBridgeHole p b := by
    cases p <;> cases b <;> decide
  have hn : 0 < returnCount p b := by omega
  have hb : (0 : ℕ) ≠ returnBridgeHole p b := by omega
  have hs : (0 : ℕ) ≠ returnShearHole p b := by omega
  exact good_returnPath p b 0 hn hb hs

theorem good_reader (p : Parity) (b : Bool) :
    ∀ l ∈ readerLabs b, Good (stL p b l) := by
  intro l hl
  simp only [readerLabs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_low_three p b false
  · exact good_fixedReader p b 0
  · exact good_fixedReader p b 1
  · exact good_fixedReader p b 2
  · exact good_fixedReader p b 3
  · exact good_fixedReader p b 4
  · exact good_fixedReader p b 5
  · cases b
    · exact good_fixedReader p false 6
    · exact good_fixedReader p true 7
  · cases b
    · exact good_fixedReader p false 8
    · exact good_fixedReader p true 9
  · cases b
    · exact good_fixedReader p false 10
    · exact good_fixedReader p true 11

theorem good_storeAB (p : Parity) (b : Bool) :
    ∀ l ∈ ([.store .saSb, .store .sbSc] ++
      (if p = .odd then [.store .saSa2] else []) : List LL),
      Good (stL p b l) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact good_store_edge p b .saSb (Or.inr (by decide))
    · exact good_store_edge p b .sbSc (Or.inr (by decide))
  · cases p with
    | even => simp at h
    | odd =>
        have he : l = LL.store .saSa2 := by simpa using h
        subst l
        exact good_store_edge .odd b .saSa2 (Or.inl rfl)

theorem good_term (p : Parity) (b : Bool) :
    ∀ l ∈ ((if p = .odd then
      (List.range 5).map (fun n => LL.oddRepair n)
      else [.evenJog 0, .evenJog 1, .evenDrop 0, .evenDrop 1]) : List LL),
      Good (stL p b l) := by
  cases p with
  | even =>
      intro l hl
      change l ∈ ([.evenJog 0, .evenJog 1,
        .evenDrop 0, .evenDrop 1] : List LL) at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · simpa [termOf, fin2] using good_term_slot .even b 0 (by decide)
      · simpa [termOf, fin2] using good_term_slot .even b 1 (by decide)
      · simpa [termOf, fin2] using good_term_slot .even b 2 (by decide)
      · simpa [termOf, fin2] using good_term_slot .even b 3 (by decide)
  | odd =>
      intro l hl
      change l ∈ (List.range 5).map (fun n => LL.oddRepair n) at hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
      have hk' : k < nTerm .odd := by
        simpa [nTerm] using (List.mem_range.mp hk)
      simpa [termOf] using good_term_slot .odd b k hk'

theorem good_storeC (p : Parity) (b : Bool) :
    ∀ l ∈ ([.returnPath 0, .bridge 0 false,
      .bridge 0 true] : List LL), Good (stL p b l) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact good_return_zero p b
  · exact good_bridge p b 0 false
  · exact good_bridge p b 0 true

theorem good_returnC (p : Parity) (b : Bool) :
    ∀ l ∈ ([.bridge 1 false, .bridge 1 true,
      .lo true 0] : List LL), Good (stL p b l) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact good_bridge p b 1 false
  · exact good_bridge p b 1 true
  · exact good_low_zero p b true

theorem good_lo (p : Parity) (b : Bool) :
    ∀ l ∈ loLabs p, Good (stL p b l) := by
  cases p with
  | even =>
      intro l hl
      change l ∈ ([.lo true 0, .lo true 1, .lo true 2,
        .guide .entrance] : List LL) at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact good_low_zero .even b true
      · exact good_low_even b true 1 (by decide)
      · exact good_low_even b true 2 (by decide)
      · exact good_fixedReader .even b 12
  | odd =>
      intro l hl
      change l ∈ ([.lo true 0, .guide .entrance] : List LL) at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact good_low_zero .odd b true
      · exact good_fixedReader .odd b 12

theorem good_guideC (p : Parity) (b : Bool) :
    ∀ l ∈ ([.guide .entrance, .guide .fork] : List LL),
      Good (stL p b l) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact good_fixedReader p b 12
  · exact good_fixedReader p b 13

theorem good_fork (p : Parity) (b : Bool) :
    ∀ l ∈ forkLabs, Good (stL p b l) := by
  intro l hl
  simp only [forkLabs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact good_fixedReader p b 13
  · exact good_low_three p b true
  · exact good_fixedReader p b 14

theorem good_store (p : Parity) (b : Bool) (l : LL) (hl : l ∈ storeLabs p b) : Good (stL p b l)
  := by
  unfold storeLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact good_storeAB p b l hl
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hl
        obtain ⟨hn1, hn2⟩ := List.mem_filter.mp hn
        have hb : (n != northShear b) = true := hn2
        exact good_north p b n (List.mem_range.mp hn1) (bne_iff_ne.mp hb)
    · exact good_term p b l hl
  · exact good_storeC p b l hl

theorem good_return (p : Parity) (b : Bool) (l : LL) (hl : l ∈ returnLabs p b) : Good (stL p b
  l) := by
  unfold returnLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hn1, hn2⟩ := List.mem_filter.mp hn
    have hb : (n != returnBridgeHole p b && n != returnShearHole p b) = true := hn2
    rw [Bool.and_eq_true] at hb
    exact good_returnPath p b n (List.mem_range.mp hn1) (bne_iff_ne.mp hb.1) (bne_iff_ne.mp hb.2)
  · exact good_returnC p b l hl

theorem good_guide (p : Parity) (b : Bool) (l : LL) (hl : l ∈ guideLabs) : Good (stL p b l) := by
  unfold guideLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact good_guideC p b l hl
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
    exact good_guideEdge p b i

theorem mem_shearOfL {g l : LL} (h : l ∈ Tile.Construction.Passes.Fup.G4CensusShear.shearOf g) :
    ∃ k, k < 8 ∧ l = LL.shear g k := by
  unfold Tile.Construction.Passes.Fup.G4CensusShear.shearOf at h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, List.mem_range.mp hk, rfl⟩

theorem good_shear (p : Parity) (b : Bool) (l : LL) (hl : l ∈ stationShearLabs p b) :
    Good (stL p b l) := by
  unfold stationShearLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨k, hk, rfl⟩ := mem_shearOfL hl
    exact good_shearN p b k hk
  · obtain ⟨k, hk, rfl⟩ := mem_shearOfL hl
    exact good_shearR p b k hk

/-- **Every label of station `(p, b)` has its code, and the code decodes to it.** -/
theorem good_station (p : Parity) (b : Bool) (l : LL) (hl : l ∈ stationAllLabs p b) :
    Good (stL p b l) := by
  unfold stationAllLabs stationLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · rcases List.mem_append.mp hl with hl | hl
          · rcases List.mem_append.mp hl with hl | hl
            · exact good_reader p b l hl
            · exact good_store p b l hl
          · exact good_return p b l hl
        · exact good_lo p b l hl
      · exact good_guide p b l hl
    · exact good_fork p b l hl
  · exact good_shear p b l hl

theorem not_mem_one {i a : ℕ} (h : i ∉ [a]) : i ≠ a := by
  intro e
  apply h
  rw [e]
  exact List.mem_cons.mpr (Or.inl rfl)

theorem not_mem_two {i a b : ℕ} (h : i ∉ [a, b]) : i ≠ a ∧ i ≠ b := by
  refine ⟨fun e => h ?_, fun e => h ?_⟩
  · rw [e]
    exact List.mem_cons.mpr (Or.inl rfl)
  · rw [e]
    exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))

theorem of_rangeBut {n : ℕ} {holes : List ℕ} {i : ℕ} (h : i ∈ rangeBut n holes) :
    i < n ∧ i ∉ holes := by
  unfold rangeBut at h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  refine ⟨List.mem_range.mp h1, fun hm => ?_⟩
  have h3 : holes.contains i = true := by simpa using hm
  have h4 : (!holes.contains i) = true := h2
  rw [h3] at h4
  exact absurd h4 (by decide)

theorem mem_shearOfR {g l : LR} (h : l ∈ Tile.Construction.Passes.Fup.G4CensusRoute.shearOf g) :
    ∃ k, k < 8 ∧ l = LR.shear g k := by
  unfold Tile.Construction.Passes.Fup.G4CensusRoute.shearOf at h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, List.mem_range.mp hk, rfl⟩

/-- A route label other than the reset start: its code is `routeIdx`, decoded by `routeOf`. -/
theorem good_rt (p : Parity) (l : LR) (hne : l ≠ .resetStart) (i : ℕ) (hi : routeIdx l = i)
    (h1 : i < 224) (h2 : routeOf i = l) : Good (rtL p l) := by
  rw [rtL_ne p l hne]
  subst hi
  exact good_route p l h1 h2

theorem good_tailEdge (p : Parity) (i : ℕ) (hi : i < 12) : Good (rtL p (.tailEdge i)) :=
  good_rt p (.tailEdge i) (by intro h; cases h) i rfl (by omega)
    (routeOf_tail i hi)

theorem good_westEdge (p : Parity) (i : ℕ) (hi : i < 29) : Good (rtL p (.westEdge i)) :=
  good_rt p (.westEdge i) (by intro h; cases h) (12 + i) rfl (by omega)
    (by rw [routeOf_west (12 + i) (by omega) (by omega), Nat.add_sub_cancel_left])

theorem good_lowerEdge (p : Parity) (f : Bool) (i : ℕ) (hi : i < 46) (h10 : i ≠ 10) (h35 : i ≠ 35) :
    Good (rtL p (.lowerEdge f i)) := by
  have hb := rank2_lt i 46 10 35 hi h10 h35 (by decide) (by decide)
  have hu := unrank2_rank2 i 10 35 h10 h35 (by decide)
  cases f
  · exact good_rt p (.lowerEdge false i) (by intro h; cases h) (85 + rank2 i 10 35) rfl (by omega)
      (by rw [routeOf_lowerF (85 + rank2 i 10 35) (by omega) (by omega),
        Nat.add_sub_cancel_left, hu])
  · exact good_rt p (.lowerEdge true i) (by intro h; cases h) (41 + rank2 i 10 35) rfl (by omega)
      (by rw [routeOf_lowerT (41 + rank2 i 10 35) (by omega) (by omega),
        Nat.add_sub_cancel_left, hu])

theorem good_headEdge (p : Parity) (i : ℕ) (hi : i < 50) (h11 : i ≠ 11) : Good (rtL p (.headEdge
  i)) := by
  have hb := rank1_lt i 11 49 (by omega) h11 (by decide)
  have hu := unrank1_rank1 i 11 h11
  exact good_rt p (.headEdge i) (by intro h; cases h) (129 + rank1 i 11) rfl (by omega)
    (by rw [routeOf_head (129 + rank1 i 11) (by omega) (by omega), Nat.add_sub_cancel_left, hu])

theorem good_shearLower (p : Parity) (f : Bool) (h : ℕ) (hh : h = 10 ∨ h = 35) (k : ℕ) (hk : k <
  8) :
    Good (rtL p (.shear (.lowerEdge f h) k)) := by
  rcases hh with rfl | rfl <;> cases f
  · exact good_rt p (.shear (.lowerEdge false 10) k) (by intro h; cases h) (194 + k) rfl (by omega)
      (by rw [routeOf_shLF10 (194 + k) (by omega) (by omega), Nat.add_sub_cancel_left])
  · exact good_rt p (.shear (.lowerEdge true 10) k) (by intro h; cases h) (178 + k) rfl (by omega)
      (by rw [routeOf_shLT10 (178 + k) (by omega) (by omega), Nat.add_sub_cancel_left])
  · exact good_rt p (.shear (.lowerEdge false 35) k) (by intro h; cases h) (202 + k) rfl (by omega)
      (by rw [routeOf_shLF35 (202 + k) (by omega) (by omega), Nat.add_sub_cancel_left])
  · exact good_rt p (.shear (.lowerEdge true 35) k) (by intro h; cases h) (186 + k) rfl (by omega)
      (by rw [routeOf_shLT35 (186 + k) (by omega) (by omega), Nat.add_sub_cancel_left])

theorem good_shearHead (p : Parity) (k : ℕ) (hk : k < 8) : Good (rtL p (.shear (.headEdge 11) k)) :=
  good_rt p (.shear (.headEdge 11) k) (by intro h; cases h) (210 + k) rfl (by omega)
    (by rw [routeOf_shH (210 + k) (by omega) (by omega), Nat.add_sub_cancel_left])

theorem good_tailC (p : Parity) :
    ∀ l ∈ ([.resetStart, .tailFork, .lowerStart true, .upperStart] : List LR), Good (rtL p l) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · change Good (stL p false (fixOf 14))
    exact good_fixedReader p false 14
  · exact good_rt p .tailFork (by intro h; cases h) 220 rfl (by omega) (routeOf_220 220 rfl)
  · exact good_rt p (.lowerStart true) (by intro h; cases h) 218 rfl (by omega) (routeOf_218 218
    rfl)
  · exact good_rt p .upperStart (by intro h; cases h) 221 rfl (by omega) (routeOf_221 221 rfl)

theorem good_lowerC (p : Parity) (f : Bool) : ∀ l ∈ ([.lowerStart f, .westIn] : List LR), Good
  (rtL p l) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · cases f
    · exact good_rt p (.lowerStart false) (by intro h; cases h) 219 rfl (by omega) (routeOf_219
      219 rfl)
    · exact good_rt p (.lowerStart true) (by intro h; cases h) 218 rfl (by omega) (routeOf_218
      218 rfl)
  · exact good_rt p .westIn (by intro h; cases h) 223 rfl (by omega) (routeOf_westIn 223 (by omega))

theorem good_westC (p : Parity) :
    ∀ l ∈ ([.westIn, .westArrive, .lowerStart false, .upperStart] : List LR), Good (rtL p l) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact good_rt p .westIn (by intro h; cases h) 223 rfl (by omega) (routeOf_westIn 223 (by omega))
  · exact good_rt p .westArrive (by intro h; cases h) 222 rfl (by omega) (routeOf_222 222 rfl)
  · exact good_rt p (.lowerStart false) (by intro h; cases h) 219 rfl (by omega) (routeOf_219
    219 rfl)
  · exact good_rt p .upperStart (by intro h; cases h) 221 rfl (by omega) (routeOf_221 221 rfl)

theorem good_headC (p : Parity) :
    ∀ l ∈ ([.upperStart, .launch] : List LR), l ≠ .launch → Good (rtL p l) := by
  intro l hl hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact good_rt p .upperStart (by intro h; cases h) 221 rfl (by omega) (routeOf_221 221 rfl)
  · exact False.elim (hne rfl)

theorem good_tail (p : Parity) (l : LR) (hl : l ∈ tailLabs) : Good (rtL p l) := by
  unfold tailLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact good_tailC p l hl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact good_tailEdge p i (List.mem_range.mp hi)

theorem good_lower (p : Parity) (f : Bool) (l : LR) (hl : l ∈ lowerLabs f) : Good (rtL p l) := by
  unfold lowerLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact good_lowerC p f l hl
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
        obtain ⟨hi1, hi2⟩ := of_rangeBut hi
        obtain ⟨h10, h35⟩ := not_mem_two hi2
        exact good_lowerEdge p f i hi1 h10 h35
    · obtain ⟨k, hk, rfl⟩ := mem_shearOfR hl
      exact good_shearLower p f 10 (Or.inl rfl) k hk
  · obtain ⟨k, hk, rfl⟩ := mem_shearOfR hl
    exact good_shearLower p f 35 (Or.inr rfl) k hk

theorem good_west (p : Parity) (l : LR) (hl : l ∈ westLabs) : Good (rtL p l) := by
  unfold westLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact good_westC p l hl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact good_westEdge p i (List.mem_range.mp hi)

theorem good_head (p : Parity) (l : LR) (hl : l ∈ headLabs) (hn : l ≠ .launch) : Good (rtL p l)
  := by
  unfold headLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · exact good_headC p l hl hn
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      obtain ⟨hi1, hi2⟩ := of_rangeBut hi
      exact good_headEdge p i hi1 (not_mem_one hi2)
  · obtain ⟨k, hk, rfl⟩ := mem_shearOfR hl
    exact good_shearHead p k hk

/-- **Every route label but the launch has its code, and the code decodes to it.** -/
theorem good_routeAll (p : Parity) (l : LR) (hl : l ∈ routeLabs) (hn : l ≠ .launch) :
    Good (rtL p l) := by
  unfold routeLabs at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact good_tail p l hl
        · exact good_lower p true l hl
      · exact good_west p l hl
    · exact good_lower p false l hl
  · exact good_head p l hl hn

/-- **The left inverse on the census labels of parity `p`.** -/
theorem good_flabsP (p : Parity) (x : FLab) (hx : x ∈ flabsP p) (hlx : isLaunch x = false) :
  Good x := by
  unfold flabsP at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact good_station p false l hl
    · obtain ⟨hx, -⟩ := List.mem_filter.mp hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact good_station p true l hl
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    refine good_routeAll p l hl ?_
    rintro rfl
    cases p <;> exact absurd hlx (by decide)

/-- **The codec is injective on the pass-`0` labels**, with codes below `876`. -/
theorem enc0_spec_proof (x : FLab) (hx : OccF x templates0) (hl : isLaunch x = false) :
    enc0 x < 876 ∧ dec0 (enc0 x) = x := by
  rcases List.mem_append.mp ((templates0_census x).mp hx) with h | h
  · exact good_flabsP .even x h hl
  · exact good_flabsP .odd x h hl

end Tile.Construction.Passes.Fup.G4Codec



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fup in
open Tile.Construction.Passes.Fup.G4Codec in
open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag') in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR) in
open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL) in
open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT) in
open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort) in
open Tile.Construction.Passes.Lift.Lft1Control (step) in
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey) in
open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs) in
open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs) in
open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs routeLabs) in
open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP) in
theorem solution :
    ∀ (x : FLab) (hx : OccF x templates0) (hl : isLaunch x = false),
    enc0 x < 876 ∧ dec0 (enc0 x) = x :=
  @Tile.Construction.Passes.Fup.G4Codec.enc0_spec_proof
end
