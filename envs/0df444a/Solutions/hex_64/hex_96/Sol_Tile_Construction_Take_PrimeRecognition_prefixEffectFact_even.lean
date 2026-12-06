-- Prove2me | solution 1 for Tile.Construction.Take.PrimeRecognition.prefixEffectFact_even
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:36:42.672846+00:00
-- url     : https://prove2.me/submissions/a82dede1-63a2-4e6c-8f3e-48d864ed4258

import Definitions.hex_40.hex_8b.Def_Tile_Construction_Take_PrimeRecognition

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.Side
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFSide

/-- Overwriting entries preserves the number of option rows. -/
theorem setRows_length (t : List (List (Bool × Nat)))
    (rows : List (Nat × List (Bool × Nat))) :
    (setRows t rows).length = t.length := by
  induction rows generalizing t with
  | nil => rfl
  | cons row rows ih =>
      change (setRows (t.set row.1 row.2) rows).length = t.length
      rw [ih, List.length_set]

/-- The side-digit changes preserve the number of rows for every base table. -/
theorem optTable_length (base : List (List (Bool × Nat))) (d : Nat) :
    (optTable base d).length = base.length := by
  simp only [optTable, setRows_length]

end Tile.Construction.Select.Select.BFSide



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

/-- `build d l` leaves exactly the elements past the first `2^d - 1`. -/
theorem build_snd_length {α : Type} : ∀ (d : ℕ) (l : List α),
    (build d l).2.length = l.length - (2 ^ d - 1)
  | 0, l => by simp [build]
  | d + 1, l => by
      have ih1 := build_snd_length d l
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      have h1 : 0 < 2 ^ d := Nat.pow_pos (by decide)
      unfold build
      split
      · rename_i lt heq
        rw [heq] at ih1
        simp only [List.length_nil] at ih1 ⊢
        omega
      · rename_i lt v l2 heq
        rw [heq] at ih1
        have ih2 := build_snd_length d l2
        split
        rename_i rt l3 heq2
        rw [heq2] at ih2
        simp only [List.length_cons] at ih1 ih2 ⊢
        omega

/-- **The tree fit moves to a table with the same key table and as many rows.** -/
theorem TreeOK.of_tables {D E : Data} (h : TreeOK D) (hk : E.keyTable = D.keyTable)
    (ho : E.optTable.length = D.optTable.length) : TreeOK E := by
  unfold TreeOK at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have hl := congrArg List.length h1
    rw [build_snd_length, zipRecs_length] at hl
    apply List.eq_nil_of_length_eq_zero
    rw [build_snd_length, zipRecs_length, hk]
    exact hl
  · rw [ho, hk]
    exact h2

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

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

-- source: Tile.Construction.Select.DiffStates
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

namespace BFDiffStates

/-- Every side-`2` difference state is a side-`1` difference state. -/
theorem sideTwo_sub : ∀ s ∈ sideTwo, s ∈ oddSides := by decide

end BFDiffStates

namespace Data

/-- A code table outside `R'` is outside every `R` contained in `R'`. -/
theorem all_out_mono {α : Type} {R R' : List ℕ} (hR : ∀ s ∈ R, s ∈ R')
    {ct : List (α × ℕ)} (hc : ct.all (fun x => !R'.contains x.2) = true) :
    ct.all (fun x => !R.contains x.2) = true := by
  rw [List.all_eq_true]
  intro x hx
  have h' := out_of_all hc hx
  cases hx2 : R.contains x.2
  · rfl
  · have hm' : R'.contains x.2 = true :=
      List.contains_iff_mem.mpr (hR _ (List.contains_iff_mem.mp hx2))
    rw [hm'] at h'
    exact absurd h' (by decide)

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.ReachOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Reach

variable {σ : Type} (code : σ → ℕ)

theorem newByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ newByCode code f xs ys → x ∈ xs
  | 0, _, _, _, h => by simp [newByCode] at h
  | _ + 1, [], _, _, h => by simp [newByCode] at h
  | _ + 1, _ :: _, [], _, h => by simpa only [newByCode] using h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [newByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons_of_mem _ (newByCode_sub f as (b :: bs) h)
      · exact List.mem_cons_of_mem _ (newByCode_sub f as bs h)
      · exact newByCode_sub f (a :: as) bs h

theorem mergeByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ mergeByCode code f xs ys → x ∈ xs ∨ x ∈ ys
  | 0, _, _, _, h => by simpa only [mergeByCode, List.mem_append] using h
  | _ + 1, [], _, _, h => by
      simp only [mergeByCode] at h
      exact Or.inr h
  | _ + 1, _ :: _, [], _, h => by
      simp only [mergeByCode] at h
      exact Or.inl h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [mergeByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases mergeByCode_sub f as (b :: bs) h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · rcases mergeByCode_sub f (a :: as) bs h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem unionByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ unionByCode code f xs ys → x ∈ xs ∨ x ∈ ys
  | 0, _, _, _, h => by simpa only [unionByCode, List.mem_append] using h
  | _ + 1, [], _, _, h => by
      simp only [unionByCode] at h
      exact Or.inr h
  | _ + 1, _ :: _, [], _, h => by
      simp only [unionByCode] at h
      exact Or.inl h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [unionByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f as (b :: bs) h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f as bs h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f (a :: as) bs h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem unionPass_sub : ∀ (runs : List (List (σ × ℕ))) {x : σ × ℕ},
    x ∈ (unionPass code runs).flatten → x ∈ runs.flatten
  | [], _, h => by simp [unionPass] at h
  | [_], _, h => by simpa only [unionPass] using h
  | xs :: ys :: rest, x, h => by
      simp only [unionPass, List.flatten_cons, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases unionByCode_sub code _ xs ys h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (unionPass_sub rest h))

theorem unionRuns_sub : ∀ (n : ℕ) (runs : List (List (σ × ℕ))) {x : σ × ℕ},
    x ∈ unionRuns code n runs → x ∈ runs.flatten
  | 0, _, _, h => by simpa only [unionRuns] using h
  | _ + 1, [], _, h => by simp [unionRuns] at h
  | _ + 1, [_], _, h => by simpa only [unionRuns, List.flatten_cons, List.flatten_nil,
      List.append_nil] using h
  | n + 1, xs :: ys :: rest, _, h => by
      simp only [unionRuns] at h
      exact unionPass_sub code _ (unionRuns_sub n _ h)

theorem sortByCode_sub (l : List (σ × ℕ)) {x : σ × ℕ} (h : x ∈ sortByCode code l) :
    x ∈ l := by
  have h' := unionRuns_sub code _ _ h
  simp only [List.mem_flatten, List.mem_map] at h'
  obtain ⟨_, ⟨y, hy, rfl⟩, hx⟩ := h'
  rw [List.mem_singleton] at hx
  rw [hx]
  exact hy

/-- **Every pair the search returns satisfies an invariant** that holds on its first layer and
passes to successors. -/
theorem reachCodes_all (P : σ × ℕ → Prop) (succ : σ × ℕ → List (σ × ℕ))
    (hP : ∀ x, P x → ∀ y ∈ succ x, P y) :
    ∀ (f : ℕ) (seen frontier : List (σ × ℕ)), (∀ x ∈ seen, P x) →
      (∀ x ∈ frontier, P x) → ∀ x ∈ reachCodes code succ f seen frontier, P x
  | 0, seen, _, hs, _, x, hx => by
      simp only [reachCodes] at hx
      exact hs x hx
  | f + 1, seen, frontier, hs, hf, x, hx => by
      have hnew : ∀ y ∈ newByCode code listFuel (sortByCode code (frontier.flatMap succ)) seen,
          P y := by
        intro y hy
        have hy' := sortByCode_sub code _ (newByCode_sub code _ _ _ hy)
        obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.mp hy'
        exact hP z (hf z hz) y hyz
      have hseen : ∀ y ∈ mergeByCode code listFuel seen
          (newByCode code listFuel (sortByCode code (frontier.flatMap succ)) seen), P y := by
        intro y hy
        rcases mergeByCode_sub code _ _ _ hy with hy | hy
        · exact hs y hy
        · exact hnew y hy
      simp only [reachCodes] at hx
      split_ifs at hx
      · exact hs x hx
      · exact reachCodes_all P succ hP f _ _ hseen hnew x hx
      · exact hseen x hx

end Reach

section Out

variable {R : List ℕ} {D E : Data}

theorem map_some_inv {α β : Type} {f : α → β} :
    ∀ {o : Option α} {y : β}, o.map f = some y → ∃ r, f r = y
  | some r, _, h => ⟨r, Option.some.inj h⟩
  | none, _, h => by simp at h

/-- A table run from a state outside a closed `R` ends outside `R`. -/
theorem tableScan_out (h : Data.TablesAgree R D E) : ∀ (w : List (Bool × Bool)) (s : ℕ),
    R.contains s = false → R.contains (D.tableScan s w).1 = false
  | [], _, hs => hs
  | σ :: w, _, hs => tableScan_out h w _ (h.pick_target hs σ.1 σ.2)

theorem treeScan_out (h : Data.TablesAgree R D E) (hT : TreeOK D) (w : List (Bool × Bool))
    (s : ℕ) (hs : R.contains s = false) : R.contains (tableScanT (recTree D) s w).1 = false := by
  rw [Data.tableScanT_eq D hT]
  exact tableScan_out h w s hs

/-- **The SELECT code table stays outside `R`** when its header state does. -/
theorem selReach_out (alpha : List Sym) (h : Data.TablesAgree R D E) (hT : TreeOK D)
    (K : KeyCode (Ph × (Bool × Bool × Bool × Bool))) {start : ℕ}
    (hs : R.contains start = false) :
    ∀ x ∈ selReach alpha D K start, R.contains x.2 = false := by
  have h0 : ∀ x ∈ [((ph0, (false, false, false, false)), (D.pick start true false).2)],
      R.contains x.2 = false := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact h.pick_target hs true false
  refine reachCodes_all K.code (fun x => R.contains x.2 = false) _ ?_ reachFuel _ _ h0 h0
  intro x hx y hy
  simp only [selSucc, List.mem_flatMap, List.mem_filterMap] at hy
  obtain ⟨s, -, a, -, hy⟩ := hy
  split at hy
  · cases hy
  · obtain ⟨r, rfl⟩ := map_some_inv hy
    exact treeScan_out h hT _ _ hx

end Out

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1e.keyTable = BF.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 1).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF1e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 2).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF2e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF3e.keyTable = BF.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 3).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF3e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF1e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF1e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF1e.keyALIGN, BF1e.keyFUP, BF1e.keyPACE, BF1e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF3eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF3e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF3e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF3e.keyALIGN, BF3e.keyFUP, BF3e.keyPACE, BF3e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- The SELECT codes lie outside `diffStates`: the search starts at `selStart`, outside
`diffStates`, and no table step enters `diffStates` from outside (`selReach_out`). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have h := selReach_out _ tables_agree BF.treeOK _ (by decide) y hy
  simpa using h

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF3eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- No SELECT code lies in `diffStates` (the side-`1` check: same codes, same states). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true :=
  BF1e.sel_out

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF2eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- No SELECT code lies in `diffStates` (the side-`1` check, `diffStates ⊆ BF1e.diffStates`). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true :=
  Data.all_out_mono (R' := BFDiffStates.oddSides) BFDiffStates.sideTwo_sub BF1e.sel_out

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.TraceTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord (Sym)

open Tile.Checker.IndexTree

/-- The tree fits of the even tables are the certificate modules' `treeOK` (side `0` a kernel
walk, sides `1`-`3` by `TreeOK.of_tables`, `Tile.Construction.Select.Transfer`). -/
theorem treeOK_BF : TreeOK BF.data := BF.treeOK

theorem treeOK_BF1e : TreeOK BF1e.data := BF1e.treeOK

theorem treeOK_BF2e : TreeOK BF2e.data := BF2e.treeOK

theorem treeOK_BF3e : TreeOK BF3e.data := BF3e.treeOK

end Tile.Construction.Select.TraceTable



end

-- source: Tile.Construction.Select.PrefixNames
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixNames

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Family.SelectSpelling

/-- This structural array identity never inspects the positive order. -/
theorem nameFromPositive_eq (positive : Array Nat) (s : Nat) :
    nameFromPositive positive s =
      (#[StateName.al,StateName.out,StateName.pa,StateName.sel,StateName.q 0] ++
        positive.map (fun k => StateName.q (k+1)))[s]? := by
  simp only [nameFromPositive,Array.getElem?_append,Array.getElem?_map] <;> rfl

/-- Every index, including an invalid one, agrees with the original name
array. Only the append/map definition is exposed at specialization. -/
theorem fastName_eq (s : Nat) : fastName s = stationStateNames[s]? := by
  simpa only [fastName,stationStateNames] using nameFromPositive_eq stationPositiveQOrder s

theorem fastNamedTakeB_eq (s : Nat) (b bp : Bool) (t : Nat) :
    fastNamedTakeB s b bp t = Tile.Construction.Select.PrefixEffect.namedTakeB s b bp t := by
  -- The two generated Option matchers are compared only after their
  -- scrutinees have become constructors. Comparing them at concrete
  -- mapped-array getters would force unnecessary kernel reduction.
  cases hs : fastName s <;> cases ht : fastName t
  all_goals
    have hs' := (fastName_eq s).symm.trans hs
    have ht' := (fastName_eq t).symm.trans ht
    simp only [fastNamedTakeB,takeFromNames,Tile.Construction.Select.PrefixEffect.namedTakeB,hs,ht,
        hs',ht']

end Tile.Construction.Select.PrefixNames



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem activeT_spec (D : Data) (hTree : Tile.Construction.Select.TraceTable.TreeOK D) (s : Nat) :
    activeT D (Tile.Construction.Select.TraceTable.recTree D) s = true ↔
      s < D.n ∧ 4 ≤ D.keyOf s := by
  simp only [activeT,Bool.and_eq_true,decide_eq_true_eq,
    Tile.Construction.Select.TraceTable.keyT_eq D hTree]

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Select.PrefixLocal
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixLocal

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Select.PrefixEffect

theorem enabled_next (ps : Plans) (edge : Nat → Bool → Bool → Nat → Bool)
    (last : Bool) (n : Node) (b : Bool) (o : Bool × Nat) (a : Bool) :
    enabled (next ps edge last n b o) a = true ↔
      enabled n a = true ∧ bitMatches ps edge last n.1 b o a = true := by
  cases a <;> simp only [enabled,next,Bool.and_eq_true,Bool.false_eq_true,if_false,if_true]

theorem guard_sound {ps : Plans} {n : Node} (h : guardB ps n = true) :
    (∃ a, enabled n a = true) ∧ (∀ a, enabled n a = true → ∃ p, ps a = some p) := by
  have hh : nonempty n = true ∧
      [false,true].all (fun a => !enabled n a || (ps a).isSome) = true := by
    simpa only [guardB,Bool.and_eq_true] using h
  constructor
  · have hor : n.2.1 = true ∨ n.2.2 = true := by
      simpa only [nonempty,Bool.or_eq_true] using hh.1
    rcases hor with hs | ht
    · exact ⟨false,hs⟩
    · exact ⟨true,ht⟩
  · intro a ha
    have hp := List.all_eq_true.mp hh.2 a (by cases a <;> simp)
    simp only [ha,Bool.not_true,Bool.false_or] at hp
    cases he : ps a with
    | none => simp only [he,Option.isSome_none,Bool.false_eq_true] at hp
    | some p => exact ⟨p,rfl⟩

theorem end_sound {ps : Plans} {n : Node} (h : endB ps n = true)
    (a : Bool) (p : Plan) (ha : enabled n a = true) (hp : ps a = some p) :
    p.finish n.1 = true := by
  have hh := List.all_eq_true.mp h a (by cases a <;> simp)
  simpa only [ha,hp,Bool.not_true,Bool.false_or] using hh

theorem bitMatches_sound {ps : Plans} {edge : Nat → Bool → Bool → Nat → Bool}
    {last : Bool} {s : Nat} {b : Bool} {o : Bool × Nat} {a : Bool}
    (h : bitMatches ps edge last s b o a = true) :
    ∃ p, ps a = some p ∧ p.output.head? = some o.1 ∧
      p.events.head? = some (edge s b o.1 o.2) ∧ (last = true → p.finish o.2 = true) := by
  cases hp : ps a with
  | none => simp only [bitMatches,hp,Bool.false_eq_true] at h
  | some p =>
    refine ⟨p,rfl,?_⟩
    have hh : (p.output.head? = some o.1 ∧ p.events.head? = some (edge s b o.1 o.2)) ∧
        (!last || p.finish o.2) = true := by
      simpa only [bitMatches,hp,Bool.and_eq_true,decide_eq_true_eq] using h
    exact ⟨hh.1.1,hh.1.2,fun hl => by simpa only [hl,Bool.not_true,Bool.false_or] using hh.2⟩

theorem local_sound {opts : Nat → Bool → List (Bool × Nat)} {active : Nat → Bool}
    {ps : Plans} {edge : Nat → Bool → Bool → Nat → Bool} {last b : Bool} {n : Node}
    (h : localB opts active ps edge last b n = true) :
    active n.1 = true ∧
      (∀ o ∈ opts n.1 b, nonempty (next ps edge last n b o) = true) ∧
      (∀ a, enabled n a = true → ∃ o ∈ opts n.1 b, bitMatches ps edge last n.1 b o a = true) := by
  have hh : (active n.1 = true ∧
      (opts n.1 b).all (fun o => nonempty (next ps edge last n b o)) = true) ∧
      [false,true].all (fun a => !enabled n a ||
        (opts n.1 b).any (fun o => bitMatches ps edge last n.1 b o a)) = true := by
    simpa only [localB,Bool.and_eq_true] using h
  refine ⟨hh.1.1,fun o ho => List.all_eq_true.mp hh.1.2 o ho,?_⟩
  intro a ha
  have h := List.all_eq_true.mp hh.2 a (by cases a <;> simp)
  simp only [ha,Bool.not_true,Bool.false_or] at h
  exact List.any_eq_true.mp h

theorem next_mem {opts : Nat → Bool → List (Bool × Nat)} {ps : Plans}
    {edge : Nat → Bool → Bool → Nat → Bool} {last b : Bool} {nodes : List Node}
    {n : Node} (hn : n ∈ nodes) {o : Bool × Nat} (ho : o ∈ opts n.1 b) :
    next ps edge last n b o ∈ nextLevel opts ps edge last b nodes := by
  rw [nextLevel,List.mem_eraseDups]
  exact List.mem_flatMap.mpr ⟨n,hn,List.mem_map.mpr ⟨o,ho,rfl⟩⟩

theorem take_succ_head (xs : List Bool) (b : Bool) (h : xs.head? = some b) (k : Nat) :
    xs.take (k+1) = b :: xs.tail.take k := by
  cases xs with
  | nil => cases h
  | cons c cs =>
    have hc : c = b := Option.some.inj h
    subst c
    rfl

/-- Monotone action-class filtering supplies a coherent action for the
entire prefix; merging identical nodes preserves this invariant. -/
theorem run_sound (D : Data) (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool)
    (hOpts : ∀ s b, D.opts s b = opts s b)
    (hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s) :
    ∀ input ps nodes, runCheck opts active edge ps input nodes = true →
      ∀ n ∈ nodes, NodeFact D edge ps n input := by
  intro input
  induction input with
  | nil =>
    intro ps nodes h n hn
    have hh : nodes.all (guardB ps) = true ∧ nodes.all (endB ps) = true := by
      simpa only [runCheck,Bool.and_eq_true] using h
    have hg := guard_sound (List.all_eq_true.mp hh.1 n hn)
    have he := List.all_eq_true.mp hh.2 n hn
    constructor
    · intro k hk t out events hp
      have hk0 : k = 0 := by simpa only [List.length_nil,Nat.le_zero] using hk
      subst k
      cases hp
      obtain ⟨a,ha⟩ := hg.1
      obtain ⟨p,hp⟩ := hg.2 a ha
      exact ⟨a,p,ha,hp,rfl,rfl,fun _ => end_sound he a p ha hp⟩
    · intro a p ha hp k hk
      have hk0 : k = 0 := by simpa only [List.length_nil,Nat.le_zero] using hk
      subst k
      exact ⟨n.1,.nil n.1,fun _ => end_sound he a p ha hp⟩
  | cons b bs ih =>
    intro ps nodes h n hn
    have hh : nodes.all (guardB ps) = true ∧
        (nodes.all (localB opts active ps edge bs.isEmpty b) = true ∧
        runCheck opts active edge (tails ps) bs (nextLevel opts ps edge bs.isEmpty b nodes) =
            true) := by
      simpa only [runCheck,Bool.and_eq_true] using h
    have hg := guard_sound (List.all_eq_true.mp hh.1 n hn)
    have hl := local_sound (List.all_eq_true.mp hh.2.1 n hn)
    have hchild := ih (tails ps) (nextLevel opts ps edge bs.isEmpty b nodes) hh.2.2
    constructor
    · intro k hk t out events hp
      cases k with
      | zero =>
        cases hp
        obtain ⟨a,ha⟩ := hg.1
        obtain ⟨p,hp⟩ := hg.2 a ha
        exact ⟨a,p,ha,hp,rfl,rfl,fun hf => by simp at hf⟩
      | succ k =>
        simp only [List.take_succ_cons] at hp
        cases hp with
        | cons s rb rest out events t r hr hs hb hkey hp =>
          have ho : (r.bp,r.t) ∈ opts n.1 b := by
            rw [← hOpts]
            simpa only [hs,hb] using ((D.mem_rows r).mp hr).2
          have hc := hchild _ (next_mem hn ho)
          obtain ⟨a,p',ha,hp',hout,hev,hfinish⟩ := hc.reverse k
              (by simp only [List.length_cons] at hk; omega) _ _ _ hp
          obtain ⟨ha0,hm⟩ := (enabled_next _ _ _ _ _ _ a).mp ha
          obtain ⟨p,hp0,hout0,hev0,_⟩ := bitMatches_sound hm
          have hpt : p' = tailPlan p := by
            have ht : some (tailPlan p) = some p' := by
                simpa only [tails,hp0,Option.map_some] using hp'
            exact (Option.some.inj ht).symm
          subst p'
          refine ⟨a,p,ha0,hp0,?_,?_,?_⟩
          · rw [take_succ_head p.output r.bp hout0 k]
            exact congrArg (List.cons r.bp) hout
          · rw [take_succ_head p.events (edge n.1 b r.bp r.t) hev0 k]
            exact congrArg (List.cons (edge n.1 b r.bp r.t)) hev
          · intro hf
            exact hfinish (by simp only [List.length_cons] at hf; omega)
    · intro a p ha hp k hk
      cases k with
      | zero => exact ⟨n.1,.nil n.1,fun hf => by simp at hf⟩
      | succ k =>
        obtain ⟨o,ho,hm⟩ := hl.2.2 a ha
        have hn' := (enabled_next _ _ _ _ _ _ a).mpr ⟨ha,hm⟩
        obtain ⟨q,hq,hout0,hev0,_⟩ := bitMatches_sound hm
        have hqp : q = p := Option.some.inj (hq.symm.trans hp)
        subst q
        have htp : tails ps a = some (tailPlan p) := by simp only [tails,hp,Option.map_some]
        obtain ⟨t,hpath,hfinish⟩ := (hchild _ (next_mem hn ho)).forward a (tailPlan p) hn' htp k
          (by simp only [List.length_cons] at hk; omega)
        have hactive := (hActive n.1).mp hl.1
        have hr : (⟨n.1,b,o.1,o.2⟩ : Row) ∈ D.rows := by
          apply (D.mem_rows _).mpr
          exact ⟨hactive.1,by rw [hOpts]; exact ho⟩
        refine ⟨t,?_,fun hf => hfinish (by simp only [List.length_cons] at hf; omega)⟩
        rw [List.take_succ_cons,take_succ_head p.output o.1 hout0 k,
          take_succ_head p.events (edge n.1 b o.1 o.2) hev0 k]
        exact .cons n.1 b (bs.take k) ((tailPlan p).output.take k)
          ((tailPlan p).events.take k) t ⟨n.1,b,o.1,o.2⟩ hr rfl rfl hactive.2 hpath

/-- The local checker supplies the existing history-indexed contract,
without recording those histories during the closed computation. -/
theorem checkPlans_sound (D : Data) (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool)
    (hOpts : ∀ s b, D.opts s b = opts s b)
    (hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s)
    (ps : Plans) (s : Nat) (input : List Bool)
    (h : checkPlans opts active edge ps s input = true) :
    NodeFact D edge ps (initial ps s) input :=
  run_sound D opts active edge hOpts hActive input ps [initial ps s] h _ (by simp)

theorem action_isTake (a : Act) : action (isTake a) = a := by cases a <;> rfl

theorem singleton_plan {p q : Plan} {a : Bool} (h : singletonPlans p a = some q) : q = p := by
  cases a with
  | false => exact (Option.some.inj h).symm
  | true => cases h

theorem initial_enabled (ps : Plans) (s : Nat) (a : Bool) (p : Plan) (h : ps a = some p) :
    enabled (initial ps s) a = true := by
  cases a <;> simp only [initial,enabled,Bool.false_eq_true,if_false,if_true,h,Option.isSome_some]

theorem expectedEvents_take (g : Bool × Bool × Bool × Bool) (s : Sym) (a : Act)
    (k n : Nat) (hk : k ≤ n) :
    (expectedEvents g s a n).take k = expectedEvents g s a k := by
  unfold expectedEvents
  rw [← List.map_take,List.take_range,Nat.min_eq_left hk]

/-- The result has exactly the accepted six-field prefix/effect type. -/
theorem prefixLocal_sound (D : Data) (ct : SelCode) (start : Nat)
    (hTree : Tile.Construction.Select.TraceTable.TreeOK D)
    (hCheck : prefixLocalCheck D ct start = true) : PrefixEffectFact D ct start := by
  let opts := Tile.Construction.Select.TraceTable.optsT
      (Tile.Construction.Select.TraceTable.recTree D)
  let active := activeT D (Tile.Construction.Select.TraceTable.recTree D)
  have hOpts : ∀ s b, D.opts s b = opts s b :=
    fun s b => (Tile.Construction.Select.TraceTable.optsT_eq D hTree s b).symm
  have hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s := activeT_spec D hTree
  change ((checkPlans opts active namedTakeB (singletonPlans (headerPlan ct)) start [true] &&
    ct.all (fun x => selAlphabetF.all fun s => decide (phStep x.1.1 s = phBad) ||
      checkPlans opts active namedTakeB (bodyPlans ct x s) x.2 (encF s))) &&
    ct.all (fun x => decide (x.1.1 ≠ phFin) ||
      checkPlans opts active namedTakeB (singletonPlans terminalPlan) x.2 (encF Sym.E))) =
          true at hCheck
  have hh : (checkPlans opts active namedTakeB (singletonPlans (headerPlan ct)) start [true] =
      true ∧
    ct.all (fun x => selAlphabetF.all fun s => decide (phStep x.1.1 s = phBad) ||
      checkPlans opts active namedTakeB (bodyPlans ct x s) x.2 (encF s)) = true) ∧
    ct.all (fun x => decide (x.1.1 ≠ phFin) ||
      checkPlans opts active namedTakeB (singletonPlans terminalPlan) x.2 (encF Sym.E)) = true := by
    simpa only [Bool.and_eq_true] using hCheck
  have hheader := checkPlans_sound D opts active namedTakeB hOpts hActive _ start [true] hh.1.1
  have hbody : ∀ x ∈ ct, ∀ s ∈ selAlphabetF, phStep x.1.1 s ≠ phBad →
      NodeFact D namedTakeB (bodyPlans ct x s) (initial (bodyPlans ct x s) x.2) (encF s) := by
    intro x hx s hs hp
    have h := List.all_eq_true.mp (List.all_eq_true.mp hh.1.2 x hx) s hs
    simp only [hp,decide_false,Bool.false_or] at h
    exact checkPlans_sound D opts active namedTakeB hOpts hActive _ _ _ h
  have hterminal : ∀ x ∈ ct, x.1.1 = phFin →
      NodeFact D namedTakeB (singletonPlans terminalPlan)
        (initial (singletonPlans terminalPlan) x.2) (encF Sym.E) := by
    intro x hx hp
    have h := List.all_eq_true.mp hh.2 x hx
    have hn : ¬ x.1.1 ≠ phFin := fun hne => hne hp
    simp only [hn,decide_false,Bool.false_or] at h
    exact checkPlans_sound D opts active namedTakeB hOpts hActive _ _ _ h
  constructor
  · intro t out events hpath
    obtain ⟨a,p,_,hp,ho,he,hf⟩ := hheader.reverse 1 (by simp) t out events
        (by simpa only [initial,List.take_succ_cons,List.take_zero] using hpath)
    have hpp := singleton_plan hp
    subst p
    exact ⟨ho,he,of_decide_eq_true (hf rfl)⟩
  · have hp : singletonPlans (headerPlan ct) false = some (headerPlan ct) := rfl
    obtain ⟨t,hpath,hf⟩ := hheader.forward false (headerPlan ct)
      (initial_enabled _ _ _ _ hp) hp 1 (by simp)
    exact ⟨t,by simpa only [initial,headerPlan,List.take_succ_cons,List.take_zero] using hpath,
      of_decide_eq_true (hf rfl)⟩
  · intro x hx hp k hk t out events hpath
    obtain ⟨a,p,_,hpp,ho,he,_⟩ := (hterminal x hx hp).reverse k hk t out events hpath
    have hpp' := singleton_plan hpp
    subst p
    refine ⟨ho,?_⟩
    simpa only [terminalPlan,List.take_replicate,Nat.min_eq_left hk] using he
  · intro x hx hp k hk
    have hpp : singletonPlans terminalPlan false = some terminalPlan := rfl
    obtain ⟨t,hpath,_⟩ := (hterminal x hx hp).forward false terminalPlan
      (initial_enabled _ _ _ _ hpp) hpp k hk
    exact ⟨t,by simpa only [initial,terminalPlan,List.take_replicate,Nat.min_eq_left hk] using
                    hpath⟩
  · intro x hx s hs hp k hk t out events hpath
    obtain ⟨a,p,_,hpp,ho,he,hf⟩ := (hbody x hx s hs hp).reverse k hk t out events hpath
    cases hstep : selectStep (fun _ => action a) (canon x.1.2) s with
    | none => simp only [bodyPlans,hstep,Option.map_none] at hpp; cases hpp
    | some r =>
      have hpp' : (⟨encF r.1,expectedEvents x.1.2 s (action a) (encF s).length,
          fun t => decide (lookupCode ct (phStep x.1.1 s,sig r.2) = some t)⟩ : Plan) = p := by
        simpa only [bodyPlans,hstep,Option.map_some,Option.some.injEq] using hpp
      subst p
      exact ⟨action a,r.1,r.2,hstep,ho,he.trans (expectedEvents_take _ _ _ k _ hk),
        fun hk' => of_decide_eq_true (hf hk')⟩
  · intro x hx s hs hp k hk a s' q' hstep
    let p : Plan := ⟨encF s',expectedEvents x.1.2 s a (encF s).length,
      fun t => decide (lookupCode ct (phStep x.1.1 s,sig q') = some t)⟩
    have hpp : bodyPlans ct x s (isTake a) = some p := by
      simp only [bodyPlans,action_isTake,hstep,Option.map_some,p]
    obtain ⟨t,hpath,hf⟩ := (hbody x hx s hs hp).forward (isTake a) p
      (initial_enabled _ _ _ _ hpp) hpp k hk
    refine ⟨t,?_,fun hk' => of_decide_eq_true (hf hk')⟩
    simpa only [initial,p,expectedEvents_take _ _ _ k _ hk] using hpath

end Tile.Construction.Select.PrefixLocal



end

-- source: Tile.Construction.Select.PrefixEffectBF
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF.data
    Tile.Construction.Select.Select.BF.selCodeS Tile.Construction.Select.Select.BF.selStart =
        true := by
  have he : namedTakeB = Tile.Construction.Select.PrefixNames.fastNamedTakeB := by
    funext s b bp t
    exact (Tile.Construction.Select.PrefixNames.fastNamedTakeB_eq s b bp t).symm
  unfold prefixLocalCheck
  rw [he]
  decide +kernel

/-- The exact accepted six-field contract at the installed BF table. -/
theorem fact : PrefixEffectFact Tile.Construction.Select.Select.BF.data
    Tile.Construction.Select.Select.BF.selCodeS Tile.Construction.Select.Select.BF.selStart :=
  prefixLocal_sound _ _ _ Tile.Construction.Select.TraceTable.treeOK_BF check

end Tile.Construction.Select.PrefixEffectBF



end

-- source: Tile.Construction.Select.PrefixLocalTransfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixLocal

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.TraceTable (recTree optsT TreeOK optsT_eq keyT_eq)

/-- **A run from states outside `R` reads the table only outside `R`.** -/
theorem runCheck_congr {R : List ℕ} {opts opts' : ℕ → Bool → List (Bool × ℕ)}
    {active active' : ℕ → Bool}
    (hopts : ∀ s, R.contains s = false → ∀ b, opts s b = opts' s b)
    (hact : ∀ s, R.contains s = false → active s = active' s)
    (htgt : ∀ s, R.contains s = false → ∀ b, ∀ o ∈ opts s b, R.contains o.2 = false)
    (edge : ℕ → Bool → Bool → ℕ → Bool) :
    ∀ (input : List Bool) (ps : Plans) (nodes : List Node),
      (∀ n ∈ nodes, R.contains n.1 = false) →
      runCheck opts active edge ps input nodes = runCheck opts' active' edge ps input nodes
  | [], ps, nodes, _ => by simp only [runCheck]
  | b :: bs, ps, nodes, hn => by
      have hloc : nodes.all (localB opts active ps edge bs.isEmpty b) =
          nodes.all (localB opts' active' ps edge bs.isEmpty b) :=
        Data.all_congr_mem fun n hn' => by
          unfold localB
          rw [hact n.1 (hn n hn'), hopts n.1 (hn n hn') b]
      have hnext : nextLevel opts ps edge bs.isEmpty b nodes =
          nextLevel opts' ps edge bs.isEmpty b nodes := by
        unfold nextLevel
        congr 1
        apply List.flatMap_congr
        intro n hn'
        simp only [hopts n.1 (hn n hn') b]
      have hgood : ∀ n' ∈ nextLevel opts ps edge bs.isEmpty b nodes, R.contains n'.1 = false := by
        intro n' hn'
        rw [nextLevel, List.mem_eraseDups, List.mem_flatMap] at hn'
        obtain ⟨n, hn1, hn2⟩ := hn'
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hn2
        exact htgt n.1 (hn n hn1) b o ho
      simp only [runCheck]
      rw [hloc, ← hnext, runCheck_congr hopts hact htgt edge bs (tails ps) _ hgood]

/-- **The local check moves to a table that agrees outside `R`**, when the SELECT codes
and start lie outside `R`. -/
theorem prefixLocalCheck_transfer {R : List ℕ} {D E : Data} (h : Data.TablesAgree R D E)
    (hn : D.n = E.n) (hD : TreeOK D) (hE : TreeOK E) {ct : SelCode} {start : ℕ}
    (hc : ct.all (fun x => !R.contains x.2) = true) (hs : R.contains start = false) :
    prefixLocalCheck D ct start = prefixLocalCheck E ct start := by
  have hopts : ∀ s, R.contains s = false → ∀ b,
      optsT (recTree D) s b = optsT (recTree E) s b := by
    intro s hs' b
    rw [optsT_eq D hD, optsT_eq E hE]
    exact h.opts s hs' b
  have hact : ∀ s, R.contains s = false →
      activeT D (recTree D) s = activeT E (recTree E) s := by
    intro s _
    unfold activeT
    rw [keyT_eq D hD, keyT_eq E hE, hn, h.keyOf_eq]
  have htgt : ∀ s, R.contains s = false → ∀ b, ∀ o ∈ optsT (recTree D) s b,
      R.contains o.2 = false := by
    intro s hs' b o ho
    rw [optsT_eq D hD] at ho
    exact h.targets s hs' b o ho
  have hcp : ∀ s, R.contains s = false → ∀ (ps : Plans) (input : List Bool),
      checkPlans (optsT (recTree D)) (activeT D (recTree D)) namedTakeB ps s input =
        checkPlans (optsT (recTree E)) (activeT E (recTree E)) namedTakeB ps s input := by
    intro s hs' ps input
    exact runCheck_congr hopts hact htgt namedTakeB input ps [initial ps s] fun n hn' => by
      rw [List.mem_singleton] at hn'
      subst hn'
      exact hs'
  have hx : ∀ x ∈ ct, R.contains x.2 = false := fun x hx' => Data.out_of_all hc hx'
  unfold prefixLocalCheck
  dsimp only
  rw [hcp start hs]
  -- `congrArg₂` instead of `congr 1`: the conjuncts are closed by rewriting, not by a
  -- definitional-unfolding `rfl` attempt on the two different tables.
  refine congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl ?_) ?_
  · exact Data.all_congr_mem fun x hx' => Data.all_congr_mem fun s _ => by
      rw [hcp x.2 (hx x hx')]
  · exact Data.all_congr_mem fun x hx' => by rw [hcp x.2 (hx x hx')]

end Tile.Construction.Select.PrefixLocal



end

-- source: Tile.Construction.Select.PrefixEffectBF2e
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF2e

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF2e.data
    Tile.Construction.Select.Select.BF2e.selCodeS Tile.Construction.Select.Select.BF2e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF2e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF2e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF2e
    (start := Tile.Construction.Select.Select.BF2e.selStart)
        Tile.Construction.Select.Select.BF2e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

/-- The exact accepted six-field contract at the installed BF2e table. -/
theorem fact : PrefixEffectFact Tile.Construction.Select.Select.BF2e.data
    Tile.Construction.Select.Select.BF2e.selCodeS Tile.Construction.Select.Select.BF2e.selStart :=
  prefixLocal_sound _ _ _ Tile.Construction.Select.TraceTable.treeOK_BF2e check

end Tile.Construction.Select.PrefixEffectBF2e



end

-- source: Tile.Construction.Select.PrefixEffectBF1e
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF1e

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF1e.data
    Tile.Construction.Select.Select.BF1e.selCodeS Tile.Construction.Select.Select.BF1e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF1e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF1e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF1e
    (start := Tile.Construction.Select.Select.BF1e.selStart)
        Tile.Construction.Select.Select.BF1e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

/-- The exact accepted six-field contract at the installed BF1e table. -/
theorem fact : PrefixEffectFact Tile.Construction.Select.Select.BF1e.data
    Tile.Construction.Select.Select.BF1e.selCodeS Tile.Construction.Select.Select.BF1e.selStart :=
  prefixLocal_sound _ _ _ Tile.Construction.Select.TraceTable.treeOK_BF1e check

end Tile.Construction.Select.PrefixEffectBF1e



end

-- source: Tile.Construction.Select.PrefixEffectBF3e
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF3e

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF3e.data
    Tile.Construction.Select.Select.BF3e.selCodeS Tile.Construction.Select.Select.BF3e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF3e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF3e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF3e
    (start := Tile.Construction.Select.Select.BF3e.selStart)
        Tile.Construction.Select.Select.BF3e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

/-- The exact accepted six-field contract at the installed BF3e table. -/
theorem fact : PrefixEffectFact Tile.Construction.Select.Select.BF3e.data
    Tile.Construction.Select.Select.BF3e.selCodeS Tile.Construction.Select.Select.BF3e.selStart :=
  prefixLocal_sound _ _ _ Tile.Construction.Select.TraceTable.treeOK_BF3e check

end Tile.Construction.Select.PrefixEffectBF3e



end

-- source: Tile.Construction.Take.PrimeRecognition
section

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Select.PrefixEffect

/-- The four installed facts discharge the source interface with no premise. -/
theorem prefixEffectFact_even_proof (i : Fin 4) :
    PrefixEffectFact (Tile.Construction.Family.Select.evenData i) (evenCode i) 3 := by
  fin_cases i
  · exact Tile.Construction.Select.PrefixEffectBF.fact
  · exact Tile.Construction.Select.PrefixEffectBF1e.fact
  · exact Tile.Construction.Select.PrefixEffectBF2e.fact
  · exact Tile.Construction.Select.PrefixEffectBF3e.fact

end Tile.Construction.Take.PrimeRecognition



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Take in
open Tile.Construction.Take.PrimeRecognition in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Select.Select in
open Tile.Construction.Native.CommonSelectSourceDecoder in
open Tile.Construction.Select.PrefixEffect in
theorem solution :
    ∀ (i : Fin 4),
    PrefixEffectFact (Tile.Construction.Family.Select.evenData i) (evenCode i) 3 :=
  @Tile.Construction.Take.PrimeRecognition.prefixEffectFact_even_proof
end
