-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.ClosureCheck.residuePostAbsorbed
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:43:21.446434+00:00
-- url     : https://prove2.me/submissions/ff12b089-735e-4a45-a9b8-01ed3c5efe9a

import Definitions.hex_b3.hex_54.Def_Tile_Construction_Passes_Cbp_ClosureCheck
import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables
import Definitions.hex_04.hex_9e.Def_Tile_Construction_Passes_Cbp_InstalledClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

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

-- source: Tile.Construction.Select.LaunchHeadSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem stateName_text_ne_q (n : Nat) (s : String) (hs : s.toList.head? = some 'H') :
    StateName.text (.q n) ≠ s := by
  intro h
  have := congrArg (fun x : String => x.toList.head?) h
  simp [StateName.text, String.toList_append, hs] at this

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Prefix.Q6ECodebook (asciiDecode)

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- The numbers of `decimalOrderFrom` from a positive number are positive. -/
theorem decimalOrderFrom_pos (N : ℕ) : ∀ (fuel n : ℕ), 1 ≤ n → ∀ m ∈ decimalOrderFrom N fuel n, 1 ≤
    m
  | 0, _, _, m, hm => by simp [decimalOrderFrom] at hm
  | fuel + 1, n, hn, m, hm => by
    simp only [decimalOrderFrom] at hm
    split at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hn
      · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hm
        exact decimalOrderFrom_pos N fuel (10 * n + d) (by omega) m hd
    · simp at hm

theorem usedQOrder_pos (m : ℕ) (hm : m ∈ usedQOrder) : 1 ≤ m := by
  simp only [usedQOrder, decimalOrder, List.mem_filter, List.mem_flatMap] at hm
  obtain ⟨⟨d, -, hd⟩, -⟩ := hm
  exact decimalOrderFrom_pos 2903 4 (d + 1) (by omega) m hd

/-- `m / 10 ^ j = n`: every number listed from `n` has `n` as a decimal prefix. -/
theorem decimalOrderFrom_prefix (N : ℕ) :
    ∀ (fuel n m : ℕ), m ∈ decimalOrderFrom N fuel n → ∃ j, m / 10 ^ j = n
  | 0, _, _, hm => by simp [decimalOrderFrom] at hm
  | fuel + 1, n, m, hm => by
    simp only [decimalOrderFrom] at hm
    split at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨0, by simp⟩
      · obtain ⟨d, hd, hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N fuel (10 * n + d) m hm
        have hd10 : d < 10 := List.mem_range.mp hd
        refine ⟨j + 1, ?_⟩
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hj]
        omega
    · simp at hm

/-- A shorter decimal prefix is at most a tenth of a longer one. -/
theorem prefix_lt {m a b j j' : ℕ} (ha : m / 10 ^ j = a) (hb : m / 10 ^ j' = b) (h : j < j') :
    10 * b ≤ a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
  have hb' : b = a / 10 ^ (t + 1) := by
    rw [← hb, ← ha, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_assoc]
  have h10 : 10 ≤ 10 ^ (t + 1) :=
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : a / 10 ^ (t + 1) ≤ a / 10 := Nat.div_le_div_left h10 (by norm_num)
  omega

/-- Two decimal prefixes of the same number with the same number of digits are equal. -/
theorem prefix_unique {m a b j j' : ℕ} (ha : m / 10 ^ j = a) (hb : m / 10 ^ j' = b)
    (hab : a < 10 * b) (hba : b < 10 * a) : a = b := by
  rcases Nat.lt_trichotomy j j' with h | rfl | h
  · have := prefix_lt ha hb h
    omega
  · exact ha.symm.trans hb
  · have := prefix_lt hb ha h
    omega

theorem decimalOrderFrom_nodup (N : ℕ) :
    ∀ (fuel n : ℕ), 1 ≤ n → (decimalOrderFrom N fuel n).Nodup
  | 0, _, _ => by simp [decimalOrderFrom]
  | fuel + 1, n, hn => by
    simp only [decimalOrderFrom]
    split
    · refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
      · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp h
        obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N fuel (10 * n + d) n hd
        have : n / 10 ^ j ≤ n := Nat.div_le_self n _
        omega
      · refine List.nodup_flatMap.mpr
          ⟨fun d _ => decimalOrderFrom_nodup N fuel (10 * n + d) (by omega), ?_⟩
        refine (show (List.range 10).Nodup from List.nodup_range).pairwise_of_forall_ne
          fun d hd d' hd' hne => ?_
        intro m h1 h2
        obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N fuel _ m h1
        obtain ⟨j', hj'⟩ := decimalOrderFrom_prefix N fuel _ m h2
        have hd10 := List.mem_range.mp hd
        have hd'10 := List.mem_range.mp hd'
        have := prefix_unique hj hj' (by omega) (by omega)
        omega
    · simp

/-- The decimal spelling order has no repetition, by its rule. -/
theorem decimalOrder_nodup (N : ℕ) : (decimalOrder N).Nodup := by
  unfold decimalOrder
  refine List.nodup_flatMap.mpr ⟨fun d _ => decimalOrderFrom_nodup N 4 (d + 1) (by omega), ?_⟩
  refine (show (List.range 9).Nodup from List.nodup_range).pairwise_of_forall_ne
    fun d hd d' hd' hne => ?_
  intro m h1 h2
  obtain ⟨j, hj⟩ := decimalOrderFrom_prefix N 4 _ m h1
  obtain ⟨j', hj'⟩ := decimalOrderFrom_prefix N 4 _ m h2
  have hd9 := List.mem_range.mp hd
  have hd'9 := List.mem_range.mp hd'
  have := prefix_unique hj hj' (by omega) (by omega)
  omega

theorem stationPositiveQOrder_nodup : stationPositiveQOrder.toList.Nodup := by
  have h : usedQOrder.Nodup := (decimalOrder_nodup 2903).filter _
  have he : stationPositiveQOrder.toList = usedQOrder.map (· - 1) := by
    simp [stationPositiveQOrder]
  rw [he]
  refine h.map_on fun x hx y hy hxy => ?_
  have := usedQOrder_pos x hx
  have := usedQOrder_pos y hy
  omega

theorem nodupMask_of_nodup : ∀ (l : List ℕ) (m : ℕ), l.Nodup → (∀ k ∈ l, m.testBit k = false) →
    nodupMask l m = true
  | [], _, _, _ => rfl
  | k :: ks, m, hl, hm => by
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hl
    have hmk : m.testBit k = false := hm k (by simp)
    simp only [nodupMask, hmk, Bool.not_false, Bool.true_and]
    refine nodupMask_of_nodup ks _ hks fun j hj => ?_
    have hjk : k ≠ j := fun h => hk (h ▸ hj)
    have hmj : m.testBit j = false := hm j (by simp [hj])
    simp [Nat.testBit_or, hmj, Nat.testBit_two_pow, hjk]

/-- `stationPositiveQOrder` has no repetition: it is the decimal spelling order of the used state
numbers less one (`decimalOrder_nodup`). -/
theorem order_ok : nodupMask stationPositiveQOrder.toList 0 = true :=
  nodupMask_of_nodup _ 0 stationPositiveQOrder_nodup (fun k _ => by simp)

/-- Numerals are injective. -/
theorem toString_inj {n m : ℕ} (h : toString n = toString m) : n = m := by
  have h2 := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits, String.toList_ofList,
    String.toList_ofList] at h2
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h2
  simpa using this

/-- Station names are injective. -/
theorem text_inj (a b : StateName) (h : a.text = b.text) : a = b := by
  cases a with
  | q n =>
    cases b with
    | q m =>
      have h2 := congrArg String.toList h
      simp only [StateName.text, String.toList_append] at h2
      rw [toString_inj (String.toList_injective (List.append_cancel_left h2))]
    | _ => exact absurd h (stateName_text_ne_q n _ (by decide))
  | _ =>
    cases b with
    | q m => exact absurd h.symm (stateName_text_ne_q m _ (by decide))
    | _ => first | rfl | exact absurd h (by decide)

theorem nodupMask_spec : ∀ (l : List ℕ) (m : ℕ), nodupMask l m = true →
    l.Nodup ∧ ∀ k ∈ l, m.testBit k = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | k :: ks, m, h => by
    simp only [nodupMask, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := nodupMask_spec ks _ h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hk => ?_, h1⟩, ?_⟩
    · have := h2 k hk
      simp [Nat.testBit_or, Nat.testBit_two_pow_self] at this
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h.1
      · have := h2 j hj
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

theorem stationStateNames_nodup : stationStateNames.toList.Nodup := by
  have hq := (nodupMask_spec _ 0 order_ok).1
  unfold stationStateNames
  rw [Array.toList_append, Array.toList_map, List.nodup_append]
  refine ⟨by simp, hq.map (fun a b h => by simpa using h), ?_⟩
  intro a ha b hb hab
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hb
  simp at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at hab

theorem station_inj (a b : ℕ) (ha : a < stationNames.size) (hb : b < stationNames.size)
    (h : stationNames[a] = stationNames[b]) : a = b := by
  simp only [stationNames, Array.getElem_map] at h
  have h2 := text_inj _ _ h
  have ha' : a < stationStateNames.toList.length := by simpa [stationNames] using ha
  have hb' : b < stationStateNames.toList.length := by simpa [stationNames] using hb
  rw [← Array.getElem_toList (h := by simpa using ha'),
    ← Array.getElem_toList (h := by simpa using hb')] at h2
  exact (stationStateNames_nodup.getElem_inj_iff).mp h2

end Tile.Construction.Select.SpellInj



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

-- source: Tile.Construction.Passes.Cbp.RawBase
section

set_option autoImplicit false

namespace Tile.Construction.Platform.StaticContracts.InstalledCbp

end Tile.Construction.Platform.StaticContracts.InstalledCbp

namespace Tile.Construction.Select.PrefixEffect

end Tile.Construction.Select.PrefixEffect

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- Every installed parity retains the same numerical key table. The odd
elbow changes only station shapes and their geometric site index. -/
theorem installed_keyTable (side : Fin 4) (odd : Bool) :
    (cbpData side odd).keyTable = Tile.Construction.Select.Select.BF.keyTable := by
  fin_cases side <;> cases odd <;>
    exact (show Tile.Construction.Select.Select.BF.keyTable =
        Tile.Construction.Select.Select.BF.keyTable from rfl)

end Tile.Construction.Passes.Cbp.Keys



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

end Tile.Construction.Select.PrefixNames



end

-- source: Tile.Construction.Passes.Cbp.Residue
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Residue

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

/-- Reuse the already certified balanced view of the installed lists. -/
theorem even_treeOK (side : Fin 4) : Tile.Construction.Select.TraceTable.TreeOK
    (cbpData side false) := by
  fin_cases side
  · exact Tile.Construction.Select.TraceTable.treeOK_BF
  · exact Tile.Construction.Select.TraceTable.treeOK_BF1e
  · exact Tile.Construction.Select.TraceTable.treeOK_BF2e
  · exact Tile.Construction.Select.TraceTable.treeOK_BF3e

/-- A Nat-array point fact is transported before constructing a source name;
no decidable equality on the semantic source-name type is needed. -/
theorem nameFromPositive_some (positive : Array Nat) (state value : Nat)
    (hstate : 5 ≤ state) (hvalue : positive[state-5]? = some value) :
    Tile.Construction.Select.PrefixNames.nameFromPositive positive state =
      some (Tile.Construction.Native.CommonSelectSourceDecoder.StateName.q (value+1)) := by
  rw [Tile.Construction.Select.PrefixNames.nameFromPositive,if_neg (by omega),hvalue]
  rfl

/-- The names are point lookups through the already proved source-array getter. -/
theorem halt_name : InstalledCbp.name 2370 = some (.q 518) := by
  rw [InstalledCbp.name, ← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 2370 517
    (by decide) (by decide +kernel)

theorem bad_name : InstalledCbp.name 2563 = some (.q 692) := by
  rw [InstalledCbp.name, ← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 2563 691
    (by decide) (by decide +kernel)

/-- A successful optional array lookup is necessarily in range. -/
theorem array_some_lt {α : Type} (array : Array α) (index : Nat) (value : α)
    (someValue : array[index]? = some value) : index < array.size := by
  by_contra h
  have absent : array[index]? = none := Array.getElem?_eq_none_iff.mpr (by omega)
  rw [absent] at someValue
  cases someValue

/-- Source-name equality identifies the actual common array index by the
already proved whole-array injectivity theorem. -/
theorem name_index_injective {a b : Nat} {value : InstalledCbp.Name}
    (ha : InstalledCbp.name a = some value) (hb : InstalledCbp.name b = some value) : a = b := by
  have ha' := array_some_lt Tile.Construction.Family.SelectSpelling.stationStateNames a value ha
  have hb' := array_some_lt Tile.Construction.Family.SelectSpelling.stationStateNames b value hb
  change Tile.Construction.Family.SelectSpelling.stationStateNames[a]? = some value at ha
  change Tile.Construction.Family.SelectSpelling.stationStateNames[b]? = some value at hb
  rw [Array.getElem?_eq_getElem ha'] at ha
  rw [Array.getElem?_eq_getElem hb'] at hb
  have same := Option.some.inj (ha.trans hb.symm)
  apply Tile.Construction.Select.SpellInj.station_inj a b
    (by simpa only [Tile.Construction.Family.SelectSpelling.stationNames,Array.size_map] using ha')
    (by simpa only [Tile.Construction.Family.SelectSpelling.stationNames,Array.size_map] using hb')
  simpa only [Tile.Construction.Family.SelectSpelling.stationNames,Array.getElem_map] using
    congrArg Tile.Construction.Native.CommonSelectSourceDecoder.StateName.text same

/-- The named E states are exactly the three fixed installed indices. -/
theorem eState_iff (live : InstalledCbp.LiveKeyTables) (state : Nat) :
    InstalledCbp.EState state ↔ state = 2370 ∨ state = 2563 ∨ state = 2852 := by
  have alignName := (live 0 false).2.2.2.2.2.1 InstalledCbp.LiveKey.align
  constructor
  · rintro (halt | bad | align)
    · exact Or.inl (name_index_injective halt halt_name)
    · exact Or.inr (Or.inl (name_index_injective bad bad_name))
    · exact Or.inr (Or.inr (name_index_injective align alignName.1))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl halt_name
    · exact Or.inr (Or.inl bad_name)
    · exact Or.inr (Or.inr alignName.1)

end Tile.Construction.Passes.Cbp.Residue



end

-- source: Tile.Construction.Passes.Cbp.ClosureCheck
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.ClosureCheck

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.InstalledClosure

theorem closed6From_sound (mask : Nat) :
    ∀ (rows : List (List (Bool × Nat))) (i : Nat), closed6From mask i rows = true →
      ∀ (j : Nat) (row : List (Bool × Nat)), rows[j]? = some row → ∀ k, k < 6 →
        mask.testBit (6 * ((i + j) / 2) + k) = true → ∀ option ∈ row,
          mask.testBit (6 * option.2 + (k + 1) % 6) = true
  | [], _, _, j, row, h, _, _, _, _, _ => by simp at h
  | first :: rows, i, check, j, row, h, k, hk, marked, option, member => by
    simp only [closed6From,Bool.and_eq_true] at check
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst row
      have hkk := List.all_eq_true.mp check.1 k (List.mem_range.mpr hk)
      simp only [Bool.or_eq_true,Bool.not_eq_true'] at hkk
      rcases hkk with unmarked | all
      · rw [Nat.add_zero] at marked
        rw [marked] at unmarked
        cases unmarked
      · exact List.all_eq_true.mp all option member
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      exact closed6From_sound mask rows (i + 1) check.2 j row h k hk
        (by rw [show i + 1 + j = i + (j + 1) by omega]; exact marked) option member

theorem edge_marked6 (D : Data) (mask : Nat) (check : closed6From mask 0 D.optTable = true)
    {state next : Nat} {read written : Bool} (edge : (written,next) ∈ D.opts state read)
    (k : Nat) (hk : k < 6) (marked : mask.testBit (6 * state + k) = true) :
    mask.testBit (6 * next + (k + 1) % 6) = true := by
  unfold Data.opts at edge
  rw [List.getD_eq_getElem?_getD] at edge
  cases h : D.optTable[2 * state + read.toNat]? with
  | none => simp only [h,Option.getD_none,List.not_mem_nil] at edge
  | some row =>
    simp only [h,Option.getD_some] at edge
    have hidx : (0 + (2 * state + read.toNat)) / 2 = state := by
      cases read <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    exact closed6From_sound mask D.optTable 0 check _ row h k hk (by rw [hidx]; exact marked)
      (written,next) edge

theorem path_marked6 {side : Fin 4} {odd : Bool} (mask : Nat)
    (check : closed6From mask 0 (cbpData side odd).optTable = true)
    {start finish : Nat} {input output : List Bool}
    (path : InstalledCbp.Path side odd start input output finish) :
    ∀ k, k < 6 → mask.testBit (6 * start + k) = true →
      mask.testBit (6 * finish + (k + input.length) % 6) = true := by
  induction path with
  | nil => intro k hk marked; simpa only [List.length_nil,Nat.add_zero,Nat.mod_eq_of_lt hk] using
              marked
  | @cons state next finish read written input output edge tail ih =>
    intro k hk marked
    have step := edge_marked6 (cbpData side odd) mask check edge k hk marked
    have result := ih ((k + 1) % 6) (Nat.mod_lt _ (by decide)) step
    have hmod : ((k + 1) % 6 + input.length) % 6 = (k + (read :: input).length) % 6 := by
      simp only [List.length_cons]
      omega
    rwa [hmod] at result

theorem closedEFrom_sound (mask : Nat) :
    ∀ (rows : List (List (Bool × Nat))) (i : Nat), closedEFrom mask i rows = true →
      ∀ (k : Nat) (row : List (Bool × Nat)), rows[k]? = some row → ∀ j, j < 6 →
        InstalledCbp.endBits.getD j false = decide ((i + k) % 2 = 1) →
        mask.testBit (7 * ((i + k) / 2) + j) = true → ∀ option ∈ row,
          mask.testBit (7 * option.2 + (j + 1)) = true
  | [], _, _, k, row, h, _, _, _, _, _, _ => by simp at h
  | first :: rows, i, check, k, row, h, j, hj, bit, marked, option, member => by
    simp only [closedEFrom,Bool.and_eq_true] at check
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst row
      have hjj := List.all_eq_true.mp check.1 j (List.mem_range.mpr hj)
      rw [Nat.add_zero] at bit marked
      simp only [bit,marked,beq_self_eq_true,Bool.not_true,Bool.false_or] at hjj
      exact List.all_eq_true.mp hjj option member
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      exact closedEFrom_sound mask rows (i + 1) check.2 k row h j hj
        (by rw [show i + 1 + k = i + (k + 1) by omega]; exact bit)
        (by rw [show i + 1 + k = i + (k + 1) by omega]; exact marked) option member

theorem drop_cons_info {l rest : List Bool} {j : Nat} {a : Bool} (h : l.drop j = a :: rest) :
    l.getD j false = a ∧ l.drop (j + 1) = rest := by
  constructor
  · have hh := congrArg List.head? h
    rw [List.head?_drop] at hh
    simp only [List.head?_cons] at hh
    simp only [List.getD_eq_getElem?_getD,hh,Option.getD_some]
  · have ht := congrArg List.tail h
    rw [List.tail_drop] at ht
    simpa using ht

theorem path_layer {side : Fin 4} {odd : Bool} (mask : Nat)
    (check : closedEFrom mask 0 (cbpData side odd).optTable = true)
    {start finish : Nat} {input output : List Bool}
    (path : InstalledCbp.Path side odd start input output finish) :
    ∀ j, input = InstalledCbp.endBits.drop j → mask.testBit (7 * start + j) = true →
      mask.testBit (7 * finish + (j + input.length)) = true := by
  induction path with
  | nil => intro j _ marked; simpa using marked
  | @cons state next finish read written input output edge tail ih =>
    intro j hin marked
    obtain ⟨hread,hrest⟩ := drop_cons_info hin.symm
    have hj : j < 6 := by
      by_contra hge
      have : InstalledCbp.endBits.drop j = [] :=
        List.drop_eq_nil_of_le (by simp [InstalledCbp.endBits]; omega)
      rw [← hin] at this
      cases this
    have step : mask.testBit (7 * next + (j + 1)) = true := by
      unfold InstalledCbp.Edge Data.opts at edge
      rw [List.getD_eq_getElem?_getD] at edge
      cases h : (cbpData side odd).optTable[2 * state + read.toNat]? with
      | none => simp only [h,Option.getD_none,List.not_mem_nil] at edge
      | some row =>
        simp only [h,Option.getD_some] at edge
        have hidx : (0 + (2 * state + read.toNat)) / 2 = state := by
          cases read <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
        have hpar : InstalledCbp.endBits.getD j false =
            decide ((0 + (2 * state + read.toNat)) % 2 = 1) := by
          rw [hread]; cases read <;> simp <;> omega
        exact closedEFrom_sound mask _ 0 check _ row h j hj hpar
          (by rw [hidx]; exact marked) (written,next) edge
    have result := ih (j + 1) hrest.symm step
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using result

/-- The residue and E-layer closure check reads only the machine tables. -/
theorem absorbedCheck_tables {D E : Data} (hk : D.keyTable = E.keyTable)
    (ho : D.optTable = E.optTable) : absorbedCheck D = absorbedCheck E := by
  have ht : Tile.Construction.Select.TraceTable.recTree D =
      Tile.Construction.Select.TraceTable.recTree E := by
    unfold Tile.Construction.Select.TraceTable.recTree
    rw [hk, ho]
  unfold absorbedCheck residueMask layerMask residueNext layerNext targets
  rw [ht, ho]

/-- The odd (elbowed) data of a side has the option table of the even data of that side. -/
theorem odd_optTable : ∀ side : Fin 4,
    (cbpData side true).optTable = (cbpData side false).optTable
  | 0 => by
      change BF0o.optTable = BF.optTable
      simp only [BF0o.optTable]
  | 1 => by
      change BF1o.optTable = BF1e.optTable
      simp only [BF1o.optTable, BF1e.optTable]
  | 2 => by
      change BF2o.optTable = BF2e.optTable
      simp only [BF2o.optTable, BF2e.optTable]
  | 3 => by
      change BF3o.optTable = BF3e.optTable
      simp only [BF3o.optTable, BF3e.optTable]

/-- The odd data of a side has the key table of the even data of that side. -/
theorem odd_keyTable (side : Fin 4) :
    (cbpData side true).keyTable = (cbpData side false).keyTable :=
  (Tile.Construction.Passes.Cbp.Keys.installed_keyTable side true).trans
    (Tile.Construction.Passes.Cbp.Keys.installed_keyTable side false).symm

theorem absorbed_0e : absorbedCheck (cbpData 0 false) = true := by decide +kernel

/-- The odd tables run the machine of the even table of their side. -/
theorem absorbed_0o : absorbedCheck (cbpData 0 true) = true :=
  (absorbedCheck_tables (odd_keyTable 0) (odd_optTable 0)).trans absorbed_0e

/-- A bit set by `foldl (· ||| 2 ^ ·)` was set before or is in the list. -/
theorem testBit_foldl_or (k : Nat) : ∀ (l : List Nat) (m : Nat),
    (l.foldl (fun m b => m ||| 2 ^ b) m).testBit k = true → m.testBit k = true ∨ k ∈ l
  | [], _, h => Or.inl h
  | b :: l, m, h => by
    rcases testBit_foldl_or k l _ h with h' | h'
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h'
      rcases h' with h' | h'
      · exact Or.inl h'
      · have hk : b = k := by simpa using h'
        exact Or.inr (List.mem_cons.mpr (Or.inl hk.symm))
    · exact Or.inr (List.mem_cons_of_mem _ h')

/-- The worklist search reads the successors of visited bits only: two successor functions
that agree on a set `P` closed under them give the same search from a todo list in `P`. -/
theorem search_congr (next next' : Nat → List Nat) (P : Nat → Prop)
    (hagree : ∀ b, P b → next b = next' b) (hclosed : ∀ b, P b → ∀ c ∈ next b, P c) :
    ∀ (fuel : Nat) (todo : List Nat) (mask : Nat), (∀ b ∈ todo, P b) →
      search next fuel todo mask = search next' fuel todo mask
  | 0, _, _, _ => by simp only [search]
  | _ + 1, [], _, _ => by simp only [search]
  | fuel + 1, bit :: todo, mask, ht => by
    have hb : P bit := ht bit List.mem_cons_self
    simp only [search, hagree bit hb]
    exact search_congr next next' P hagree hclosed fuel _ _ fun b hb' =>
      (List.mem_append.mp hb').elim
        (fun h1 => hclosed bit hb b (by rw [hagree bit hb]; exact List.mem_of_mem_filter h1))
        (fun h2 => ht b (List.mem_cons_of_mem _ h2))

/-- Every bit the search sets lies in a set `P` closed under the successors, when the todo list
and the initial mask do. -/
theorem search_mem (next : Nat → List Nat) (P : Nat → Prop)
    (hclosed : ∀ b, P b → ∀ c ∈ next b, P c) :
    ∀ (fuel : Nat) (todo : List Nat) (mask : Nat), (∀ b ∈ todo, P b) →
      (∀ k, mask.testBit k = true → P k) →
      ∀ k, (search next fuel todo mask).testBit k = true → P k
  | 0, _, _, _, hm, k, h => hm k (by simpa only [search] using h)
  | _ + 1, [], _, _, hm, k, h => hm k (by simpa only [search] using h)
  | fuel + 1, bit :: todo, mask, ht, hm, k, h => by
    have hb : P bit := ht bit List.mem_cons_self
    simp only [search] at h
    refine search_mem next P hclosed fuel _ _ ?_ ?_ k h
    · intro b hb'
      exact (List.mem_append.mp hb').elim
        (fun h1 => hclosed bit hb b (List.mem_of_mem_filter h1))
        (fun h2 => ht b (List.mem_cons_of_mem _ h2))
    · intro j hj
      rcases testBit_foldl_or j _ _ hj with hj | hj
      · exact hm j hj
      · exact hclosed bit hb j (List.mem_of_mem_filter hj)

theorem targets_agree {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D)
        (hE : Tile.Construction.Select.TraceTable.TreeOK E) (s : Nat)
    (hs : R.contains s = false) : targets D s = targets E s := by
  simp only [targets, Tile.Construction.Select.TraceTable.recAt_eq D hD,
      Tile.Construction.Select.TraceTable.recAt_eq E hE,
    h.opts s hs]

theorem targets_out {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D) (s : Nat) (hs : R.contains s = false) :
    ∀ t ∈ targets D s, R.contains t = false := by
  intro t ht
  simp only [targets, Tile.Construction.Select.TraceTable.recAt_eq D hD, List.mem_append,
      List.mem_map] at ht
  rcases ht with ⟨o, ho, rfl⟩ | ⟨o, ho, rfl⟩
  · exact h.targets s hs false o ho
  · exact h.targets s hs true o ho

theorem residueNext_agree {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D)
        (hE : Tile.Construction.Select.TraceTable.TreeOK E) (bit : Nat)
    (hb : R.contains (bit / 6) = false) : residueNext D bit = residueNext E bit := by
  unfold residueNext
  rw [targets_agree h hD hE _ hb]

theorem residueNext_out {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D) (bit : Nat)
        (hb : R.contains (bit / 6) = false) :
    ∀ c ∈ residueNext D bit, R.contains (c / 6) = false := by
  intro c hc
  unfold residueNext at hc
  simp only [List.mem_map] at hc
  obtain ⟨t, ht, rfl⟩ := hc
  rw [show (6 * t + (bit % 6 + 1) % 6) / 6 = t by omega]
  exact targets_out h hD _ hb t ht

theorem layerNext_agree {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D)
        (hE : Tile.Construction.Select.TraceTable.TreeOK E) (bit : Nat)
    (hb : R.contains (bit / 7) = false) : layerNext D bit = layerNext E bit := by
  unfold layerNext
  simp only [Tile.Construction.Select.TraceTable.recAt_eq D hD,
      Tile.Construction.Select.TraceTable.recAt_eq E hE,
    h.opts (bit / 7) hb]

theorem layerNext_out {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D) (bit : Nat)
        (hb : R.contains (bit / 7) = false) :
    ∀ c ∈ layerNext D bit, R.contains (c / 7) = false := by
  intro c hc
  unfold layerNext at hc
  split at hc
  · simp only [Tile.Construction.Select.TraceTable.recAt_eq D hD, List.mem_map] at hc
    obtain ⟨o, ho, rfl⟩ := hc
    rw [show (7 * o.2 + (bit % 7 + 1)) / 7 = o.2 by omega]
    split at ho
    · exact h.targets _ hb true o ho
    · exact h.targets _ hb false o ho
  · simp at hc

theorem layerSeeds_out {R : List Nat} {residue : Nat}
    (hres : ∀ k, residue.testBit k = true → R.contains (k / 6) = false) :
    ∀ b ∈ layerSeeds residue, R.contains (b / 7) = false := by
  intro b hb
  unfold layerSeeds at hb
  simp only [List.mem_map, List.mem_filter, List.mem_range] at hb
  obtain ⟨s, ⟨-, hs⟩, rfl⟩ := hb
  rw [show 7 * s / 7 = s by omega]
  have := hres _ hs
  rwa [show (6 * s + 1) / 6 = s by omega] at this

theorem seed_three {R : List Nat} (h3 : R.contains 3 = false) :
    ∀ b ∈ [6 * 3], R.contains (b / 6) = false := by
  intro b hb
  rw [List.mem_singleton] at hb
  subst hb
  rw [show 6 * 3 / 6 = 3 by omega]
  exact h3

theorem residueMask_agree {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D)
        (hE : Tile.Construction.Select.TraceTable.TreeOK E)
    (h3 : R.contains 3 = false) : residueMask D = residueMask E :=
  search_congr (residueNext D) (residueNext E) (fun bit => R.contains (bit / 6) = false)
    (fun bit hb => residueNext_agree h hD hE bit hb) (fun bit hb => residueNext_out h hD bit hb)
    40000 [6 * 3] (2 ^ (6 * 3)) (seed_three h3)

theorem residueMask_out {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D) (h3 : R.contains 3 = false) :
    ∀ k, (residueMask D).testBit k = true → R.contains (k / 6) = false :=
  search_mem (residueNext D) (fun bit => R.contains (bit / 6) = false)
    (fun bit hb => residueNext_out h hD bit hb) 40000 [6 * 3] (2 ^ (6 * 3)) (seed_three h3)
    (fun k hk => by
      rw [Nat.testBit_two_pow] at hk
      have hk' : 6 * 3 = k := by simpa using hk
      subst hk'
      rw [show 6 * 3 / 6 = 3 by omega]
      exact h3)

theorem layerMask_agree {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D)
        (hE : Tile.Construction.Select.TraceTable.TreeOK E) (residue : Nat)
    (hres : ∀ k, residue.testBit k = true → R.contains (k / 6) = false) :
    layerMask D residue = layerMask E residue :=
  search_congr (layerNext D) (layerNext E) (fun bit => R.contains (bit / 7) = false)
    (fun bit hb => layerNext_agree h hD hE bit hb) (fun bit hb => layerNext_out h hD bit hb)
    40000 (layerSeeds residue) _ (layerSeeds_out hres)

theorem layerMask_out {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D) (residue : Nat)
    (hres : ∀ k, residue.testBit k = true → R.contains (k / 6) = false) :
    ∀ k, (layerMask D residue).testBit k = true → R.contains (k / 7) = false :=
  search_mem (layerNext D) (fun bit => R.contains (bit / 7) = false)
    (fun bit hb => layerNext_out h hD bit hb) 40000 (layerSeeds residue) _
    (layerSeeds_out hres)
    (fun k hk => by
      rcases testBit_foldl_or k _ _ hk with hk | hk
      · rw [Nat.zero_testBit] at hk
        cases hk
      · exact layerSeeds_out hres k hk)

/-- Two row lists that agree at every row of a state outside `R`, when every state of `R` is
unmarked at all six residues, pass `closed6From` together. -/
theorem closed6From_congr (mask : Nat) (R : List Nat) :
    ∀ (i : Nat) (rows rows' : List (List (Bool × Nat))), rows.length = rows'.length →
      (∀ j, R.contains ((i + j) / 2) = false → rows[j]? = rows'[j]?) →
      (∀ j, R.contains ((i + j) / 2) = true → ∀ k, k < 6 →
        mask.testBit (6 * ((i + j) / 2) + k) = false) →
      closed6From mask i rows = closed6From mask i rows'
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, hl, _, _ => by simp at hl
  | _, _ :: _, [], hl, _, _ => by simp at hl
  | i, row :: rows, row' :: rows', hl, hrow, hun => by
    have ih := closed6From_congr mask R (i + 1) rows rows' (by simpa using hl)
      (fun j hj => by
        rw [show i + 1 + j = i + (j + 1) by omega] at hj
        simpa using hrow (j + 1) hj)
      (fun j hj k hk => by
        rw [show i + 1 + j = i + (j + 1) by omega] at hj ⊢
        exact hun (j + 1) hj k hk)
    simp only [closed6From, ih]
    cases hR : R.contains (i / 2)
    · have hr := hrow 0 (by simpa using hR)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      rw [hr]
    · have hu := hun 0 (by simpa using hR)
      simp only [Nat.add_zero] at hu
      have hall : ∀ r : List (Bool × Nat), (List.range 6).all (fun k =>
          !mask.testBit (6 * (i / 2) + k) ||
            r.all fun option => mask.testBit (6 * option.2 + (k + 1) % 6)) = true := by
        intro r
        rw [List.all_eq_true]
        intro k hk
        simp only [hu k (List.mem_range.mp hk), Bool.not_false, Bool.true_or]
      rw [hall row, hall row']

/-- The same for `closedEFrom`, with the seven layer bits of a state. -/
theorem closedEFrom_congr (mask : Nat) (R : List Nat) :
    ∀ (i : Nat) (rows rows' : List (List (Bool × Nat))), rows.length = rows'.length →
      (∀ j, R.contains ((i + j) / 2) = false → rows[j]? = rows'[j]?) →
      (∀ j, R.contains ((i + j) / 2) = true → ∀ k, k < 6 →
        mask.testBit (7 * ((i + j) / 2) + k) = false) →
      closedEFrom mask i rows = closedEFrom mask i rows'
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, hl, _, _ => by simp at hl
  | _, _ :: _, [], hl, _, _ => by simp at hl
  | i, row :: rows, row' :: rows', hl, hrow, hun => by
    have ih := closedEFrom_congr mask R (i + 1) rows rows' (by simpa using hl)
      (fun j hj => by
        rw [show i + 1 + j = i + (j + 1) by omega] at hj
        simpa using hrow (j + 1) hj)
      (fun j hj k hk => by
        rw [show i + 1 + j = i + (j + 1) by omega] at hj ⊢
        exact hun (j + 1) hj k hk)
    simp only [closedEFrom, ih]
    cases hR : R.contains (i / 2)
    · have hr := hrow 0 (by simpa using hR)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      rw [hr]
    · have hu := hun 0 (by simpa using hR)
      simp only [Nat.add_zero] at hu
      have hall : ∀ r : List (Bool × Nat), (List.range 6).all (fun j =>
          !(InstalledCbp.endBits.getD j false == decide (i % 2 = 1)) ||
            !mask.testBit (7 * (i / 2) + j) ||
            r.all fun option => mask.testBit (7 * option.2 + (j + 1))) = true := by
        intro r
        rw [List.all_eq_true]
        intro j hj
        simp only [hu j (List.mem_range.mp hj), Bool.not_false, Bool.or_true, Bool.true_or]
      rw [hall row, hall row']

/-- A mask whose set bits all belong to states outside `R` is clear at every bit of a state of
`R` (bits `m * s + k`, `k < m`). -/
theorem unmarked_of_out {R : List Nat} {mask m : Nat}
    (hm : ∀ b, mask.testBit b = true → R.contains (b / m) = false) (hm0 : 0 < m) (s k : Nat)
    (hk : k < m) (hs : R.contains s = true) : mask.testBit (m * s + k) = false := by
  cases hb : mask.testBit (m * s + k)
  · rfl
  · have := hm _ hb
    rw [Nat.mul_add_div hm0, Nat.div_eq_of_lt hk, Nat.add_zero, hs] at this
    cases this

/-- **The residue check transfers along a table agreement**: for tables with the same number
of rows that agree outside `R`, both fitting their record trees, with `H.sel` outside `R`. -/
theorem absorbedCheck_transfer {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D)
        (hE : Tile.Construction.Select.TraceTable.TreeOK E)
    (h3 : R.contains 3 = false) (hl : D.optTable.length = E.optTable.length) :
    absorbedCheck D = absorbedCheck E := by
  have hres := residueMask_out h hD h3
  have hlay := layerMask_out h hD (residueMask D) hres
  have hrows : ∀ j, R.contains ((0 + j) / 2) = false → D.optTable[j]? = E.optTable[j]? := by
    intro j hj
    rw [Nat.zero_add] at hj
    have ho := h.opts (j / 2) hj (decide (j % 2 = 1))
    unfold Data.opts at ho
    have hidx : 2 * (j / 2) + (decide (j % 2 = 1)).toNat = j := by
      by_cases hp : j % 2 = 1
      · simp only [decide_eq_true hp, Bool.toNat_true]
        omega
      · simp only [decide_eq_false hp, Bool.toNat_false]
        omega
    rw [hidx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at ho
    by_cases hjl : j < D.optTable.length
    · have hjl' : j < E.optTable.length := hl ▸ hjl
      rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjl'] at ho ⊢
      simp only [Option.getD_some] at ho
      rw [ho]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hres6 : ∀ j, R.contains ((0 + j) / 2) = true → ∀ k, k < 6 →
      (residueMask D).testBit (6 * ((0 + j) / 2) + k) = false :=
    fun j hj k hk => unmarked_of_out (m := 6) hres (by omega) ((0 + j) / 2) k hk hj
  have hlay7 : ∀ j, R.contains ((0 + j) / 2) = true → ∀ k, k < 6 →
      (layerMask D (residueMask D)).testBit (7 * ((0 + j) / 2) + k) = false :=
    fun j hj k hk => unmarked_of_out (m := 7) hlay (by omega) ((0 + j) / 2) k (by omega) hj
  simp only [absorbedCheck]
  rw [← residueMask_agree h hD hE h3, ← layerMask_agree h hD hE (residueMask D) hres,
    closed6From_congr (residueMask D) R 0 D.optTable E.optTable hl hrows hres6,
    closedEFrom_congr (layerMask D (residueMask D)) R 0 D.optTable E.optTable hl hrows hlay7]

/-- The side tables reset six rows of `BF.optTable` (`BFSide.optTable`): same number of rows. -/
theorem side_optTable_length (side : Fin 4) :
    (cbpData 0 false).optTable.length = (cbpData side false).optTable.length := by
  fin_cases side
  · rfl
  · exact (BFSide.optTable_length BF.optTable 1).symm
  · exact (BFSide.optTable_length BF.optTable 2).symm
  · exact (BFSide.optTable_length BF.optTable 3).symm

/-- The side tables agree with `BF` outside their difference sets, which `H.sel` (state `3`)
avoids: their residue checks are the `BF` check. -/
theorem absorbed_1e : absorbedCheck (cbpData 1 false) = true :=
  (absorbedCheck_transfer
    (show Data.TablesAgree BF1e.diffStates (cbpData 0 false) (cbpData 1 false) from
      BF1e.tables_agree)
    (Tile.Construction.Passes.Cbp.Residue.even_treeOK 0)
        (Tile.Construction.Passes.Cbp.Residue.even_treeOK 1) (by decide)
    (side_optTable_length 1)).symm.trans absorbed_0e

theorem absorbed_1o : absorbedCheck (cbpData 1 true) = true :=
  (absorbedCheck_tables (odd_keyTable 1) (odd_optTable 1)).trans absorbed_1e

theorem absorbed_2e : absorbedCheck (cbpData 2 false) = true :=
  (absorbedCheck_transfer
    (show Data.TablesAgree BF2e.diffStates (cbpData 0 false) (cbpData 2 false) from
      BF2e.tables_agree)
    (Tile.Construction.Passes.Cbp.Residue.even_treeOK 0)
        (Tile.Construction.Passes.Cbp.Residue.even_treeOK 2) (by decide)
    (side_optTable_length 2)).symm.trans absorbed_0e

theorem absorbed_2o : absorbedCheck (cbpData 2 true) = true :=
  (absorbedCheck_tables (odd_keyTable 2) (odd_optTable 2)).trans absorbed_2e

theorem absorbed_3e : absorbedCheck (cbpData 3 false) = true :=
  (absorbedCheck_transfer
    (show Data.TablesAgree BF3e.diffStates (cbpData 0 false) (cbpData 3 false) from
      BF3e.tables_agree)
    (Tile.Construction.Passes.Cbp.Residue.even_treeOK 0)
        (Tile.Construction.Passes.Cbp.Residue.even_treeOK 3) (by decide)
    (side_optTable_length 3)).symm.trans absorbed_0e

theorem absorbed_3o : absorbedCheck (cbpData 3 true) = true :=
  (absorbedCheck_tables (odd_keyTable 3) (odd_optTable 3)).trans absorbed_3e

theorem absorbed (side : Fin 4) (odd : Bool) : absorbedCheck (cbpData side odd) = true :=
  by fin_cases side <;> cases odd
     exacts [absorbed_0e, absorbed_0o, absorbed_1e, absorbed_1o, absorbed_2e, absorbed_2o,
         absorbed_3e, absorbed_3o]

/-- **F2**: every E post of the residue-one set of H.sel is a named E state. -/
theorem residuePostAbsorbed_proof : ResiduePostAbsorbed := by
  intro side odd finish ⟨state,outputE,⟨input,output,before,residue⟩,ending⟩
  have check := absorbed side odd
  unfold absorbedCheck at check
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨closed,seed⟩,bound⟩,closedE⟩,boundE⟩,post⟩ := check
  have marked := path_marked6 _ closed before 0 (by decide)
    (by simpa [InstalledCbp.Header.index] using seed)
  rw [Nat.zero_add,residue] at marked
  have hstate : state < 2904 := by
    by_contra hge
    have hlt : residueMask (cbpData side odd) < 2 ^ (6 * state + 1) :=
      Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt] at marked
    cases marked
  have hrow := List.all_eq_true.mp post state (List.mem_range.mpr hstate)
  simp only [Bool.and_eq_true,marked,Bool.not_true,Bool.false_or] at hrow
  have hlayer := path_layer _ closedE ending 0 (by simp) (by simpa using hrow.1)
  have hsix : (0 + InstalledCbp.endBits.length) = 6 := rfl
  rw [hsix] at hlayer
  have hfinish : finish < 2904 := by
    by_contra hge
    have hlt : layerMask (cbpData side odd) (residueMask (cbpData side odd)) <
        2 ^ (7 * finish + 6) :=
      Nat.lt_of_lt_of_le boundE (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt] at hlayer
    cases hlayer
  have hend := List.all_eq_true.mp post finish (List.mem_range.mpr hfinish)
  simp only [Bool.and_eq_true,hlayer,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    beq_iff_eq] at hend
  apply (Tile.Construction.Passes.Cbp.Residue.eState_iff
      Tile.Construction.Passes.Cbp.Keys.liveKeyTables finish).mpr
  rcases hend.2 with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end Tile.Construction.Passes.Cbp.ClosureCheck



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.ClosureCheck in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.OutgoingSource (cbpData) in
open Tile.Construction.Platform.StaticContracts in
open Tile.Construction.Passes.Cbp.InstalledClosure in
theorem solution :
    ResiduePostAbsorbed :=
  @Tile.Construction.Passes.Cbp.ClosureCheck.residuePostAbsorbed_proof
end
