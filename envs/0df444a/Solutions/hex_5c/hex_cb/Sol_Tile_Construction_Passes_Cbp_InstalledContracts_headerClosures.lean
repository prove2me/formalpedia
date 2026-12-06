-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.InstalledContracts.headerClosures
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:17:35.89651+00:00
-- url     : https://prove2.me/submissions/ace50453-2ce0-4d70-b11d-3d33a1e554bc

import Definitions.hex_04.hex_9e.Def_Tile_Construction_Passes_Cbp_InstalledClosure
import Theorems.hex_fc.hex_12.Thm_Tile_Construction_Passes_Cbp_SelectTakes_reach_q1666
import Theorems.hex_78.hex_d3.Thm_Tile_Construction_Passes_Cbp_SelectTakes_reach_q0
import Theorems.hex_41.hex_f6.Thm_Tile_Construction_Passes_Cbp_SelectTakes_reach_q2357
import Theorems.hex_37.hex_78.Thm_Tile_Construction_Passes_Cbp_SelectTakes_reach_q1
import Theorems.hex_9b.hex_50.Thm_Tile_Construction_Passes_Cbp_ClosureCheck_takeFree_out
import Theorems.hex_11.hex_77.Thm_Tile_Construction_Passes_Cbp_ClosureCheck_takeFree_al

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

-- source: Tile.Construction.Passes.Cbp.RawBase
section

set_option autoImplicit false

namespace Tile.Construction.Platform.StaticContracts.InstalledCbp

end Tile.Construction.Platform.StaticContracts.InstalledCbp

namespace Tile.Construction.Select.PrefixEffect

theorem semTakeB_spec (s t : Tile.Construction.Native.CommonSelectSourceDecoder.StateName) :
    semTakeB s t = true ↔ Tile.Construction.Take.Prime.SemTake s t := by
  cases s <;> cases t <;> simp [semTakeB,Tile.Construction.Take.Prime.SemTake]

theorem namedTakeB_spec (s t : Nat) (b bp : Bool)
    (a z : Tile.Construction.Native.CommonSelectSourceDecoder.StateName)
    (hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a)
    (ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z) :
    namedTakeB s b bp t = true ↔ b = false ∧ bp = true ∧
        Tile.Construction.Take.Prime.SemTake a z := by
  simp only [namedTakeB,hs,ht,Bool.and_eq_true,Bool.not_eq_true',semTakeB_spec]
  tauto

end Tile.Construction.Select.PrefixEffect

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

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

/-- A Nat-array point fact is transported before constructing a source name;
no decidable equality on the semantic source-name type is needed. -/
theorem nameFromPositive_some (positive : Array Nat) (state value : Nat)
    (hstate : 5 ≤ state) (hvalue : positive[state-5]? = some value) :
    Tile.Construction.Select.PrefixNames.nameFromPositive positive state =
      some (Tile.Construction.Native.CommonSelectSourceDecoder.StateName.q (value+1)) := by
  rw [Tile.Construction.Select.PrefixNames.nameFromPositive,if_neg (by omega),hvalue]
  rfl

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

end Tile.Construction.Passes.Cbp.Residue



end

-- source: Tile.Construction.Passes.Cbp.Headers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Headers

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Cbp.RawCbp

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.Residue (nameFromPositive_some)

/-- These optional names project the existing common array, without
constructing a second state numbering or computing a header closure. -/
theorem name_q0 : InstalledCbp.name 4 = some (.q 0) := by
  rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  rfl

theorem name_q1 : InstalledCbp.name 5 = some (.q 1) := by
  rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 5 0
    (by decide) (by decide +kernel)

theorem name_q1666 : InstalledCbp.name 745 = some (.q 1666) := by
  rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 745 1665
    (by decide) (by decide +kernel)

theorem name_q2357 : InstalledCbp.name 1513 = some (.q 2357) := by
  rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 1513
      2356
    (by decide) (by decide +kernel)

theorem name_q2282 : InstalledCbp.name 1430 = some (.q 2282) := by
  rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 1430
      2281
    (by decide) (by decide +kernel)

theorem name_q1046 : InstalledCbp.name 58 = some (.q 1046) := by
  rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 58 1045
    (by decide) (by decide +kernel)

end Tile.Construction.Passes.Cbp.Headers



end

-- source: Tile.Construction.Passes.Cbp.InstalledClosure
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.InstalledClosure

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.Residue

/-- C5 from the installed closure statements. The SemTake conclusion is the
existing named-edge specification; no raw state is used. -/
theorem headerClosures_of (exclusion : NonSelectTakeFree) (existence : SelectTakesReachable) :
    InstalledCbp.HeaderClosures := by
  intro side odd header source target
  constructor
  · rintro ⟨state,next,read,written,reach,edge,named,hs,ht⟩
    exact ⟨exclusion side odd header state next read written reach edge named,
      ((Tile.Construction.Select.PrefixEffect.namedTakeB_spec state next
          read written source target hs ht).mp
        named).2.2⟩
  · rintro ⟨rfl,semantic⟩
    exact existence side odd source target semantic

end Tile.Construction.Passes.Cbp.InstalledClosure



end

-- source: Tile.Construction.Passes.Cbp.ClosureCheck
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.ClosureCheck

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.InstalledClosure

theorem closedFrom_sound (mask : Nat) :
    ∀ (rows : List (List (Bool × Nat))) (i : Nat), closedFrom mask i rows = true →
      ∀ (j : Nat) (row : List (Bool × Nat)), rows[j]? = some row →
        mask.testBit ((i + j) / 2) = true → ∀ option ∈ row, mask.testBit option.2 = true
  | [], _, _, j, row, h, _, _, _ => by simp at h
  | first :: rows, i, check, j, row, h, marked, option, member => by
    simp only [closedFrom,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at check
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst row
      rcases check.1 with unmarked | all
      · rw [Nat.add_zero] at marked
        rw [marked] at unmarked
        cases unmarked
      · exact List.all_eq_true.mp all option member
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      exact closedFrom_sound mask rows (i + 1) check.2 j row h
        (by rw [show i + 1 + j = i + (j + 1) by omega]; exact marked) option member

/-- Every installed edge from a marked state ends at a marked state. -/
theorem edge_marked (D : Data) (mask : Nat) (check : closedFrom mask 0 D.optTable = true)
    {state next : Nat} {read written : Bool} (edge : (written,next) ∈ D.opts state read)
    (marked : mask.testBit state = true) : mask.testBit next = true := by
  unfold Data.opts at edge
  rw [List.getD_eq_getElem?_getD] at edge
  cases h : D.optTable[2 * state + read.toNat]? with
  | none => simp only [h,Option.getD_none,List.not_mem_nil] at edge
  | some row =>
    simp only [h,Option.getD_some] at edge
    have hidx : (0 + (2 * state + read.toNat)) / 2 = state := by
      cases read <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    exact closedFrom_sound mask D.optTable 0 check _ row h (by rw [hidx]; exact marked)
      (written,next) edge

theorem path_marked {side : Fin 4} {odd : Bool} (mask : Nat)
    (check : closedFrom mask 0 (cbpData side odd).optTable = true)
    {start finish : Nat} {input output : List Bool}
    (path : InstalledCbp.Path side odd start input output finish) :
    mask.testBit start = true → mask.testBit finish = true := by
  induction path with
  | nil => exact id
  | cons edge tail ih => exact fun marked => ih (edge_marked (cbpData side odd) mask check edge
      marked)

theorem takeFree_pa_0e : takeFreeCheck (cbpData 0 false) 2 = true := by decide +kernel

theorem takeFree_pa_0o : takeFreeCheck (cbpData 0 true) 2 = true := by decide +kernel

theorem takeFree_pa_1e : takeFreeCheck (cbpData 1 false) 2 = true := by decide +kernel

theorem takeFree_pa_1o : takeFreeCheck (cbpData 1 true) 2 = true := by decide +kernel

theorem takeFree_pa_2e : takeFreeCheck (cbpData 2 false) 2 = true := by decide +kernel

theorem takeFree_pa_2o : takeFreeCheck (cbpData 2 true) 2 = true := by decide +kernel

theorem takeFree_pa_3e : takeFreeCheck (cbpData 3 false) 2 = true := by decide +kernel

theorem takeFree_pa_3o : takeFreeCheck (cbpData 3 true) 2 = true := by decide +kernel

theorem takeFree_pa (side : Fin 4) (odd : Bool) : takeFreeCheck (cbpData side odd) 2 = true :=
  by fin_cases side <;> cases odd
     exacts [takeFree_pa_0e, takeFree_pa_0o, takeFree_pa_1e, takeFree_pa_1o, takeFree_pa_2e,
         takeFree_pa_2o, takeFree_pa_3e, takeFree_pa_3o]

/-- A named TAKE edge starts at one of the four fixed source indices. -/
theorem named_source {state next : Nat} {read written : Bool}
    (named : Tile.Construction.Select.PrefixEffect.namedTakeB state read written next = true) :
    state = 4 ∨ state = 5 ∨ state = 745 ∨ state = 1513 := by
  unfold Tile.Construction.Select.PrefixEffect.namedTakeB at named
  cases hs : Tile.Construction.Family.SelectSpelling.stationStateNames[state]? with
  | none => simp [hs] at named
  | some a =>
    cases ht : Tile.Construction.Family.SelectSpelling.stationStateNames[next]? with
    | none => simp [hs,ht] at named
    | some z =>
      simp only [hs,ht,Bool.and_eq_true] at named
      have hsem := (Tile.Construction.Select.PrefixEffect.semTakeB_spec a z).mp named.2
      have hname : InstalledCbp.name state = some a := hs
      rcases hsem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact Or.inl (Tile.Construction.Passes.Cbp.Residue.name_index_injective hname
          Tile.Construction.Passes.Cbp.Headers.name_q0)
      · exact Or.inr (Or.inl (Tile.Construction.Passes.Cbp.Residue.name_index_injective hname
          Tile.Construction.Passes.Cbp.Headers.name_q1))
      · exact Or.inr (Or.inr (Or.inl
          (Tile.Construction.Passes.Cbp.Residue.name_index_injective hname
              Tile.Construction.Passes.Cbp.Headers.name_q1666)))
      · exact Or.inr (Or.inr (Or.inr
          (Tile.Construction.Passes.Cbp.Residue.name_index_injective hname
              Tile.Construction.Passes.Cbp.Headers.name_q2357)))

theorem takeFree_sound {side : Fin 4} {odd : Bool} {start : Nat}
    (check : takeFreeCheck (cbpData side odd) start = true) {state : Nat}
    (reach : ∃ input output, InstalledCbp.Path side odd start input output state) :
    state ≠ 4 ∧ state ≠ 5 ∧ state ≠ 745 ∧ state ≠ 1513 := by
  obtain ⟨input,output,path⟩ := reach
  unfold takeFreeCheck at check
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at check
  obtain ⟨⟨⟨⟨⟨closed,seed⟩,h4⟩,h5⟩,h745⟩,h1513⟩ := check
  have marked := path_marked _ closed path seed
  refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> simp_all

/-- **F1**: no named TAKE edge is reachable from H.al, H.out or H.pa. -/
theorem nonSelectTakeFree : NonSelectTakeFree := by
  intro side odd header state next read written reach _ named
  cases header
  · exact absurd (named_source named) (by
      have := takeFree_sound (takeFree_al side odd) reach; omega)
  · exact absurd (named_source named) (by
      have := takeFree_sound (takeFree_out side odd) reach; omega)
  · exact absurd (named_source named) (by
      have := takeFree_sound (takeFree_pa side odd) reach; omega)
  · rfl

end Tile.Construction.Passes.Cbp.ClosureCheck



end

-- source: Tile.Construction.Passes.Cbp.SelectTakes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.SelectTakes

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.Residue

open Tile.Construction.Passes.Cbp.InstalledClosure

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem row_take0 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 4 false = [(false,1737),(true,1430)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_take1 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 5 false = [(false,2312),(true,58)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_take1666 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 745 false = [(true,1430)] := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem row_take2357 (side : Fin 4) (odd : Bool) :
    (cbpData side odd).opts 1513 false = [(true,58)] := by
  fin_cases side <;> cases odd <;> decide +kernel

/-- A reachable actual named TAKE row. -/
theorem reachableTake_of (side : Fin 4) (odd : Bool) (state next : Nat)
    (source target : InstalledCbp.Name) (semantic : Tile.Construction.Take.Prime.SemTake source
        target)
    (reach : InstalledCbp.Reach side odd .select state)
    (row : (true,next) ∈ (cbpData side odd).opts state false)
    (hs : InstalledCbp.name state = some source) (ht : InstalledCbp.name next = some target) :
    InstalledCbp.ReachableTake side odd .select source target :=
  ⟨state,next,false,true,reach,row,
    (Tile.Construction.Select.PrefixEffect.namedTakeB_spec state next
        false true source target hs ht).mpr
      ⟨rfl,rfl,semantic⟩,hs,ht⟩

/-- **C5 existence**: all four semantic pairs, every side and parity. -/
theorem selectTakesReachable : SelectTakesReachable := by
  intro side odd source target semantic
  rcases id semantic with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact reachableTake_of side odd 4 1430 _ _ semantic
      (reach_q0 side odd) (by rw [row_take0]; simp)
      Tile.Construction.Passes.Cbp.Headers.name_q0 Tile.Construction.Passes.Cbp.Headers.name_q2282
  · exact reachableTake_of side odd 5 58 _ _ semantic
      (reach_q1 side odd) (by rw [row_take1]; simp)
      Tile.Construction.Passes.Cbp.Headers.name_q1 Tile.Construction.Passes.Cbp.Headers.name_q1046
  · exact reachableTake_of side odd 745 1430 _ _ semantic
      (reach_q1666 side odd) (by rw [row_take1666]; simp)
      Tile.Construction.Passes.Cbp.Headers.name_q1666
          Tile.Construction.Passes.Cbp.Headers.name_q2282
  · exact reachableTake_of side odd 1513 58 _ _ semantic
      (reach_q2357 side odd) (by rw [row_take2357]; simp)
      Tile.Construction.Passes.Cbp.Headers.name_q2357
          Tile.Construction.Passes.Cbp.Headers.name_q1046

end Tile.Construction.Passes.Cbp.SelectTakes



end

-- source: Tile.Construction.Passes.Cbp.InstalledContracts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.InstalledContracts

open Tile.Construction.Platform.StaticContracts

/-- **C5** on all sides and parities, without the raw quotient. -/
theorem headerClosures_proof : InstalledCbp.HeaderClosures :=
  Tile.Construction.Passes.Cbp.InstalledClosure.headerClosures_of
      Tile.Construction.Passes.Cbp.ClosureCheck.nonSelectTakeFree
    Tile.Construction.Passes.Cbp.SelectTakes.selectTakesReachable

end Tile.Construction.Passes.Cbp.InstalledContracts



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.InstalledContracts in
open Tile.Construction.Platform.StaticContracts in
theorem solution :
    InstalledCbp.HeaderClosures :=
  @Tile.Construction.Passes.Cbp.InstalledContracts.headerClosures_proof
end
