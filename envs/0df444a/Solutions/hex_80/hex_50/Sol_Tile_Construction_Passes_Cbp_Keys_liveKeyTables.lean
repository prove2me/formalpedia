-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.Keys.liveKeyTables
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:49:35.160796+00:00
-- url     : https://prove2.me/submissions/74342b59-b08e-42dc-bcc8-b9bbf0310dc9

import Definitions.hex_6c.hex_89.Def_Tile_Construction_Platform_StaticContracts
import Definitions.hex_62.hex_ff.Def_Tile_Construction_Select_BF2eCertificate
import Definitions.hex_17.hex_6e.Def_Tile_Construction_Select_TakeRealized_grp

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

theorem ltN_irrefl : ∀ a : List ℕ, ltN a a = false
  | [] => rfl
  | a :: as => by simp [ltN, ltN_irrefl as]

theorem ltN_trans : ∀ a b c : List ℕ, ltN a b = true → ltN b c = true → ltN a c = true
  | [], [], _, h, _ => by simp [ltN] at h
  | [], _ :: _, [], _, h => by simp [ltN] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [ltN] at h
  | _ :: _, _ :: _, [], _, h => by simp [ltN] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [ltN, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, ltN_trans as bs cs h1 h2⟩

theorem chainN_pairwise : ∀ l : List (List ℕ), chainN l = true →
    l.Pairwise (fun a b => ltN a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [chainN, Bool.and_eq_true] at h
    have ih := chainN_pairwise (b :: rest) h.2
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact ltN_trans _ _ _ h.1 (List.rel_of_pairwise_cons ih hz)

theorem keyNames_toList : keyNames.toList = keyFixed ++ usedQOrder.map dq ++ ["halt"] := by
  have hdq : (fun n : ℕ => "dormant-q" ++ toString n) = dq := rfl
  have hfix : (["ALIGN", "FUP", "PACE", "bterm", "dormant-A", "dormant-H.al", "dormant-H.out",
      "dormant-H.pa", "dormant-H.sel", "dormant-P", "dormant-bad", "dormant-q0"] : List String) =
      keyFixed := rfl
  simp only [keyNames, List.toList_toArray, hdq, hfix]

/-- The byte conditions and the strict order of the thirteen literal key names. -/
theorem keyLit_ok : ((keyFixed ++ ["halt"]).map bytesN).all keyOK = true ∧
    chainN ((keyFixed ++ ["halt"]).map bytesN) = true := by
  decide +kernel

theorem bytesN_append (x y : String) : bytesN (x ++ y) = bytesN x ++ bytesN y := by
  simp only [bytesN, String.toByteArray_append, ByteArray.data_append, Array.toList_append,
      List.map_append]

theorem dq_inj {n m : ℕ} (h : dq n = dq m) : n = m := by
  have h2 := congrArg String.toList h
  simp only [dq, String.toList_append] at h2
  exact toString_inj (String.toList_injective (List.append_cancel_left h2))

theorem dq_zero : dq 0 = "dormant-q0" := by
  apply String.toList_injective
  rw [dq, String.toList_append, Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  first | decide | rfl

/-- A numbered key name begins with the bytes of `dormant-q`. -/
theorem dq_ne (n : ℕ) (L : String) (hL : (bytesN L).take 9 ≠ bytesN "dormant-q") : dq n ≠ L := by
  intro h
  apply hL
  rw [← h, dq, bytesN_append]
  have h9 : (bytesN "dormant-q").length = 9 := by decide +kernel
  rw [← h9, List.take_left]

/-- The used state numbers have no repetition (`order_ok`). -/
theorem usedQOrder_nodup : usedQOrder.Nodup := by
  have h : (usedQOrder.map (· - 1)).Nodup := (nodupMask_spec _ 0 order_ok).1
  exact h.of_map

theorem nodup_of_chainN (l : List String) (h : chainN (l.map bytesN) = true) : l.Nodup := by
  have hp := chainN_pairwise _ h
  have hn : (l.map bytesN).Nodup :=
    hp.imp (fun {x y} hxy he => by rw [he, ltN_irrefl] at hxy; cases hxy)
  exact hn.of_map

theorem keyNames_nodup : keyNames.toList.Nodup := by
  rw [keyNames_toList]
  have hLit := nodup_of_chainN _ keyLit_ok.2
  rw [List.nodup_append] at hLit
  obtain ⟨hF, -, hFh⟩ := hLit
  have hB : (usedQOrder.map dq).Nodup := usedQOrder_nodup.map (fun _ _ h => dq_inj h)
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hF, hB, ?_⟩, List.nodup_singleton _, ?_⟩
  · intro a ha b hb hab
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hb
    have hn0 : n ≠ 0 := by have := usedQOrder_pos n hn; omega
    have hq0 : dq n ≠ "dormant-q0" := fun h => hn0 (dq_inj (h.trans dq_zero.symm))
    simp only [keyFixed, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hq0 hab.symm
      | exact dq_ne n _ (by decide +kernel) hab.symm
  · intro a ha c hc hac
    rw [List.mem_singleton] at hc
    subst hc
    rcases List.mem_append.mp ha with ha | ha
    · exact hFh a ha "halt" (List.mem_singleton_self _) hac
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp ha
      exact dq_ne n "halt" (by decide +kernel) hac

theorem key_inj (a b : ℕ) (ha : a < keyNames.size) (hb : b < keyNames.size)
    (h : keyNames[a] = keyNames[b]) : a = b := by
  rw [← Array.getElem_toList (h := by simpa using ha),
    ← Array.getElem_toList (h := by simpa using hb)] at h
  exact (keyNames_nodup.getElem_inj_iff).mp h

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

-- source: Tile.Construction.Passes.Cbp.Keys
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Select.Select (Data)

/-- Paper C4 (`docs/r5-m1m2-proof.md:51`): the original base key table has
four dormant header entries, nine consecutive dormant-key intervals, and
the eight source terminal overrides. This is a source-data identity, with
no case enumeration over installed states or replacement table.
-/
theorem keyTable_source_shape :
    Tile.Construction.Select.Select.BF.keyTable =
      [5,6,7,8] ++
      List.range' 11 137 ++ [2] ++
      List.range' 149 297 ++ [9] ++
      List.range' 447 63 ++ [3] ++
      List.range' 511 1598 ++ [4] ++
      List.range' 2110 267 ++ [2911] ++
      List.range' 2378 192 ++ [10] ++
      List.range' 2571 263 ++ [1] ++
      List.range' 2835 24 ++ [0] ++
      List.range' 2860 51 := by
  decide +kernel

/-- Length follows from the source intervals, without reducing the original
literal list a second time. -/
theorem keyTable_length : Tile.Construction.Select.Select.BF.keyTable.length = 2904 := by
  rw [keyTable_source_shape]
  simp only [List.length_append,List.length_range',List.length_cons,List.length_nil]

/-- The dormant intervals are disjoint, the terminal replacements are
distinct, and none of those replacements lies in a retained interval. -/
theorem keyTable_nodup : Tile.Construction.Select.Select.BF.keyTable.Nodup := by
  rw [keyTable_source_shape]
  simp [List.nodup_append,List.nodup_range',List.mem_range']
  repeat' first | apply And.intro | intro
  all_goals omega

theorem installed_n (side : Fin 4) (odd : Bool) :
    (cbpData side odd).n = 2904 := by
  fin_cases side <;> cases odd <;> rfl

theorem installed_liveKeys (side : Fin 4) (odd : Bool) :
    (cbpData side odd).liveKeys = [0,1,2,3] := by
  fin_cases side <;> cases odd <;> rfl

/-- Four fixed source points, through the already certified balanced getter.
The reverse direction below uses structural injectivity, not a state scan. -/
theorem base_key_point (key : InstalledCbp.LiveKey) :
    Tile.Construction.Select.Select.BF.data.keyOf key.index = key.id := by
  have tree : Tile.Construction.Select.TraceTable.TreeOK
      Tile.Construction.Select.Select.BF.data := by
    simpa [cbpData,Tile.Construction.Family.Select.evenData] using
        Tile.Construction.Passes.Cbp.Residue.even_treeOK 0
  rw [← Tile.Construction.Select.TraceTable.keyT_eq Tile.Construction.Select.Select.BF.data tree]
  cases key <;> decide +kernel

/-- The four live key indices are states of the 2904-state table. -/
theorem liveIndex_lt (key : InstalledCbp.LiveKey) : key.index < 2904 := by
  cases key <;> decide

/-- The four live key fibres are singleton indices because the complete
source key list has no repetitions. -/
theorem base_key_inverse (state : Nat) (bound : state < 2904)
    (key : InstalledCbp.LiveKey) :
    Tile.Construction.Select.Select.BF.data.keyOf state = key.id ↔ state = key.index := by
  constructor
  · intro same
    have hs : state < Tile.Construction.Select.Select.BF.keyTable.length := by
      rw [keyTable_length]
      exact bound
    have hk : key.index < Tile.Construction.Select.Select.BF.keyTable.length := by
      rw [keyTable_length]
      exact liveIndex_lt key
    have getters := same.trans (base_key_point key).symm
    change Tile.Construction.Select.Select.BF.keyTable.getD state 0 =
      Tile.Construction.Select.Select.BF.keyTable.getD key.index 0 at getters
    apply (List.getElem?_inj hs keyTable_nodup).mp
    rw [List.getElem?_eq_getElem hs,List.getElem?_eq_getElem hk]
    apply congrArg some
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hs,
      List.getElem?_eq_getElem hk,Option.getD_some] using getters
  · intro same
    subst state
    exact base_key_point key

/-- The four station meanings are points of the original positive-q order,
transported by the existing source-name getter theorem. -/
theorem live_name_point (key : InstalledCbp.LiveKey) :
    InstalledCbp.name key.index = some key.name := by
  cases key
  all_goals rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  · exact Tile.Construction.Passes.Cbp.Residue.nameFromPositive_some
      Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 2852 951 (by decide)
          (by decide +kernel)
  · exact Tile.Construction.Passes.Cbp.Residue.nameFromPositive_some
      Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 2827 92 (by decide)
          (by decide +kernel)
  · exact Tile.Construction.Passes.Cbp.Residue.nameFromPositive_some
      Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 141 1119 (by decide)
          (by decide +kernel)
  · exact Tile.Construction.Passes.Cbp.Residue.nameFromPositive_some
      Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 503 1447 (by decide)
          (by decide +kernel)

/-- Existing source-name injectivity supplies every reverse name lookup. -/
theorem live_name_inverse (key : InstalledCbp.LiveKey) (state : Nat)
    (name_eq : InstalledCbp.name state = some key.name) : state = key.index :=
  Tile.Construction.Passes.Cbp.Residue.name_index_injective name_eq (live_name_point key)

/-- The physical key-name ABI starts with the four live strings. -/
theorem live_text_point (key : InstalledCbp.LiveKey) :
    Tile.Construction.Family.SelectSpelling.keyNames[key.id]? = some key.text := by
  cases key <;> decide +kernel

/-- Global key-name injectivity is already checked independently of the
numeric state key table. Only the four point names are specialized here. -/
theorem live_text_inverse (key : InstalledCbp.LiveKey) (index : Nat)
    (bound : index < Tile.Construction.Family.SelectSpelling.keyNames.size) :
    Tile.Construction.Family.SelectSpelling.keyNames[index]? = some key.text ↔ index = key.id := by
  constructor
  · intro name_eq
    have point := live_text_point key
    have hk := Tile.Construction.Passes.Cbp.Residue.array_some_lt
      Tile.Construction.Family.SelectSpelling.keyNames key.id key.text point
    rw [Array.getElem?_eq_getElem bound] at name_eq
    rw [Array.getElem?_eq_getElem hk] at point
    exact Tile.Construction.Select.SpellInj.key_inj index key.id bound hk
      (Option.some.inj (name_eq.trans point.symm))
  · intro same
    subst index
    exact live_text_point key

/-- Paper C4 on all eight actual installed station tables. The numeric
inverse comes from the source interval identity; names use the existing
independent source-spelling injectivity proofs. -/
theorem liveKeyTables_proof : InstalledCbp.LiveKeyTables := by
  intro side odd
  refine ⟨installed_n side odd,?_,?_,installed_liveKeys side odd,?_,?_,?_⟩
  · rw [installed_keyTable,keyTable_length]
  · rw [installed_keyTable,installed_keyTable]
  · intro state bound key
    rw [installed_n side odd] at bound
    change (cbpData side odd).keyTable.getD state 0 = key.id ↔ state = key.index
    rw [installed_keyTable]
    exact base_key_inverse state bound key
  · intro key
    exact ⟨live_name_point key,fun state _ same => live_name_inverse key state same⟩
  · exact live_text_inverse

end Tile.Construction.Passes.Cbp.Keys



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.Keys in
open Tile.Construction.Passes.Out.OutgoingSource (cbpData) in
open Tile.Construction.Platform.StaticContracts in
open Tile.Construction.Select.Select (Data) in
theorem solution :
    InstalledCbp.LiveKeyTables :=
  @Tile.Construction.Passes.Cbp.Keys.liveKeyTables_proof
end
