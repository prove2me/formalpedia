-- Prove2me | solution 1 for OAI.Computability.BorderVNP.TeamSite.TimedProcessor.Row.finish
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T18:47:56.359416+00:00
-- url     : https://prove2.me/submissions/9dd71055-088e-47b1-8a7b-f2c6d5da33d8

import Mathlib
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.VPVNP.RAMTapeCeilLogCost
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.CeilLog

theorem clog_step {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
  simpa using Nat.clog_of_two_le (by decide : 1 < 2) hn

end RAMTape.CeilLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMLayout
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

variable {d : ℕ}

variable {H w : ℕ}

theorem offset_sort (s : Layer d) (dir : Fin 2) (j : Fin (blockBits H w)) :
    (offset d H w (.inr (s, dir, j))).val =
      16 * w + s.ordinal.val * (2 * blockBits H w) + dir.val * blockBits H w + j.val := by
  change 2 * (8 * w) + (j.val + blockBits H w * dir.val + 2 * blockBits H w * s.ordinal.val) = _
  ring

end RAMLayout

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSerialization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMMemory

variable {w k : ℕ}

theorem arrayBits_at (a : Fin k → Word w) (i : Fin k) (j : Fin w) :
    arrayBits k w a (finProdFinEquiv (i, j)) = wordBits w (a i) j := by
  simp [arrayBits, Equiv.curry]

theorem wordBits_zero (j : Fin w) : wordBits w 0 j = false := by
  change (finFunctionFinEquiv.symm (0 : Word w) j == 1) = false
  have hz : finFunctionFinEquiv.symm (0 : Word w) j = 0 := by
    apply Fin.ext
    simp [finFunctionFinEquiv_symm_apply_val]
  simp [hz]

variable {α : Type*}

theorem Format.decode_iff (f : Format w k α) (b : Fin (k * w) → Bool) (x : α) :
    f.decode b = some x ↔ b = f.encode x := by
  constructor
  · simp only [Format.decode]
    split
    · rename_i h
      intro he
      cases he
      exact h.symm
    · simp
  · rintro rfl
    simp [Format.decode, Format.encode, f.parse_words]

theorem recordFormat_empty (hw : 2 ≤ w) : (recordFormat hw).encode none = fun _ ↦ false := by
  funext i
  obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact (arrayBits_at _ j t).trans (wordBits_zero t)

variable {cap : ℕ}

end RAMSerialization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortCompareCost
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMMemory RAMSerialization

namespace WordCompare

private theorem le_iff_key {V : Type*} [LinearOrder V] (s t : OrderedSlot V) :
    s ≤ t ↔ key s ≤ key t := Iff.rfl

private theorem program_slots {w : ℕ} (s t : OrderedSlot (Word w)) :
    program.eval (inputs (slotWords s) (slotWords t)) ≠ 0 ↔ s ≤ t := by
  rcases s with ⟨_ | ⟨k, a, v, c, j⟩⟩ <;> rcases t with ⟨_ | ⟨k', a', v', c', j'⟩⟩
  all_goals rw [le_iff_key]
  all_goals first | cases k | skip
  all_goals first | cases k' | skip
  all_goals simp [program, occupied, compareField, lexStep, probeFlag, Expr.eval, inputs,
    slotWords, tag, key, kindIndex, Record.timestamp, Prod.Lex.toLex_le_toLex,
    Prod.Lex.toLex_lt_toLex]
  all_goals try split_ifs
  all_goals (try simp_all) <;> omega

end WordCompare

theorem compareSlots_result {w : ℕ} (s t : OrderedSlot (Word w)) :
    (compareSlots s t).1 = decide (s ≤ t) :=
  decide_eq_decide.mpr (WordCompare.program_slots s t)

namespace WordCompare

private theorem occupied_eval (x : Input) (side : Bool) :
    (occupied side).eval x = if Occupied (x side) then 1 else 0 := by
  by_cases hi : 3 < x side 0
  · simp [occupied, Expr.eval, Occupied, hi, Nat.not_le_of_lt hi]
  · have hle := Nat.le_of_not_gt hi
    by_cases hpos : 0 < x side 0 <;> simp [occupied, Expr.eval, Occupied, hi, hle, hpos]

private theorem program_normalize (x y : Fin 5 → ℕ) :
    program.eval (inputs x y) = program.eval (inputs (normalize x) (normalize y)) := by
  by_cases hy : Occupied y
  · by_cases hx : Occupied x
    · simp [normalize, hx, hy]
    · have hz : ¬Occupied (fun _ ↦ 0) := by simp [Occupied]
      simp [program, Expr.eval, occupied_eval, inputs, normalize, hx, hy, hz]
  · have hz : ¬Occupied (fun _ ↦ 0) := by simp [Occupied]
    simp [program, Expr.eval, occupied_eval, inputs, normalize, hy, hz]

private theorem slotWords_parse {w : ℕ} (hw : 2 ≤ w) (a : Fin 5 → Word w) :
    slotWords (parsedSlot hw a) = normalize (fun i ↦ (a i).val) := by
  by_cases hv : Occupied (fun i ↦ (a i).val)
  · rw [normalize, ite_eq_left hv]
    change 0 < (a 0).val ∧ (a 0).val ≤ 3 at hv
    have ht : (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by omega
    rcases ht with h | h | h <;> funext i <;> fin_cases i <;>
      simp [slotWords, parsedSlot, recordFormat, WordRecord.record, tag, h]
  · rw [normalize, ite_eq_right hv]
    change ¬(0 < (a 0).val ∧ (a 0).val ≤ 3) at hv
    have h₁ : (a 0).val ≠ 1 := by omega
    have h₂ : (a 0).val ≠ 2 := by omega
    have h₃ : (a 0).val ≠ 3 := by omega
    simp [slotWords, parsedSlot, recordFormat]

end WordCompare

namespace WordCompare

private theorem flag_val {w : ℕ} (hw : 2 ≤ w) (p : Prop) [Decidable p] :
    (flag hw p).val = if p then 1 else 0 := by
  by_cases h : p <;> simp [flag, h]

theorem Expr.runWord_spec {w : ℕ} (hw : 2 ≤ w) (x : Bool → Fin 5 → Word w) (e : Expr) :
    (e.runWord hw x).1.val = e.eval (fun b i ↦ (x b i).val) ∧ (e.runWord hw x).2 = e.steps := by
  induction e with
  | field | const => exact ⟨rfl, rfl⟩
  | eq a b ha hb =>
    simp only [runWord, eval, steps, flag_val, Fin.ext_iff, ha.1, hb.1, ha.2, hb.2, and_self]
  | lt a b ha hb =>
    simp only [runWord, eval, steps, flag_val, Fin.lt_def, ha.1, hb.1, ha.2, hb.2, and_self]
  | le a b ha hb =>
    simp only [runWord, eval, steps, flag_val, Fin.le_def, ha.1, hb.1, ha.2, hb.2, and_self]
  | select t a b ht ha hb =>
    simp only [runWord, eval, steps, ht.1, ht.2, ha.2, hb.2, and_true]
    split
    · exact hb.1
    · exact ha.1

end WordCompare

/-- The direct word computation gives exactly the abstract slot order and
cost, even on arbitrary tag values that the raw parser interprets as empty. -/
theorem compareWords_eq {w : ℕ} (hw : 2 ≤ w) (l r : Fin 5 → Word w) :
    compareWords hw l r = compareSlots (parsedSlot hw l) (parsedSlot hw r) := by
  have spec := WordCompare.program.runWord_spec hw (fun side ↦ if side then r else l)
  simp only [compareWords, spec.1, spec.2, compareSlots, WordCompare.slotWords_parse]
  change (decide (WordCompare.program.eval (WordCompare.inputs (fun i ↦ (l i).val)
    (fun i ↦ (r i).val)) ≠ 0), _) = _
  rw [WordCompare.program_normalize]

namespace WordCompare

private theorem lex_eval (x : Input) (a b tail : Expr) :
    decide ((lexStep a b tail).eval x ≠ 0) =
      lexBit (a.eval x) (b.eval x) (decide (tail.eval x ≠ 0)) := by
  by_cases he : a.eval x = b.eval x <;> by_cases hl : a.eval x < b.eval x <;>
    simp [lexStep, lexBit, Expr.eval, he, hl]

/-- The bit-level sorting comparator can compute each lexicographic step
as soon as it has classified the two unsigned word values. -/
theorem compareWords_lex {w : ℕ} (hw : 2 ≤ w) (a b : Fin 5 → Word w) :
    (compareWords hw a b).1 =
      if 0 < (b 0).val ∧ (b 0).val ≤ 3 then
        if 0 < (a 0).val ∧ (a 0).val ≤ 3 then
          lexBit (a 1).val (b 1).val (lexBit (if 1 < (a 0).val then 1 else 0)
            (if 1 < (b 0).val then 1 else 0) (lexBit (a 3).val (b 3).val
            (lexBit (a 4).val (b 4).val (lexBit (a 0).val (b 0).val (decide (a 2 ≤ b 2)))))) else false
      else true := by
  have spec := program.runWord_spec hw (fun side ↦ if side then b else a)
  simp only [compareWords, spec.1]
  let x : Input := inputs (fun i ↦ (a i).val) (fun i ↦ (b i).val)
  change decide (program.eval x ≠ 0) = _
  have ha : (occupied false).eval x = if 0 < (a 0).val ∧ (a 0).val ≤ 3 then 1 else 0 :=
    occupied_eval x false
  have hb : (occupied true).eval x = if 0 < (b 0).val ∧ (b 0).val ≤ 3 then 1 else 0 :=
    occupied_eval x true
  let body := compareField 1 (lexStep (probeFlag false) (probeFlag true)
    (compareField 3 (compareField 4 (compareField 0 (.le (.field false 2) (.field true 2))))))
  change decide ((if (occupied true).eval x = 0 then 1 else if (occupied false).eval x = 0 then 0
    else body.eval x) ≠ 0) = _
  rw [ha,hb]
  by_cases vb : 0 < (b 0).val ∧ (b 0).val ≤ 3
  · rw [ite_eq_left vb, ite_eq_right (by decide : (1:ℕ) ≠ 0), ite_eq_left vb]
    by_cases va : 0 < (a 0).val ∧ (a 0).val ≤ 3
    · rw [ite_eq_left va, ite_eq_right (by decide : (1:ℕ) ≠ 0), ite_eq_left va]
      dsimp only [body, compareField]
      erw [lex_eval, lex_eval, lex_eval, lex_eval, lex_eval]
      apply congrArg (fun bit ↦ lexBit (a 1).val (b 1).val (lexBit (if 1 < (a 0).val then 1 else 0)
        (if 1 < (b 0).val then 1 else 0) (lexBit (a 3).val (b 3).val (lexBit (a 4).val (b 4).val
        (lexBit (a 0).val (b 0).val bit)))))
      apply decide_eq_decide.mpr
      change (if (a 2).val ≤ (b 2).val then 1 else 0) ≠ 0 ↔ _
      by_cases hv : (a 2).val ≤ (b 2).val <;> simp [hv, show (a 2 ≤ b 2) ↔ _ from Fin.le_def]
    · rw [ite_eq_right va, ite_eq_left rfl, ite_eq_right va]
      rfl
  · rw [ite_eq_right vb, ite_eq_left rfl, ite_eq_right vb]
    rfl

end WordCompare
end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortBlockSlices
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

theorem recordSlice_at (H w : ℕ) (bits : Fin (RAMLayout.blockBits H w) → Bool) (i : Fin (4 * H))
    (j : Fin 5) (t : Fin w) :
    recordSlice H w bits i (finProdFinEquiv (j, t)) =
      bits (finProdFinEquiv (finProdFinEquiv (i, j), t)) := by
  apply congrArg bits
  apply Fin.ext
  change i.val * 5 * w + (t.val + w * j.val) = t.val + w * (j.val + 5 * i.val)
  ring

/-- Parsing the physical slice reads the corresponding entry of the full
block parser on every input, including malformed encodings. -/
theorem blockParse_slice (H : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (bits : Fin (RAMLayout.blockBits H w) → Bool) (i : Fin (4 * H)) :
    (recordFormat hw).parse ((arrayBits 5 w).symm (recordSlice H w bits i)) =
      (blockFormat H hw).parse ((arrayBits (4 * H * 5) w).symm bits) i := by
  unfold RAMLayout.blockBits at bits
  simp only [blockFormat, Format.replicate]
  apply congrArg (recordFormat hw).parse
  funext j
  apply (wordBits w).injective
  funext t
  rw [← arrayBits_at, Equiv.apply_symm_apply, recordSlice_at H w bits i j t, ← arrayBits_at,
    Equiv.apply_symm_apply]

/-- Slicing an encoded block gives the encoding of its corresponding slot. -/
theorem blockEncode_slice (H : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (records : Fin (4 * H) → Option (WordRecord w)) (i : Fin (4 * H)) :
    recordSlice H w ((blockFormat H hw).encode records) i = (recordFormat hw).encode (records i) := by
  funext u
  obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective u
  refine (recordSlice_at H w ((blockFormat H hw).encode records) i j t).trans ?_
  simp only [Format.encode, arrayBits_at, blockFormat, Format.replicate, Equiv.symm_apply_apply]

/-- A block passes its re-encoding test precisely when every physical slice
is the canonical encoding of a record or an empty slot. -/
theorem blockCanonical_iff (H : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (bits : Fin (RAMLayout.blockBits H w) → Bool) :
    bits = (blockFormat H hw).encode ((blockFormat H hw).parse ((arrayBits _ w).symm bits)) ↔
      ∀ i, ∃ r, recordSlice H w bits i = (recordFormat hw).encode r := by
  let records := (blockFormat H hw).parse ((arrayBits (4 * H * 5) w).symm bits)
  constructor
  · intro he i
    refine ⟨records i, ?_⟩
    exact (congrArg (fun b ↦ recordSlice H w b i) he).trans (blockEncode_slice H hw records i)
  · intro hs
    have sameSlice (i : Fin (4 * H)) :
        recordSlice H w bits i = recordSlice H w ((blockFormat H hw).encode records) i := by
      rw [blockEncode_slice, show records i = _ from (blockParse_slice H hw bits i).symm]
      obtain ⟨r, hr⟩ := hs i
      rw [hr]
      simp [Format.encode, Format.parse_words]
    funext u
    obtain ⟨⟨p, t⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    exact (recordSlice_at H w bits i j t).symm.trans <|
      (congrFun (sameSlice i) (finProdFinEquiv (j, t))).trans (recordSlice_at H w _ i j t)

end RAMSerialization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSharedFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

variable {d H w : ℕ}

theorem incident_send (a : SendArrays d H w) (i : SendIndex d H w) :
    (incidentEquiv d H w a).val (sendBit i).val =
      match i with
      | .inl (v, j) => a.1 v j
      | .inr (s, v, j) => a.2 s v j := by
  have hinv := (assignmentEquiv d H w).symm_apply_apply ((sendArraysEquiv d H w).symm a)
  have he := congrFun hinv (sendBit i)
  rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> exact he

theorem incident_receive_sort (a : SendArrays d H w) (s : Layer d) (v : Fin (2 ^ d))
    (j : Fin (blockBits H w)) :
    (incidentEquiv d H w a).val (v, .inr (s, 1, j)) = a.2 s (s.partner v) j := by
  have h : peer v (.inr (s, 1, j)) = some (sendBit (.inr (s, s.partner v, j))).val := rfl
  exact ((incidentEquiv d H w a).property.2 _ _ h).trans (incident_send a (.inr (s, s.partner v, j)))

end RAMLayout

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeUnaryWordValue
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.UnaryWord

open BurstRAM TapeWord

theorem incScan_length (carry : Bool) (bits : List Bool) :
    (incScan carry bits).1.length = bits.length := by
  induction bits generalizing carry with
  | nil => rfl
  | cons b bits ih => simp [incScan, ih]

theorem incScan_value (carry : Bool) (bits : List Bool) :
    value (incScan carry bits).1 + 2 ^ bits.length * (incScan carry bits).2.toNat =
      value bits + carry.toNat := by
  induction bits generalizing carry with
  | nil => simp [incScan, value]
  | cons b bits ih =>
    have h := ih (b && carry)
    have hdigit : (b ^^ carry).toNat + 2 * (b && carry).toNat = b.toNat + carry.toNat := by
      cases b <;> cases carry <;> decide
    simp only [incScan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
    omega

theorem zeros_wordBits (w : ℕ) : List.replicate w false = wordBits (0 : Word w) :=
  eq_of_length_value (by simp) (by simp [value_wordBits])

end RAMTape.UnaryWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortDecodeCost
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMSerialization

variable {w : ℕ}

theorem scanWord_eq (b : Fin w → Bool) : (scanWord b).1 = (wordBits w).symm b := by
  apply Fin.ext
  simp [scanWord, scanFrom_value, inverse_word_value]

private theorem parseSaved_eq (hw : 2 ≤ w) (a : Fin 5 → Word w) :
    (parseSaved a).1 = (recordFormat hw).parse a := by
  simp only [parseSaved, recordFormat]
  generalize (a 0).val = tag
  match tag with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

private theorem checkPrefix_spec (a b : Fin 5 → Word w) (k : ℕ) (hk : k ≤ 5) :
    (checkPrefix a b k hk).1 = true ↔ ∀ i : Fin 5, i.val < k → a i = b i := by
  induction k with
  | zero => simp [checkPrefix]
  | succ k ih =>
    rw [checkPrefix]
    split
    · rename_i he
      rw [ih]
      constructor
      · intro hall i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
        · exact hall i h
        · exact (Fin.ext h : i = ⟨k, hk⟩) ▸ he
      · exact fun hall i hi ↦ hall i (Nat.lt_succ_of_lt hi)
    · rename_i hne
      simp only [Bool.false_eq_true, false_iff]
      exact fun hall ↦ hne (hall ⟨k, hk⟩ (Nat.lt_succ_self k))

private theorem readField_eq (b : Fin (5 * w) → Bool) (i : Fin 5) :
    (readField b i).1 = (arrayBits 5 w).symm b i := by
  rw [readField, scanWord_eq]
  apply (wordBits w).injective
  funext j
  rw [Equiv.apply_symm_apply]
  rw [← arrayBits_at, Equiv.apply_symm_apply]

/-- The bounded decoder and the message format agree for every input bit string. -/
theorem decodeSlot_eq (hw : 2 ≤ w) (b : Fin (5 * w) → Bool) :
    (decodeSlot hw b).1 = (recordFormat hw).decode b := by
  let a := (arrayBits 5 w).symm b
  have hv : ![(readField b 0).1, (readField b 1).1, (readField b 2).1, (readField b 3).1,
      (readField b 4).1] = a := by
    funext i
    fin_cases i <;> apply readField_eq
  have hcheck (u v : Fin 5 → Word w) : (checkPrefix u v 5 le_rfl).1 = true ↔ u = v := by
    rw [checkPrefix_spec]
    exact ⟨fun h ↦ funext (fun i ↦ h i i.isLt), fun h _ _ ↦ congrFun h _⟩
  simp only [decodeSlot, hv, Format.decode, hcheck, parseSaved_eq hw, Format.encode]
  have hc (x : Fin 5 → Word w) : arrayBits 5 w x = b ↔ x = a :=
    (arrayBits 5 w).eq_symm_apply.symm
  simp only [hc]
  rfl

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMValidatorBoundaryWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open BurstRAM RAMMemory RAMSort RAMSort.WordCompare RAMSerialization

variable {w : ℕ}

private theorem occupied_eval (x : Input) (side : Bool) :
    (occupied side).eval x = if Used (x side) then 1 else 0 := by
  by_cases hz : x side 0 = 0
  · simp [occupied, Expr.eval, Used, hz]
  · simp [occupied, Expr.eval, Used, hz, Nat.pos_of_ne_zero hz]

private theorem read_eval (a b : Fields) :
    readProgram.eval (inputs a b) ≠ 0 ↔
      (b 0 = 2 → b 2 = if Used a ∧ a 1 = b 1 then a 2 else 0) := by
  by_cases hr : b 0 = 2 <;> by_cases ha : Used a <;> by_cases he : a 1 = b 1 <;>
    simp [readProgram, sameField, Expr.eval, occupied_eval, inputs, hr, ha, he]

private theorem requireSame_eval (i : Fin 5) (tail : Expr) (a b : Fields) :
    (requireSame i tail).eval (inputs a b) ≠ 0 ↔ a i = b i ∧ tail.eval (inputs a b) ≠ 0 := by
  by_cases h : a i = b i <;> simp [requireSame, sameField, Expr.eval, inputs, h]

private theorem equal_eval (a b : Fields) :
    equalProgram.eval (inputs a b) ≠ 0 ↔
      if Used a then a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 else ¬Used b := by
  have hleft : (occupied false).eval (inputs a b) = if Used a then 1 else 0 :=
    occupied_eval ..
  have hright : (occupied true).eval (inputs a b) = if Used b then 1 else 0 :=
    occupied_eval ..
  by_cases ha : Used a
  · simp only [equalProgram, Expr.eval, hleft, ite_eq_left ha, one_ne_zero, ite_false,
      requireSame_eval]
    by_cases h : a 4 = b 4 <;> simp [sameField, Expr.eval, inputs, h]
  · by_cases hb : Used b <;> simp [equalProgram, Expr.eval, hleft, hright, ha, hb]

private theorem words_none : slotWords (⟨none⟩ : OrderedSlot (Word w)) = fun _ ↦ 0 := rfl

private theorem words_some (r : Record (Word w)) :
    slotWords ⟨some r⟩ = ![r.kind.code + 1, r.address, r.value.val, r.startCost, r.ordinal] := by
  rcases r with ⟨k, _, _, _, _⟩
  cases k <;> rfl

theorem readOK_spec (prev curr : Slot w) : (readOK prev curr).1 = true ↔
    ∀ r ∈ curr, r.kind = .read → r.value = previousValue prev r.address := by
  simp only [readOK, typedRun, decide_eq_true_eq, read_eval]
  rcases curr with _ | ⟨k, a, v, c, j⟩
  · simp [words_none]
  · cases k <;> rcases prev with _ | ⟨k', a', v', c', j'⟩
    all_goals first | cases k' | skip
    all_goals simp [words_none, words_some, Used, Kind.code, previousValue]
    all_goals split_ifs <;> first | exact Fin.ext_iff.symm | simp

theorem equalSlot_spec (a b : Slot w) : (equalSlot a b).1 = true ↔ a = b := by
  simp only [equalSlot, typedRun, decide_eq_true_eq, equal_eval]
  rcases a with _ | ⟨k, _, _, _, _⟩ <;> rcases b with _ | ⟨k', _, _, _, _⟩
  all_goals first | cases k | skip
  all_goals first | cases k' | skip
  all_goals simp [words_none, words_some, Used, Kind.code]
  all_goals intros; exact Fin.ext_iff.symm

end RAMBoundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMValidatorBoundary
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open RAMMemory BurstRAM

variable {B S w : ℕ} {α β V : Type*}

private theorem remaining_succ (get : Fin B → α) (k : ℕ) (hk : k+1 ≤ B) :
    remaining get (k+1) hk = get ⟨k, hk⟩ :: remaining get k (by omega) := by
  rw [remaining, List.ofFn_succ, Fin.rev_zero]
  simp only [remaining, Fin.rev_succ]
  rfl

private theorem remaining_full (block : Fin B → α) :
    remaining (fun i ↦ block i.rev) B le_rfl = List.ofFn block := by
  simp [remaining]

private theorem loop_spec [Zero V]
    (read equal : Option (Record V) → Option (Record V) → Bool × ℕ)
    (hr : ∀ p c, (read p c).1 = true ↔ ∀ r ∈ c, r.kind = .read → r.value = previousValue p r.address)
    (he : ∀ a b, (equal a b).1 = true ↔ a = b)
    (expected : Option (Option (Record V))) (get : Fin B → Option (Record V))
    (k : ℕ) (hk : k ≤ B) (previous : Option (Record V)) (ok : Bool) (work : ℕ) :
    (loop read equal expected get k hk previous ok work).1 = true ↔
      ok = true ∧ PaddedCheck previous (remaining get k hk) ∧
        ∀ x ∈ expected, x = (remaining get k hk).getLast?.getD previous := by
  induction k generalizing previous ok work with
  | zero =>
    cases expected <;> simp [loop, finish, remaining, PaddedCheck, he]
  | succ k ih =>
    rw [loop, ih, remaining_succ, List.getLast?_cons, Option.getD_some, Bool.and_eq_true, hr]
    cases hc : get ⟨k, hk⟩ <;> simp [PaddedCheck, and_assoc]

/-- The status for independently supplied incoming and outgoing fields. -/
theorem scan_ok_iff (hB : 0 < B) (previous : Slot w) (expected : Option (Slot w))
    (block : Fin B → Slot w) :
    (scan previous expected block).1 = true ↔
      PaddedCheck previous (List.ofFn block) ∧ ∀ x ∈ expected, x = lastSlot hB block := by
  have hlast : (List.ofFn block).getLast? = some (lastSlot hB block) := by
    rw [List.getLast?_eq_some_getLast (mt List.ofFn_eq_nil_iff.mp (Nat.ne_of_gt hB)), List.getLast_ofFn]
    rfl
  simpa only [scan, remaining_full, hlast, Option.getD_some, true_and] using
    loop_spec readOK equalSlot readOK_spec equalSlot_spec expected (fun i ↦ block i.rev) B
      le_rfl previous true 0

/-- The counted local scan implements the boundary predicate of Lemma 10.1
on all message and record assignments. -/
theorem scan_spec (hB : 0 < B) (sent : Sends S (Word w)) (v : Fin S) (block : Fin B → Slot w) :
    (scan (receive sent v) (if v.val + 1 < S then some (outgoing sent v) else none) block).1 = true ↔
      checkAt hB sent v block := by
  rw [scan_ok_iff hB]
  by_cases hv : v.val + 1 < S <;> simp [checkAt, hv]

end RAMBoundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortFieldIndex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- The sender read during local replay is the peer specified by the physical field. -/
theorem sourceSite_eq_physical {h d : ℕ} (s : Stage (h + d)) (hc : h ≤ s.stride)
    (v : Fin (2 ^ d)) :
    sourceSite s hc v = ((crossStageEquiv h d).symm ⟨s, hc⟩).partner v := by
  have hs := (crossStageEquiv h d).apply_symm_apply ⟨s, hc⟩
  have hj := congrArg (fun t ↦ t.val.stride) hs
  let l := (crossStageEquiv h d).symm ⟨s, hc⟩
  change h + l.siteBit = s.stride at hj
  apply Fin.ext
  change partner (s.stride - h) v.val = partner l.siteBit v.val
  rw [← hj, Nat.add_sub_cancel_left]

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortCostLayout
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

theorem fieldStart_eval (h w a j dir off : ℕ) :
    (fieldStart h w a j dir off).eval =
      16 * w + ((((a-h-1) * ((a-h-1)+1) / 2 + (a-j-1)) * 2 + dir) *
        (2 ^ h * 5 * w)) + off * 5 * w := by
  simp [fieldStart, IndexExpr.eval, Nat.shiftLeft_eq]

/-- The straight-line address is the address in the allocation of equation
(10.1), including the offset of an individual bit inside its record. -/
theorem fieldStart_physical {h d H w : ℕ} (hw : 2 ^ h = 4 * H)
    (s : Stage (h+d)) (hc : h ≤ s.stride) (dir : Fin 2) (off : Fin (2 ^ h))
    (bit : Fin (5 * w)) :
    (fieldStart h w s.phase s.stride dir.val off.val).eval + bit.val =
      (RAMLayout.offset d H w (.inr (((crossStageEquiv h d).symm ⟨s, hc⟩), dir,
        ⟨off.val * 5 * w + bit.val, by
          have hoff : (off.val + 1) ≤ 4 * H := hw ▸ off.isLt
          have hb := Nat.mul_le_mul_right (5 * w) hoff
          have hbit := bit.isLt
          simp only [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc] at hb
          unfold RAMLayout.blockBits
          omega⟩))).val := by
  rw [fieldStart_eval, RAMLayout.offset_sort]
  simp only [crossStageEquiv, Equiv.coe_fn_symm_mk, RAMLayout.Layer.ordinal, RAMLayout.layerCount,
    Nat.choose_two_right, Nat.add_sub_cancel, RAMLayout.blockBits, hw]
  rw [Nat.mul_comm (s.phase - h - 1 + 1) (s.phase - h - 1)]
  ring

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortCost
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMSerialization RAMMemory

variable {h d w : ℕ}

private theorem exchange_value (keepMin : Bool) (x y : Slot w) :
    (exchange keepMin x y).1 = if keepMin then min x y else max x y := by
  by_cases hle : x ≤ y
  · cases keepMin <;> simp [exchange, compareSlots_result, hle]
  · have hy := le_of_not_ge hle
    cases keepMin <;> simp [exchange, compareSlots_result, hle, min_eq_right hy, max_eq_left hy]

private theorem exchange_orientation (first up : Bool) (x y : Slot w) :
    (exchange (first == up) x y).1 = if first then lower up x y else upper up y x := by
  rw [exchange_value]
  cases first <;> cases up <;> simp [lower, upper, min_comm, max_comm]

private theorem scanRow_spec (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d))
    (send : Sends h d s (Slot w)) (v : Fin (2^d)) (current : Wires h (Slot w))
    (i : Fin (2^h)) (hs : Loads hw incident s send v) :
    (scanRow hw incident s v current i).slot = localLayer s send v current i ∧
      ((scanRow hw incident s v current i).ok = true ↔ ∀ hc, send hc v i = current i) := by
  by_cases hc : h ≤ s.stride
  · obtain ⟨h₀, h₁⟩ := hs hc i
    simp only [scanRow, localLayer, hc, dite_true, h₀, h₁, Option.getD_some, Option.isSome_some,
      wireIndex_eval, wirePartner_eval, directionBit_eval, exchange_orientation, compareSlots_result,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    simp only [true_and]
    exact ⟨fun h _ ↦ le_antisymm h.1 h.2, fun he ↦ ⟨(he trivial).le, (he trivial).ge⟩⟩
  · simp [scanRow, localLayer, hc, exchange_orientation]

/-- Whenever the physical fields parse, this costed scan runs exactly the
local validator: it gives the same resulting records and the same decision. -/
theorem scanStages_spec (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (ss : List (Stage (h+d))) (fields : Fields h d (Slot w) ss) (current : Wires h (Slot w))
    (hs : LoadsStages hw incident v ss fields) :
    (scanStages hw incident v ss current).block = replay v ss fields current ∧
      ((scanStages hw incident v ss current).ok = true ↔ checks v ss fields current) := by
  induction ss generalizing current with
  | nil => simp [scanStages, replay, checks]
  | cons s ss ih =>
    have hr := fun i ↦ scanRow_spec hw incident s fields.1 v current i hs.1
    have hblock : (scanLayer hw incident s v current).block = localLayer s fields.1 v current :=
      funext fun i ↦ by simpa [scanLayer] using (hr i).1
    have hok : (scanLayer hw incident s v current).ok = true ↔ ∀ hc, fields.1 hc v = current := by
      simp only [scanLayer, Vector.getElem_ofFn, List.all_eq_true, List.mem_ofFn, id_eq]
      constructor
      · intro hh hc
        funext i
        exact ((hr i).2.mp (hh _ ⟨i, rfl⟩)) hc
      · rintro hh _ ⟨i, rfl⟩
        exact (hr i).2.mpr fun hc ↦ congrFun (hh hc) i
    have ht := ih fields.2 (localLayer s fields.1 v current) hs.2
    simp only [scanStages, replay, checks, hblock, Bool.and_eq_true, hok, ht.1, ht.2, true_and]

private theorem canonical_of_readSlot (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d))
    (dir : Fin 2) (i : Fin (2 ^ h)) (hp : (readSlot hw incident s dir i).1.isSome = true) :
    ∃ r : Option (WordRecord w),
      (fun bit : Fin (5*w) ↦ incident ((fieldStart h w s.phase s.stride dir.val i.val).eval +
        bit.val)) = (recordFormat hw).encode r := by
  let bits := fun bit : Fin (5*w) ↦
    incident ((fieldStart h w s.phase s.stride dir.val i.val).eval + bit.val)
  change ((decodeSlot hw bits).1.map orderedRecord).isSome = true at hp
  rw [decodeSlot_eq] at hp
  cases hp' : (recordFormat hw).decode bits with
  | none => simp [hp'] at hp
  | some r => exact ⟨r, ((recordFormat hw).decode_iff bits r).mp hp'⟩

/-- Passing the costed scan forces every raw send and receive field used by
this site to be a canonical encoding. A malformed tag or noncanonical
padding at any layer prevents acceptance. -/
theorem scanStages_canonical (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (ss : List (Stage (h+d))) (current : Wires h (Slot w))
    (hp : (scanStages hw incident v ss current).ok = true) :
    ∀ s ∈ ss, h ≤ s.stride → ∀ dir : Fin 2, ∀ i : Fin (2^h), ∃ r : Option (WordRecord w),
      (fun bit : Fin (5*w) ↦ incident ((fieldStart h w s.phase s.stride dir.val i.val).eval +
        bit.val)) = (recordFormat hw).encode r := by
  induction ss generalizing current with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨hfirst, htail⟩ := Bool.and_eq_true_iff.mp hp
    intro t ht hc dir i
    rcases List.mem_cons.mp ht with rfl | hmem
    · have hr : (scanRow hw incident t v current i).ok = true := by
        simp only [scanLayer, Vector.getElem_ofFn] at hfirst
        exact List.all_eq_true.mp hfirst _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simp only [scanRow, hc, dite_true, Bool.and_eq_true] at hr
      apply canonical_of_readSlot
      have hdir : dir = 0 ∨ dir = 1 := by
        have hv : dir.val = 0 ∨ dir.val = 1 := by have := dir.isLt; omega
        rcases hv with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hdir with rfl | rfl
      · exact hr.1.1.1
      · exact hr.1.1.2
    · exact ih _ htail t hmem hc dir i

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundaryBits
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary TapeWord

theorem foldField_cons (j : Fin 5) (s : Flags) (a b : Bool) (xs ys : List Bool) :
    foldField j s (a :: xs) (b :: ys) = foldField j (stepField j s a b) xs ys := rfl

variable {w : ℕ}

private theorem same_cons (a b : Bool) (xs ys : List Bool) :
    decide (a :: xs = b :: ys) = ((a == b) && decide (xs = ys)) := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem zero_cons (a : Bool) (xs : List Bool) :
    decide (value (a :: xs) = 0) = (!a && decide (value xs = 0)) := by
  cases a <;> simp [value]

private theorem payload_append (j : Fin 5) (s : Flags) (ae az be bz : Bool) :
    payload j (payload j s ae az) be bz = payload j s (ae && be) (az && bz) := by
  by_cases h₁ : j = 1 <;> by_cases h₂ : j = 2 <;> simp [payload, h₁, h₂, Bool.and_assoc]

private theorem highTag_append (s : Flags) (az bz ae cz dz be : Bool) :
    highTag (highTag s az bz ae) cz dz be = highTag s (az && cz) (bz && dz) (ae && be) := by
  simp [highTag, Bool.and_assoc]

private theorem fold_payload (j : Fin 5) (hj : j ≠ 0) (s : Flags) (xs ys : List Bool)
    (hlen : xs.length = ys.length) :
    foldField j s xs ys = payload j s (decide (xs = ys)) (decide (value ys = 0)) := by
  induction xs generalizing ys s with
  | nil =>
    have : ys = [] := by simpa using hlen.symm
    subst ys
    simp [payload, value]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      rw [foldField_cons, ih _ _ (Nat.succ.inj hlen), same_cons, zero_cons]
      simp only [stepField, hj, ite_false, payload_append]

private theorem fold_high (s : Flags) (h : s.phase = .high) (xs ys : List Bool)
    (hlen : xs.length = ys.length) : foldField 0 s xs ys =
      highTag s (decide (value xs = 0)) (decide (value ys = 0)) (decide (xs = ys)) := by
  induction xs generalizing ys s with
  | nil =>
    have : ys = [] := by simpa using hlen.symm
    subst ys
    simp [highTag, value]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      rw [foldField_cons, ih _ (by simp [stepField, h, highTag]) _ (Nat.succ.inj hlen),
        same_cons, zero_cons, zero_cons]
      simp only [stepField, h, ite_true, highTag_append]

private theorem used_digits (lo hi : Bool) (n : ℕ) :
    ((lo || hi) && decide (n = 0)) =
      decide (0 < lo.toNat + 2 * (hi.toNat + 2 * n) ∧ lo.toNat + 2 * (hi.toNat + 2 * n) ≤ 3) := by
  apply Bool.eq_iff_iff.mpr
  cases lo <;> cases hi <;> simp <;> omega

private theorem read_digits (lo hi : Bool) (n : ℕ) :
    ((!lo && hi) && decide (n = 0)) = decide (lo.toNat + 2 * (hi.toNat + 2 * n) = 2) := by
  apply Bool.eq_iff_iff.mpr
  cases lo <;> cases hi <;> simp <;> omega

private theorem fold_tag (xs ys : List Bool) (hl : xs.length = ys.length) (hw : 2 ≤ xs.length) :
    foldField 0 initial xs ys = tagSummary (value xs) (value ys) (decide (xs = ys)) := by
  obtain ⟨a₀, a₁, xs, rfl⟩ : ∃ a₀ a₁ as, xs = a₀ :: a₁ :: as := by
    cases xs with
    | nil => simp at hw
    | cons a as => cases as <;> simp_all; omega
  obtain ⟨b₀, b₁, ys, rfl⟩ : ∃ b₀ b₁ bs, ys = b₀ :: b₁ :: bs := by
    cases ys with
    | nil => simp at hl
    | cons b bs => cases bs <;> simp_all
  rw [foldField_cons, foldField_cons, fold_high _ rfl _ _ (by simpa using hl)]
  simp only [tagSummary, highTag, stepField, initial, ite_true, Bool.true_and, used_digits, read_digits,
    value, same_cons]
  simp only [Bool.and_assoc]
  rfl

private theorem wordBits_eq {a b : Word w} : BurstRAM.wordBits a = BurstRAM.wordBits b ↔ a = b := by
  constructor
  · intro h
    apply Fin.ext
    simpa only [value_wordBits] using congrArg value h
  · rintro rfl
    rfl

private theorem fold_payload_word (j : Fin 5) (hj : j ≠ 0) (s : Flags) (a b : Word w) :
    foldField j s (BurstRAM.wordBits a) (BurstRAM.wordBits b) =
      payload j s (decide (a = b)) (decide (b.val = 0)) := by
  rw [fold_payload _ hj _ _ _ (by simp), value_wordBits, decide_eq_decide.mpr wordBits_eq]

private theorem fold_tag_word (hw : 2 ≤ w) (a b : Word w) :
    foldField 0 initial (BurstRAM.wordBits a) (BurstRAM.wordBits b) =
      tagSummary a.val b.val (decide (a = b)) := by
  rw [fold_tag _ _ (by simp) (by simpa using hw), value_wordBits, value_wordBits,
    decide_eq_decide.mpr wordBits_eq]

private theorem used_tags {w : ℕ} {a : RawSlot w} (h : Used a) :
    (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by
  unfold Used at h
  omega

private theorem unused_parse {w : ℕ} (hw : 2 ≤ w) (a : RawSlot w) (h : ¬Used a) :
    (parsedSlot hw a).record = none := by
  unfold Used at h
  have h₁ : (a 0).val ≠ 1 := by omega
  have h₂ : (a 0).val ≠ 2 := by omega
  have h₃ : (a 0).val ≠ 3 := by omega
  simp [parsedSlot, recordFormat]

private theorem parsed_read_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    (readOK (parsedSlot hw a).record (parsedSlot hw b).record).1 = true ↔
      ((b 0).val = 2 → (if Used a ∧ a 1 = b 1 then b 2 = a 2 else (b 2).val = 0)) := by
  rw [readOK_spec]
  by_cases hb : Used b
  · rcases used_tags hb with ht | ht | ht
    · simp [parsedSlot, recordFormat, WordRecord.record, ht]
    · by_cases ha : Used a
      · rcases used_tags ha with h | h | h <;> by_cases he : a 1 = b 1 <;>
          simp [parsedSlot, recordFormat, WordRecord.record, ht, h, previousValue, he,
            Fin.val_inj]
      · rw [unused_parse hw a ha]
        simp [parsedSlot, recordFormat, WordRecord.record, ht, previousValue, ha]
    · simp [parsedSlot, recordFormat, WordRecord.record, ht]
  · have ht : (b 0).val ≠ 2 := fun he ↦ hb (by simp [Used, he])
    simp [unused_parse hw b hb, ht]

private theorem fields_iff {w : ℕ} (a b : RawSlot w) (h : (a 0).val = (b 0).val) :
    (a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4) ↔ a = b := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    funext i
    fin_cases i <;> first | exact Fin.ext h | assumption
  · rintro rfl
    simp

private theorem parsed_equal_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    (equalSlot (parsedSlot hw a).record (parsedSlot hw b).record).1 = true ↔
      if Used a then a = b else ¬Used b := by
  rw [equalSlot_spec]
  by_cases ha : Used a
  · rw [ite_eq_left ha]
    constructor
    · intro he
      by_cases hb : Used b
      · rcases used_tags ha with ht | ht | ht <;> rcases used_tags hb with ht' | ht' | ht' <;>
          simp [parsedSlot, recordFormat, WordRecord.record, ht, ht', Fin.val_inj] at he
        all_goals exact (fields_iff a b (ht.trans ht'.symm)).1 he
      · rw [unused_parse hw b hb] at he
        rcases used_tags ha with ht | ht | ht <;> simp [parsedSlot, recordFormat, ht] at he
    · rintro rfl
      rfl
  · rw [ite_eq_right ha, unused_parse hw a ha]
    by_cases hb : Used b
    · rcases used_tags hb with ht | ht | ht <;> simp [parsedSlot, recordFormat, ht]
    · simp [unused_parse hw b hb, hb]

private theorem complete_equal (a b : RawSlot w) :
    ((((decide (a 0 = b 0) && decide (a 1 = b 1)) && decide (a 2 = b 2)) &&
      decide (a 3 = b 3)) && decide (a 4 = b 4)) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨h₀, hs⟩
    exact (fields_iff a b (congrArg Fin.val h₀)).1 hs
  · rintro rfl
    simp

private theorem foldRecord_summary (hw : 2 ≤ w) (a b : RawSlot w) :
    foldRecord a b = ⟨.high, decide (Used a), decide (Used b), decide ((b 0).val = 2),
      decide (a 1 = b 1), decide (a 2 = b 2), decide ((b 2).val = 0), decide (a = b)⟩ := by
  rw [foldRecord, show List.finRange 5 = [0, 1, 2, 3, 4] from rfl]
  simp only [foldFields, fold_tag_word hw, fold_payload_word 1 (by decide), fold_payload_word 2 (by decide),
    fold_payload_word 3 (by decide), fold_payload_word 4 (by decide)]
  simp [payload, tagSummary, initial, Used, complete_equal]

/-- For arbitrary tuples, the read flag is precisely the word validator's decision. -/
theorem checked_foldRecord (hw : 2 ≤ w) (a b : RawSlot w) :
    checked (foldRecord a b) = (readOK (parsedSlot hw a).record (parsedSlot hw b).record).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [parsed_read_iff, foldRecord_summary hw]
  by_cases hr : (b 0).val = 2 <;> by_cases ha : Used a <;> by_cases he : a 1 = b 1 <;>
    simp [checked, hr, ha, he, eq_comm (a := a 2)]

/-- Complete-slot equality ignores the payload when both tags parse as empty. -/
theorem equalChecked_foldRecord (hw : 2 ≤ w) (a b : RawSlot w) :
    equalChecked (foldRecord a b) = (equalSlot (parsedSlot hw a).record (parsedSlot hw b).record).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [parsed_equal_iff, foldRecord_summary hw]
  change (if decide (Used a) then decide (a = b) else !decide (Used b)) = true ↔ _
  by_cases ha : Used a
  · rw [ite_eq_left (decide_eq_true ha), ite_eq_left ha, decide_eq_true_eq]
  · rw [ite_eq_right (fun h ↦ ha (of_decide_eq_true h)), ite_eq_right ha]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundaryDecision
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary RAMMemory RAMSort

variable {w B : ℕ}

private theorem rows_last (previous : RawSlot w) (records : List (RawSlot w)) (ok : Bool) :
    (rows previous records ok).1 = records.getLast?.getD previous := by
  induction records generalizing previous ok with
  | nil => rfl
  | cons current rest ih => simp [rows, ih, List.getLast?_cons]

private theorem rows_check (hw : 2 ≤ w) (previous : RawSlot w) (records : List (RawSlot w))
    (ok : Bool) :
    (rows previous records ok).2 = true ↔ ok = true ∧
      PaddedCheck (parsedSlot hw previous).record (records.map fun r ↦ (parsedSlot hw r).record) := by
  induction records generalizing previous ok with
  | nil => simp [rows, PaddedCheck]
  | cons current rest ih =>
    rw [rows, ih, Bool.and_eq_true, checked_foldRecord hw, readOK_spec, List.map_cons]
    cases h : (parsedSlot hw current).record <;> simp [PaddedCheck, and_assoc]

/-- The tape decision is the parsed-slot scan conjoined with a zero-bit
test on each missing endpoint. The raw records may use any tag or payload. -/
theorem decision_scan (hw : 2 ≤ w) (hasPrev hasNext : Bool) (previous sent : RawSlot w)
    (block : Fin B → RawSlot w) :
    decision hasPrev hasNext previous sent (List.ofFn block) =
      ((hasPrev || (recordBytes previous).all (!·)) &&
        (scan (parsedSlot hw previous).record (if hasNext then some (parsedSlot hw sent).record else none)
          (fun i ↦ (parsedSlot hw (block i)).record)).1 &&
        (hasNext || (recordBytes sent).all (!·))) := by
  cases B with
  | zero =>
    cases hasNext with
    | false =>
      change (_ && _) = (_ && true && _)
      simp [rows]
    | true =>
      change (_ && equalChecked (foldRecord previous sent)) =
        (_ && (true && (equalSlot (parsedSlot hw sent).record (parsedSlot hw previous).record).1) && true)
      apply Bool.eq_iff_iff.mpr
      simp [rows, equalChecked_foldRecord hw, equalSlot_spec]
      grind only
  | succ b =>
    have hB : 0 < b + 1 := Nat.succ_pos b
    have hlast : (List.ofFn block).getLast? = some (block ⟨(b + 1) - 1, by omega⟩) := by
      rw [List.getLast?_eq_some_getLast (mt List.ofFn_eq_nil_iff.mp (Nat.ne_of_gt hB)),
        List.getLast_ofFn]
    apply Bool.eq_iff_iff.mpr
    simp only [decision, Bool.and_eq_true, rows_check hw, rows_last, hlast, Option.getD_some,
      List.map_ofFn, Function.comp_def, scan_ok_iff hB]
    cases hasNext <;> simp [equalChecked_foldRecord hw, equalSlot_spec, lastSlot, and_assoc]
    grind only

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortScanMessages
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMLayout RAMSerialization RAMMemory RAMSort

variable {d e w : ℕ}

private theorem rawSlice (b : SendArrays d (2^e) w) (v : Fin (2^d)) (s : Stage ((2+e)+d))
    (hs : 2+e ≤ s.stride) (dir : Fin 2) (i : Fin (2^(2+e))) :
    (fun bit : Fin (5*w) ↦ sortIncident b v
      ((fieldStart (2+e) w s.phase s.stride dir i.val).eval + bit.val)) =
      recordSlice (2^e) w
        (b.2 (physicalLayer s hs) (if dir = 0 then v else (physicalLayer s hs).partner v))
        (recordPosition e i) := by
  funext bit
  rw [fieldStart_physical (record_width e) s hs dir i bit, sortIncident_offset]
  have hv : dir.val = 0 ∨ dir.val = 1 := by have := dir.isLt; omega
  rcases hv with he | he
  · obtain rfl : dir = 0 := Fin.ext he
    simp only [ite_true]
    exact incident_send b (.inr (physicalLayer s hs, v, _))
  · obtain rfl : dir = 1 := Fin.ext he
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact incident_receive_sort ..

private theorem readSlot_of_canonical (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (b : SendArrays d (2^e) w) (v : Fin (2^d)) (s : Stage ((2+e)+d)) (hs : 2+e ≤ s.stride)
    (dir : Fin 2) (i : Fin (2^(2+e))) (hcan : SortCanonical hw hc b v) :
    (readSlot hw (sortIncident b v) s dir i).1 =
      some ((unpackMessages (parseMessages hw hc b)).memory.sortSends (physicalLayer s hs)
        (if dir = 0 then v else (physicalLayer s hs).partner v) i) := by
  let l := physicalLayer s hs
  let u := if dir = 0 then v else l.partner v
  let records := (parseMessages hw hc b).2 l u
  have hbits : b.2 l u = (blockFormat (2^e) hw).encode records := by
    dsimp only [records, u]
    split
    · exact (hcan l).1
    · exact (hcan l).2
  have hslice : recordSlice (2^e) w (b.2 l u) (recordPosition e i) =
      (recordFormat hw).encode (records (recordPosition e i)) :=
    (congrArg (fun y ↦ recordSlice (2^e) w y (recordPosition e i)) hbits).trans (blockEncode_slice ..)
  simp only [readSlot, rawSlice b v s hs dir i, decodeSlot_eq]
  rw [show (recordFormat hw).decode (recordSlice (2^e) w (b.2 l u) (recordPosition e i)) =
    some (records (recordPosition e i)) from ((recordFormat hw).decode_iff ..).mpr hslice]
  rfl

private theorem loadsOfStages {h : ℕ} (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Fin (2^d))
    (f : ∀ s : Stage (h+d), Sends h d s (OrderedSlot (Word w)))
    (hf : ∀ s, Loads hw raw s (f s) v) (ss : List (Stage (h+d))) (hn : ss.Nodup) :
    LoadsStages hw raw v ss ((fieldsOfStages ss hn) (fun s _ ↦ f s)) := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact ⟨hf s, ih hn.of_cons⟩

private theorem loadsMessages (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (hcan : SortCanonical hw hc b v) :
    LoadsStages hw (sortIncident b v) v (layers e d)
      (physicalFieldsEquiv.{0,0} (2+e) d _ (unpackMessages (parseMessages hw hc b)).memory.sortSends) := by
  apply loadsOfStages hw _ v
    (fun s hs ↦ (unpackMessages (parseMessages hw hc b)).memory.sortSends (physicalLayer s hs))
  intro s hs i
  constructor
  · simpa using readSlot_of_canonical hw hc b v s hs 0 i hcan
  · rw [sourceSite_eq_physical]
    simpa [physicalLayer] using readSlot_of_canonical hw hc b v s hs 1 i hcan
  exact phases_nodup le_rfl

private theorem canonicalOfScan (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (input : Wires (2+e) (OrderedSlot (Word w)))
    (hp : (scanStages hw (sortIncident b v) v (layers e d) input).ok = true) :
    SortCanonical hw hc b v := by
  intro l
  let s := (crossStageEquiv (2+e) d) l
  have hl : physicalLayer s.val s.property = l := (crossStageEquiv (2+e) d).symm_apply_apply l
  have hall (dir : Fin 2) :
      ∀ k, ∃ r, recordSlice (2^e) w (b.2 l (if dir = 0 then v else l.partner v)) k =
        (recordFormat hw).encode r := by
    intro k
    obtain ⟨i, rfl⟩ := (recordPosition e).surjective k
    obtain ⟨r, hr⟩ := scanStages_canonical hw (sortIncident b v) v _ input hp s.val (mem_fullPhases _)
      s.property dir i
    rw [rawSlice b v s.val s.property dir i, hl] at hr
    exact ⟨r, hr⟩
  constructor
  · exact (blockCanonical_iff (2^e) hw _).mpr (by simpa using hall 0)
  · exact (blockCanonical_iff (2^e) hw _).mpr (by simpa using hall 1)

/-- Exact acceptance criterion for the costed local sorting scan on an
arbitrary raw assignment. -/
theorem sortScan_messages (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (input : Wires (2+e) (OrderedSlot (Word w))) :
    (scanStages hw (sortIncident b v) v (layers e d) input).ok = true ↔
      SortCanonical hw hc b v ∧ checks v (layers e d)
        (physicalFieldsEquiv.{0,0} (2+e) d _ (unpackMessages (parseMessages hw hc b)).memory.sortSends)
        input := by
  constructor
  · intro hp
    have hcan := canonicalOfScan hw hc b v input hp
    exact ⟨hcan, ((scanStages_spec hw _ _ _ _ _ (loadsMessages hw hc b v hcan)).2).mp hp⟩
  · rintro ⟨hcan, hp⟩
    exact ((scanStages_spec hw _ _ _ _ _ (loadsMessages hw hc b v hcan)).2).mpr hp

/-- With canonically parsed sorting fields, the record array handed to the
predecessor check is the exact `outputAt` array of the typed validator. -/
theorem sortScan_output (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (input : Wires (2+e) (OrderedSlot (Word w))) (hcan : SortCanonical hw hc b v) :
    (fun i ↦ ((scanStages hw (sortIncident b v) v (layers e d) input).block i).record) =
      outputAt (unpackMessages (parseMessages hw hc b)).memory v input :=
  congrArg (fun f : Wires (2+e) (OrderedSlot (Word w)) ↦ fun i ↦ (f i).record)
    ((scanStages_spec hw _ _ _ _ _ (loadsMessages hw hc b v hcan)).1)

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStacks
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K Q : Type*} [DecidableEq K]

theorem StackRuns.paths {code : StackCode K Q} {n q s t u}
    (h : StackRuns code n q s t u) (fuel : ℕ) :
    stackPaths code (fuel + n) q s = stackPaths code fuel t u := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [stackPaths]

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStackLift
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q R : Type*}

theorem installStacks_eq {ports : K → L} (hp : Function.Injective ports) (base : Stacks L)
    (small : Stacks K) (he : ∀ k, base (ports k) = small k) :
    installStacks ports base small = base := by
  funext l
  by_cases hm : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := hm
    rw [installStacks_at hp, he]
  · exact installStacks_outside _ _ (not_exists.mp hm)

variable [DecidableEq K] [DecidableEq L]

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStacks
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

namespace Routine

variable {K Q R M : Type*}

variable [DecidableEq K]

/-- A fixed closed machine realizes the continuation semantics for either return outcome. -/
theorem stackPaths_close (r : Routine K Q) (b : Bool) (t : ℕ) (q : Option Q) (s : Stacks K) :
    stackPaths (r.close b) t q s = r.countFrom (fun n _ => if n = 0 then 0 else b.toNat) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> rfl
  | succ t ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [stackPaths, close, countFrom]
      cases r.code q <;> simp only [ih]

/-- An installed control counts precisely the same paths as its original routine,
then resumes with the residual budget. -/
theorem countFrom_install (outer : Routine K R) (inner : Routine K Q)
    (label : Q → R) (resume : Option R)
    (h : ∀ q, outer.code (label q) = inner.install label resume q)
    (continuation : ℕ → Stacks K → ℕ) (t : ℕ) (q : Option Q) (s : Stacks K) :
    outer.countFrom continuation t (q.elim resume (some ∘ label)) s =
      inner.countFrom (fun n st => outer.countFrom continuation n resume st) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> rfl
  | succ t ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Option.elim_some, Function.comp_apply, countFrom, h, install]
      cases inner.code q <;> simp only [StackOp.rename, Function.comp_apply, id_eq, ih]

/-- Sequencing spends no instruction on transferring control from one routine to the next. -/
theorem count_followedBy (a : Routine K Q) (b : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (a.followedBy b).count c t s = a.count (b.count c) t s := by
  have second (n : ℕ) (st : Stacks K) :
      (a.followedBy b).countFrom c n (some (.inr b.entry)) st = b.count c n st := by
    simpa only [Option.elim_some, Function.comp_apply, countFrom_none] using
      countFrom_install (a.followedBy b) b Sum.inr none (fun _ => rfl) c n (some b.entry) st
  change (a.followedBy b).countFrom c t (some (.inl a.entry)) s =
    a.countFrom (fun n st => b.count c n st) t (some a.entry) s
  simpa only [Option.elim_some, Function.comp_apply, second] using
    countFrom_install (a.followedBy b) a Sum.inl (some (.inr b.entry)) (fun _ => rfl)
      c t (some a.entry) s

private theorem installed_normal (outer : Routine K R) (inner : Routine K Q)
    (label : Q → R) (h : ∀ q, outer.code (label q) = inner.install label none q)
    (c : ℕ → Stacks K → ℕ) (n : ℕ) (s : Stacks K) :
    outer.countFrom c n (some (label inner.entry)) s = inner.count c n s := by
  simpa only [Option.elim_some, Function.comp_apply, countFrom_none] using
    countFrom_install outer inner label none h c n (some inner.entry) s

/-- A case instruction consumes exactly one machine step and removes the head when present. -/
theorem count_popCase (k : K) (missing : Routine K M) (low : Routine K Q) (high : Routine K R)
    (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    (popCase k missing low high).count c (t + 1) s =
      let st := Function.update s k (s k).tail
      match (s k).head? with
      | none => missing.count c t st
      | some false => low.count c t st
      | some true => high.count c t st := by
  let outer := popCase k missing low high
  unfold count
  rw [countFrom]
  cases hb : (s k).head? with
  | none =>
    simpa only [outer, popCase, hb, Function.comp_apply, count] using installed_normal outer missing (Sum.inr ∘ Sum.inl)
      (fun _ => rfl) c t (Function.update s k (s k).tail)
  | some b =>
    cases b
    · simpa only [outer, popCase, hb, Function.comp_apply, count] using installed_normal outer low (Sum.inr ∘ Sum.inr ∘ Sum.inl)
        (fun _ => rfl) c t (Function.update s k (s k).tail)
    · simpa only [outer, popCase, hb, Function.comp_apply, count] using installed_normal outer high (Sum.inr ∘ Sum.inr ∘ Sum.inr)
        (fun _ => rfl) c t (Function.update s k (s k).tail)

end Routine
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackClock
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K Q : Type*} [DecidableEq K] {code : StackCode K Q}

/-- The normal stop budget of a deterministic prefix is added to the budget at its exit. -/
theorem StackRuns.stopsWithin_iff {n q s u v} (h : StackRuns code n q s u v) (fuel : ℕ) :
    StopsWithin code (fuel+n) q s ↔ StopsWithin code fuel u v := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [StopsWithin]

theorem StopsWithin.mono {n m : ℕ} (hnm : n ≤ m) {q : Q} {s : Stacks K}
    (h : StopsWithin code n q s) : StopsWithin code m q s := by
  induction n generalizing m q s with
  | zero => exact h.elim
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    cases he : code q <;> simp only [StopsWithin, he] at h ⊢
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact ih (by omega) h
    · exact ⟨ih (by omega) h.1, ih (by omega) h.2⟩

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackCount
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q : Type*} [DecidableEq K]

private theorem countFrom_runs (r : Routine K Q) {q q' : Option Q} {s out : Stacks K} {n : ℕ}
    (h : StackRuns r.standalone n q s q' out) (c : ℕ → Stacks K → ℕ) (fuel : ℕ) :
    r.countFrom c (fuel+n) q s = r.countFrom c fuel q' out := by
  induction h with
  | nil => rfl
  | @cons q₀ _ _ _ _ _ _ hs _ ih =>
    cases q₀ with
    | none => cases hs <;> simp [standalone, close] at *
    | some q =>
      cases hs with
      | push h =>
        simp only [standalone, close] at h
        simp only [countFrom, h]
        exact ih
      | pop h =>
        simp only [standalone, close] at h
        simp only [countFrom, h]
        exact ih
      | goto h =>
        simp only [standalone, close] at h
        simp only [countFrom, h]
        exact ih

/-- A deterministic run to a normal return invokes the continuation once,
with exactly the run length deducted from the available budget. -/
theorem Runs.count_eq {r : Routine K Q} {n : ℕ} {s out : Stacks K} (h : r.Runs n s out)
    (c : ℕ → Stacks K → ℕ) (fuel : ℕ) : r.count c (fuel + n) s = c fuel out :=
  (countFrom_runs r h c fuel).trans (countFrom_none ..)

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundaryField
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary.Field

variable {F : Type*} (step : F → Bool → Bool → F)

private theorem update_width (w v l r s u : List Bool) :
    Function.update (store w v l r s) .width u = store u v l r s := by
  funext p; cases p <;> rfl

private theorem update_back (w v l r s u : List Bool) :
    Function.update (store w v l r s) .widthBack u = store w u l r s := by
  funext p; cases p <;> rfl

private theorem update_left (w v l r s u : List Bool) :
    Function.update (store w v l r s) .left u = store w v u r s := by
  funext p; cases p <;> rfl

private theorem update_right (w v l r s u : List Bool) :
    Function.update (store w v l r s) .right u = store w v l u s := by
  funext p; cases p <;> rfl

private theorem update_saved (w v l r s u : List Bool) :
    Function.update (store w v l r s) .saved u = store w v l r u := by
  funext p; cases p <;> rfl

private theorem readPair (f : F) (a b : Bool) (w v l r s : List Bool) :
    StackRuns (code step) 5 (.tick f) (store (true :: w) v (a :: l) (b :: r) s)
      (.tick (step f a b)) (store w (true :: v) l r (b :: s)) := by
  refine .cons (.pop rfl) ?_
  simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_width]
  refine .cons (.pop rfl) ?_
  simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_left]
  refine .cons (.pop rfl) ?_
  simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_right]
  refine .cons (.push rfl) ?_
  simp only [store, update_saved]
  refine .cons (.push rfl) ?_
  simp only [store, update_back]
  exact .nil ..

private theorem collect (f : F) (xs ys l r s : List Bool) (n : ℕ)
    (h : xs.length = ys.length) :
    StackRuns (code step) (5 * xs.length + 1) (.tick f)
      (store (List.replicate xs.length true) (List.replicate n true) (xs ++ l) (ys ++ r) s)
      (.rewindWidth (fold step f xs ys))
      (store [] (List.replicate (xs.length + n) true) l r (ys.reverse ++ s)) := by
  induction xs generalizing f ys n s with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp h.symm
    subst ys
    simp only [List.length_nil, List.replicate_zero, List.nil_append, Nat.zero_add, Nat.mul_zero,
      List.reverse_nil, fold]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, List.tail_nil, Option.elim_none, update_width]
    exact .nil ..
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have h₁ := readPair step f a b (List.replicate xs.length true) (List.replicate n true)
        (xs ++ l) (ys ++ r) s
      have h₂ := ih (step f a b) ys (b :: s) (n+1) (Nat.succ.inj h)
      rw [List.replicate_succ (n := n)] at h₂
      simpa [List.replicate_succ, fold, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
        List.reverse_cons, List.append_assoc] using h₁.trans h₂

private theorem rewind (f : F) (n : ℕ) (w l r s : List Bool) :
    StackRuns (code step) (2 * n + 1) (.rewindWidth f) (store w (List.replicate n true) l r s)
      (.done f) (store (List.replicate n true ++ w) [] l r s) := by
  induction n generalizing w with
  | zero =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.replicate_zero, List.head?_nil, List.tail_nil, Option.elim_none, update_back,
      List.nil_append]
    exact .nil ..
  | succ n ih =>
    have hh : 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 := by omega
    rw [hh, List.replicate_succ]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_back]
    refine .cons (.push rfl) ?_
    simp only [store, update_width]
    have hr := ih (true :: w)
    rw [← List.singleton_append (x := true), ← List.append_assoc, ← List.replicate_succ'] at hr
    exact hr

/-- A field of width `xs.length` takes five instructions per pair and two per
restored mark. The two additional pops detect the ends of the width stacks. -/
theorem runs (f : F) (xs ys leftTail rightTail saved : List Bool) (h : xs.length = ys.length) :
    StackRuns (code step) (7 * xs.length + 2) (.tick f)
      (store (List.replicate xs.length true) [] (xs ++ leftTail) (ys ++ rightTail) saved)
      (.done (fold step f xs ys))
      (store (List.replicate xs.length true) [] leftTail rightTail (ys.reverse ++ saved)) := by
  have h₁ := collect step f xs ys leftTail rightTail saved 0 h
  have h₂ := rewind step (fold step f xs ys) xs.length [] leftTail rightTail (ys.reverse ++ saved)
  simp only [List.replicate_zero, Nat.add_zero] at h₁
  simp only [List.append_nil] at h₂
  exact (show 5 * xs.length + 1 + (2 * xs.length + 1) = 7 * xs.length + 2 by omega) ▸ h₁.trans h₂

end RAMTape.Boundary.Field

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeCeilLog
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.CeilLog

private theorem update_store (x t o v : List Bool) (k : Port) :
    Function.update (store x t o) k v = match k with
      | .src => store v t o
      | .tmp => store x v o
      | .out => store x t v := by
  funext i
  cases k <;> cases i <;> simp [store]

private theorem pairs_run (B n : ℕ) (t o : List Bool) :
    StackRuns (code B) (n + (n+1)/2 + 1) .pair (store (ones n) t o)
      (.emit (Fin.last B)) (store [] (ones ((n+1)/2) ++ t) o) := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | one => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | more n ih _ =>
    have hhalf : (n+2+1)/2 = (n+1)/2 + 1 := by omega
    rw [hhalf, show n+2+((n+1)/2+1)+1 = (n+(n+1)/2+1)+1+1+1 by omega]
    change StackRuns _ _ _ (store (true :: true :: ones n) t o) _ _
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    simpa only [ones, List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (true :: t)

private theorem emit_run (B : ℕ) (k : ℕ) (hk : k ≤ B) (t o : List Bool) :
    StackRuns (code B) (k+1) (.emit ⟨k, by omega⟩) (store [] t o)
      .transfer (store [] t (ones k ++ o)) := by
  induction k generalizing o with
  | zero => exact .cons (.goto (by simp [code])) (.nil ..)
  | succ k ih =>
    have h : code B (.emit ⟨k+1, by omega⟩) = .push .out true (.emit ⟨k, by omega⟩) := by
      simp [code]
    refine .cons (.push h) ?_
    simpa only [ones, store, update_store, List.replicate_succ', List.append_assoc, List.singleton_append]
      using ih (by omega) (true :: o)

private theorem transfer_run (B k : ℕ) (x o : List Bool) :
    StackRuns (code B) (2*k+1) .transfer (store x (ones k) o) .scan (store (ones k ++ x) [] o) := by
  induction k generalizing x with
  | zero => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | succ k ih =>
    simp only [Nat.mul_succ]
    change StackRuns _ _ _ (store x (true :: ones k) o) _ _
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    simpa only [ones, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: x)

private theorem round_run (B n : ℕ) (o : List Bool) :
    let m := (n+2+1)/2
    StackRuns (code B) (n+2 + 3*m + B + 3) .scan (store (ones (n+2)) [] o)
      .scan (store (ones m) [] (ones B ++ o)) := by
  let m := (n+2+1)/2
  have hp := pairs_run B n [true] o
  have hstack : ones ((n+1)/2) ++ [true] = ones m := by
    rw [show m = (n+1)/2+1 by dsimp [m]; omega]
    exact List.replicate_succ'.symm
  rw [hstack] at hp
  have he := emit_run B B le_rfl (ones m) o
  have ht := transfer_run B m [] (ones B ++ o)
  rw [List.append_nil] at ht
  have h := (hp.trans he).trans ht
  change StackRuns _ (n+2+3*m+B+3) _ (store (true :: true :: ones n) [] o) _ _
  rw [show n+2+3*m+B+3 = ((n+(n+1)/2+1 + (B+1)) + (2*m+1))+1+1+1 by dsimp [m]; omega]
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
  exact h

/-- The output stack receives exactly the site's address width
`B * Nat.clog 2 n` in unary. The source and temporary stacks finish empty.
The exact instruction count is `cost B n`, bounded by `cost_le`. -/
theorem runs (B n : ℕ) (out : List Bool) :
    StackRuns (code B) (cost B n) .scan (store (List.replicate n true) [] out)
      .done (store [] [] (List.replicate (B * Nat.clog 2 n) true ++ out)) := by
  induction n using Nat.strong_induction_on generalizing out with
  | h n ih =>
    match n with
    | 0 =>
      simp only [cost_zero, Nat.clog_zero_right, Nat.mul_zero, List.replicate_zero, List.nil_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      exact .nil ..
    | 1 =>
      simp only [cost_one, Nat.clog_one_right, Nat.mul_zero, List.replicate_zero, List.nil_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      exact .nil ..
    | n + 2 =>
      let m := (n+2+1)/2
      have h := (round_run B n out).trans (ih m (by dsimp [m]; omega) (ones B ++ out))
      rw [cost_step B (by omega : 2 ≤ n+2), clog_step (by omega : 2 ≤ n+2), Nat.mul_succ,
        List.replicate_add (B * Nat.clog 2 m) B, List.append_assoc]
      exact h

end RAMTape.CeilLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISAPorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

attribute [instance] FiniteRoutine.finiteState

namespace FiniteRoutine

variable {K L Q : Type}

theorem runs_ofStackCode [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) (base : Stacks L)
    {t : ℕ} {s u : Stacks K} (h : StackRuns src t entry s exit u) :
    (ofStackCode src ports entry normal).Runs t (installStacks ports base s) (installStacks ports base u) := by
  let labels (q : Q) : Option Q := if normal q then none else some q
  let target := (ofStackCode src ports entry normal).body.standalone
  have hc (q : Q) (hn : (src q).returns = false) : target (labels q) = (src q).rename ports labels := by
    have hq : normal q = false := by
      cases h : normal q with
      | false => rfl
      | true => exact Bool.noConfusion ((hs q h).symm.trans hn)
    simp [target, labels, ofStackCode, ofRoutine, Routine.standalone, Routine.close, hq]
  have lifted := h.lift ports hp labels base hc
  simp only [labels, he, hx, Bool.false_eq_true, ite_false, ite_true] at lifted
  exact lifted

end FiniteRoutine

namespace ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

end ISA
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRoutinePorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q : Type}

theorem FiniteRoutine.runs_ofStackCode_framed [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : StackRuns src t entry small exit out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (ofStackCode src ports entry normal).Runs t s u := by
  have hrun := runs_ofStackCode hp he hx hs s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackLoop
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine.Runs

variable {K Q R : Type*} [DecidableEq K]
variable (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R)
variable {s mid out : Stacks K} {tail : List Bool} {n m : ℕ}

/-- The final nonempty iteration costs one pop plus the body. -/
theorem popLoop_stop {b : Bool} (hstack : s k = b :: tail) (hrep : repeatOn b = false)
    (hbody : if b then high.Runs n (Function.update s k tail) out
      else low.Runs n (Function.update s k tail) out) :
    (popLoop k repeatOn low high).Runs (1 + n) s out := by
  simpa only [hrep, Bool.false_eq_true, ite_false, Nat.add_comm n 1] using
    popLoop_body k repeatOn low high hstack hbody

theorem popLoop_false_stop (hstack : s k = false :: tail) (hrep : repeatOn false = false)
    (hbody : low.Runs n (Function.update s k tail) out) :
    (popLoop k repeatOn low high).Runs (1 + n) s out :=
  popLoop_stop k repeatOn low high hstack hrep hbody

end RAMTape.Routine.Runs

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open Routine

private theorem frame_eq (s : Stacks InputPort) (f : Field) :
    frame s f (s .input) (s f.counter) (s .tmp) (s f.output) = s := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_in (s : Stacks InputPort) (f : Field) (x c t o x' : List Bool) :
    Function.update (frame s f x c t o) .input x' = frame s f x' c t o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_count (s : Stacks InputPort) (f : Field) (x c t o c' : List Bool) :
    Function.update (frame s f x c t o) f.counter c' = frame s f x c' t o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_tmp (s : Stacks InputPort) (f : Field) (x c t o t' : List Bool) :
    Function.update (frame s f x c t o) .tmp t' = frame s f x c t' o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_out (s : Stacks InputPort) (f : Field) (x c t o o' : List Bool) :
    Function.update (frame s f x c t o) f.output o' = frame s f x c t o' := by
  funext j
  cases j <;> cases f <;> rfl

private theorem at_count (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o f.counter = c := by cases f <;> rfl

private theorem at_tmp (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o .tmp = t := by cases f <;> rfl

private theorem at_out (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o f.output = o := by cases f <;> rfl

private theorem copyBit_runs (s : Stacks InputPort) (f : Field) (b : Bool) (x c t o : List Bool) :
    copyBit.Runs 2 (frame s f (b::x) c t o) (frame s f x c (b::t) o) := by
  have put := runs_push InputPort.tmp b (frame s f x c t o)
  rw [at_tmp, write_tmp] at put
  have hi : frame s f (b::x) c t o .input = b :: x := rfl
  cases b with
  | false => exact runs_popCase_false InputPort.input _ _ _ hi (by rw [write_in]; exact put)
  | true => exact runs_popCase_true InputPort.input _ _ _ hi (by rw [write_in]; exact put)

private theorem collect_runs (s : Stacks InputPort) (f : Field) (xs suffix t o : List Bool) :
    (collect f).Runs (3*xs.length+1) (frame s f (xs++suffix) (List.replicate xs.length true) t o)
      (frame s f suffix [] (xs.reverse ++ t) o) := by
  induction xs generalizing t with
  | nil =>
    exact Runs.popLoop_empty f.counter (fun _ => true) (Routine.halt false) copyBit (at_count s f suffix [] t o)
  | cons b bs ih =>
    let c := List.replicate bs.length true
    let x := bs ++ suffix
    have h := Runs.popLoop_true_continue (mid := frame s f x c (b::t) o) (n := 2) f.counter (fun _ => true) (Routine.halt false) copyBit
      (at_count s f (b::x) (true::c) t o) rfl
      (by rw [write_count]; exact copyBit_runs s f b x c t o) (ih (b::t))
    simpa [collect, c, x, List.replicate_succ, List.reverse_cons, List.append_assoc,
      Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem restore_runs (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    (restore f).Runs (2*t.length+1) (frame s f x c t o) (frame s f x c [] (t.reverse++o)) := by
  induction t generalizing o with
  | nil => exact Runs.popLoop_empty .tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true) (at_tmp s f x c [] o)
  | cons b bs ih =>
    have put : (Routine.push f.output b).Runs 1 (frame s f x c bs o) (frame s f x c bs (b::o)) := by
      rw [← write_out s f x c bs o (b::o)]
      have hs : StackStep (Routine.push f.output b).standalone (some ()) (frame s f x c bs o)
          none (Function.update (frame s f x c bs o) f.output (b :: frame s f x c bs o f.output)) :=
        .push rfl
      rw [at_out] at hs
      exact .cons hs (.nil ..)
    have h := Runs.popLoop_continue (mid := frame s f x c bs (b::o)) (n := 1) InputPort.tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true)
      (at_tmp s f x c (b::bs) o) rfl (by rw [write_tmp]; cases b <;> exact put) (ih (b::o))
    simpa [restore, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

/-- One counter mark and one input bit are consumed in three stack steps,
then two steps restore each bit to its original order. -/
theorem readField_runs (s : Stacks InputPort) (f : Field) (data suffix : List Bool)
    (hin : s .input = data ++ suffix) (hc : s f.counter = List.replicate data.length true)
    (ht : s .tmp = []) :
    (readField f).Runs (5*data.length+2) s (fieldResult s f data suffix) := by
  have h₁ := collect_runs s f data suffix [] (s f.output)
  simp only [List.append_nil] at h₁
  have h₂ := restore_runs s f suffix [] data.reverse (s f.output)
  simp only [List.length_reverse, List.reverse_reverse] at h₂
  have hs := frame_eq s f
  rw [hin, hc, ht] at hs
  have he : frame s f suffix [] [] (data ++ s f.output) = fieldResult s f data suffix := by
    funext i
    cases f <;> cases i <;> first | rfl | exact ht.symm
  rw [hs] at h₁
  rw [he] at h₂
  exact (show 3*data.length+1+(2*data.length+1) = 5*data.length+2 by omega) ▸ h₁.followedBy h₂

end RAMTape.InputReader

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackTotal
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R : Type*} [DecidableEq K]

theorem stopsWithin_close_iff (r : Routine K Q) (outcome : Bool) (t : ℕ) (q : Option Q)
    (s : Stacks K) :
    StopsWithin (r.close outcome) t q s ↔ r.AllStopsFrom (fun n _ => 0 < n) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> simp [StopsWithin, AllStopsFrom]
  | succ t ih =>
    cases q with
    | none => simp [StopsWithin, AllStopsFrom, close]
    | some q =>
      simp only [StopsWithin, close, AllStopsFrom]
      cases r.code q <;> simp only [ih]

theorem allStopsFrom_install (outer : Routine K R) (inner : Routine K Q)
    (label : Q → R) (resume : Option R) (h : ∀ q, outer.code (label q) = inner.install label resume q)
    (c : ℕ → Stacks K → Prop) (t : ℕ) (q : Option Q) (s : Stacks K) :
    outer.AllStopsFrom c t (q.elim resume (some ∘ label)) s ↔
      inner.AllStopsFrom (fun n st => outer.AllStopsFrom c n resume st) t q s := by
  induction t generalizing q s with
  | zero => cases q <;> rfl
  | succ t ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Option.elim_some, Function.comp_apply, AllStopsFrom, h, install]
      cases inner.code q <;> simp only [StackOp.rename, id_eq, Function.comp_apply, ih]

theorem allStops_followedBy (a : Routine K Q) (b : Routine K R) (c : ℕ → Stacks K → Prop)
    (t : ℕ) (s : Stacks K) :
    (a.followedBy b).AllStops c t s ↔ a.AllStops (b.AllStops c) t s := by
  have second (n : ℕ) (st : Stacks K) :
      (a.followedBy b).AllStopsFrom c n (some (.inr b.entry)) st ↔ b.AllStops c n st := by
    simpa only [Option.elim_some, Function.comp_apply, allStopsFrom_none] using
      allStopsFrom_install (a.followedBy b) b Sum.inr none (fun _ => rfl) c n (some b.entry) st
  change (a.followedBy b).AllStopsFrom c t (some (.inl a.entry)) s ↔
    a.AllStopsFrom (fun n st => b.AllStops c n st) t (some a.entry) s
  simpa only [Option.elim_some, Function.comp_apply, second] using
    allStopsFrom_install (a.followedBy b) a Sum.inl (some (.inr b.entry)) (fun _ => rfl)
      c t (some a.entry) s

/-- A deterministic successful run spends exactly its stated cost and hands every
remaining clock tick to the continuation. -/
theorem Runs.allStops_iff {r : Routine K Q} {n : ℕ} {s out : Stacks K} (h : r.Runs n s out)
    (cont : ℕ → Stacks K → Prop) (fuel : ℕ) :
    r.AllStops cont (fuel+n) s ↔ cont fuel out := by
  have aux {a : ℕ} {q q' : Option Q} {u v : Stacks K}
      (run : StackRuns r.standalone a q u q' v) :
      r.AllStopsFrom cont (fuel+a) q u ↔ r.AllStopsFrom cont fuel q' v := by
    induction run with
    | nil => rfl
    | @cons q u _ _ _ _ a hs _ ih =>
      cases q with
      | none => cases hs <;> contradiction
      | some q =>
        cases hs with
        | push he | pop he | goto he =>
          change r.code q = _ at he
          rw [show fuel + (a+1) = (fuel+a)+1 by omega, AllStopsFrom, he]
          exact ih
  simpa only [allStopsFrom_none] using aux h

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorEnds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorEnds

open TapeWord BurstRAM

variable {K : Type*}

theorem any_zero (xs : List Bool) : xs.any (!·) = decide (value xs + 1 < 2 ^ xs.length) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb := value_lt xs
    rw [List.any_cons, ih]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [value, pow_succ] <;> omega

theorem any_one (xs : List Bool) : xs.any id = decide (0 < value xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.any_cons, ih]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [value]

variable [DecidableEq K] (src tmp : K)

private theorem bank_src (s : Stacks K) (x t : List Bool) : bank src tmp s x t src = x := by
  simp [bank]

private theorem bank_tmp (h : src ≠ tmp) (s : Stacks K) (x t : List Bool) :
    bank src tmp s x t tmp = t := by
  simp [bank, Function.update_of_ne (Ne.symm h)]

private theorem write_src (s : Stacks K) (x t v : List Bool) :
    Function.update (bank src tmp s x t) src v = bank src tmp s v t := by
  simp only [bank, Function.update_idem]

private theorem write_tmp (h : src ≠ tmp) (s : Stacks K) (x t v : List Bool) :
    Function.update (bank src tmp s x t) tmp v = bank src tmp s x v := by
  rw [bank, Function.update_comm h, Function.update_idem, bank]

private theorem read_run (h : src ≠ tmp) (s : Stacks K) (x t : List Bool) (o i : Bool) :
    StackRuns (code src tmp) (2 * x.length + 1) (.read o i) (bank src tmp s x t)
      (.restore (o || x.any (!·)) (i || x.any id)) (bank src tmp s [] (x.reverse ++ t)) := by
  induction x generalizing t o i with
  | nil =>
    simp only [List.any_nil, Bool.or_false, List.reverse_nil, List.nil_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank_src, bank_tmp _ _ h, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ h])
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.any_cons, id_eq, ← Bool.or_assoc]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank_src, bank_tmp _ _ h, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ h])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank_src, bank_tmp _ _ h, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ h])
    exact ih _ _ _

private theorem restore_run (h : src ≠ tmp) (s : Stacks K) (x t : List Bool) (o i : Bool) :
    StackRuns (code src tmp) (2 * t.length + 1) (.restore o i) (bank src tmp s x t)
      (.done o i) (bank src tmp s (t.reverse ++ x) []) := by
  induction t generalizing x with
  | nil =>
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank_src, bank_tmp _ _ h, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ h])
    exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank_src, bank_tmp _ _ h, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ h])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank_src, bank_tmp _ _ h, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ h])
    exact ih _

/-- The entire bank is restored, including the address. The empty address
returns two false flags, as required for the single-site chain. -/
theorem run (h : src ≠ tmp) (s : Stacks K) (ht : s tmp = []) :
    StackRuns (code src tmp) (4 * (s src).length + 2) (.read false false) s
      (.done (decide (value (s src) + 1 < 2 ^ (s src).length)) (decide (0 < value (s src)))) s := by
  let xs := s src
  have hf := read_run src tmp h s xs [] false false
  have hr := restore_run src tmp h s [] xs.reverse (xs.any (!·)) (xs.any id)
  have hs : bank src tmp s xs [] = s := by
    simp [bank, xs, ← ht]
  simp only [Bool.false_or, List.append_nil, List.length_reverse, List.reverse_reverse, hs] at hf hr
  have hc := hf.trans hr
  rw [any_zero, any_one] at hc
  convert hc using 1
  dsimp [xs]
  omega

theorem word_run {d : ℕ} (h : src ≠ tmp) (s : Stacks K) (v : Word d)
    (hv : s src = wordBits v) (ht : s tmp = []) :
    StackRuns (code src tmp) (4 * d + 2) (.read false false) s
      (.done (decide (v.val + 1 < 2 ^ d)) (decide (0 < v.val))) s := by
  simpa only [hv, length_wordBits, value_wordBits] using run src tmp h s ht

end RAMTape.SuccessorEnds

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorTags
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorTags

open TapeWord

/-- The enumeration maps all values of at least four to its final constructor. -/

theorem Tag.ofNat_large {n : ℕ} (h : 4 ≤ n) : Tag.ofNat n = .large := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

private theorem high_fold (xs : List Bool) (t : Tag) :
    finish (xs.foldl advance (.high t)) = if value xs = 0 then t else .large := by
  induction xs generalizing t with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [advance, ih, value]

/-- The width-independent scan classifies the full unsigned word. -/
theorem finish_fold (word : List Bool) :
    finish (word.foldl advance .first) = Tag.ofNat (value word) := by
  cases word with
  | nil => rfl
  | cons low rest =>
    cases rest with
    | nil => simp [advance, finish, value]
    | cons b xs =>
      simp only [List.foldl_cons, advance, high_fold, value]
      by_cases h : value xs = 0
      · simp [h]
      · rw [ite_eq_right h]
        exact (Tag.ofNat_large (by omega)).symm

end RAMTape.SuccessorTags

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundaryControl
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

theorem fieldPorts_injective (m : Mode) : Function.Injective (fieldPorts m) := by
  intro x y he
  cases m <;> cases x <;> cases y <;> simp_all [fieldPorts]

theorem update_store (b p s w r t n v : List Bool) (k : Port) :
    Function.update (store b p s w r t n) k v = match k with
      | .block => store v p s w r t n
      | .previous => store b v s w r t n
      | .sent => store b p v w r t n
      | .width => store b p s v r t n
      | .widthBack => store b p s w v t n
      | .saved => store b p s w r v n
      | .slots => store b p s w r t v := by
  funext i
  cases k <;> cases i <;> rfl

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeMapWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.WordCopy

variable {K : Type} (tmpPort outPort : K)
open Routine

variable [DecidableEq K] {src : K}

private theorem frame_eq (src : K) (s : Stacks K) :
    frame tmpPort outPort src s (s src) (s tmpPort) (s outPort) = s := by
  funext j
  simp only [frame]
  split_ifs <;> subst_vars <;> rfl

private theorem set_src (s : Stacks K) (x tmp buf x' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) src x' = frame tmpPort outPort src s x' tmp buf := by
  funext j
  by_cases h : j=src <;> simp [frame, h]

private theorem set_tmp (h : src ≠ tmpPort) (s : Stacks K) (x tmp buf tmp' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) tmpPort tmp' = frame tmpPort outPort src s x tmp' buf := by
  funext j
  by_cases h₁ : j=tmpPort <;> simp [frame, h₁, Ne.symm h]

private theorem set_buf (h : src ≠ outPort) (hd : tmpPort ≠ outPort) (s : Stacks K) (x tmp buf buf' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) outPort buf' = frame tmpPort outPort src s x tmp buf' := by
  funext j
  by_cases h₁ : j=outPort <;> simp [frame, h₁, Ne.symm h, Ne.symm hd]

private theorem saveBit_runs (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (x tmp buf : List Bool) (b : Bool) :
    (saveBit tmpPort outPort f b).Runs 2 (frame tmpPort outPort src s x tmp buf) (frame tmpPort outPort src s x (b::tmp) (f b::buf)) := by
  have hb := runs_push outPort (f b) (frame tmpPort outPort src s x tmp buf)
  have ht := runs_push tmpPort b (frame tmpPort outPort src s x tmp (f b::buf))
  simp only [set_buf _ _ h₂ h₃, set_tmp _ _ h₁, frame, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃,
    ↓reduceIte] at hb ht
  exact hb.followedBy ht

private theorem save_runs (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (x tmp buf : List Bool) :
    (save tmpPort outPort f src).Runs (3*x.length+1) (frame tmpPort outPort src s x tmp buf)
      (frame tmpPort outPort src s [] (x.reverse++tmp) ((x.map f).reverse++buf)) := by
  induction x generalizing tmp buf with
  | nil =>
    apply Runs.popLoop_empty
    simp [frame]
  | cons b xs ih =>
    have head : frame tmpPort outPort src s (b::xs) tmp buf src = b::xs := by simp [frame]
    have hbody := saveBit_runs tmpPort outPort f h₁ h₂ h₃ s xs tmp buf b
    have tail := ih (b::tmp) (f b::buf)
    have H := Runs.popLoop_continue src (fun _ => true) (saveBit tmpPort outPort f false) (saveBit tmpPort outPort f true) head rfl
      (by rw [set_src]; cases b <;> exact hbody) tail
    simpa [save, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using H

private theorem restore_runs (h₁ : src ≠ tmpPort) (s : Stacks K) (x tmp buf : List Bool) :
    (restore tmpPort src).Runs (2*tmp.length+1) (frame tmpPort outPort src s x tmp buf)
      (frame tmpPort outPort src s (tmp.reverse++x) [] buf) := by
  induction tmp generalizing x with
  | nil =>
    apply Runs.popLoop_empty
    simp [frame, Ne.symm h₁]
  | cons b tmp ih =>
    have head : frame tmpPort outPort src s x (b::tmp) buf tmpPort = b::tmp := by simp [frame, Ne.symm h₁]
    have hbody := runs_push src b (frame tmpPort outPort src s x tmp buf)
    rw [set_src] at hbody
    have H := Runs.popLoop_continue tmpPort (fun _ => true) (Routine.push src false)
      (Routine.push src true) head rfl (by
        rw [set_tmp _ _ h₁]
        cases b <;> simpa [frame] using hbody) (ih (b::x))
    simpa [restore, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using H

/-- Five primitive instructions per source bit and the two empty-stack tests. -/
theorem mapWord_run (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort) (s : Stacks K)
    (ht : s tmpPort = []) :
    (mapWord tmpPort outPort f src).Runs (5*(s src).length+2) s
      (Function.update s outPort (((s src).map f).reverse ++ s outPort)) := by
  let x := s src
  let b := s outPort
  have ha := save_runs tmpPort outPort f h₁ h₂ h₃ s x [] b
  have hr := restore_runs tmpPort outPort h₁ s [] x.reverse ((x.map f).reverse ++ b)
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at ha hr
  have H := ha.followedBy hr
  have hi := frame_eq tmpPort outPort src s
  rw [ht] at hi
  have ho := set_buf tmpPort outPort (src := src) h₂ h₃ s x [] b ((x.map f).reverse ++ b)
  rw [hi] at ho
  rw [hi, ← ho] at H
  rw [show 3*x.length+1+(2*x.length+1) = 5*x.length+2 by omega] at H
  exact H

/-- Prepare a zero word from the preserved width template, using one empty
scratch stack. Every input bit contributes one output zero. -/
theorem zero_template (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (hs : s tmpPort = []) (ho : s outPort = []) :
    (mapWord tmpPort outPort (fun _ => false) src).Runs (5*(s src).length+2) s
      (Function.update s outPort (List.replicate (s src).length false)) := by
  simpa [ho, List.map_const'] using mapWord_run tmpPort outPort (fun _ => false) h₁ h₂ h₃ s hs

end RAMTape.WordCopy

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecordWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

theorem appendWord_run {src : Port} (h₁ : src ≠ .temp) (h₂ : src ≠ .reverseBuffer)
    (s : Stacks Port) (ht : s .temp = []) :
    (appendWord src).Runs (5*(s src).length+2) s
      (Function.update s .reverseBuffer ((s src).reverse ++ s .reverseBuffer)) := by
  simpa [appendWord] using WordCopy.mapWord_run .temp .reverseBuffer id h₁ h₂ (by decide) s ht

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorFields

/-- The physical input tape is the row-major concatenation of fixed-width fields. -/
theorem raw_eq_flatten {α : Type*} {k w : ℕ} (b : Fin (k * w) → α) :
    List.ofFn b = (List.ofFn fun i : Fin k =>
      List.ofFn fun j : Fin w => b (finProdFinEquiv (i, j))).flatten := by
  simpa only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.mul_comm w, Nat.add_comm] using List.ofFn_mul b

/-- Decoding the word array preserves every bit, including for malformed successor messages. -/
theorem raw_eq_flatten_words {k w : ℕ} (b : Fin (k * w) → Bool) :
    List.ofFn b = (List.ofFn fun i : Fin k =>
      BurstRAM.wordBits ((RAMSerialization.arrayBits k w).symm b i)).flatten := by
  rw [raw_eq_flatten]
  congr 1
  apply congrArg List.ofFn
  funext i
  unfold BurstRAM.wordBits
  apply congrArg List.ofFn
  funext j
  simpa only [Equiv.apply_symm_apply] using
    RAMSerialization.arrayBits_at ((RAMSerialization.arrayBits k w).symm b) i j

open RAMLayout

/-- The incident stack exposes its send field, then its receive field, then
the unchanged sorting wires. This includes both zero-clamped boundary fields. -/
theorem incident_prefix {α : Type*} {d H w : ℕ} (inc : Fin (width d H w) → α) :
    List.ofFn inc =
      List.ofFn (fun j => inc (offset d H w (.inl (0, j)))) ++
      List.ofFn (fun j => inc (offset d H w (.inl (1, j)))) ++
      (List.ofFn inc).drop (16*w) := by
  let head := fun i : Fin (2*(8*w)) => inc (Fin.castAdd (layerCount d * (2*blockBits H w)) i)
  let tail := fun i : Fin (layerCount d * (2*blockBits H w)) => inc (Fin.natAdd (2*(8*w)) i)
  have hs : List.ofFn inc = List.ofFn head ++ List.ofFn tail := List.ofFn_add
  have hd : (List.ofFn inc).drop (16*w) = List.ofFn tail := by
    rw [hs, show 16*w = (List.ofFn head).length by simp [head]; omega, List.drop_left]
  rw [hd, hs, raw_eq_flatten head]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

end RAMTape.SuccessorFields

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecordClose
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open Routine

private theorem set_remaining (s : Stacks Port) (k k' : ℕ) (buf out : List Bool) :
    Function.update (cells s k buf out) .remaining (List.replicate k' true) = cells s k' buf out := by
  funext i; cases i <;> simp [cells]

private theorem set_buffer (s : Stacks Port) (k : ℕ) (buf out b : List Bool) :
    Function.update (cells s k buf out) .reverseBuffer b = cells s k b out := by
  funext i; cases i <;> simp [cells]

private theorem set_output (s : Stacks Port) (k : ℕ) (buf out o : List Bool) :
    Function.update (cells s k buf out) .output o = cells s k buf o := by
  funext i; cases i <;> simp [cells]

private theorem zeros_run (s : Stacks Port) {w : ℕ} (ht : s .temp = []) (hz : s .zeros = List.replicate w false)
    (t k : ℕ) (buf out : List Bool) :
    (zeros t).Runs (t*(5*w+2)+1) (cells s k buf out)
      (cells s k (List.replicate (t*w) false ++ buf) out) := by
  induction t generalizing buf with
  | zero => simpa [zeros, FiniteRoutine.ret, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] using runs_ret (cells s k buf out)
  | succ t ih =>
    have h := appendWord_run (src := .zeros) (by decide) (by decide) (cells s k buf out) ht
    change (appendWord .zeros).Runs (5*(s .zeros).length+2) _ (Function.update _ _ ((s .zeros).reverse ++ buf)) at h
    rw [hz, List.reverse_replicate, List.length_replicate, set_buffer] at h
    have H := h.followedBy (ih (List.replicate w false ++ buf))
    rw [show 5*w+2+(t*(5*w+2)+1) = (t+1)*(5*w+2)+1 by ring] at H
    simpa only [zeros, Nat.succ_mul, List.replicate_add, List.append_assoc] using H

private theorem pad_run (s : Stacks Port) {w : ℕ} (ht : s .temp = []) (hz : s .zeros = List.replicate w false)
    (k : ℕ) (buf out : List Bool) :
    pad.Runs (k*(25*w+12)+1) (cells s k buf out)
      (cells s 0 (List.replicate (k*(5*w)) false ++ buf) out) := by
  induction k generalizing buf with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append]
    exact Runs.popLoop_empty Port.remaining (fun _ => true) (halt false) (zeros 5).body (s := cells s 0 buf out) rfl
  | succ k ih =>
    have head : cells s (k+1) buf out .remaining = true :: List.replicate k true := List.replicate_succ
    have hb := zeros_run s ht hz 5 k buf out
    have H := Runs.popLoop_true_continue Port.remaining (fun _ => true) (halt false) (zeros 5).body head rfl
      (by rw [set_remaining]; exact hb) (ih (List.replicate (5*w) false ++ buf))
    rw [show 1+(5*(5*w+2)+1)+(k*(25*w+12)+1) = (k+1)*(25*w+12)+1 by ring] at H
    simpa only [pad, FiniteRoutine.ofRoutine, Nat.succ_mul, List.replicate_add, List.append_assoc] using H

private theorem reverse_run (s : Stacks Port) (k : ℕ) (buf out : List Bool) :
    reverse.Runs (2*buf.length+1) (cells s k buf out) (cells s k [] (buf.reverse++out)) := by
  induction buf generalizing out with
  | nil => exact Runs.popLoop_empty Port.reverseBuffer (fun _ => true) (push Port.output false) (push Port.output true) (s := cells s k [] out) rfl
  | cons b xs ih =>
    have head : cells s k (b::xs) out .reverseBuffer = b::xs := rfl
    have hb := runs_push Port.output b (cells s k xs out)
    change (push Port.output b).Runs 1 _ (Function.update _ .output (b::out)) at hb
    rw [set_output] at hb
    have H := Runs.popLoop_continue Port.reverseBuffer (fun _ => true) (push Port.output false) (push Port.output true)
      head rfl (by rw [set_buffer]; cases b <;> exact hb) (ih (b::out))
    rw [show 1+1+(2*xs.length+1) = 2*(xs.length+1)+1 by omega] at H
    simpa only [reverse, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.length_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append] using H

/-- Closing adds the exact prescribed suffix of zero bits. It clears the
slot counter and reverse buffer, and preserves the five field registers,
the zero template, and the empty scratch stack. -/
theorem close_run (s : Stacks Port) (w k : ℕ) (buf : List Bool) (ht : s .temp = [])
    (hz : s .zeros = List.replicate w false) (hk : s .remaining = List.replicate k true)
    (hb : s .reverseBuffer = buf.reverse) (ho : s .output = []) :
    close.Runs (k*(25*w+12)+1 + (2*(buf.length+k*(5*w))+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer [])
        .output (buf ++ List.replicate (k*(5*w)) false)) := by
  have h₁ := pad_run s ht hz k buf.reverse []
  have h₂ := reverse_run s 0 (List.replicate (k*(5*w)) false ++ buf.reverse) []
  have h := h₁.followedBy h₂
  have hi : cells s k buf.reverse [] = s := by funext j; cases j <;> simp [cells, hk, hb, ho]
  have hout (x : List Bool) : cells s 0 [] x =
      Function.update (Function.update (Function.update s .remaining []) .reverseBuffer []) .output x := by
    funext j; cases j <;> simp [cells]
  rw [hi, hout] at h
  simpa only [close, List.length_append, List.length_replicate, List.length_reverse, List.reverse_append,
    List.reverse_replicate, List.reverse_reverse, List.append_nil, Nat.add_comm (k*(5*w))] using h

open RAMSerialization

theorem block_serialized {w H : ℕ} (hw : 2 ≤ w) (block : Fin (4*H) → Option (WordRecord w)) :
    List.ofFn ((blockFormat H hw).encode block) = serialized hw (List.ofFn block) := by
  let bits := (blockFormat H hw).encode block
  have cast : 4*H*5*w = (4*H)*(5*w) := Nat.mul_assoc _ _ _
  rw [List.ofFn_congr cast ((blockFormat H hw).encode block), List.ofFn_mul]
  rw [serialized, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h := congrFun (blockEncode_slice H hw block i) j
  change bits ⟨i.val*(5*w)+j.val, _⟩ = _
  apply Eq.trans _ h
  apply congrArg bits
  apply Fin.ext
  change i.val*(5*w)+j.val = i.val*5*w+j.val
  ring

private theorem padding_serialized {w : ℕ} (hw : 2 ≤ w) (k : ℕ) :
    serialized hw (List.replicate k none) = List.replicate (k*(5*w)) false := by
  induction k with
  | zero => simp [serialized]
  | succ k ih =>
    rw [List.replicate_succ, serialized, List.flatMap_cons, recordFormat_empty, List.ofFn_const,
      ← serialized, ih, ← List.replicate_add]
    apply congrArg (fun a => List.replicate a false)
    ring

/-- When the existing records followed by the vacant slots describe a
complete block, the output is its canonical sorting-exchange encoding. -/
theorem close_block {w H : ℕ} (hw : 2 ≤ w) (k : ℕ) (s : Stacks Port)
    (records : List (Option (WordRecord w))) (block : Fin (4*H) → Option (WordRecord w))
    (hblock : List.ofFn block = records ++ List.replicate k none)
    (ht : s .temp = []) (hz : s .zeros = List.replicate w false) (hk : s .remaining = List.replicate k true)
    (hb : s .reverseBuffer = (serialized hw records).reverse) (ho : s .output = []) :
    close.Runs (k*(25*w+12)+1 + (2*(4*H*5*w)+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer [])
        .output (List.ofFn ((blockFormat H hw).encode block))) := by
  have he : List.ofFn ((blockFormat H hw).encode block) =
      serialized hw records ++ List.replicate (k*(5*w)) false := by
    rw [block_serialized, hblock, serialized, List.flatMap_append, ← serialized, ← serialized,
      padding_serialized]
  have hlen := congrArg List.length he
  simp only [List.length_ofFn, List.length_append, List.length_replicate] at hlen
  rw [he, hlen]
  exact close_run s w k (serialized hw records) ht hz hk hb ho

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorRecord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorFields

private theorem update_frame (x tmp dst bits : List Bool) (k : CopyPort) :
    Function.update (frame x tmp dst) k bits = match k with
      | .src => frame bits tmp dst
      | .tmp => frame x bits dst
      | .dst => frame x tmp bits := by
  cases k <;> funext j <;> cases j <;> rfl

private theorem read_runs (x tmp dst : List Bool) :
    StackRuns copyCode (2*x.length+1) .read (frame x tmp dst)
      .restore (frame [] (x.reverse ++ tmp) dst) := by
  induction x generalizing tmp with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame]); exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    exact ih (b :: tmp)

private theorem restore_runs_C072 (x tmp dst : List Bool) :
    StackRuns copyCode (3*tmp.length+1) .restore (frame x tmp dst)
      .done (frame (tmp.reverse ++ x) [] (tmp.reverse ++ dst)) := by
  induction tmp generalizing x dst with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame]); exact .nil ..
  | cons b tmp ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    exact ih (b :: x) (b :: dst)

private theorem copy_runs (x dst : List Bool) :
    StackRuns copyCode (5*x.length+2) .read (frame x [] dst) .done (frame x [] (x ++ dst)) := by
  have h := read_runs x [] dst
  rw [List.append_nil] at h
  have h' := restore_runs_C072 [] x.reverse dst
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
  rw [show 5*x.length+2 = (2*x.length+1) + (3*x.length+1) by omega]
  exact h.trans h'

/-- Each bit costs two instructions to save it and three to restore and copy it.
The two empty pops finish the scans. Only the destination changes. -/
theorem prependCopy_runs {K : Type} [DecidableEq K] (src dst tmp : K)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (s : Stacks K) (ht : s tmp = []) :
    (prependCopy src dst tmp).Runs (5 * (s src).length + 2) s
      (Function.update s dst (s src ++ s dst)) := by
  have inj : Function.Injective (copyPorts src dst tmp) := by
    intro i j h
    cases i <;> cases j <;> simp_all [copyPorts]
  apply FiniteRoutine.runs_ofStackCode_framed inj (normal := normal) rfl rfl
    (fun q h => by cases q <;> first | rfl | contradiction) (copy_runs (s src) (s dst))
  · intro i
    cases i <;> first | rfl | exact ht
  · intro i
    cases i <;> simp [copyPorts, frame, hsd, hdt.symm, ht]
  · intro i h
    exact Function.update_of_ne (Ne.symm (h .dst)) ..

end RAMTape.SuccessorFields

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowAddressUnary
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress.Unary

open TapeWord

private theorem set_raw (xs out tmp v : List Bool) (p : Port) :
    Function.update (raw xs out tmp) p v = match p with
      | .bits => raw v out tmp
      | .out => raw xs v tmp
      | .tmp => raw xs out v := by
  cases p <;> funext k <;> cases k <;> rfl

private theorem double_runs (b : Bool) (xs : List Bool) (n k : ℕ) :
    StackRuns code (3*n+1) (.double b) (bank xs n k) (.restore b) (bank xs 0 (k+2*n)) := by
  change StackRuns code _ _ (raw xs _ _) _ (raw xs _ _)
  induction n generalizing k with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw]); exact .nil ..
  | succ n ih =>
    simp only [Nat.mul_succ]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    simpa only [List.replicate_zero, List.replicate_succ, show k + (2*n+2) = (k+1+1)+2*n by omega]
      using ih (k+1+1)

private theorem restore_runs (b : Bool) (xs : List Bool) (n k : ℕ) :
    StackRuns code (2*k+1) (.restore b) (bank xs n k) (if b then .extra else .read)
      (bank xs (n+k) 0) := by
  change StackRuns code _ _ (raw xs _ _) _ (raw xs _ _)
  induction k generalizing n with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw]); exact .nil ..
  | succ k ih =>
    simp only [Nat.mul_succ]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    simpa only [List.replicate_zero, List.replicate_succ, show n+(k+1) = (n+1)+k by omega] using ih (n+1)

private theorem scan (xs : List Bool) (n : ℕ) : ∃ t, t + 7*n ≤ 7*eval xs n + 4*xs.length+1 ∧
    StackRuns code t .read (bank xs n 0) .done (bank [] (eval xs n) 0) := by
  induction xs generalizing n with
  | nil =>
    refine ⟨1, by simp [eval]; omega, ?_⟩
    change StackRuns code 1 _ (raw [] _ _) _ (raw [] _ _)
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    exact .nil ..
  | cons b xs ih =>
    obtain ⟨t, ht, tail⟩ := ih (2*n+b.toNat)
    have hd := double_runs b xs n 0
    have hr := restore_runs b xs 0 (2*n)
    simp only [Nat.zero_add] at hd hr
    have start : StackRuns code 1 .read (bank (b :: xs) n 0) (.double b) (bank xs n 0) := by
      change StackRuns code 1 _ (raw _ _ _) _ (raw _ _ _)
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
      exact .nil ..
    have endStep : StackRuns code b.toNat (if b then .extra else .read)
        (bank xs (2*n) 0) .read (bank xs (2*n+b.toNat) 0) := by
      cases b with
      | false => exact .nil ..
      | true =>
        change StackRuns code 1 _ (raw _ _ _) _ (raw _ _ _)
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
        exact .nil ..
    refine ⟨_, ?_, (((start.trans hd).trans hr).trans endStep).trans tail⟩
    simp only [eval, List.foldl_cons, List.length_cons] at ht ⊢
    cases b <;> simp_all only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem eval_value (xs : List Bool) (n : ℕ) :
    eval xs n = value xs.reverse + 2^xs.length*n := by
  induction xs generalizing n with
  | nil => simp [eval, value]
  | cons b xs ih =>
    change eval xs (2*n+b.toNat) = _
    rw [ih, List.reverse_cons, value_append, List.length_reverse, List.length_cons, pow_succ]
    simp only [value, Nat.mul_zero, Nat.add_zero]
    ring

/-- The accumulator doubles once per bit. Charging each old unary mark to a newly
created mark bounds the total number of stack steps linearly in the final offset. -/
theorem runs (xs : List Bool) : ∃ t ≤ 7*value xs + 4*xs.length+1,
    routine.Runs t (bank xs.reverse 0 0) (bank [] (value xs) 0) := by
  obtain ⟨t, ht, run⟩ := scan xs.reverse 0
  simp only [eval_value, List.reverse_reverse, Nat.mul_zero, Nat.add_zero, List.length_reverse] at ht run
  refine ⟨t, ht, ?_⟩
  exact FiniteRoutine.runs_ofStackCode_framed Function.injective_id rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) run (fun _ => rfl) (fun _ => rfl)
    (fun k h => (h k rfl).elim)

end RAMTape.SortRowAddress.Unary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowAddressScan
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress.IndexScan

open TapeWord

theorem read_value (j : ℕ) (xs : List Bool) : read j xs = (value xs).testBit j := by
  induction xs generalizing j with
  | nil => simp [value, read]
  | cons b xs ih =>
    have h : b.toNat < 2^1 := by cases b <;> decide
    rw [value, Nat.add_comm, ← pow_one (2 : ℕ), Nat.testBit_two_pow_mul_add _ h]
    cases j with
    | zero => cases b <;> rfl
    | succ j => simpa [read] using ih j

private theorem read_flip (j k : ℕ) (xs : List Bool) :
    read k (flip j xs) = (read k xs ^^ decide (j = k ∧ j < xs.length)) := by
  induction xs generalizing j k with
  | nil => simp [read, flip]
  | cons b xs ih =>
    cases j <;> cases k <;> simp [read, flip, ih]

theorem flip_value (j : ℕ) (xs : List Bool) :
    value (flip j xs) = if j < xs.length then RAMSort.partner j (value xs) else value xs := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← read_value, read_flip, read_value]
  by_cases h : j < xs.length <;> simp [h, RAMSort.partner, Nat.testBit_two_pow]

private theorem set_bank (xs n rev flag v : List Bool) (p : Port) :
    Function.update (bank xs n rev flag) p v = match p with
      | .bits => bank v n rev flag
      | .count => bank xs v rev flag
      | .rev => bank xs n v flag
      | .flag => bank xs n rev v := by
  cases p <;> funext k <;> cases k <;> rfl

private theorem clear_run (peer b : Bool) (j : ℕ) (rev flag : List Bool) :
    StackRuns (code peer) (j+2) (.clear b) (bank [] (List.replicate j true) rev flag)
      .done (bank [] [] rev (b :: flag)) := by
  induction j with
  | zero => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank]); exact .nil ..
  | succ j ih => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank]); exact ih

private theorem rest_run (peer b : Bool) (xs rev flag : List Bool) :
    StackRuns (code peer) (2*xs.length+3) (.rest b) (bank xs [] rev flag)
      .done (bank [] [] (if peer then xs.reverse ++ rev else rev) ((peer || b) :: flag)) := by
  induction xs generalizing rev with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.nil_append, ite_self]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank])
    exact clear_run peer _ 0 _ _
  | cons c xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank])
    cases peer <;> simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank]) <;> exact ih _

theorem scan_run (peer : Bool) (j : ℕ) (xs rev flag : List Bool) :
    ∃ t ≤ 3*xs.length+j+3, StackRuns (code peer) t .scan (bank xs (List.replicate j true) rev flag)
      .done (bank [] [] (if peer then (flip j xs).reverse ++ rev else rev)
        ((if peer then decide (j < xs.length) else read j xs) :: flag)) := by
  induction xs generalizing j rev with
  | nil =>
    refine ⟨(j+2)+1, by simp, ?_⟩
    simp only [flip, read, List.length_nil, List.reverse_nil, List.nil_append, ite_self, Nat.not_lt_zero,
      decide_false]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank])
    exact clear_run peer false j rev flag
  | cons c xs ih =>
    cases j with
    | zero =>
      refine ⟨2*xs.length+3+3, by simp; omega, ?_⟩
      simp only [read, flip, List.length_cons, Nat.zero_lt_succ, decide_true, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank])
      cases peer <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank])
      · simpa using rest_run false c xs rev flag
      · simpa using rest_run true c xs ((!c)::rev) flag
    | succ j =>
      let out := if peer then c :: rev else rev
      obtain ⟨t, ht, h⟩ := ih j out
      refine ⟨t+3, by simp; omega, ?_⟩
      simp only [read, flip, List.length_cons, Nat.succ_lt_succ_iff, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank])
      cases peer <;> simp only [out, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_ | refine StackRuns.cons (.goto rfl) ?_) <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank]) <;> exact h

theorem runs (peer : Bool) (j : ℕ) (xs : List Bool) :
    ∃ t ≤ 3*xs.length+j+3, (routine peer).Runs t (bank xs (List.replicate j true) [] [])
      (bank [] [] (if peer then (flip j xs).reverse else [])
        [if peer then decide (j < xs.length) else (value xs).testBit j]) := by
  obtain ⟨t, ht, run⟩ := scan_run peer j xs [] []
  simp only [List.append_nil, read_value] at run
  refine ⟨t, ht, ?_⟩
  exact FiniteRoutine.runs_ofStackCode_framed Function.injective_id rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) run (fun _ => rfl) (fun _ => rfl)
    (fun k h => (h k rfl).elim)

end RAMTape.SortRowAddress.IndexScan

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowAddress
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress

open BurstRAM TapeWord

private theorem copy_run (src dst : Port) (hd : src ≠ dst) (hs : src ≠ .tmp) (ht : dst ≠ .tmp)
    (s : Stacks Port) (h : s .tmp = []) :
    (copy src dst).Runs (5*(s src).length+2) s (Function.update s dst (s src ++ s dst)) :=
  SuccessorFields.prependCopy_runs _ _ _ hd hs ht s h

private theorem readWire_run (axis : Axis) (row site : List Bool) (a j : ℕ) (obs : Axis → List Bool)
    (ho : obs axis = []) :
    let k := number a j axis
    let g := value (row ++ site)
    ∃ t ≤ 8*(row.length+site.length)+6*k+9, (readWire axis).Runs t
      (frame row site a j {observed := obs})
      (frame row site a j {observed := Function.update obs axis [g.testBit k]}) := by
  let k := number a j axis
  let F := frame row site a j
  let s₀ : Work := {observed := obs}
  let s₁ := {s₀ with bits := site}
  let s₂ := {s₁ with bits := row ++ site}
  let s₃ := {s₂ with count := marks k}
  let s₄ : Work := {observed := Function.update obs axis [(value (row ++ site)).testBit k]}
  have c₁ := copy_run .site .bits (by decide) (by decide) (by decide) (F s₀) rfl
  have c₂ := copy_run .row .bits (by decide) (by decide) (by decide) (F s₁) rfl
  have c₃ := copy_run (.index axis) .count (by intro h; cases h) (by intro h; cases h) (by decide) (F s₂) rfl
  have e₁ : Function.update (F s₀) Port.bits (site ++ []) = F s₁ := by
    funext p; cases p <;> simp [F, s₀, s₁, frame, Function.update]
  have e₂ : Function.update (F s₁) Port.bits (row ++ site) = F s₂ := by
    funext p; cases p <;> rfl
  have e₃ : Function.update (F s₂) Port.count (marks k ++ []) = F s₃ := by
    funext p; cases p <;> simp [F, s₂, s₃, frame, Function.update]
  change (copy ..).Runs (5*site.length+2) (F s₀) (Function.update (F s₀) .bits (site ++ [])) at c₁
  change (copy ..).Runs (5*row.length+2) (F s₁) (Function.update (F s₁) .bits (row ++ site)) at c₂
  change (copy ..).Runs (5*(marks k).length+2) (F s₂) (Function.update (F s₂) .count (marks k ++ [])) at c₃
  rw [e₁] at c₁
  rw [e₂] at c₂
  rw [e₃, List.length_replicate] at c₃
  obtain ⟨n, hn, hscan⟩ := IndexScan.runs false k (row ++ site)
  have scan : ((IndexScan.routine false).onPorts (scanPorts (.observed axis))).Runs n (F s₃) (F s₄) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by intro x y h; cases x <;> cases y <;> simp_all [scanPorts]) hscan
    · intro p; cases p <;> first | rfl | exact ho
    · intro p; cases p <;> first | rfl | exact Function.update_self ..
    · intro p h
      cases p with
      | observed z =>
        exact Function.update_of_ne (by intro e; subst z; exact h .flag rfl) ..
      | bits => exact (h .bits rfl).elim
      | count => exact (h .count rfl).elim
      | row | site | index | orientation | offset | localFlag | rev | tmp => rfl
  refine ⟨_, ?_, ((c₁.followedBy c₂).followedBy c₃).followedBy scan⟩
  simp only [List.length_append] at hn
  dsimp only [k] at *
  omega

private theorem equalBits_run (row site : List Bool) (a j : ℕ) (x y : Bool) :
    equalBits.Runs 3 (frame row site a j {observed := fun | .phase => [x] | .stride => [y]})
      (frame row site a j {orientation := [x == y]}) := by
  let F := frame row site a j
  let s₀ : Work := {observed := fun | .phase => [x] | .stride => [y]}
  let s₁ : Work := {observed := fun | .phase => [] | .stride => [y]}
  let s₂ : Work := {}
  let s₃ : Work := {orientation := [x == y]}
  have e₁ : Function.update (F s₀) (.observed .phase) [] = F s₁ := by
    funext p; cases p <;> first | rfl | rename_i k; cases k <;> rfl
  have e₂ : Function.update (F s₁) (.observed .stride) [] = F s₂ := by
    funext p; cases p <;> first | rfl | rename_i k; cases k <;> rfl
  have e₃ : Function.update (F s₂) Port.orientation [x == y] = F s₃ := by
    funext p; cases p <;> rfl
  have run : StackRuns eqCode 3 .phase (F s₀) .done (F s₃) := by
    refine .cons (.pop rfl) ?_
    change StackRuns eqCode 2 (.stride x) (Function.update (F s₀) (.observed .phase) []) _ _
    rw [e₁]
    refine .cons (.pop rfl) ?_
    change StackRuns eqCode 1 (.emit (x == y)) (Function.update (F s₁) (.observed .stride) []) _ _
    rw [e₂]
    refine .cons (.push rfl) ?_
    change StackRuns eqCode 0 .done (Function.update (F s₂) .orientation [x == y]) _ _
    rw [e₃]
    exact .nil ..
  exact FiniteRoutine.runs_ofStackCode_framed Function.injective_id rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) run (fun _ => rfl) (fun _ => rfl)
    (fun p h => (h p rfl).elim)

private theorem offset_run (row site : List Bool) (a j : ℕ) (direction : Bool) :
    let peer := IndexScan.flip j row
    ∃ t ≤ 12*row.length+6*j+7*value peer+8, offsetRoutine.Runs t
      (frame row site a j {orientation := [direction]})
      (frame row site a j {orientation := [direction], offset := value peer, localFlag := [decide (j<row.length)]}) := by
  let F := frame row site a j
  let s₀ : Work := {orientation := [direction]}
  let s₁ := {s₀ with bits := row}
  let s₂ := {s₁ with count := marks j}
  let peer := IndexScan.flip j row
  let s₃ := {s₀ with localFlag := [decide (j < row.length)], rev := peer.reverse}
  let s₄ := {s₃ with offset := value peer, rev := []}
  have c₁ := copy_run .row .bits (by decide) (by decide) (by decide) (F s₀) rfl
  have c₂ := copy_run .stride .count (by decide) (by decide) (by decide) (F s₁) rfl
  have e₁ : Function.update (F s₀) Port.bits (row ++ []) = F s₁ := by
    funext p; cases p <;> simp [F, s₀, s₁, frame, Function.update]
  have e₂ : Function.update (F s₁) Port.count (marks j ++ []) = F s₂ := by
    funext p; cases p <;> simp [F, s₁, s₂, frame, Function.update]
  change (copy ..).Runs (5*row.length+2) (F s₀) (Function.update (F s₀) .bits (row ++ [])) at c₁
  change (copy ..).Runs (5*(marks j).length+2) (F s₁) (Function.update (F s₁) .count (marks j ++ [])) at c₂
  rw [e₁] at c₁
  rw [e₂, List.length_replicate] at c₂
  obtain ⟨n, hn, hscan⟩ := IndexScan.runs true j row
  have scan : ((IndexScan.routine true).onPorts (scanPorts .localFlag)).Runs n (F s₂) (F s₃) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by intro x y h; cases x <;> cases y <;> simp_all [scanPorts]) hscan
    · intro p; cases p <;> rfl
    · intro p; cases p <;> rfl
    · intro p h; cases p <;> first | rfl | exact (h .bits rfl).elim | exact (h .count rfl).elim
                                         | exact (h .rev rfl).elim | exact (h .flag rfl).elim
  obtain ⟨u, hu, hunary⟩ := Unary.runs peer
  have un : (Unary.routine.onPorts unaryPorts).Runs u (F s₃) (F s₄) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by intro x y h; cases x <;> cases y <;> simp_all [unaryPorts]) hunary
    · intro p; cases p <;> rfl
    · intro p; cases p <;> rfl
    · intro p h; cases p <;> first | rfl | exact (h .bits rfl).elim | exact (h .out rfl).elim
  refine ⟨_, ?_, ((c₁.followedBy c₂).followedBy scan).followedBy un⟩
  simp only [peer, IndexScan.length_flip] at hu
  omega

theorem initial_port (row site : List Bool) (a j : ℕ) (p : Port) :
    initial row site a j p = match p with
      | .row => row
      | .site => site
      | .index .phase => List.replicate a true
      | .index .stride => List.replicate j true
      | _ => [] := by
  cases p <;> first | rfl | rename_i ax; cases ax <;> rfl

theorem final_port (row site : List Bool) (a j : ℕ) (keepMin localStride : Bool)
    (offset : ℕ) (p : Port) :
    final row site a j keepMin localStride offset p = match p with
      | .orientation => [keepMin]
      | .localFlag => [localStride]
      | .offset => List.replicate offset true
      | _ => initial row site a j p := by
  cases p <;> rfl

/-- The maximum phase, equal to the total width, reads a zero direction bit.
This also covers empty row and site words. -/
theorem runs_bits (row site : List Bool) (a j : ℕ) :
    let g := value site * 2^row.length + value row
    let off := if j < row.length then RAMSort.partner j (value row) else value row
    ∃ t ≤ budget row.length site.length a j, routine.Runs t (initial row site a j)
      (final row site a j (g.testBit j == g.testBit a) (decide (j < row.length)) off) := by
  let g := value (row ++ site)
  let obs : Axis → List Bool := Function.update (fun _ => []) .phase [g.testBit a]
  obtain ⟨t, ht, h₁⟩ := readWire_run .phase row site a j (fun _ => []) rfl
  obtain ⟨u, hu, h₂⟩ := readWire_run .stride row site a j obs rfl
  have he : Function.update obs Axis.stride [g.testBit j] =
      fun | .phase => [g.testBit a] | .stride => [g.testBit j] := by funext ax; cases ax <;> rfl
  change (readWire .stride).Runs u _ (frame row site a j {observed := Function.update obs .stride [g.testBit j]}) at h₂
  rw [he] at h₂
  have eq := equalBits_run row site a j (g.testBit a) (g.testBit j)
  obtain ⟨v, hv, h₃⟩ := offset_run row site a j (g.testBit a == g.testBit j)
  have chain := ((h₁.followedBy h₂).followedBy eq).followedBy h₃
  have hval := value_lt (IndexScan.flip j row)
  rw [IndexScan.length_flip] at hval
  have hg : g = value site * 2^row.length + value row := by simp [g, value_append, Nat.mul_comm, Nat.add_comm]
  change routine.Runs _ (initial row site a j)
    (final row site a j (g.testBit a == g.testBit j) (decide (j < row.length)) (value (IndexScan.flip j row))) at chain
  rw [hg, IndexScan.flip_value, BEq.comm] at chain
  refine ⟨_, ?_, chain⟩
  change t ≤ 8*(row.length+site.length)+6*a+9 at ht
  change u ≤ 8*(row.length+site.length)+6*j+9 at hu
  unfold budget
  omega

theorem runs {h d : ℕ} (i : Word h) (v : Word d) (a j : ℕ) :
    let g := v.val * 2^h + i.val
    let off := if j < h then RAMSort.partner j i.val else i.val
    ∃ t ≤ budget h d a j, routine.Runs t (initial (wordBits i) (wordBits v) a j)
      (final (wordBits i) (wordBits v) a j (g.testBit j == g.testBit a) (decide (j<h)) off) := by
  simpa only [length_wordBits, value_wordBits] using runs_bits (wordBits i) (wordBits v) a j

/-- The lower-numbered wire in an XOR pair is the one with a zero stride bit. -/
theorem lt_partner_iff (g j : ℕ) : g < RAMSort.partner j g ↔ g.testBit j = false := by
  have same (k : ℕ) (hk : j < k) : (RAMSort.partner j g).testBit k = g.testBit k := by
    simp [RAMSort.partner, Nat.testBit_two_pow_of_ne hk.ne]
  have toggled : (RAMSort.partner j g).testBit j = !(g.testBit j) := by
    simp [RAMSort.partner, Nat.testBit_two_pow_self]
  cases h : g.testBit j with
  | false =>
    have lt := Nat.lt_of_testBit j h (by simpa [h] using toggled)
      (fun k hk => (same k hk).symm)
    simp [lt]
  | true =>
    have lt := Nat.lt_of_testBit j (by simpa [h] using toggled) h same
    simp [Nat.not_lt_of_ge lt.le]

end RAMTape.SortRowAddress

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortScheduleFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortSchedule

open RAMSort RAMLayout

theorem exchangeNumber_eq {h d : ℕ} (s : Stage (h+d)) (hc : h ≤ s.stride) :
    exchangeNumber h s = some (((crossStageEquiv h d).symm ⟨s,hc⟩).ordinal.val) := by
  simp [exchangeNumber, hc, crossStageEquiv, Layer.ordinal]

private theorem strides_numbers {b : ℕ} (h a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a) :
    (strides b a ha k hk).filterMap (exchangeNumber h) =
      List.range' (layerCount (a-h-1)+(a-k)) (k-h) := by
  induction k with
  | zero => simp [strides]
  | succ k ih =>
    rw [strides, List.filterMap_cons]
    by_cases hc : h ≤ k
    · have hcount : k+1-h = (k-h)+1 := by omega
      have hpos : layerCount (a-h-1)+(a-(k+1))+1 = layerCount (a-h-1)+(a-k) := by omega
      simp only [exchangeNumber, hc, ite_true, ih (by omega), hcount, List.range', hpos]
      congr 2
    · simp only [exchangeNumber, hc, ite_false, ih (by omega)]
      rw [show k-h=0 by omega, show k+1-h=0 by omega]
      rfl

private theorem phases_numbers {b : ℕ} (h a : ℕ) (ha : a ≤ b) :
    (phases b a ha).filterMap (exchangeNumber h) = List.range' 0 (layerCount (a-h)) := by
  induction a with
  | zero => simp [phases, layerCount]
  | succ a ih =>
    rw [phases, List.filterMap_append, ih, strides_numbers]
    simp only [Nat.sub_self, Nat.add_zero]
    by_cases hle : h ≤ a
    · have he : a+1-h=(a-h)+1 := by omega
      rw [he, Nat.add_sub_cancel]
      have ht (v : ℕ) : layerCount (v+1) = layerCount v + (v+1) := by
        rw [layerCount, layerCount, Nat.choose_succ_succ (v+1) 1, Nat.choose_one_right, Nat.add_comm]
      rw [ht]
      simpa only [Nat.zero_add] using
        (List.range'_append_1 (s := 0) (m := layerCount (a-h)) (n := a-h+1))
    · rw [show a+1-h=0 by omega, show a-h=0 by omega]
      rfl

/-- Reading two consecutive blocks per cross stride visits physical layer
ordinals from zero up to the full incident width, in exactly that order. -/
theorem exchangeNumbers (h d : ℕ) :
    (phases (h+d) (h+d) le_rfl).filterMap (exchangeNumber h) = List.range (layerCount d) := by
  simpa only [Nat.add_sub_cancel_left, List.range_eq_range'] using phases_numbers h (h+d) le_rfl

variable {d H w : ℕ}

private theorem two_fields {n : ℕ} (f : Fin (2*n) → Bool) :
    List.ofFn f = (List.ofFn fun j : Fin n => f (finProdFinEquiv (0, j))) ++
      (List.ofFn fun j : Fin n => f (finProdFinEquiv (1, j))) := by
  rw [SuccessorFields.raw_eq_flatten]
  simp [List.ofFn_succ]

private theorem ordinal_map {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem (by simp)
  intros
  simp

/-- The tape bytes consumed by the successor pass and by the chronological
stage loop are exactly the supplied incident bit vector, including for
arbitrary malformed record encodings. -/
theorem incident_stream (h : ℕ) (incident : Fin (width d H w) → Bool) :
    List.ofFn incident =
      (List.ofFn fun j : Fin (8*w) => incident (offset d H w (.inl (0,j)))) ++
      (List.ofFn fun j : Fin (8*w) => incident (offset d H w (.inl (1,j)))) ++
      ((phases (h+d) (h+d) le_rfl).filterMap (exchangeNumber h)).flatMap (fieldPair incident) := by
  rw [exchangeNumbers, List.flatMap_def, ← ordinal_map]
  apply (List.ofFn_add (n := 2*(8*w)) (m := layerCount d * (2*blockBits H w)) (f := incident)).trans
  congr 1
  · exact two_fields _
  · rw [SuccessorFields.raw_eq_flatten]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    rw [fieldPair, dite_eq_left i.isLt]
    have he : layerEquiv d ((layerEquiv d).symm i) = i := Equiv.apply_symm_apply _ _
    have pair (dir : Fin 2) (j : Fin (blockBits H w)) :
        offset d H w (.inr ((layerEquiv d).symm i, dir, j)) =
          Fin.natAdd (2*(8*w)) (finProdFinEquiv (i,finProdFinEquiv (dir,j))) := by
      change Fin.natAdd _ (finProdFinEquiv (layerEquiv d ((layerEquiv d).symm i), _)) = _
      rw [he]
    simpa only [pair] using
      (two_fields (fun j : Fin (2*blockBits H w) =>
        incident (Fin.natAdd (2*(8*w)) (finProdFinEquiv (i,j)))))

end RAMTape.SortSchedule

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundaryRecord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary

private theorem install_recordView (m : Mode) (left right other width widthBack saved slots : List Bool) :
    installStacks (fieldPorts m) (recordView m [] [] other [] [] [] slots)
      (Field.store width widthBack left right saved) =
    recordView m left right other width widthBack saved slots := by
  funext k
  by_cases hk : ∃ j, fieldPorts m j = k
  · obtain ⟨j, rfl⟩ := hk
    rw [installStacks_at (fieldPorts_injective m)]
    cases m <;> cases j <;> rfl
  · rw [installStacks_outside _ _ (not_exists.mp hk)]
    cases m <;> cases k <;> first
      | rfl
      | exact (hk ⟨.left, rfl⟩).elim
      | exact (hk ⟨.right, rfl⟩).elim
      | exact (hk ⟨.width, rfl⟩).elim
      | exact (hk ⟨.widthBack, rfl⟩).elim
      | exact (hk ⟨.saved, rfl⟩).elim

private theorem field_fold (j : Fin 5) (f : Flags) (xs ys : List Bool) :
    Field.fold (stepField j) f xs ys = foldField j f xs ys := by
  induction xs generalizing f ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => exact ih _ _

private theorem field_run (hasPrev hasNext : Bool) (m : Mode) (j : Fin 5) (ok : Bool)
    (f : Flags) {w : ℕ} (a b : RawSlot w) (leftTail rightTail other saved slots : List Bool) :
    StackRuns (code hasPrev hasNext) (7*w+3) (.field m j ok (.tick f))
      (recordView m (BurstRAM.wordBits (a j) ++ leftTail) (BurstRAM.wordBits (b j) ++ rightTail)
        other (List.replicate w true) [] saved slots)
      (afterField m j ok (foldField j f (BurstRAM.wordBits (a j)) (BurstRAM.wordBits (b j))))
      (recordView m leftTail rightTail other (List.replicate w true) []
        ((BurstRAM.wordBits (b j)).reverse ++ saved) slots) := by
  have h := Field.runs (stepField j) f (BurstRAM.wordBits (a j)) (BurstRAM.wordBits (b j))
    leftTail rightTail saved (by simp)
  have linked := h.lift (target := code hasPrev hasNext) (fieldPorts m) (fieldPorts_injective m)
    (.field m j ok) (recordView m [] [] other [] [] [] slots) (by
      intro q hq
      cases q <;> first | rfl | contradiction)
  simp only [BurstRAM.length_wordBits, install_recordView, field_fold] at linked
  exact linked.trans (.cons (.goto rfl) (.nil ..))

private theorem recordBytes_fields {w : ℕ} (a : RawSlot w) :
    recordBytes a = BurstRAM.wordBits (a 0) ++ (BurstRAM.wordBits (a 1) ++
      (BurstRAM.wordBits (a 2) ++ (BurstRAM.wordBits (a 3) ++ BurstRAM.wordBits (a 4)))) := by
  rw [recordBytes, recordWords, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

/-- A whole record takes five field scans, including one continuation jump
per field. The last continuation chooses the check for the active mode. -/
theorem record_run (hasPrev hasNext : Bool) (m : Mode) (ok : Bool) {w : ℕ}
    (a b : RawSlot w) (leftTail rightTail other saved slots : List Bool) :
    StackRuns (code hasPrev hasNext) (5 * (7*w+3)) (.field m 0 ok (.tick initial))
      (recordView m (recordBytes a ++ leftTail) (recordBytes b ++ rightTail)
        other (List.replicate w true) [] saved slots)
      (.restoreSlot m (ok && if m = .row then checked (foldRecord a b) else equalChecked (foldRecord a b)))
      (recordView m leftTail rightTail other (List.replicate w true) []
        ((recordBytes b).reverse ++ saved) slots) := by
  let n := 7*w+3
  rw [show 5 * (7*w+3) = n + (n + (n + (n + n))) by omega]
  simp only [recordBytes_fields, List.append_assoc, List.reverse_append, foldRecord,
    show List.finRange 5 = [0, 1, 2, 3, 4] from rfl, foldFields]
  refine (field_run hasPrev hasNext m 0 ok initial a b _ _ other saved slots).trans ?_
  refine (field_run hasPrev hasNext m 1 ok _ a b _ _ other _ slots).trans ?_
  refine (field_run hasPrev hasNext m 2 ok _ a b _ _ other _ slots).trans ?_
  refine (field_run hasPrev hasNext m 3 ok _ a b _ _ other _ slots).trans ?_
  exact field_run hasPrev hasNext m 4 ok _ a b leftTail rightTail other _ slots

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundaryEnds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

/-- Return the saved slot to the predecessor stack, reversing the order in
which its bits were pushed during the scan. -/
theorem restoreSlot_runs (hasPrev hasNext : Bool) (m : Mode) (ok : Bool)
    (block previous sent width widthBack saved slots : List Bool) :
    StackRuns (code hasPrev hasNext) (2 * saved.length + 1) (.restoreSlot m ok)
      (store block previous sent width widthBack saved slots)
      (if m = .row then .next ok else .done ok)
      (store block (saved.reverse ++ previous) sent width widthBack [] slots) := by
  induction saved generalizing previous with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, update_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact .nil ..
  | cons b bs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, update_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, update_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact ih (b :: previous)

/-- Check an incoming boundary message and save the inspected bits. -/
theorem checkPrev_runs (hasPrev hasNext ok : Bool)
    (block previous sent width widthBack saved slots : List Bool) :
    StackRuns (code hasPrev hasNext) (2 * previous.length + 1) (.checkPrev ok)
      (store block previous sent width widthBack saved slots)
      (.restoreSlot .row (ok && previous.all (!·)))
      (store block [] sent width widthBack (previous.reverse ++ saved) slots) := by
  induction previous generalizing saved ok with
  | nil =>
    simp only [List.all_nil, Bool.and_true]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, update_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact .nil ..
  | cons b bs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.all_cons, ← Bool.and_assoc]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, update_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, update_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact ih (ok && !b) (b :: saved)

/-- Check an outgoing boundary message and consume its bit stream. -/
theorem checkSent_runs (hasPrev hasNext ok : Bool)
    (block previous sent width widthBack saved slots : List Bool) :
    StackRuns (code hasPrev hasNext) (sent.length + 1) (.checkSent ok)
      (store block previous sent width widthBack saved slots)
      (.done (ok && sent.all (!·))) (store block previous [] width widthBack saved slots) := by
  induction sent generalizing ok with
  | nil =>
    simp only [List.all_nil, Bool.and_true]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, update_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact .nil ..
  | cons b bs ih =>
    simp only [List.length_cons, List.all_cons, ← Bool.and_assoc]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, update_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact ih (ok && !b)

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundary
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary

variable {w : ℕ}

private theorem scanRows (hp hs : Bool) (previous sent : RawSlot w) (xs : List (RawSlot w)) (ok : Bool) :
    let result := rows previous xs ok
    StackRuns (code hp hs) (xs.length * (45*w+17)) (.next ok)
      (store (blockBytes xs) (recordBytes previous) (recordBytes sent) (tally w) [] [] (tally xs.length))
      (.next result.2) (store [] (recordBytes result.1) (recordBytes sent) (tally w) [] [] []) := by
  induction xs generalizing previous ok with
  | nil =>
    simp only [rows, List.length_nil, Nat.zero_mul]
    exact .nil ..
  | cons current xs ih =>
    let n := tally xs.length
    let ok' := ok && checked (foldRecord previous current)
    have hr := record_run hp hs .row ok previous current [] (blockBytes xs) (recordBytes sent) [] n
    simp only [recordView, List.append_nil, ite_true] at hr
    have ht := restoreSlot_runs hp hs .row ok' (blockBytes xs) [] (recordBytes sent) (tally w) []
      (recordBytes current).reverse n
    simp only [ite_true, List.reverse_reverse, List.append_nil, List.length_reverse, length_recordBytes] at ht
    have hnext : StackRuns (code hp hs) 1 (.next ok)
        (store (blockBytes (current :: xs)) (recordBytes previous) (recordBytes sent)
          (tally w) [] [] (true :: n))
        (.field .row 0 ok (.tick initial))
        (store (recordBytes current ++ blockBytes xs) (recordBytes previous)
          (recordBytes sent) (tally w) [] [] n) := by
      refine .cons (.pop rfl) ?_
      simp only [store, update_store, List.head?_cons, List.tail_cons, Option.elim_some]
      exact .nil ..
    have h := ((hnext.trans hr).trans ht).trans (ih current ok')
    change StackRuns _ ((xs.length+1)*(45*w+17)) _ _ _ _
    rw [show (xs.length+1)*(45*w+17) =
      1 + 5*(7*w+3) + (2*(5*w)+1) + xs.length*(45*w+17) by rw [Nat.add_mul, Nat.one_mul]; omega]
    exact h

private theorem finish (hp hs : Bool) (last sent : RawSlot w) (ok : Bool) :
    StackRuns (code hp hs) (if hs then 45*w+17 else 5*w+2) (.next ok)
      (store [] (recordBytes last) (recordBytes sent) (tally w) [] [] [])
      (.done (ok && if hs then equalChecked (foldRecord last sent) else (recordBytes sent).all (!·)))
      (store [] (recordBytes (if hs then sent else last)) [] (tally w) [] [] []) := by
  cases hs with
  | false =>
    have h := checkSent_runs hp false ok [] (recordBytes last) (recordBytes sent) (tally w) [] [] []
    simp only [length_recordBytes] at h
    refine .cons (.pop rfl) ?_
    simpa only [store, update_store, List.head?_nil, List.tail_nil, Option.elim_none,
      Bool.false_eq_true, ite_false] using h
  | true =>
    let ok' := ok && equalChecked (foldRecord last sent)
    have hr := record_run hp true .edge ok last sent [] [] [] [] []
    simp only [recordView, List.append_nil, reduceCtorEq, ite_false] at hr
    have ht := restoreSlot_runs hp true .edge ok' [] [] [] (tally w) [] (recordBytes sent).reverse []
    simp only [reduceCtorEq, ite_false, List.reverse_reverse, List.append_nil, List.length_reverse,
      length_recordBytes] at ht
    have h := hr.trans ht
    simp only [ite_true]
    rw [show 45*w+17 = (5*(7*w+3)+(2*(5*w)+1))+1 by omega]
    refine .cons (.pop rfl) ?_
    simpa only [store, update_store, List.head?_nil, List.tail_nil, Option.elim_none, ite_true] using h

private theorem start (hp hs : Bool) (previous sent : RawSlot w) (block slots : List Bool) :
    let s := store block (recordBytes previous) (recordBytes sent) (tally w) [] [] slots
    StackRuns (code hp hs) (1 + if hp then 0 else 20*w+2) .start s
      (.next (hp || (recordBytes previous).all (!·))) s := by
  cases hp with
  | true => exact .cons (.goto rfl) (.nil ..)
  | false =>
    have h₁ := checkPrev_runs false hs true block (recordBytes previous) (recordBytes sent) (tally w) [] [] slots
    simp only [length_recordBytes, Bool.true_and, List.append_nil] at h₁
    have h₂ := restoreSlot_runs false hs .row ((recordBytes previous).all (!·)) block []
      (recordBytes sent) (tally w) [] (recordBytes previous).reverse slots
    simp only [ite_true, List.length_reverse, length_recordBytes, List.reverse_reverse, List.append_nil] at h₂
    have h := h₁.trans h₂
    simp only [Bool.false_eq_true, ite_false, Bool.false_or]
    rw [show 1+(20*w+2) = (2*(5*w)+1+(2*(5*w)+1))+1 by omega]
    exact .cons (.goto rfl) h

theorem work_le (hp hs : Bool) (B w : ℕ) : work hp hs B w ≤ 96*(B+1)*(w+1) := by
  cases hp <;> cases hs <;> simp only [work, ite_true, Bool.false_eq_true, ite_false] <;>
    nlinarith only [Nat.zero_le (B*w), Nat.zero_le B, Nat.zero_le w]

/-- The concrete finite control starts with just the two endpoint fields,
the sorted block, and two unary sizes. It implements all read, outgoing,
and clamping checks. It consumes the sorted block and both scratch stacks
finish empty. -/
theorem runs (hp hs : Bool) (previous sent : RawSlot w) (xs : List (RawSlot w)) :
    let result := rows previous xs (hp || (recordBytes previous).all (!·))
    StackRuns (code hp hs) (work hp hs xs.length w) .start
      (store (blockBytes xs) (recordBytes previous) (recordBytes sent) (List.replicate w true) [] []
        (List.replicate xs.length true))
      (.done (decision hp hs previous sent xs))
      (store [] (recordBytes (if hs then sent else result.1)) [] (List.replicate w true) [] [] []) := by
  let ok := hp || (recordBytes previous).all (!·)
  let result := rows previous xs ok
  exact ((start hp hs previous sent (blockBytes xs) (tally xs.length)).trans
    (scanRows hp hs previous sent xs ok)).trans (finish hp hs result.1 sent result.2)

/-- The deterministic pass contributes one accepting path exactly when
the scanned fields pass. The final instruction reads the latched status. -/
theorem path_count (hp hs : Bool) (previous sent : RawSlot w) (xs : List (RawSlot w)) :
    stackPaths (code hp hs) (1 + work hp hs xs.length w) .start
      (store (blockBytes xs) (recordBytes previous) (recordBytes sent) (List.replicate w true) [] []
        (List.replicate xs.length true)) =
      (decision hp hs previous sent xs).toNat := by
  rw [(runs hp hs previous sent xs).paths 1]
  rfl

/-- On a site's actual parsed edge fields the terminal stack program has
one accepting path precisely when the local `checkAt` predicate holds and
the two missing endpoint fields, when present in the physical layout, are zero. -/
theorem path_count_checkAt_iff {B S : ℕ} (hw : 2 ≤ w) (hB : 0 < B)
    (messages : RAMBoundary.Sends S (BurstRAM.Word w)) (v : Fin S)
    (previous sent : RawSlot w) (block : Fin B → RawSlot w)
    (hprev : (RAMSort.parsedSlot hw previous).record = RAMBoundary.receive messages v)
    (hsent : v.val+1 < S → (RAMSort.parsedSlot hw sent).record = RAMBoundary.outgoing messages v) :
    let hp := decide (0 < v.val)
    let hs := decide (v.val+1 < S)
    stackPaths (code hp hs) (1 + work hp hs B w) .start
      (store (blockBytes (List.ofFn block)) (recordBytes previous) (recordBytes sent)
        (List.replicate w true) [] [] (List.replicate B true)) = 1 ↔
      (v.val = 0 → (recordBytes previous).all (!·) = true) ∧
      RAMBoundary.checkAt hB messages v (fun i ↦ (RAMSort.parsedSlot hw (block i)).record) ∧
      (S ≤ v.val+1 → (recordBytes sent).all (!·) = true) := by
  let hp := decide (0 < v.val)
  let hs := decide (v.val+1 < S)
  have hc := path_count hp hs previous sent (List.ofFn block)
  simp only [List.length_ofFn] at hc
  have hedges : (if hs then some (RAMSort.parsedSlot hw sent).record else none) =
      (if v.val+1 < S then some (RAMBoundary.outgoing messages v) else none) := by
    by_cases he : v.val+1 < S <;> simp [hs, he, hsent]
  dsimp only
  rw [hc, Bool.toNat_eq_one, decision_scan hw, hprev, hedges]
  simp only [Bool.and_eq_true, Bool.or_eq_true, hp, hs, decide_eq_true_eq, RAMBoundary.scan_spec hB]
  grind

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorDispatch
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorEnds

open BurstRAM

variable {K : Type}

theorem dispatch_runs [DecidableEq K] {d : ℕ} (src tmp : K) (hne : src ≠ tmp)
    (body : Bool → Bool → FiniteRoutine K) (s : Stacks K) (v : Word d)
    (hv : s src = BurstRAM.wordBits v) (ht : s tmp = []) {n : ℕ} {out : Stacks K}
    (hb : (body (decide (v.val + 1 < 2 ^ d)) (decide (0 < v.val))).Runs n s out) :
    (dispatch src tmp body).Runs (4 * d + 3 + n) s out := by
  let r := (dispatch src tmp body).body
  let f := (decide (v.val + 1 < 2 ^ d), decide (0 < v.val))
  have he := (word_run src tmp hne s v hv ht).lift id Function.injective_id
    (fun q ↦ some (Sum.inl q)) s (target := r.standalone)
    (by intro q h; cases q <;> first | rfl | contradiction)
  have hframe : installStacks id s s = s := funext fun i ↦ installStacks_at Function.injective_id s s i
  rw [hframe] at he
  have hj : StackStep r.standalone (some (.inl (.done f.1 f.2))) s
      (some (.inr ⟨f, (body f.1 f.2).body.entry⟩)) s := .goto rfl
  have hrun := hb.link r (fun q ↦ .inr ⟨f, q⟩) none (fun _ ↦ rfl)
  rw [show 4 * d + 3 + n = (4 * d + 2) + (n + 1) by omega]
  exact he.trans (.cons hj hrun)

end RAMTape.SuccessorEnds

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSiteTerminal
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteTerminal

open BurstRAM Boundary RAMBoundary

variable {K : Type} [DecidableEq K]

private theorem branch_runs (ports : Boundary.Port → K) (hi : Function.Injective ports) (flags : K)
    (hf : ∀ j, ports j ≠ flags) (hp hs : Bool) (s : Stacks K) {w : ℕ} (prev sent : RawSlot w)
    (xs : List (RawSlot w)) (hb : ∀ j, s (ports j) = inputs prev sent xs j) :
    (branch ports flags hs hp).Runs (Boundary.work hp hs xs.length w+1) s
      (Function.update (after ports s hp hs prev sent xs) flags
        (decision hp hs prev sent xs :: s flags)) := by
  let r := (branch ports flags hs hp).body
  have h := (Boundary.runs hp hs prev sent xs).lift ports hi some s (target := r.standalone)
    (by intro q hq; cases q <;> first | rfl | contradiction)
  have hin := installStacks_eq hi s (inputs prev sent xs) hb
  change StackRuns r.standalone _ (some .start) (installStacks ports s (inputs prev sent xs))
    (some (.done (decision hp hs prev sent xs))) (after ports s hp hs prev sent xs) at h
  rw [hin] at h
  have endFlag : after ports s hp hs prev sent xs flags = s flags := installStacks_outside _ _ hf
  have push := StackStep.push (s := after ports s hp hs prev sent xs) (code := r.standalone)
    (q := some (.done (decision hp hs prev sent xs)))
    (show r.standalone (some (.done _)) = .push flags (decision hp hs prev sent xs) none from rfl)
  rw [endFlag] at push
  exact h.trans (.cons push (.nil ..))

private theorem verdicts_count (flags : K) (c : ℕ → Stacks K → ℕ) (extra : ℕ)
    (xs : List Bool) (s : Stacks K) (hf : s flags = xs) :
    (verdicts flags).body.count c (extra+xs.length+2) s = (xs.all id).toNat := by
  induction xs generalizing s extra with
  | nil =>
    change (verdicts flags).body.countFrom c ((extra+1)+1) (some none) s = 1
    change (verdicts flags).body.countFrom c (extra+1) (some (if (s flags).head?.isNone then some true else
      if (s flags).head? = some true then none else some false)) _ = _
    rw [hf]; rfl
  | cons b xs ih =>
    rw [List.length_cons, show extra+(xs.length+1)+2 = (extra+xs.length+2)+1 by omega]
    change (verdicts flags).body.countFrom c ((extra+xs.length+2)+1) (some none) s = _
    change (verdicts flags).body.countFrom c (extra+xs.length+2) (some (if (s flags).head?.isNone then
      some true else if (s flags).head? = some true then none else some false))
      (Function.update s flags (s flags).tail) = _
    rw [hf]
    cases b with
    | false => rfl
    | true => exact ih extra (Function.update s flags xs) (Function.update_self ..)

private theorem verdicts_total (flags : K) (c : ℕ → Stacks K → Prop) (extra : ℕ)
    (xs : List Bool) (s : Stacks K) (hf : s flags = xs) :
    (verdicts flags).body.AllStops c (extra+xs.length+2) s := by
  induction xs generalizing s extra with
  | nil =>
    change (verdicts flags).body.AllStopsFrom c ((extra+1)+1) (some none) s
    change (verdicts flags).body.AllStopsFrom c (extra+1) (some (if (s flags).head?.isNone then some true else
      if (s flags).head? = some true then none else some false)) _
    rw [hf]; trivial
  | cons b xs ih =>
    rw [List.length_cons, show extra+(xs.length+1)+2 = (extra+xs.length+2)+1 by omega]
    change (verdicts flags).body.AllStopsFrom c ((extra+xs.length+2)+1) (some none) s
    change (verdicts flags).body.AllStopsFrom c (extra+xs.length+2) (some (if (s flags).head?.isNone then
      some true else if (s flags).head? = some true then none else some false))
      (Function.update s flags (s flags).tail)
    rw [hf]
    cases b with
    | false => trivial
    | true => exact ih extra (Function.update s flags xs) (Function.update_self ..)

theorem steps_le (d w B : ℕ) (v : Word d) (flags : List Bool) :
    steps d w B v flags ≤ flags.length + 4*d + 96*(B+1)*(w+1) + 7 := by
  have h := Boundary.work_le (decide (0<v.val)) (decide (v.val+1<2^d)) B w
  unfold steps
  omega

variable (ports : Boundary.Port → K) (hi : Function.Injective ports) (addr tmp flags : K)
  (hat : addr ≠ tmp) (hf : ∀ j, ports j ≠ flags) {w d : ℕ} (prev sent : RawSlot w)
  (xs : List (RawSlot w)) (v : Word d) (s : Stacks K)
  (ha : s addr = BurstRAM.wordBits v) (ht : s tmp = []) (hb : ∀ j, s (ports j) = inputs prev sent xs j)

include hi hat hf ha ht hb

theorem count (c : ℕ → Stacks K → ℕ) (extra : ℕ) :
    (routine ports addr tmp flags).body.count c (extra + steps d w xs.length v (s flags)) s =
      (decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent xs && (s flags).all id).toNat := by
  let hp := decide (0<v.val)
  let hs := decide (v.val+1<2^d)
  let b := decision hp hs prev sent xs
  let out := Function.update (after ports s hp hs prev sent xs) flags (b :: s flags)
  have h := SuccessorEnds.dispatch_runs addr tmp hat (branch ports flags) s v ha ht
    (branch_runs ports hi flags hf hp hs s prev sent xs hb)
  rw [show extra+steps d w xs.length v (s flags) =
    (extra+(b::s flags).length+2)+(4*d+3+(Boundary.work hp hs xs.length w+1)) by simp [steps,hp,hs]; omega]
  change ((SuccessorEnds.dispatch addr tmp (branch ports flags)).body.followedBy (verdicts flags).body).count c _ s = _
  rw [Routine.count_followedBy, h.count_eq]
  exact verdicts_count flags c extra (b::s flags) out (Function.update_self ..)

theorem total (c : ℕ → Stacks K → Prop) (extra : ℕ) :
    (routine ports addr tmp flags).body.AllStops c (extra + steps d w xs.length v (s flags)) s := by
  let hp := decide (0<v.val)
  let hs := decide (v.val+1<2^d)
  let b := decision hp hs prev sent xs
  let out := Function.update (after ports s hp hs prev sent xs) flags (b :: s flags)
  have h := SuccessorEnds.dispatch_runs addr tmp hat (branch ports flags) s v ha ht
    (branch_runs ports hi flags hf hp hs s prev sent xs hb)
  rw [show extra+steps d w xs.length v (s flags) =
    (extra+(b::s flags).length+2)+(4*d+3+(Boundary.work hp hs xs.length w+1)) by simp [steps,hp,hs]; omega]
  change ((SuccessorEnds.dispatch addr tmp (branch ports flags)).body.followedBy (verdicts flags).body).AllStops c _ s
  rw [Routine.allStops_followedBy, h.allStops_iff]
  exact verdicts_total flags c extra (b::s flags) out (Function.update_self ..)

end RAMTape.SiteTerminal

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortCompareBits
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMSort RAMBoundary TapeWord

private theorem order_fold (o : Ordering) (xs ys : List Bool) (h : xs.length = ys.length) :
    Boundary.Field.fold orderStep o xs ys = orderWith (value xs) (value ys) o := by
  induction xs generalizing ys o with
  | nil => cases ys <;> simp_all [Boundary.Field.fold, orderWith, value]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rw [Boundary.Field.fold, ih _ ys (Nat.succ.inj h)]
      rcases lt_trichotomy (value xs) (value ys) with hlt | he | hgt <;> cases x <;> cases y <;>
        simp [value, orderStep, orderWith] <;> grind

private theorem word_fold (s : WordState) (xs ys : List Bool) (h : xs.length = ys.length) :
    Boundary.Field.fold WordState.step s xs ys =
      ⟨xs.foldl SuccessorTags.advance s.lhs, ys.foldl SuccessorTags.advance s.rhs,
        Boundary.Field.fold orderStep s.ord xs ys⟩ := by
  induction xs generalizing ys s with
  | nil => cases ys <;> simp_all [Boundary.Field.fold]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rw [Boundary.Field.fold, ih _ ys (Nat.succ.inj h)]
      rfl

theorem wordState_spec {w : ℕ} (a b : Word w) :
    let s := Boundary.Field.fold WordState.step WordState.start (wordBits a) (wordBits b)
    SuccessorTags.finish s.lhs = SuccessorTags.Tag.ofNat a.val ∧
      SuccessorTags.finish s.rhs = SuccessorTags.Tag.ofNat b.val ∧
      s.ord = compare a.val b.val := by
  have h : (wordBits a).length = (wordBits b).length := by simp
  simp only [word_fold _ _ _ h, WordState.start, SuccessorTags.finish_fold, order_fold _ _ _ h, value_wordBits, true_and]
  simp only [orderWith, compareOfLessAndEq, compare]
  split_ifs <;> grind

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortDecision
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMBoundary RAMSort RAMSerialization SuccessorTags

theorem observe_fold {w : ℕ} (a b : RawSlot w) (i : Fin 5) :
    observe (Boundary.Field.fold WordState.step WordState.start (BurstRAM.wordBits (a i))
      (BurstRAM.wordBits (b i))) = expected a b i := by
  obtain ⟨hl,hr,ho⟩ := wordState_spec (a i) (b i)
  simp only [observe, expected, hl, hr, ho]

private theorem tags (n : ℕ) :
    used (Tag.ofNat n) = decide (0 < n ∧ n ≤ 3) ∧
    (probe (Tag.ofNat n)).toNat = (if 1 < n then 1 else 0) ∧
    (Tag.ofNat n = .zero ↔ n = 0) := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | n + 4 =>
    rw [Tag.ofNat_large (by omega)]
    simp [used, probe]

private theorem chooseOrder_compare (a b : ℕ) (tie : Bool) :
    chooseOrder (compare a b) tie = WordCompare.lexBit a b tie := by
  rcases lt_trichotomy a b with hl | he | hg
  · simp [compare, compareOfLessAndEq, WordCompare.lexBit, chooseOrder, hl, hl.ne]
  · subst b; simp [compare, compareOfLessAndEq, WordCompare.lexBit, chooseOrder]
  · simp [compare, compareOfLessAndEq, WordCompare.lexBit, chooseOrder, not_lt_of_gt hg, hg.ne']

/-- On an arbitrary five-word tuple the scan compares the parsed slots,
including the parser's empty value for unknown tags. -/
theorem leDecision_eq {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    leDecision (expected a b) = decide (parsedSlot hw a ≤ parsedSlot hw b) := by
  rw [← compareSlots_result, ← compareWords_eq hw a b, WordCompare.compareWords_lex]
  simp only [leDecision, expected, chooseOrder_compare, (tags _).1, (tags _).2.1, decide_eq_true_eq]
  have tail : WordCompare.lexBit (a 2).val (b 2).val true = decide (a 2 ≤ b 2) := by
    by_cases he : (a 2).val = (b 2).val
    · simp [WordCompare.lexBit, he, show a 2 ≤ b 2 from Nat.le_of_eq he]
    · by_cases hl : (a 2).val < (b 2).val
      · simp [WordCompare.lexBit, he, hl, show a 2 ≤ b 2 from hl.le]
      · simp [WordCompare.lexBit, he, hl, show ¬a 2 ≤ b 2 from fun h ↦ by
          change (a 2).val ≤ (b 2).val at h; omega]
  rw [tail]

theorem canonical_iff {w : ℕ} (hw : 2 ≤ w) (a : RawSlot w) :
    canonical (fun i ↦ Tag.ofNat (a i).val) = true ↔ ∃ r, (recordFormat hw).words r = a := by
  simp only [canonical, (tags _).1, (tags _).2.2, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · have ht : (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by omega
      rcases ht with hi | hr | hw'
      · exact ⟨some ⟨.init,a 1,a 2,a 3,a 4⟩, funext fun i ↦ by fin_cases i <;> first | rfl | exact Fin.ext hi.symm⟩
      · exact ⟨some ⟨.read,a 1,a 2,a 3,a 4⟩, funext fun i ↦ by fin_cases i <;> first | rfl | exact Fin.ext hr.symm⟩
      · exact ⟨some ⟨.write,a 1,a 2,a 3,a 4⟩, funext fun i ↦ by fin_cases i <;> first | rfl | exact Fin.ext hw'.symm⟩
    · exact ⟨none, funext fun j ↦ Fin.ext (h j).symm⟩
  · rintro ⟨_ | ⟨kind,a',v,c,j⟩, rfl⟩
    · exact Or.inr (fun _ ↦ rfl)
    · left
      cases kind with
      | init => change 0 < 1 ∧ 1 ≤ 3; decide
      | read => change 0 < 2 ∧ 2 ≤ 3; decide
      | write => change 0 < 3 ∧ 3 ≤ 3; decide

theorem equalDecision_eq {w : ℕ} (a b : RawSlot w) :
    equalDecision (expected a b) = decide (a = b) := by
  apply decide_eq_decide.mpr
  change (∀ i, compare (a i).val (b i).val = .eq) ↔ a = b
  simp only [compare_eq_iff_eq]
  exact ⟨fun h ↦ funext fun i ↦ Fin.ext (h i), fun h i ↦ h ▸ rfl⟩

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortGatherWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

namespace WordMove

private theorem update_bank (block width back dest val : List Bool) (p : Port) :
    Function.update (bank block width back dest) p val = match p with
      | .block => bank val width back dest
      | .width => bank block val back dest
      | .widthBack => bank block width val dest
      | .dest => bank block width back val := by
  funext j
  cases p <;> cases j <;> rfl

private theorem collect (data tail back dst : List Bool) :
    StackRuns code (4 * data.length + 1) .tick
      (bank (data ++ tail) (List.replicate data.length true) back dst)
      .rewind (bank tail [] (List.replicate data.length true ++ back) (data.reverse ++ dst)) := by
  induction data generalizing back dst with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.nil_append, List.reverse_nil,
      List.replicate_zero]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_bank])
    exact .nil ..
  | cons b bs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.cons_append, List.reverse_cons,
      List.append_assoc]
    rw [List.replicate_succ (n := bs.length)]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_bank])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_bank])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_bank])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_bank])
    have hr := ih (true :: back) (b :: dst)
    rw [← List.singleton_append (x := true), ← List.append_assoc, ← List.replicate_succ', List.replicate_succ] at hr
    exact hr

private theorem restore (block width dest : List Bool) (n : ℕ) :
    StackRuns code (2*n+1) .rewind (bank block width (List.replicate n true) dest) .done
      (bank block (List.replicate n true ++ width) [] dest) := by
  induction n generalizing width with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_bank])
    exact .nil ..
  | succ n ih =>
    rw [Nat.mul_succ, List.replicate_succ (n := n)]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_bank])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_bank])
    have hr := ih (true :: width)
    rw [← List.singleton_append (x := true), ← List.append_assoc, ← List.replicate_succ', List.replicate_succ] at hr
    exact hr

theorem runs (s : Stacks Port) (data tail : List Bool)
    (hb : s .block = data ++ tail) (hw : s .width = List.replicate data.length true)
    (ht : s .widthBack = []) :
    StackRuns code (6*data.length+2) .tick s .done
      (Function.update (Function.update s .block tail) .dest (data.reverse ++ s .dest)) := by
  have h₁ := collect data tail [] (s .dest)
  have h₂ := restore tail [] (data.reverse ++ s .dest) data.length
  simp only [List.append_nil] at h₁ h₂
  have hs : bank (data ++ tail) (List.replicate data.length true) [] (s .dest) = s := by
    funext p
    cases p <;> simp [bank, hb, hw, ht]
  have hu : bank tail (List.replicate data.length true) [] (data.reverse ++ s .dest) =
      Function.update (Function.update s .block tail) .dest (data.reverse ++ s .dest) := by
    funext p
    cases p <;> simp [bank, hw, ht]
  rw [hs] at h₁
  rw [hu] at h₂
  convert h₁.trans h₂ using 1
  omega

end WordMove

private theorem injective_wordPorts (b : Buffer) : Function.Injective (wordPorts b) := by
  intro i j h
  cases b <;> cases i <;> cases j <;> first | rfl | cases h

theorem word_runs (b : Buffer) (s : Stacks Port) (data tail : List Bool)
    (hb : s .block = data ++ tail) (hw : s .width = List.replicate data.length true)
    (ht : s .widthBack = []) :
    (word b).Runs (6*data.length+2) s
      (Function.update (Function.update s .block tail) b.dest (data.reverse ++ s b.dest)) := by
  let small := s ∘ wordPorts b
  unfold word
  apply FiniteRoutine.runs_ofStackCode_framed (src := WordMove.code) (injective_wordPorts b)
    (normal := fun q => decide (q = .done)) (entry := .tick) (exit := .done) rfl rfl
    (fun q h => by have hq : q = .done := of_decide_eq_true h; subst q; rfl)
    (WordMove.runs small data tail hb hw ht) (fun _ => rfl)
  · intro i
    cases b <;> cases i <;> simp [wordPorts, Buffer.dest, small]
  · intro j hj
    simp [show j ≠ b.dest from Ne.symm (hj .dest), show j ≠ .block from Ne.symm (hj .block)]

end RAMTape.SortGather

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortGatherScan
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

open Routine

private theorem words_runs (b : Buffer) (w n : ℕ) (s : Stacks Port) (data tail : List Bool)
    (hlen : data.length = n*w) (hb : s .block = data ++ tail)
    (hw : s .width = List.replicate w true) (ht : s .widthBack = []) :
    (words b n).Runs (n*(6*w+2)+1) s
      (Function.update (Function.update s .block tail) b.dest (data.reverse ++ s b.dest)) := by
  induction n generalizing s data with
  | zero =>
    have hd : data = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst data
    simp only [List.nil_append] at hb
    simp only [words, Nat.zero_mul, Nat.zero_add, List.reverse_nil, List.nil_append, ← hb,
      Function.update_eq_self]
    exact runs_ret s
  | succ n ih =>
    let x := data.take w
    let xs := data.drop w
    have hs : x ++ xs = data := List.take_append_drop ..
    have hle : w ≤ data.length := by rw [hlen, Nat.succ_mul]; omega
    have hx : x.length = w := by simp [x, hle]
    have hxs : xs.length = n*w := by simp [xs, hlen, Nat.succ_mul]
    let mid := Function.update (Function.update s Port.block (xs ++ tail)) b.dest
      (x.reverse ++ s b.dest)
    have hm : s .block = x ++ (xs ++ tail) := by rw [← List.append_assoc, hs, hb]
    have first := word_runs b s x (xs++tail) hm (by rwa [hx]) ht
    have rest := ih mid xs hxs (by cases b <;> simp [mid, Buffer.dest])
      (by cases b <;> simp [mid, Buffer.dest, hw]) (by cases b <;> simp [mid, Buffer.dest, ht])
    have finish : Function.update (Function.update mid .block tail) b.dest (xs.reverse ++ mid b.dest) =
        Function.update (Function.update s .block tail) b.dest (data.reverse ++ s b.dest) := by
      rw [← hs, List.reverse_append, List.append_assoc]
      funext k
      cases b <;> cases k <;> simp [mid, Buffer.dest]
    rw [finish] at rest
    rw [hx] at first
    simpa only [words, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      FiniteRoutine.Runs.followedBy first rest

theorem skip_runs (w i : ℕ) (pre tail saved selected out : List Bool)
    (hlen : pre.length = i*(5*w)) :
    skip.Runs (i*(30*w+12)+1) (store w i (pre++tail) saved selected out)
      (store w 0 tail (pre.reverse++saved) selected out) := by
  induction i generalizing pre saved with
  | zero =>
    have h : pre = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst pre
    simp only [Nat.zero_mul, Nat.zero_add, List.nil_append, List.reverse_nil]
    exact Runs.popLoop_empty Port.offset (fun _ => true) (halt false) (words .skipped 5).body rfl
  | succ i ih =>
    let x := pre.take (5*w)
    let xs := pre.drop (5*w)
    have hs : x ++ xs = pre := List.take_append_drop ..
    have hle : 5*w ≤ pre.length := by rw [hlen, Nat.succ_mul i (5*w)]; omega
    have hx : x.length = 5*w := by simp [x, hle]
    have hxs : xs.length = i*(5*w) := by simp [xs, hlen, Nat.succ_mul]
    let start := store w (i+1) (pre++tail) saved selected out
    let one := store w i (pre++tail) saved selected out
    have head : start .offset = true :: List.replicate i true := List.replicate_succ
    have pop : Function.update start .offset (List.replicate i true) = one := by
      funext k
      cases k <;> rfl
    have hb := words_runs .skipped w 5 one x (xs++tail) hx
      (by change pre ++ tail = _; rw [← hs, List.append_assoc]) rfl rfl
    have hu : Function.update (Function.update one .block (xs++tail)) Buffer.skipped.dest
        (x.reverse ++ one Buffer.skipped.dest) = store w i (xs++tail) (x.reverse++saved) selected out := by
      funext k
      cases k <;> rfl
    rw [hu] at hb
    have rest := ih xs (x.reverse++saved) hxs
    have loop := Runs.popLoop_true_continue Port.offset (fun _ => true) (halt false)
      (words .skipped 5).body head rfl (by rw [pop]; exact hb) rest
    rw [show 1+(5*(6*w+2)+1)+(i*(30*w+12)+1) = (i+1)*(30*w+12)+1 by ring] at loop
    have hend : pre.reverse ++ saved = xs.reverse ++ (x.reverse ++ saved) := by
      rw [← hs, List.reverse_append, List.append_assoc]
    rw [hend]
    exact loop

theorem select_runs (w i : ℕ) (data tail saved selected out : List Bool)
    (hlen : data.length = 5*w) :
    select.Runs (30*w+11) (store w i (data++tail) saved selected out)
      (store w i tail saved (data.reverse++selected) out) := by
  have h := words_runs .selected w 5 (store w i (data++tail) saved selected out) data tail hlen
    rfl rfl rfl
  have he : Function.update (Function.update (store w i (data++tail) saved selected out)
      .block tail) Buffer.selected.dest (data.reverse ++ selected) = store w i tail saved
      (data.reverse++selected) out := by
    funext k
    cases k <;> rfl
  change select.Runs _ _ (Function.update _ Buffer.selected.dest (data.reverse ++ selected)) at h
  rw [he, show 5*(6*w+2)+1 = 30*w+11 by ring] at h
  exact h

end RAMTape.SortGather

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortGather
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

open Routine

private theorem set_block (w i : ℕ) (block saved selected out val : List Bool) :
    Function.update (store w i block saved selected out) .block val =
      store w i val saved selected out := by funext k; cases k <;> rfl

private theorem set_output (w i : ℕ) (block saved selected out val : List Bool) :
    Function.update (store w i block saved selected out) .output val =
      store w i block saved selected val := by funext k; cases k <;> rfl

private theorem set_saved (w i : ℕ) (block saved selected out val : List Bool) :
    Function.update (store w i block saved selected out) .saved val =
      store w i block val selected out := by funext k; cases k <;> rfl

private theorem set_recordBack (w i : ℕ) (block saved selected out val : List Bool) :
    Function.update (store w i block saved selected out) .recordBack val =
      store w i block saved val out := by funext k; cases k <;> rfl

private theorem emitRecord_runs (w i : ℕ) (block saved data out : List Bool) :
    emitRecord.Runs (3*data.length+1) (store w i block saved data out)
      (store w i (data.reverse++block) saved [] (data.reverse++out)) := by
  induction data generalizing block out with
  | nil =>
    exact Runs.popLoop_empty Port.recordBack (fun _ => true) (emit false) (emit true) rfl
  | cons b bs ih =>
    have pushB := runs_push Port.block b (store w i block saved bs out)
    have pushO := runs_push Port.output b (store w i (b::block) saved bs out)
    simp only [set_block, set_output, store] at pushB pushO
    have he := pushB.followedBy pushO
    have hh := Runs.popLoop_continue Port.recordBack (fun _ => true) (emit false) (emit true)
      (s := store w i block saved (b::bs) out) rfl rfl
      (by rw [set_recordBack]; cases b <;> exact he) (ih (b::block) (b::out))
    rw [show 1+(1+1)+(3*bs.length+1) = 3*(bs.length+1)+1 by omega] at hh
    simpa only [emitRecord, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.length_cons] using hh

private theorem rewindPrefix_runs (w i : ℕ) (block saved selected out : List Bool) :
    rewindPrefix.Runs (2*saved.length+1) (store w i block saved selected out)
      (store w i (saved.reverse++block) [] selected out) := by
  induction saved generalizing block with
  | nil =>
    exact Runs.popLoop_empty Port.saved (fun _ => true) (push Port.block false) (push Port.block true) rfl
  | cons b bs ih =>
    have hp := runs_push Port.block b (store w i block bs selected out)
    simp only [set_block, store] at hp
    have hh := Runs.popLoop_continue Port.saved (fun _ => true) (push Port.block false)
      (push Port.block true) (s := store w i block (b::bs) selected out) rfl rfl
      (by rw [set_saved]; cases b <;> exact hp) (ih (b::block))
    rw [show 1+1+(2*bs.length+1) = 2*(bs.length+1)+1 by omega] at hh
    simpa only [rewindPrefix, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.length_cons] using hh

theorem fetch_runs (w i : ℕ) (s : Stacks Port) (pre data tail : List Bool)
    (hp : pre.length = i*(5*w)) (hd : data.length = 5*w)
    (hb : s .block = pre ++ data ++ tail) (hi : s .offset = List.replicate i true)
    (hw : s .width = List.replicate w true) (ht : s .widthBack = [])
    (hs : s .saved = []) (hr : s .recordBack = []) :
    fetch.Runs (cost i w) s
      (Function.update (Function.update s .offset []) .output (data ++ s .output)) := by
  have h₁ := skip_runs w i pre (data++tail) [] [] (s .output) hp
  have h₂ := select_runs w 0 data tail pre.reverse [] (s .output) hd
  have h₃ := emitRecord_runs w 0 tail pre.reverse data.reverse (s .output)
  have h₄ := rewindPrefix_runs w 0 (data++tail) pre.reverse [] (data++s .output)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂ h₃ h₄
  have h := ((FiniteRoutine.Runs.followedBy h₁ h₂).followedBy h₃).followedBy h₄
  have hstart : store w i (pre ++ (data ++ tail)) [] [] (s .output) = s := by
    funext k
    cases k <;> simp [store, hb, hi, hw, ht, hs, hr, List.append_assoc]
  have hend : store w 0 (pre ++ (data ++ tail)) [] [] (data++s .output) =
      Function.update (Function.update s .offset []) .output (data++s .output) := by
    funext k
    cases k <;> simp [store, hb, hw, ht, hs, hr, List.append_assoc]
  rw [hstart, hend, hp, hd] at h
  unfold fetch
  convert h using 1
  unfold cost
  ring

open RAMSerialization

end RAMTape.SortGather

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortOffsetsCode
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOffsets

open BurstRAM UnaryWord TapeWord

private theorem set_store (w x u t f v : List Bool) (k : Port) :
    Function.update (store w x u t f) k v = match k with
      | .width => store v x u t f
      | .index => store w v u t f
      | .unary => store w x v t f
      | .tmp => store w x u v f
      | .again => store w x u t v := by
  funext j; cases k <;> cases j <;> simp [store]

private theorem alloc_run (n : ℕ) (x t : List Bool) :
    StackRuns code (3*n+1) .init (store (ones n) x [] t [])
      .restoreWidth (store [] (zeros n ++ x) [] (ones n ++ t) []) := by
  induction n generalizing x t with
  | zero => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact .nil ..
  | succ n ih =>
    simp only [Nat.mul_succ]
    change StackRuns code _ _ (store (true :: ones n) x [] t []) _ _
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    simpa only [zeros, ones, List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (false :: x) (true :: t)

private theorem width_run (n : ℕ) (w x : List Bool) :
    StackRuns code (2*n+2) .restoreWidth (store w x [] (ones n) []) .done
      (store (ones n ++ w) x [] [] [true]) := by
  induction n generalizing w with
  | zero => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact .nil ..
  | succ n ih =>
    rw [show 2*(n+1)+2 = (2*n+2)+1+1 by omega]
    change StackRuns code _ _ (store w x [] (true :: ones n) []) _ _
    rw [show ones (n+1) ++ w = ones n ++ true :: w by
      simp [ones, List.replicate_succ', List.append_assoc]]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact ih (true :: w)

/-- Initialize from the supplied width. -/
theorem initialize_run (h : ℕ) :
    StackRuns code (5*h+3) .init (store (ones h) [] [] [] []) .done
      (store (ones h) (wordBits (0 : Word h)) [] [] [true]) := by
  have h₁ := alloc_run h [] []
  have h₂ := width_run h [] (zeros h)
  simp only [List.append_nil] at h₁ h₂
  simpa only [zeros_wordBits, show 3*h+1+(2*h+2) = 5*h+3 by omega] using h₁.trans h₂

private theorem scan_run (carry : Bool) (w x u t : List Bool) :
    StackRuns code (2*x.length+1) (.add carry) (store w x u t [])
      (.restore (incScan carry x).2) (store w [] u ((incScan carry x).1.reverse ++ t) []) := by
  induction x generalizing carry t with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, incScan, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact ih (b && carry) ((b ^^ carry) :: t)

private theorem restore_run (ov : Bool) (w x u t : List Bool) :
    StackRuns code (2*t.length+3) (.restore ov) (store w x u t []) .done
      (store w (t.reverse ++ x) (true :: u) [] [!ov]) := by
  induction t generalizing x with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact .nil ..
  | cons b t ih =>
    rw [show 2*(b::t).length+3 = (2*t.length+3)+1+1 by simp [Nat.mul_succ]]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact ih (b :: x)

/-- Advance both counters and set the continuation flag from the binary carry out. -/
theorem advance_run (w x u : List Bool) :
    StackRuns code (4*x.length+4) (.add true) (store w x u [] []) .done
      (store w (incScan true x).1 (true :: u) [] [!(incScan true x).2]) := by
  have h₁ := scan_run true w x u []
  have h₂ := restore_run (incScan true x).2 w [] u (incScan true x).1.reverse
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse, incScan_length] at h₁ h₂
  simpa only [show 2*x.length+1+(2*x.length+3) = 4*x.length+4 by omega] using h₁.trans h₂

private theorem clear_unary (w u : List Bool) :
    StackRuns code (u.length+1) .clearUnary (store w [] u [] []) .done (store w [] [] [] []) := by
  induction u with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact .nil ..
  | cons b u ih => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact ih

/-- Clear both counters after the final row. -/
theorem clear_run (w x u : List Bool) :
    StackRuns code (x.length+u.length+2) .clearIndex (store w x u [] []) .done (store w [] [] [] []) := by
  induction x with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); simpa using clear_unary w u
  | cons b x ih =>
    rw [show (b::x).length+u.length+2 = (x.length+u.length+2)+1 by simp; omega]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact ih

end RAMTape.SortOffsets

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortOffsets
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOffsets

open BurstRAM UnaryWord TapeWord

variable {K : Type}

variable [DecidableEq K]

private theorem part_run {q : Phase} (hq : q ≠ .done) {s t : Stacks Port} {m : ℕ}
    (run : StackRuns code m q s .done t) (data : Stacks K) :
    (part q).Runs m (Sum.elim data s) (Sum.elim data t) := by
  apply FiniteRoutine.runs_ofStackCode_framed Sum.inr_injective (normal := (· == .done))
    (by simpa using hq) rfl (fun u h => by simp only [beq_iff_eq] at h; subst u; rfl) run
  · intro; rfl
  · intro; rfl
  · intro p hp; cases p with
    | inl k => rfl
    | inr k => exact (hp k rfl).elim

private theorem pop_flag (data : Stacks K) (h i : ℕ) (b : Bool) :
    Function.update (row data h i [b]) (.inr Port.again) [] = row data h i [] := by
  funext p; cases p with
  | inl k => simp [row]
  | inr p => cases p <;> simp [row, store]

private theorem ofNat_val {h i : ℕ} (hi : i < 2^h) :
    (Fin.ofNat (2^h) i).val = i := Nat.mod_eq_of_lt hi

omit [DecidableEq K] in
private theorem visit_eq_row (data : Stacks K) {h i : ℕ} (hi : i < 2^h) :
    visit data ⟨i,hi⟩ = row data h i [] := by
  simp only [visit, row, show Fin.ofNat (2^h) i = ⟨i,hi⟩ from Fin.ext (ofNat_val hi)]

private theorem advance {h i : ℕ} (hi : i < 2^h) (data : Stacks K) :
    (part (.add true)).Runs (4*h+4) (row data h i [])
      (row data h (i+1) [decide (i+1 < 2^h)]) := by
  let x := wordBits (Fin.ofNat (2^h) i)
  have hx : x.length = h := length_wordBits _
  have hv : value x = i := (value_wordBits _).trans (ofNat_val hi)
  have hl : (incScan true x).1.length = h := (incScan_length ..).trans hx
  have ha := incScan_value true x
  rw [hx, hv, Bool.toNat_true] at ha
  have hsmall := value_lt (incScan true x).1
  rw [hl] at hsmall
  have ho : (!(incScan true x).2) = decide (i+1 < 2^h) := by
    cases hh : (incScan true x).2 <;> simp [hh] at ha ⊢ <;> omega
  have hout : (incScan true x).1 = wordBits (Fin.ofNat (2^h) (i+1)) := by
    apply eq_of_length_value (hl.trans (length_wordBits _).symm)
    rw [value_wordBits]
    change value (incScan true x).1 = (i+1) % (2^h)
    cases hh : (incScan true x).2
    · simp only [hh, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at ha
      rw [← ha, Nat.mod_eq_of_lt hsmall]
    · simp only [hh, Bool.toNat_true, Nat.mul_one] at ha
      have he : i+1 = 2^h := by omega
      rw [he, Nat.mod_self]
      omega
  have hr := part_run (by decide : Phase.add true ≠ .done) (advance_run (ones h) x (ones i)) data
  simpa only [hx, hout, ho, row, ones, List.replicate_succ] using hr

private theorem loop_run (body : FiniteRoutine (K ⊕ Port)) (data : ℕ → Stacks K) (h T : ℕ)
    (bodyRun : ∀ i : Fin (2^h), ∃ t ≤ T,
      body.Runs t (visit (data i.val) i) (visit (data (i.val+1)) i))
    (m i : ℕ) (hs : m+i = 2^h) :
    ∃ t ≤ m*(T+4*h+5)+2, (loop body).Runs t
      (row (data i) h i [decide (i < 2^h)]) (row (data (2^h)) h (2^h) []) := by
  induction m generalizing i with
  | zero =>
    have he : i = 2^h := by omega
    subst i
    simp only [Nat.lt_irrefl, decide_false, Nat.zero_mul, Nat.zero_add]
    refine ⟨2, le_rfl, ?_⟩
    apply Routine.Runs.popLoop_false_stop (.inr Port.again) id Routine.ret
      (body.followedBy (part (.add true))).body (s := row (data (2^h)) h (2^h) [false])
      (n := 1) rfl rfl
    rw [pop_flag]
    exact Routine.runs_ret _
  | succ m ih =>
    have hi : i < 2^h := by omega
    have hre : decide (i < 2^h) = true := decide_eq_true hi
    obtain ⟨t, ht, hb⟩ := bodyRun ⟨i,hi⟩
    simp only [visit_eq_row] at hb
    have ha := advance hi (data (i+1))
    have hr := hb.followedBy ha
    obtain ⟨s, hs', hr'⟩ := ih (i+1) (by omega)
    rw [hre]
    refine ⟨1+(t+(4*h+4))+s, ?_, ?_⟩
    · rw [Nat.succ_mul m]; omega
    · let hiBody := (body.followedBy (part (.add true))).body
      change (Routine.popLoop (.inr Port.again) id Routine.ret hiBody).Runs _ _ _ at hr' ⊢
      exact Routine.Runs.popLoop_true_continue (.inr Port.again) id Routine.ret hiBody
        (s := row (data i) h i [true]) (tail := []) (n := t+(4*h+4)) (m := s)
        (mid := row (data (i+1)) h (i+1) [decide (i+1 < 2^h)]) rfl rfl
        (by rw [pop_flag]; exact hr) hr'

/-- A traversal makes one callback for each physical row, in increasing order.
The additive charge per row is linear in its binary width and includes the
cleanup of the unary offsets after the last callback. -/
theorem runs (body : FiniteRoutine (K ⊕ Port)) (data : ℕ → Stacks K) (h T : ℕ)
    (bodyRun : ∀ i : Fin (2^h), ∃ t ≤ T,
      body.Runs t (visit (data i.val) i) (visit (data (i.val+1)) i)) :
    ∃ t ≤ 6*h+7 + 2^h*(T+4*h+6), (routine body).Runs t (idle (data 0) h) (idle (data (2^h)) h) := by
  have hinit : (part .init).Runs (5*h+3) (idle (data 0) h) (row (data 0) h 0 [true]) :=
    part_run (by decide : Phase.init ≠ .done) (initialize_run h) (data 0)
  obtain ⟨t, ht, hloop⟩ := loop_run body data h T bodyRun (2^h) 0 (by omega)
  rw [decide_eq_true (Nat.two_pow_pos _)] at hloop
  let x := wordBits (Fin.ofNat (2^h) (2^h))
  have hclear := part_run (by decide : Phase.clearIndex ≠ .done)
    (clear_run (ones h) x (ones (2^h))) (data (2^h))
  simp only [x, ones, length_wordBits, List.length_replicate] at hclear
  refine ⟨_, ?_, (hinit.followedBy hloop).followedBy hclear⟩
  rw [show T+4*h+6 = (T+4*h+5)+1 by omega, Nat.mul_succ]
  omega

end RAMTape.SortOffsets

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortSchedule
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortSchedule

open RAMSort Routine

variable {K : Type} [DecidableEq K]

private theorem copyPhase_run (s : Stacks K) (left a : ℕ) :
    copyPhase.Runs (5*a+2) (bank s left a 0) (bank s left a a) := by
  let registers : Tally.State Control
    | .remaining => left
    | .phase => a
    | _ => 0
  have h := Tally.copyAdd_runs Control.phase .stride .tmp (by decide) (by decide) (by decide) registers rfl
  apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> simp [bank, Tally.encode, registers, Function.update]
  · rintro (i|k) h
    · exact (h i rfl).elim
    · rfl

private theorem change_left (s : Stacks K) (left next a j : ℕ) :
    Function.update (bank s left a j) (.inl .remaining) (List.replicate next true) = bank s next a j := by
  funext k; rcases k with c | k; cases c <;> simp [bank]; simp [bank]

private theorem change_stride (s : Stacks K) (left a j next : ℕ) :
    Function.update (bank s left a j) (.inl .stride) (List.replicate next true) = bank s left a next := by
  funext k; rcases k with c | k; cases c <;> simp [bank]; simp [bank]

private theorem incPhase_run (s : Stacks K) (left a : ℕ) :
    (push (Sum.inl Control.phase) true).Runs 1 (bank s left a 0) (bank s left (a+1) 0) := by
  convert runs_push (Sum.inl Control.phase) true (bank s left a 0) using 1
  funext i; rcases i with c | k; cases c <;> simp [bank, List.replicate_succ]; simp [bank]

variable (layer : FiniteRoutine (Port K))

variable {X : Type*} {b : ℕ} (view : X → Stacks K) (next : X → Stage b → X) (limit : ℕ)

private theorem Visits.split {b : ℕ} {layer : FiniteRoutine (Port K)} {limit : ℕ}
    (ls rs : List (Stage b)) {x z : Stacks K} (h : Visits layer limit (ls++rs) x z) :
    ∃ y, Visits layer limit ls x y ∧ Visits layer limit rs y z := by
  induction ls generalizing x with
  | nil => exact ⟨x, .nil _, h⟩
  | cons s ss ih =>
    cases h with
    | cons ht run rest =>
      obtain ⟨y, first, tail⟩ := ih rest
      exact ⟨y, .cons ht run first, tail⟩

private theorem traceStrides {b limit : ℕ} (a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a)
    {x z : Stacks K} (h : Visits layer limit (strides b a ha k hk) x z) :
    ∃ t ≤ k*(limit+1)+1, (eachStride layer).Runs t (bank x (b-a) a k) (bank z (b-a) a 0) := by
  induction k generalizing x with
  | zero =>
    cases h
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body
      (s := bank z (b-a) a 0) rfl⟩
  | succ k ih =>
    cases h with
    | @cons _ _ _ y _ u hu hc rest =>
      obtain ⟨t, ht, tail⟩ := ih (by omega) rest
      simp only [eachStride, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at tail
      have hh : bank x (b-a) a (k+1) (.inl .stride) = true :: List.replicate k true := List.replicate_succ
      have run := Runs.popLoop_true_continue (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body hh rfl
        (by rw [change_stride]; exact hc) tail
      refine ⟨_, ?_, run⟩
      rw [Nat.succ_mul]
      omega

private theorem phases_future (b a k : ℕ) (h : a+k ≤ b) :
    phases b a (by omega) ++ future b a k h = phases b (a+k) h := by
  induction k generalizing a with
  | zero => simp [future]
  | succ k ih =>
    rw [future, ← List.append_assoc, ← phases]
    simpa only [Nat.add_assoc, Nat.add_comm 1 k] using ih (a+1) (by omega)

private theorem traceFuture {b limit : ℕ} (a k : ℕ) (hk : a+k=b) {x z : Stacks K}
    (h : Visits layer limit (future b a k hk.le) x z) :
    ∃ t ≤ k*((limit+6)*b+5)+1, (program layer).Runs t (bank x k a 0) (bank z 0 b 0) := by
  induction k generalizing a x with
  | zero =>
    cases h
    simp only [Nat.add_zero] at hk
    subst b
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body (s := bank z 0 a 0) rfl⟩
  | succ k ih =>
    rw [future] at h
    obtain ⟨y, first, rest⟩ := h.split _ _
    obtain ⟨t, ht, hstr⟩ := traceStrides layer (a+1) (by omega) (a+1) le_rfl first
    rw [show b-(a+1)=k by omega] at hstr
    have inc : (FiniteRoutine.ofRoutine (push (.inl Control.phase) true)).Runs 1
        (bank x k a 0) (bank x k (a+1) 0) := incPhase_run ..
    have body := (inc.followedBy (copyPhase_run x k (a+1))).followedBy hstr
    obtain ⟨v, hv, tail⟩ := ih (a+1) (by omega) rest
    simp only [program, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at tail
    have hh : bank x (k+1) a 0 (.inl .remaining) = true :: List.replicate k true := List.replicate_succ
    have run := Runs.popLoop_true_continue (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body hh rfl (by rw [change_left]; exact body) tail
    refine ⟨_, ?_, run⟩
    have hbound : 1+(1+(5*(a+1)+2)+((a+1)*(limit+1)+1)) ≤ (limit+6)*b+5 := calc
      _ = (limit+6)*(a+1)+5 := by ring
      _ ≤ _ := by gcongr; omega
    rw [Nat.succ_mul k]
    omega

/-- Each callback need only run on the state it actually receives. -/
theorem runs_of_visits {b limit : ℕ} {x z : Stacks K} (h : Visits layer limit (phases b b le_rfl) x z) :
    ∃ t ≤ b*((limit+6)*b+5)+1, (program layer).Runs t (bank x b 0 0) (bank z 0 b 0) := by
  have eq : future b 0 b (by omega) = phases b b le_rfl := by
    simpa only [phases, List.nil_append, Nat.zero_add] using phases_future b 0 b (by omega)
  apply traceFuture layer 0 b (by omega)
  rwa [eq]

/-- Compose stage computations that consume a chronological suffix of the
incident stream. Local stages take an empty prefix. The final stage returns
whatever tail the caller placed after the sorting fields. -/
theorem Visits.of_stream {b limit : ℕ} (layer : FiniteRoutine (Port K)) {A : Type*}
    (data : A → List Bool → Stacks K) (update : A → Stage b → A) (field : Stage b → List Bool)
    (one : ∀ (x : A) (s : Stage b) (tail : List Bool), ∃ t ≤ limit,
      layer.Runs t (bank (data x (field s ++ tail)) (b-s.phase) s.phase s.stride)
        (bank (data (update x s) tail) (b-s.phase) s.phase s.stride))
    (ss : List (Stage b)) (x : A) (tail : List Bool) :
    Visits layer limit ss (data x (ss.flatMap field ++ tail)) (data (ss.foldl update x) tail) := by
  induction ss generalizing x with
  | nil => exact .nil _
  | cons s ss ih =>
    obtain ⟨t, ht, h⟩ := one x s (ss.flatMap field ++ tail)
    rw [List.flatMap_cons, List.append_assoc]
    exact .cons ht h (ih (update x s))

end RAMTape.SortSchedule

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.EvaluatorInputBank
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator.InputBank

open RAMTape

variable {K : Type} [DecidableEq K]

private theorem put_raw (raw raw' : List Bool) (bank : Stacks K) :
    Function.update (frame raw bank) none raw' = frame raw' bank := by
  funext k
  cases k <;> simp [frame]

private theorem put_port (raw bs : List Bool) (bank : Stacks K) (k : K) :
    Function.update (frame raw bank) (some k) bs = frame raw (Function.update bank k bs) := by
  funext j
  cases j with
  | none => simp [frame]
  | some i => by_cases h : i = k <;> simp [frame, h]

private theorem read_tagged (k : K) (bits tail : List Bool) (bank : Stacks K) :
    (readField k).Runs (3*bits.length+1) (frame (tagged bits ++ tail) bank)
      (frame tail (Function.update bank k (bits.reverse ++ bank k))) := by
  induction bits generalizing bank with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [frame, tagged, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons, put_raw]
    exact .nil ..
  | cons b bits ih =>
    rw [show 3*(b::bits).length+1 = ((3*bits.length+1)+1)+1+1 by simp; omega]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [tagged, List.cons_append, frame, List.head?_cons, List.tail_cons, put_raw]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [frame, List.head?_cons, List.tail_cons, put_raw, Option.elim_some]
    apply StackRuns.cons (StackStep.push (code := (readField k).standalone) rfl)
    have h := ih (Function.update bank k (b::bank k))
    simp only [Function.update_self, Function.update_idem] at h
    simp only [frame, put_port, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h

/-- Reading one field consumes its terminator and leaves the next field at
the top of the input. It uses three instructions per bit and one for the tag. -/
theorem readField_runs (k : K) (bs tail : List Bool) (bank : Stacks K) :
    (readField k).Runs (3*bs.length+1) (frame (fieldBits bs ++ tail) bank)
      (frame tail (Function.update bank k (bs ++ bank k))) := by
  simpa [fieldBits] using read_tagged k bs.reverse tail bank

end Evaluator.InputBank

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortLayerDispatch
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerDispatch

private theorem set_bank (w j t v : List Bool) (p : Port) :
    Function.update (bank w j t) p v = match p with
      | .width => bank v j t
      | .stride => bank w v t
      | .tmp => bank w j v := by
  funext k
  cases p <;> cases k <;> rfl

private theorem scan_pairs (n h j : ℕ) (tmp : List Bool) :
    StackRuns code (3*n) .scanWidth (bank (marks (h+n)) (marks (j+n)) tmp)
      .scanWidth (bank (marks h) (marks j) (marks n ++ tmp)) := by
  induction n generalizing tmp with
  | zero => exact .nil ..
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_succ, Nat.add_succ]
    change StackRuns _ _ _ (bank (true :: marks (h+n)) (true :: marks (j+n)) tmp) _ _
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
    simpa only [marks, List.replicate_succ', List.append_assoc, List.singleton_append]
      using ih (true :: tmp)

private theorem restore_pairs (b : Bool) (n h j : ℕ) (tmp : List Bool) :
    StackRuns code (3*n+2) (.restore b)
      (bank (marks h) (marks j) (marks n ++ false :: tmp))
      .done (bank (marks (h+n)) (marks (j+n)) (b :: tmp)) := by
  induction n generalizing h j with
  | zero =>
    change StackRuns _ 2 _ (bank _ _ (false :: tmp)) _ _
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
    exact .nil ..
  | succ n ih =>
    rw [Nat.mul_succ, show 3*n+3+2 = (3*n+2)+1+1+1 by omega]
    change StackRuns _ _ _ (bank _ _ (true :: (marks n ++ false :: tmp))) _ _
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
    simpa only [marks, List.replicate_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using ih (h+1) (j+1)

private theorem scan_cross (h d : ℕ) (tmp : List Bool) :
    StackRuns code (6*h+4) .start (bank (marks h) (marks (d+h)) tmp)
      .done (bank (marks h) (marks (d+h)) (true :: tmp)) := by
  have pairs := scan_pairs h 0 d (false :: tmp)
  have restore := restore_pairs true h 0 d tmp
  simp only [Nat.zero_add] at pairs restore
  have finish : StackRuns code ((3*h+2)+1) .scanWidth
      (bank [] (marks d) (marks h ++ false :: tmp)) .done
      (bank (marks h) (marks (d+h)) (true :: tmp)) := by
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
    exact restore
  rw [show 6*h+4 = (3*h + ((3*h+2)+1))+1 by omega]
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
  exact pairs.trans finish

private theorem scan_local (j d : ℕ) (tmp : List Bool) :
    StackRuns code (6*j+6) .start (bank (marks (d+1+j)) (marks j) tmp)
      .done (bank (marks (d+1+j)) (marks j) (false :: tmp)) := by
  have pairs := scan_pairs j (d+1) 0 (false :: tmp)
  have restore := restore_pairs false j (d+1) 0 tmp
  simp only [Nat.zero_add] at pairs restore
  have finish : StackRuns code ((3*j+2)+1+1+1) .scanWidth
      (bank (true :: marks d) [] (marks j ++ false :: tmp)) .done
      (bank (marks (d+1+j)) (marks j) (false :: tmp)) := by
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
    exact restore
  rw [show 6*j+6 = (3*j + ((3*j+2)+1+1+1))+1 by omega]
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, Bool.false_ne_true, Option.some.injEq, ↓reduceIte])
  exact pairs.trans finish

variable {K : Type}

variable [DecidableEq K]

private theorem test_runs (ports : Port → K) (hp : Function.Injective ports)
    {h j n : ℕ} {b : Bool} (s : Stacks K) (hh : s (ports .width) = marks h)
    (hj : s (ports .stride) = marks j)
    (run : StackRuns code n .start (bank (marks h) (marks j) (s (ports .tmp)))
      .done (bank (marks h) (marks j) (b :: s (ports .tmp)))) :
    (test ports).Runs n s (Function.update s (ports .tmp) (b :: s (ports .tmp))) := by
  apply FiniteRoutine.runs_ofStackCode_framed hp (normal := (· == .done)) rfl rfl
    (fun q e => by simp only [beq_iff_eq] at e; subst q; rfl) run
  · intro p
    cases p <;> first | assumption | rfl
  · intro p
    cases p <;> simp [hp.eq_iff, bank, hh, hj]
  · intro k hk
    exact Function.update_of_ne (hk .tmp).symm ..

/-- Cross-site stride, including the equality boundary. -/
theorem cross_runs (ports : Port → K) (hp : Function.Injective ports)
    (cross sameSite : FiniteRoutine K) {s out : Stacks K} {h j t : ℕ}
    (hh : s (ports .width) = List.replicate h true)
    (hj : s (ports .stride) = List.replicate j true) (hc : h ≤ j)
    (hr : cross.Runs t s out) :
    (routine ports cross sameSite).Runs (6*h+5+t) s out := by
  have scan := scan_cross h (j-h) (s (ports .tmp))
  rw [Nat.sub_add_cancel hc] at scan
  have first := test_runs ports hp s hh hj scan
  let mid := Function.update s (ports .tmp) (true :: s (ports .tmp))
  have pick : (branch (ports .tmp) cross sameSite).Runs (t+1) mid out := by
    apply Routine.runs_popCase_true (ports .tmp) (Routine.halt false) sameSite.body cross.body (s := mid)
      (Function.update_self ..)
    simpa only [mid, Function.update_idem, Function.update_eq_self] using hr
  rw [show 6*h+5+t = (6*h+4)+(t+1) by omega]
  exact first.followedBy pick

/-- Strides strictly below the site's row width use its materialized block. -/
theorem local_runs (ports : Port → K) (hp : Function.Injective ports)
    (cross sameSite : FiniteRoutine K) {s out : Stacks K} {h j t : ℕ}
    (hh : s (ports .width) = List.replicate h true)
    (hj : s (ports .stride) = List.replicate j true) (hl : j < h)
    (hr : sameSite.Runs t s out) :
    (routine ports cross sameSite).Runs (6*j+7+t) s out := by
  have scan := scan_local j (h-j-1) (s (ports .tmp))
  rw [show h-j-1+1+j = h by omega] at scan
  have first := test_runs ports hp s hh hj scan
  let mid := Function.update s (ports .tmp) (false :: s (ports .tmp))
  have pick : (branch (ports .tmp) cross sameSite).Runs (t+1) mid out := by
    apply Routine.runs_popCase_false (ports .tmp) (Routine.halt false) sameSite.body cross.body (s := mid)
      (Function.update_self ..)
    simpa only [mid, Function.update_idem, Function.update_eq_self] using hr
  rw [show 6*j+7+t = (6*j+6)+(t+1) by omega]
  exact first.followedBy pick

end RAMTape.SortLayerDispatch

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRoutineTotalPorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.FiniteRoutine

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Transport the continuation predicate through the installed ports, at any control label. -/
theorem allStopsFrom_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → Prop) (n : ℕ) (q : Option r.State) (s : Stacks K) :
    (r.onPorts ports).body.AllStopsFrom c n q (installStacks ports base s) ↔
      r.body.AllStopsFrom (fun fuel out => c fuel (installStacks ports base out)) n q s := by
  induction n generalizing q s with
  | zero => cases q <;> rfl
  | succ n ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Routine.AllStopsFrom]
      have hcode : (r.onPorts ports).body.code q = (r.body.code q).rename ports id := rfl
      rw [hcode]
      cases r.body.code q <;> simp [installStacks_at hp, installStacks_update hp, ih]

/-- The local machine starts with exactly the caller's stacks at its named ports. -/
theorem allStops_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → Prop) (n : ℕ) :
    (r.onPorts ports).body.AllStops c n base ↔
      r.body.AllStops (fun fuel out => c fuel (installStacks ports base out)) n (base ∘ ports) := by
  have h := allStopsFrom_onPorts r ports hp base c n (some r.body.entry) (base ∘ ports)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end RAMTape.FiniteRoutine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.EvaluatorRoutineFrame
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.FiniteRoutine

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Exact continuation semantics on a disjoint set of named ports. -/
theorem countFrom_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → ℕ) (n : ℕ) (q : Option r.State) (s : Stacks K) :
    (r.onPorts ports).body.countFrom c n q (installStacks ports base s) =
      r.body.countFrom (fun fuel out => c fuel (installStacks ports base out)) n q s := by
  induction n generalizing q s with
  | zero => cases q <;> rfl
  | succ n ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Routine.countFrom]
      have hcode : (r.onPorts ports).body.code q = (r.body.code q).rename ports id := rfl
      rw [hcode]
      cases r.body.code q <;> simp [installStacks_at hp, installStacks_update hp, ih]

/-- The entry point of a framed routine can be invoked from an arbitrary caller state. -/
theorem count_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → ℕ) (n : ℕ) :
    (r.onPorts ports).body.count c n base =
      r.body.count (fun fuel out => c fuel (installStacks ports base out)) n (base ∘ ports) := by
  have h := countFrom_onPorts r ports hp base c n (some r.body.entry) (base ∘ ports)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end RAMTape.FiniteRoutine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.AffinePinIndex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace AffinePin.Index

open RAMTape EvaluatorRadixDivision

theorem decode_runs (xs : List Bool) : ∃ k ≤ 7*TapeWord.value xs + 6*xs.length+2,
    decode.Runs k (bank xs [] 0) (bank [] [] (TapeWord.value xs)) := by
  have rev := reverseOnto_runs (src := Port.bits) (dst := .high) (by decide)
    (bank xs [] 0) (bank [] xs.reverse 0) rfl (by simp [bank])
    (by intro j h h'; cases j <;> first | rfl | exact (h rfl).elim | exact (h' rfl).elim)
  obtain ⟨k,hk,hr⟩ := SortRowAddress.Unary.runs xs
  have dec : (SortRowAddress.Unary.routine.onPorts unaryPorts).Runs k (bank [] xs.reverse 0)
      (bank [] [] (TapeWord.value xs)) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by decide) hr
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · intro j hj; cases j <;> first | rfl | exact (hj .bits rfl).elim | exact (hj .out rfl).elim
  refine ⟨_, ?_, rev.followedBy dec⟩
  change 2*xs.length+1+k ≤ _
  omega

end AffinePin.Index

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP RAMTape InputReader SuccessorFields

/-- Scratch fields are empty on entry. The public length's tagged bits are consumed only
from the peek stack, leaving the original input untouched. -/
theorem readLength_runs (f : LengthField) (s : Stacks Port) (bs tail : List Bool)
    (hin : s (.peek .input) = Evaluator.InputBank.fieldBits bs ++ tail)
    (hb : s .bits = []) (hh : s .high = []) (hs : s .scratch = []) (hc : s (counter f) = []) :
    ∃ t ≤ 7*TapeWord.value bs + 9*bs.length+3, (readLength f).Runs t s
      (Function.update (Function.update s (.peek .input) tail) (counter f)
        (List.replicate (TapeWord.value bs) true)) := by
  let u := Function.update (Function.update s (.peek .input) tail) Port.bits bs
  let z := Function.update (Function.update s (.peek .input) tail) (counter f) (List.replicate (TapeWord.value bs) true)
  have raw := Evaluator.InputBank.readField_runs () bs tail (fun _ => [])
  have r : ((FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts readPorts).Runs
      (3*bs.length+1) s u := by
    apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed
      (by decide : Function.Injective readPorts) raw
    · intro k; cases k <;> first | exact hin | exact hb
    · intro k; cases k <;> simp [readPorts, u, Evaluator.InputBank.frame]
    · intro k hk
      have h₁ : k ≠ .peek .input := fun e => hk none e.symm
      have h₂ : k ≠ .bits := fun e => hk (some ()) e.symm
      simp [u, h₁, h₂]
  obtain ⟨t, ht, dec⟩ := AffinePin.Index.decode_runs bs
  have hd : (AffinePin.Index.decode.onPorts (decodePorts f)).Runs t u z := by
    apply AffinePin.Index.decode.runs_onPorts_framed
      (by cases f <;> decide : Function.Injective (decodePorts f)) dec
    · intro k; cases k <;> cases f <;> simp_all [u, decodePorts, counter, AffinePin.Index.bank]
    · intro k; cases k <;> cases f <;> simp_all [z, decodePorts, counter, AffinePin.Index.bank]
    · intro k hk
      have h₁ : k ≠ .bits := fun e => hk .bits e.symm
      have h₂ : k ≠ counter f := fun e => hk .index e.symm
      simp [z, u, h₁, h₂]
  exact ⟨_, by omega, r.followedBy hd⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortGatherPreserve
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

variable {K : Type}

variable [DecidableEq K]

theorem fetchPreserving_runs (ports : Port → K) (hp : Function.Injective ports) (index : K)
    (hdist : ∀ j, index ≠ ports j) (w i : ℕ) (s : Stacks K) (pre data tail : List Bool)
    (hpre : pre.length = i*(5*w)) (hdata : data.length = 5*w)
    (hb : s (ports .block) = pre ++ data ++ tail) (hi : s index = List.replicate i true)
    (ho : s (ports .offset) = []) (hw : s (ports .width) = List.replicate w true)
    (ht : s (ports .widthBack) = []) (hs : s (ports .saved) = []) (hr : s (ports .recordBack) = []) :
    (fetchPreserving ports index).Runs (5*i+2 + cost i w) s
      (Function.update s (ports .output) (data++s (ports .output))) := by
  let m := Function.update s (ports .offset) (List.replicate i true)
  have copy := SuccessorFields.prependCopy_runs index (ports .offset) (ports .widthBack)
    (hdist _) (hdist _) (hp.ne (by decide)) s ht
  rw [hi, ho, List.append_nil, List.length_replicate] at copy
  have neq (p : Port) (h : p ≠ .offset) : m (ports p) = s (ports p) :=
    Function.update_of_ne (hp.ne h) ..
  have run := fetch_runs w i (m ∘ ports) pre data tail hpre hdata
    ((neq _ (by decide)).trans hb) (Function.update_self ..) ((neq _ (by decide)).trans hw)
    ((neq _ (by decide)).trans ht) ((neq _ (by decide)).trans hs) ((neq _ (by decide)).trans hr)
  have lifted : (fetch.onPorts ports).Runs (cost i w) m
      (Function.update s (ports .output) (data++s (ports .output))) := by
    apply fetch.runs_onPorts_framed hp run (fun _ => rfl)
    · intro j
      cases j <;> simp [m, Function.comp_def, hp.eq_iff, ho]
    · intro j hj
      simp [m, Ne.symm (hj .output), Ne.symm (hj .offset)]
  exact FiniteRoutine.Runs.followedBy copy lifted

end RAMTape.SortGather

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortBoundary
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortBoundary

open EvaluatorRadixDivision (reverseOnto reverseOnto_runs)

private theorem injective_gatherPorts : Function.Injective gatherPorts := by
  intro i j h
  cases i <;> cases j <;> first | rfl | cases h

theorem splitCross_runs (n w : ℕ) (s : Stacks Port) (data tail : List Bool)
    (hlen : data.length = n*(5*w)) (hb : s .crossReceive = data ++ tail)
    (hc : s .crossSend = []) (hw : s .width = List.replicate w true)
    (hn : s .slots = List.replicate n true) (ht : s .scratch1 = []) (hu : s .scratch2 = []) :
    splitCross.Runs (splitCost n w) s
      (Function.update (Function.update s .crossReceive tail) .crossSend data) := by
  let m := Function.update s Port.scratch1 (List.replicate n true)
  have copy := SuccessorFields.prependCopy_runs Port.slots .scratch1 .scratch2
    (by decide) (by decide) (by decide) s hu
  rw [hn, ht, List.append_nil, List.length_replicate] at copy
  let u := Function.update (Function.update s Port.crossReceive tail) .scratch2 data.reverse
  have move := SortGather.skip_runs w n data tail [] (s .current) (s .next) hlen
  simp only [List.append_nil] at move
  have lifted : (SortGather.skip.onPorts gatherPorts).Runs (n*(30*w+12)+1) m u := by
    apply SortGather.skip.runs_onPorts_framed injective_gatherPorts move
    · intro j
      cases j <;> simp [gatherPorts, SortGather.store, m, hb, hw, hu, hc]
    · intro j
      cases j <;> simp [gatherPorts, SortGather.store, u, ht, hw, hc]
    · intro j hj
      have h₁ := Ne.symm (hj .block)
      have h₂ := Ne.symm (hj .saved)
      have h₃ := Ne.symm (hj .offset)
      simp only [gatherPorts] at h₁ h₂ h₃
      simp [u, m, h₁, h₂, h₃]
  let out := Function.update (Function.update s Port.crossReceive tail) .crossSend data
  have rewind := reverseOnto_runs (src := Port.scratch2) (dst := .crossSend) (by decide) u out
    (by simp [out, hu]) (by simp [u, out, hc]) (by
      intro j h₁ h₂
      simp [u, out, h₁, h₂])
  simp only [u, Function.update_self, List.length_reverse, hlen] at rewind
  have h := (FiniteRoutine.Runs.followedBy copy lifted).followedBy rewind
  unfold splitCross copySlots
  convert h using 1
  unfold splitCost
  ring

private theorem clearCurrent_runs (s : Stacks Port) :
    clearCurrent.Runs ((s .current).length+1) s (Function.update s .current []) := by
  generalize hx : s Port.current = xs
  induction xs generalizing s with
  | nil =>
    have hp := StackStep.pop (s := s) (code := clearCurrent.body.standalone)
      (q := some clearCurrent.body.entry)
      (show clearCurrent.body.standalone (some clearCurrent.body.entry) =
          .pop .current (fun b => b.map fun _ => ()) from rfl)
    rw [hx] at hp
    exact .cons hp (.nil ..)
  | cons b xs ih =>
    have hp := StackStep.pop (s := s) (code := clearCurrent.body.standalone)
      (q := some clearCurrent.body.entry)
      (show clearCurrent.body.standalone (some clearCurrent.body.entry) =
          .pop .current (fun b => b.map fun _ => ()) from rfl)
    rw [hx] at hp
    have hr := ih (Function.update s .current xs) (Function.update_self ..)
    rw [Function.update_idem] at hr
    exact .cons hp hr

theorem advance_runs (s : Stacks Port) :
    advance.Runs ((s .current).length + 2*(s .next).length + 2) s
      (Function.update (Function.update s .next []) .current (s .next).reverse) := by
  let m := Function.update s Port.current []
  let out := Function.update (Function.update s Port.next []) .current (s .next).reverse
  have move := reverseOnto_runs (src := Port.next) (dst := .current) (by decide) m out
    (by simp [out]) (by simp [out, m]) (by intro j h₁ h₂; simp [m, out, h₁, h₂])
  have h := FiniteRoutine.Runs.followedBy (clearCurrent_runs s) move
  change advance.Runs ((s .current).length+1+(2*(s .next).length+1)) s out at h
  exact (show (s .current).length+1+(2*(s .next).length+1) = (s .current).length+2*(s .next).length+2
    by omega) ▸ h

end RAMTape.SortBoundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowPorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open Boundary RAMSort RAMBoundary

theorem fetch_runs {w B : ℕ} (o : Operand) (s : Stacks Port) (block : Fin B → RawSlot w)
    (i : Fin B) (hready : FetchReady w s) (hblock : s .current = blockBytes (List.ofFn block))
    (hidx : s o.index = List.replicate i.val true) :
    (fetch o).Runs (5*i.val+2+SortGather.cost i.val w) s
      (Function.update s o.destination (recordBytes (block i) ++ s o.destination)) := by
  let rows := List.ofFn block
  have hi : i.val < rows.length := by simp [rows]
  have hs := List.take_append_drop i.val rows
  rw [List.drop_eq_getElem_cons hi] at hs
  have he : s .current = blockBytes (rows.take i.val) ++ recordBytes (block i) ++
      blockBytes (rows.drop (i.val+1)) := by
    rw [hblock]
    have h := congrArg blockBytes hs
    simpa only [blockBytes, List.flatMap_append, List.flatMap_cons, rows, List.getElem_ofFn,
      List.append_assoc] using h.symm
  have hinj : Function.Injective (fetchPorts o) := by cases o <;> decide
  have hdis : ∀ j, o.index ≠ fetchPorts o j := by cases o <;> decide
  apply SortGather.fetchPreserving_runs _ hinj _ hdis w i.val s
    (blockBytes (rows.take i.val)) (recordBytes (block i)) (blockBytes (rows.drop (i.val+1)))
  · simp [rows]
  · exact length_recordBytes _
  · exact he
  · exact hidx
  · exact hready.lookup
  · exact hready.width
  · exact hready.widthBack
  · exact hready.saved
  · exact hready.recordBack

theorem clearPartner_runs (s : Stacks Port) :
    clearPartner.Runs (2*(s .partner).length+1) s (Function.update s .partner []) := by
  generalize hx : s .partner = xs
  induction xs generalizing s with
  | nil =>
    have he : Function.update s .partner [] = s := by rw [← hx, Function.update_eq_self]
    rw [he]
    simpa [clearPartner, FiniteRoutine.ofRoutine, FiniteRoutine.Runs] using Routine.Runs.popLoop_empty Port.partner (fun _ => true) Routine.ret Routine.ret hx
  | cons b xs ih =>
    let mid := Function.update s Port.partner xs
    have h := Routine.Runs.popLoop_continue Port.partner (fun _ => true) Routine.ret Routine.ret hx rfl
      (mid := mid) (n := 1) (by cases b <;> exact Routine.runs_ret mid)
      (ih mid (Function.update_self ..))
    rw [show 1+1+(2*xs.length+1) = 2*(xs.length+1)+1 by omega] at h
    simpa only [clearPartner, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.length_cons,
      mid, Function.update_idem] using h

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortLayerRowsPorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary

theorem rowPorts_injective : Function.Injective rowPorts := by decide
theorem addressPorts_injective : Function.Injective addressPorts := by decide

/-- Running the installed address machine leaves all pending tape streams
available to the record operation on that row. -/
theorem address_run {h d w : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h)
    (cur next send recv flags : List Bool) :
    let b := bank v s.phase s.stride w cur next send recv flags
    ∃ t ≤ SortRowAddress.budget h d s.phase s.stride,
      (SortRowAddress.routine.onPorts addressPorts).Runs t (SortOffsets.visit b i) (prepared s v i b) := by
  obtain ⟨t,ht,hr⟩ := SortRowAddress.runs i v s.phase s.stride
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_onPorts_framed _ addressPorts_injective hr
  · intro p
    rw [SortRowAddress.initial_port]
    cases p <;> first | rfl | rename_i ax; cases ax <;> rfl
  · intro p
    rw [SortRowAddress.final_port, SortRowAddress.initial_port]
    cases p with
    | index ax => cases ax <;> rfl
    | offset =>
      by_cases hj : s.stride < h <;> simp [prepared, addressPorts, peerIndex, hj]
    | _ => rfl
  · intro p hp
    rcases p with (r | e) | f
    · cases r <;> first | rfl | exact (hp .orientation rfl).elim
                            | exact (hp .offset rfl).elim | exact (hp .localFlag rfl).elim
    · rfl
    · rfl

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortField
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

theorem Bank.update_stacks (s : Bank) (i : Port) (l : List Bool) :
    Function.update s.stacks i l = (s.update i l).stacks := by
  funext j
  cases i <;> cases j <;> rfl

private theorem readPair (s : WordState) (b : Bank) (x y : Bool) :
    StackRuns fieldCode 6 (.tick s)
      {b with width := true :: b.width, left := x :: b.left, right := y :: b.right}.stacks
      (.tick (s.step x y))
      {b with widthBack := true :: b.widthBack, savedLeft := x :: b.savedLeft, savedRight := y :: b.savedRight}.stacks := by
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [Bank.stacks, Bank.update_stacks, Bank.update, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [Bank.stacks, Bank.update_stacks, Bank.update, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [Bank.stacks, Bank.update_stacks, Bank.update, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [Bank.stacks, Bank.update_stacks, Bank.update, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [Bank.stacks, Bank.update_stacks, Bank.update, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [Bank.stacks, Bank.update_stacks, Bank.update, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
  exact .nil ..

private theorem collect (s : WordState) (b : Bank) (xs ys : List Bool) (n : ℕ)
    (h : xs.length = ys.length) :
    StackRuns fieldCode (6*xs.length+1) (.tick s)
      {b with left := xs ++ b.left, right := ys ++ b.right, width := List.replicate xs.length true, widthBack := List.replicate n true}.stacks (.rewind (Boundary.Field.fold WordState.step s xs ys))
      {b with width := [], widthBack := List.replicate (xs.length+n) true, savedLeft := xs.reverse ++ b.savedLeft, savedRight := ys.reverse ++ b.savedRight}.stacks := by
  induction xs generalizing s b ys n with
  | nil =>
    have he := List.length_eq_zero_iff.mp h.symm
    subst ys
    simp only [List.length_nil, List.replicate_zero, List.nil_append, List.reverse_nil, Nat.zero_add,
      Nat.mul_zero, Boundary.Field.fold]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [Bank.stacks, Bank.update_stacks, Bank.update, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact .nil ..
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      let c := {b with left := xs ++ b.left, right := ys ++ b.right, width := List.replicate xs.length true, widthBack := List.replicate n true}
      have hnext := ih (s.step x y) {b with savedLeft := x :: b.savedLeft, savedRight := y :: b.savedRight}
        ys (n+1) (Nat.succ.inj h)
      rw [List.replicate_succ (n := n)] at hnext
      simpa [c, List.replicate_succ, Boundary.Field.fold, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm, List.reverse_cons, List.append_assoc] using (readPair s c x y).trans hnext

private theorem rewind (s : WordState) (b : Bank) (n : ℕ) :
    StackRuns fieldCode (2*n+1) (.rewind s) {b with widthBack := List.replicate n true}.stacks
      (.done s) {b with width := List.replicate n true ++ b.width, widthBack := []}.stacks := by
  induction n generalizing b with
  | zero =>
    simp only [List.replicate_zero, Nat.mul_zero, List.nil_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [Bank.stacks, Bank.update_stacks, Bank.update, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact .nil ..
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1+1)+1 by omega, List.replicate_succ]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [Bank.stacks, Bank.update_stacks, Bank.update, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [Bank.stacks, Bank.update_stacks, Bank.update, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    have hr := ih {b with width := true :: b.width}
    rw [← List.singleton_append (x := true), ← List.append_assoc, ← List.replicate_succ'] at hr
    exact hr

/-- Both consumed operands remain available on the two saved stacks in
reverse order. The width counter is returned intact. -/
theorem field_runs (s : WordState) (b : Bank) (xs ys : List Bool) (h : xs.length = ys.length) :
    StackRuns fieldCode (8*xs.length+2) (.tick s)
      {b with left := xs ++ b.left, right := ys ++ b.right, width := List.replicate xs.length true, widthBack := []}.stacks (.done (Boundary.Field.fold WordState.step s xs ys))
      {b with width := List.replicate xs.length true, widthBack := [], savedLeft := xs.reverse ++ b.savedLeft, savedRight := ys.reverse ++ b.savedRight}.stacks := by
  have hc := collect s b xs ys 0 h
  let endState := Boundary.Field.fold WordState.step s xs ys
  have hr := rewind endState {b with width := [], savedLeft := xs.reverse ++ b.savedLeft, savedRight := ys.reverse ++ b.savedRight} xs.length
  simp only [Nat.add_zero, List.replicate_zero] at hc
  simp only [List.append_nil] at hr
  rw [show 8*xs.length+2 = (6*xs.length+1)+(2*xs.length+1) by omega]
  exact hc.trans hr

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowModel
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem comparePorts_injective (src : RightSource) : Function.Injective (comparePorts src) := by
  cases src <;> decide

variable {w B : ℕ}

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRecordCode
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMBoundary

/-- The returned validity bit for a comparison checks both five-word encodings. -/
theorem selectOK_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    selectOK a b = true ↔ (∃ r, (RAMSerialization.recordFormat hw).words r = a) ∧
      ∃ r, (RAMSerialization.recordFormat hw).words r = b := by
  simp only [selectOK, bothCanonical, expected, Bool.and_eq_true, canonical_iff hw]

/-- The outgoing field must be exactly the same canonical five words as
the staged local record. -/
theorem verifyOK_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    verifyOK a b = true ↔ (∃ r, (RAMSerialization.recordFormat hw).words r = a) ∧ a = b := by
  rw [verifyOK, Bool.and_eq_true, selectOK_iff hw, equalDecision_eq, decide_eq_true_iff]
  constructor
  · exact fun h ↦ ⟨h.1.1, h.2⟩
  · rintro ⟨h,rfl⟩; exact ⟨⟨h,h⟩,rfl⟩

private theorem install_id (base small : Stacks Port) : installStacks id base small = small := by
  funext p
  exact installStacks_at Function.injective_id base small p

private theorem fieldExit_eq {w : ℕ} (mode : Mode) (j : Fin 5) (a b : RawSlot w) (s : WordState)
    (hobs : observe s = expected a b j) :
    fieldExit mode j (prefixInfo j.val (expected a b)) s = position mode (expected a b) (j.val+1) := by
  let f := expected a b
  have hf : Function.update (prefixInfo j.val f) j (observe s) = prefixInfo (j.val+1) f := by
    funext k
    by_cases he : k = j
    · subst k; simp [prefixInfo, hobs, f]
    · have hn : k.val ≠ j.val := fun hv ↦ he (Fin.ext hv)
      have hlt : k.val < j.val + 1 ↔ k.val < j.val := by omega
      simp [Function.update_of_ne he, prefixInfo, hlt]
  change fieldExit mode j (prefixInfo j.val f) s = position mode f (j.val+1)
  unfold fieldExit
  rw [hf]
  unfold position
  split
  · rfl
  · have hall : prefixInfo (j.val+1) f = f := by
      funext k
      have hk := k.isLt
      simp [prefixInfo, show k.val < j.val+1 by omega]
    simp [hall]

private theorem field_run (mode : Mode) {w : ℕ} (a b : RawSlot w) (j : Fin 5) (base : Bank) :
    StackRuns (recordCode mode) (8*w+3) (position mode (expected a b) j.val)
      {base with left := wordBits (a j) ++ base.left, right := wordBits (b j) ++ base.right, width := List.replicate w true, widthBack := []}.stacks
      (position mode (expected a b) (j.val+1))
      {base with width := List.replicate w true, widthBack := [], savedLeft := (wordBits (a j)).reverse ++ base.savedLeft, savedRight := (wordBits (b j)).reverse ++ base.savedRight}.stacks := by
  let f := expected a b
  have hr := field_runs WordState.start base (wordBits (a j)) (wordBits (b j)) (by simp)
  have hl := hr.lift (target := recordCode mode) id Function.injective_id (.field j (prefixInfo j.val f))
    (fun _ ↦ []) (fun q hq ↦ by cases q <;> first | rfl | contradiction)
  simp only [install_id, length_wordBits] at hl
  rw [position, dite_eq_left j.isLt]
  have hx := fieldExit_eq mode j a b _ (observe_fold a b j)
  exact hl.trans (.cons (.goto (show recordCode mode _ = .goto _ from congrArg StackOp.goto hx)) (.nil ..))

private theorem bytes_fields {w : ℕ} (a : RawSlot w) :
    Boundary.recordBytes a = wordBits (a 0) ++ (wordBits (a 1) ++ (wordBits (a 2) ++
      (wordBits (a 3) ++ wordBits (a 4)))) := by
  rw [Boundary.recordBytes, Boundary.recordWords, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

/-- The five-word pass consumes exactly two records and preserves their
complete bit strings on the two save stacks. -/
theorem record_run (mode : Mode) {w : ℕ} (a b : RawSlot w) (base : Bank) :
    StackRuns (recordCode mode) (5*(8*w+3)) entry
      {base with left := Boundary.recordBytes a ++ base.left, right := Boundary.recordBytes b ++ base.right, width := List.replicate w true, widthBack := []}.stacks
      (cleanup mode (expected a b))
      {base with width := List.replicate w true, widthBack := [], savedLeft := (Boundary.recordBytes a).reverse ++ base.savedLeft, savedRight := (Boundary.recordBytes b).reverse ++ base.savedRight}.stacks := by
  let go (j : Fin 5) (lt rt ls rs : List Bool) :=
    field_run mode a b j {base with left := lt, right := rt, savedLeft := ls, savedRight := rs}
  let n := 8*w+3
  rw [show 5*(8*w+3) = n+(n+(n+(n+n))) by omega]
  simp only [bytes_fields, List.append_assoc, List.reverse_append]
  refine (go 0 _ _ base.savedLeft base.savedRight).trans ?_
  refine (go 1 _ _ _ _).trans ?_
  refine (go 2 _ _ _ _).trans ?_
  refine (go 3 _ _ _ _).trans ?_
  let saved (z : RawSlot w) (s : List Bool) := (wordBits (z 3)).reverse ++
    ((wordBits (z 2)).reverse ++ ((wordBits (z 1)).reverse ++ ((wordBits (z 0)).reverse ++ s)))
  exact go 4 base.left base.right (saved a base.savedLeft) (saved b base.savedRight)

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortCompare
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open RAMBoundary

private theorem discard_run (mode : Mode) (r : Route) (ok : Bool) (hd : r.dst = none)
    (s : Stacks Port) (xs : List Bool) :
    StackRuns (recordCode mode) (xs.length + 1) (.clean r ok) (Function.update s r.src xs)
      (r.after ok) (Function.update s r.src []) := by
  induction xs with
  | nil =>
    refine StackRuns.cons (.pop rfl) ?_
    simp only [Function.update_self, List.head?_nil, List.tail_nil, Option.elim_none, Function.update_idem]
    exact .nil ..
  | cons x xs ih =>
    refine StackRuns.cons (.pop rfl) ?_
    simp only [Function.update_self, List.head?_cons, List.tail_cons, Option.elim_some,
      Function.update_idem, hd, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact ih

private theorem move_run (mode : Mode) (r : Route) (ok : Bool) (dst : Port)
    (hd : r.dst = some dst) (hne : r.src ≠ dst) (s : Stacks Port) (xs ys : List Bool) :
    StackRuns (recordCode mode) (2*xs.length+1) (.clean r ok) (pair s r.src dst xs ys)
      (r.after ok) (pair s r.src dst [] (xs.reverse ++ ys)) := by
  have getSrc (a b : List Bool) : pair s r.src dst a b r.src = a := by simp [pair, hne]
  have getDst (a b : List Bool) : pair s r.src dst a b dst = b := by simp [pair]
  have setSrc (a b c : List Bool) : Function.update (pair s r.src dst a b) r.src c =
      pair s r.src dst c b := by simp only [pair]; rw [Function.update_comm hne.symm, Function.update_idem]
  have setDst (a b c : List Bool) : Function.update (pair s r.src dst a b) dst c =
      pair s r.src dst a c := by simp [pair]
  induction xs generalizing ys with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, List.reverse_nil, List.nil_append]
    refine StackRuns.cons (.pop rfl) ?_
    simp only [getSrc, List.head?_nil, List.tail_nil, Option.elim_none, setSrc]
    exact .nil ..
  | cons x xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine StackRuns.cons (.pop rfl) ?_
    simp only [getSrc, List.head?_cons, List.tail_cons, Option.elim_some, setSrc,
      hd, Option.isSome_some, ite_true]
    refine StackRuns.cons (.push rfl) ?_
    simp only [hd, Option.getD_some, getDst, setDst]
    exact ih (x :: ys)

private theorem discard_bank (mode : Mode) (r : Route) (ok : Bool) (hd : r.dst = none) (s : Bank) :
    StackRuns (recordCode mode) ((s.stacks r.src).length+1) (.clean r ok) s.stacks
      (r.after ok) (s.update r.src []).stacks := by
  simpa only [Function.update_eq_self, Bank.update_stacks] using discard_run mode r ok hd s.stacks (s.stacks r.src)

private theorem move_bank (mode : Mode) (r : Route) (ok : Bool) (dst : Port)
    (hd : r.dst = some dst) (hne : r.src ≠ dst) (s : Bank) :
    StackRuns (recordCode mode) (2*(s.stacks r.src).length+1) (.clean r ok) s.stacks
      (r.after ok) ((s.update r.src []).update dst ((s.stacks r.src).reverse ++ s.stacks dst)).stacks := by
  simpa only [pair, Function.update_eq_self, Bank.update_stacks] using
    move_run mode r ok dst hd hne s.stacks (s.stacks r.src) (s.stacks dst)

private theorem emit_run (mode : Mode) (ok : Bool) (b : Bank) :
    StackRuns (recordCode mode) 1 (.emit ok) b.stacks .done {b with valid := ok :: b.valid}.stacks := by
  refine StackRuns.cons (.push rfl) ?_
  rw [Bank.update_stacks]; exact .nil ..

private theorem scan_saved (mode : Mode) {w : ℕ} (a b : RawSlot w) (s : Bank) :
    StackRuns (recordCode mode) (5*(8*w+3)) entry (ready a b s).stacks
      (cleanup mode (expected a b)) (saved a b s).stacks := by
  simpa only [ready,saved,List.append_nil] using
    record_run mode a b {s with savedLeft := [], savedRight := [], tmp := []}

private theorem returning (mode : Mode) (k : ℕ) (s t : Bank)
    (h : StackRuns (recordCode mode) k entry s.stacks .done t.stacks) :
    (routine mode).Runs k s.stacks t.stacks := by
  apply FiniteRoutine.runs_ofStackCode_framed (ports := id) Function.injective_id
    (normal := fun q ↦ decide (q = State.done)) (entry := entry) (exit := .done)
    (by rfl) (by rfl) (fun q hq ↦ by obtain rfl := of_decide_eq_true hq; rfl) h
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact fun j hj ↦ (hj j rfl).elim

/-- Verifying an outgoing slot compares all five raw words and rejects
noncanonical records through the returned bit. No input values affect its clock. -/
theorem verify_runs {w : ℕ} (a b : RawSlot w) (s : Bank) :
    verify.Runs (50*w+18) (ready a b s).stacks (returned w s (verifyOK a b) []).stacks := by
  let ok := verifyOK a b
  let start := saved a b s
  let x := start.update .savedLeft []
  let y := x.update .savedRight []
  have h₀ := scan_saved .verify a b s
  have h₁ := discard_bank .verify .verifyLeft ok rfl start
  have h₂ := discard_bank .verify .verifyRight ok rfl x
  have h₃ := emit_run .verify ok y
  have hh := h₀.trans (h₁.trans (h₂.trans h₃))
  simp only [Route.src, start, x, saved, Bank.update, Bank.stacks, List.length_reverse,
    Boundary.length_recordBytes] at hh
  apply returning
  convert hh using 1 <;> first | rfl | omega

private theorem select_left {w : ℕ} (keepMin ok : Bool) (a b : RawSlot w) (s : Bank) :
    StackRuns (recordCode (.select keepMin)) (25*w+4) (.clean (.discardOther true) ok) (saved a b s).stacks
      .done (returned w s ok (Boundary.recordBytes a).reverse).stacks := by
  let mode := Mode.select keepMin
  let start := saved a b s
  let x := start.update .savedRight []
  let y := (x.update .savedLeft []).update .tmp ((x.stacks .savedLeft).reverse ++ x.stacks .tmp)
  let z := (y.update .tmp []).update .next ((y.stacks .tmp).reverse ++ y.stacks .next)
  have hd := discard_bank mode (.discardOther true) ok rfl start
  have hm := move_bank mode (.saved true) ok .tmp rfl (by decide) x
  have hn := move_bank mode .staged ok .next rfl (by decide) y
  have he := emit_run mode ok z
  have hh := hd.trans (hm.trans (hn.trans he))
  simp only [start,x,y,z,saved,Bank.update,Bank.stacks,Route.src,ite_true,List.length_reverse,
    List.reverse_reverse,List.append_nil,Boundary.length_recordBytes] at hh
  convert hh using 1 <;> first | rfl | omega

private theorem select_right {w : ℕ} (keepMin ok : Bool) (a b : RawSlot w) (s : Bank) :
    StackRuns (recordCode (.select keepMin)) (25*w+4) (.clean (.discardOther false) ok) (saved a b s).stacks
      .done (returned w s ok (Boundary.recordBytes b).reverse).stacks := by
  let mode := Mode.select keepMin
  let start := saved a b s
  let x := start.update .savedLeft []
  let y := (x.update .savedRight []).update .tmp ((x.stacks .savedRight).reverse ++ x.stacks .tmp)
  let z := (y.update .tmp []).update .next ((y.stacks .tmp).reverse ++ y.stacks .next)
  have hd := discard_bank mode (.discardOther false) ok rfl start
  have hm := move_bank mode (.saved false) ok .tmp rfl (by decide) x
  have hn := move_bank mode .staged ok .next rfl (by decide) y
  have he := emit_run mode ok z
  have hh := hd.trans (hm.trans (hn.trans he))
  simp only [start,x,y,z,saved,Bank.update,Bank.stacks,Route.src,Bool.false_eq_true,ite_false,
    List.length_reverse,List.reverse_reverse,List.append_nil,Boundary.length_recordBytes] at hh
  convert hh using 1 <;> first | rfl | omega

/-- Select the comparator output and append its reversed five-word encoding
to the backward destination block. All scratch stacks are empty on return. -/
theorem select_runs {w : ℕ} (keepMin : Bool) (a b : RawSlot w) (s : Bank) :
    (select keepMin).Runs (65*w+19) (ready a b s).stacks
      (returned w s (selectOK a b) (Boundary.recordBytes (chosen keepMin a b)).reverse).stacks := by
  apply returning
  rw [show 65*w+19 = 5*(8*w+3)+(25*w+4) by omega]
  apply (scan_saved (.select keepMin) a b s).trans
  by_cases h : (leDecision (expected a b) == keepMin) = true
  · simpa [cleanup,h,chosen,selectOK] using select_left keepMin (selectOK a b) a b s
  · have hf := Bool.eq_false_iff.mpr h
    simpa [cleanup,hf,chosen,selectOK] using select_right keepMin (selectOK a b) a b s

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecordBuffer
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open BurstRAM RAMMemory RAMSerialization

variable {w H : ℕ}

theorem Holds.close {hw : 2 ≤ w} {records : List (WordRecord w)} {s : Stacks Port}
    (h : Holds hw H records s) :
    RecordBuffer.close.Runs ((4*H-records.length)*(25*w+12)+1+(2*(4*H*5*w)+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer []) .output
        (List.ofFn ((blockFormat H hw).encode (slots H records)))) :=
  close_block hw _ s _ _ (slots_list H records h.fit) h.scratch h.zeros h.remaining h.buffer h.output

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortReplaySlot
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary

variable {h d w : ℕ}

theorem canonical_iff (hw : 2 ≤ w) (a : RawSlot w) :
    Canonical hw a ↔ ∃ r, (recordFormat hw).words r = a := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨r, rfl⟩
    simp [Canonical, Format.parse_words]

theorem canonical_observed (hw : 2 ≤ w) (a : RawSlot w) :
    Sorter.canonical (fun i ↦ SuccessorTags.Tag.ofNat (a i).val) = true ↔ Canonical hw a :=
  (Sorter.canonical_iff hw a).trans (canonical_iff hw a).symm

theorem parsed_eq_iff (hw : 2 ≤ w) {a b : RawSlot w} (ha : Canonical hw a) (hb : Canonical hw b) :
    parsedSlot hw a = parsedSlot hw b ↔ a = b := by
  refine ⟨?_, fun h => h ▸ rfl⟩
  intro he
  have hh := congrArg OrderedSlot.record he
  change ((recordFormat hw).parse a).map WordRecord.record =
    ((recordFormat hw).parse b).map WordRecord.record at hh
  have inj : Function.Injective (Option.map (WordRecord.record (w := w))) := by
    intro r t ht
    cases r <;> cases t <;> simp_all [WordRecord.record_injective.eq_iff]
  exact ha.symm.trans ((congrArg (recordFormat hw).words (inj hh)).trans hb)

theorem readSlot_eq (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2^h)) :
    (readSlot hw incident s dir i).1 =
      if Canonical hw (fieldWords w incident s dir i) then some (parsedSlot hw (fieldWords w incident s dir i))
      else none := by
  let bits := fun bit : Fin (5*w) => incident ((fieldStart h w s.phase s.stride dir.val i.val).eval + bit.val)
  let a := (arrayBits 5 w).symm bits
  have he : (recordFormat hw).encode ((recordFormat hw).parse a) = bits ↔ Canonical hw a :=
    ((arrayBits 5 w).eq_symm_apply).symm
  simp only [readSlot, decodeSlot_eq, Format.decode]
  change (if (recordFormat hw).encode ((recordFormat hw).parse a) = bits then some ((recordFormat hw).parse a)
      else none).map _ = if Canonical hw a then some (parsedSlot hw a) else none
  simp only [he]
  split <;> rfl

/-- The integer address comparison and phase-direction test in the checked
replay give the same bit as the finite row-address routine. -/
theorem orientation (g a j : ℕ) :
    (decide (g < partner j g) == phaseDirection a g) = (g.testBit j == g.testBit a) := by
  have he : phaseDirection a g = !(g.testBit a) := by
    simp only [phaseDirection, Nat.testBit_eq_decide_div_mod_eq, ← decide_not, decide_eq_decide]
    have := Nat.mod_lt (g / 2^a) (by decide : 0 < 2)
    omega
  have hd : decide (g < partner j g) = decide (g.testBit j = false) := decide_eq_decide.mpr (SortRowAddress.lt_partner_iff g j)
  rw [he, hd]
  cases g.testBit j <;> cases g.testBit a <;> decide

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortReplayFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open RAMSort RAMLayout RAMBoundary Boundary

variable {h d H w : ℕ}

/-- Decoding one addressed record and writing its five words recovers its original bits,
including for malformed tags and noncanonical payloads. -/
theorem recordBytes_fieldWords (w : ℕ) (raw : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2^h)) :
    recordBytes (fieldWords w raw s dir i) = List.ofFn fun bit : Fin (5*w) =>
      raw ((fieldStart h w s.phase s.stride dir.val i.val).eval+bit.val) :=
  (SuccessorFields.raw_eq_flatten_words _).symm

/-- Row-major concatenation of the addressed five-word records exactly recovers the
incident send or receive field selected by this cross-site stride. -/
theorem fieldWords_bits (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (s : Stage (h+d)) (hc : h ≤ s.stride) (dir : Fin 2) :
    (List.ofFn fun j : Fin (blockBits H w) =>
      incident (offset d H w (.inr ((crossStageEquiv h d).symm ⟨s,hc⟩,dir,j)))) =
      blockBytes (List.ofFn (fieldWords w raw s dir)) := by
  let l := (crossStageEquiv h d).symm ⟨s,hc⟩
  let f (k : Fin (blockBits H w)) := incident (offset d H w (.inr (l,dir,k)))
  have hwidth : 2^h*(5*w) = blockBits H w := by rw [hslots, blockBits]; ring
  let f' (k : Fin (2^h*(5*w))) := f (k.cast hwidth)
  have he : List.ofFn f = List.ofFn f' := by
    apply List.ext_getElem (by simp [hwidth])
    intro k h₁ h₂
    simp [f']
  change List.ofFn f = _
  rw [he, SuccessorFields.raw_eq_flatten, blockBytes, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  change (List.ofFn fun bit => f' (finProdFinEquiv (i,bit))) = recordBytes (fieldWords w raw s dir i)
  rw [recordBytes_fieldWords]
  apply congrArg List.ofFn
  funext bit
  rw [fieldStart_physical hslots s hc dir i bit, hraw]
  apply congrArg (fun k : Fin (blockBits H w) => incident (offset d H w (.inr (l,dir,k))))
  apply Fin.ext
  change bit.val + 5*w*i.val = i.val*5*w+bit.val
  ring

/-- The two consecutive streams in the physical schedule carry exactly the rows
of the outgoing and incoming blocks for this stage. -/
theorem fieldPair_eq_blocks (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (s : Stage (h+d)) (hc : h ≤ s.stride) :
    SortSchedule.fieldPair incident ((crossStageEquiv h d).symm ⟨s,hc⟩).ordinal.val =
      blockBytes (List.ofFn (fieldWords w raw s 0)) ++ blockBytes (List.ofFn (fieldWords w raw s 1)) := by
  let l := (crossStageEquiv h d).symm ⟨s,hc⟩
  rw [SortSchedule.fieldPair, dite_eq_left l.ordinal.isLt]
  change (List.ofFn fun k : Fin (blockBits H w) =>
    incident (offset d H w (.inr ((layerEquiv d).symm ((layerEquiv d) l),0,k)))) ++
    (List.ofFn fun k : Fin (blockBits H w) =>
    incident (offset d H w (.inr ((layerEquiv d).symm ((layerEquiv d) l),1,k)))) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg₂ List.append (fieldWords_bits hslots incident raw hraw s hc 0)
    (fieldWords_bits hslots incident raw hraw s hc 1)

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortStream
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStream

open RAMSort RAMLayout Boundary SortReplay

variable {h d H w : ℕ}

private theorem chronological (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (ss : List (Stage (h+d))) :
    (ss.filterMap (SortSchedule.exchangeNumber h)).flatMap (SortSchedule.fieldPair incident) =
      ss.flatMap (bytes w raw) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.filterMap_cons, List.flatMap_cons]
    by_cases hj : s.stride < h
    · rw [show SortSchedule.exchangeNumber h s = none by simp [SortSchedule.exchangeNumber, Nat.not_le_of_lt hj]]
      simp only [bytes, hj, ite_true, List.nil_append, ih]
    · have hc := Nat.le_of_not_gt hj
      rw [SortSchedule.exchangeNumber_eq s hc]
      simp only [List.flatMap_cons, ih, bytes, hj, ite_false]
      rw [fieldPair_eq_blocks hslots incident raw hraw s hc]

/-- Removing the two successor fields leaves precisely the stream on which
the stage routine operates. This covers malformed tags and padding. -/
theorem suffix (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k) :
    (List.ofFn incident).drop (16*w) = (phases (h+d) (h+d) le_rfl).flatMap (bytes w raw) := by
  have h₁ := SuccessorFields.incident_prefix incident
  have h₂ := SortSchedule.incident_stream h incident
  rw [chronological hslots incident raw hraw] at h₂
  exact List.append_cancel_left (h₁.symm.trans h₂)

end RAMTape.SortStream

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateFragment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateFragment

open VPVNP.RAMTape TeamPrivateTape

variable {K R : Type} {Q : Type*} {d : ℕ}

/-- Lifting a deterministic stack segment to replay leaves all choice bits untouched. -/
theorem replay_segment [DecidableEq K] {C : StackCode K R} {n q s q' s'}
    (run : StackRuns C n q s q' s') (bs : List Bool) :
    StackRuns (replay C) n (q, bs) s (q', bs) s' := by
  induction run with
  | nil => exact .nil ..
  | cons step _ ih =>
    cases step with
    | push h => exact .cons (.push (by simp [replay, h])) ih
    | @pop k f h => exact .cons (.pop (k := k) (f := fun b => (f b, bs)) (by simp [replay, h, Function.comp_def])) ih
    | goto h => exact .cons (.goto (by simp [replay, h])) ih

end TeamPrivateFragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortOneStagePorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMBoundary Boundary

theorem dispatchPorts_injective : Function.Injective dispatchPorts := by decide
theorem boundaryPorts_injective : Function.Injective boundaryPorts := by decide

private theorem split_run {d : ℕ} (v : Word d) (a j w h : ℕ)
    (cur send recv flags : List Bool) (hlen : send.length = 2^h*(5*w)) :
    (SortBoundary.splitCross.onPorts boundaryPorts).Runs (SortBoundary.splitCost (2^h) w)
      (bank v a j w h cur [] [] (send++recv) flags)
      (bank v a j w h cur [] send recv flags) := by
  let initial := bank v a j w h cur [] [] (send++recv) flags
  let small := initial ∘ boundaryPorts
  have hr := SortBoundary.splitCross_runs (2^h) w small send recv hlen rfl rfl rfl rfl rfl rfl
  apply FiniteRoutine.runs_onPorts_framed _ boundaryPorts_injective hr
  · intro p; rfl
  · intro p; cases p <;> rfl
  · intro p hp
    rcases p with ((r|e)|o)|u
    · cases r <;> first | rfl | exact (hp .crossSend rfl).elim | exact (hp .crossReceive rfl).elim
    · cases e <;> rfl
    · rfl
    · rfl

theorem prepare_cross {d : ℕ} (v : Word d) (a j w h : ℕ)
    (cur send recv flags : List Bool) (hc : h ≤ j) (hlen : send.length = 2^h*(5*w)) :
    prepare.Runs (6*h+5+SortBoundary.splitCost (2^h) w)
      (bank v a j w h cur [] [] (send++recv) flags)
      (bank v a j w h cur [] send recv flags) :=
  SortLayerDispatch.cross_runs _ dispatchPorts_injective _ .ret rfl rfl hc (split_run v a j w h cur send recv flags hlen)

theorem prepare_local {d : ℕ} (v : Word d) (a j w h : ℕ)
    (cur recv flags : List Bool) (hl : j < h) :
    prepare.Runs (6*j+8) (bank v a j w h cur [] [] recv flags) (bank v a j w h cur [] [] recv flags) :=
  SortLayerDispatch.local_runs _ dispatchPorts_injective (SortBoundary.splitCross.onPorts boundaryPorts)
    .ret (s := bank v a j w h cur [] [] recv flags) rfl rfl hl (Routine.runs_ret _)

theorem advance_runs {d : ℕ} (v : Word d) (a j w h : ℕ)
    (cur next recv flags : List Bool) :
    advance.Runs (cur.length + 2*next.length + 2)
      (bank v a j w h cur next.reverse [] recv flags)
      (bank v a j w h next [] [] recv flags) := by
  let initial := bank v a j w h cur next.reverse [] recv flags
  let small := initial ∘ boundaryPorts
  have hr := SortBoundary.advance_runs small
  change SortBoundary.advance.Runs (cur.length + 2*next.reverse.length + 2) small
    (Function.update (Function.update small .next []) .current next.reverse.reverse) at hr
  rw [List.reverse_reverse, List.length_reverse] at hr
  apply FiniteRoutine.runs_onPorts_framed _ boundaryPorts_injective hr
  · intro p; rfl
  · intro p; cases p <;> rfl
  · intro p hp
    rcases p with ((r|e)|o)|u
    · cases r <;> first | rfl | exact (hp .current rfl).elim | exact (hp .next rfl).elim
    · cases e <;> rfl
    · rfl
    · rfl

theorem rows_runs {d : ℕ} (v : Word d) (a j w h : ℕ)
    {cur next send recv flags cur' next' send' recv' flags' : List Bool}
    {rows : FiniteRoutine SortLayerRows.Port} {t : ℕ}
    (hr : rows.Runs t (SortOffsets.idle (SortLayerRows.bank v a j w cur next send recv flags) h)
      (SortOffsets.idle (SortLayerRows.bank v a j w cur' next' send' recv' flags') h)) :
    (rows.onPorts (Sum.inl : SortLayerRows.Port → Port)).Runs t
      (bank v a j w h cur next send recv flags) (bank v a j w h cur' next' send' recv' flags') := by
  apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hr
  · intro p; rfl
  · intro p; rfl
  · rintro (p|u) hp
    · exact (hp p rfl).elim
    · rfl

theorem schedulePorts_injective : Function.Injective schedulePorts := by decide

private theorem schedule_bank {d : ℕ} (v : Word d) (a j w h left : ℕ) (cur : Word h → RawSlot w)
    (recv flags : List Bool) (p : Port) :
    SortSchedule.bank (data v w h cur recv flags) left a j (schedulePorts p) =
      bank v a j w h (blockBytes (List.ofFn cur)) [] [] recv flags p := by
  rcases p with ((r|e)|o)|u
  · cases r <;> rfl
  · cases e <;> rfl
  · rfl
  · rfl

theorem schedule_run {d : ℕ} (v : Word d) (a j w h left : ℕ) (cur cur' : Word h → RawSlot w)
    (recv flags recv' flags' : List Bool) {native : FiniteRoutine Port} {t : ℕ}
    (hr : native.Runs t (bank v a j w h (blockBytes (List.ofFn cur)) [] [] recv flags)
      (bank v a j w h (blockBytes (List.ofFn cur')) [] [] recv' flags')) :
    (native.onPorts schedulePorts).Runs t
      (SortSchedule.bank (data v w h cur recv flags) left a j)
      (SortSchedule.bank (data v w h cur' recv' flags') left a j) := by
  apply FiniteRoutine.runs_onPorts_framed _ schedulePorts_injective hr
    (schedule_bank v a j w h left cur recv flags) (schedule_bank v a j w h left cur' recv' flags')
  intro p hp
  rcases p with c | (((r|e)|o)|u)
  · cases c <;> rfl
  · exact (hp (.inl (.inl (.inl r))) rfl).elim
  · cases e <;> rfl
  · exact (hp (.inl (.inr o)) rfl).elim
  · exact (hp (.inr u) rfl).elim

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortLayerRowsModel
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

theorem pending_cross {s : Stage (h+d)} (hj : ¬s.stride < h) (field : Wires h (RawSlot w))
    (tail : List Bool) (i : Word h) :
    pending s field tail i.val = recordBytes (field i) ++ pending s field tail (i.val+1) := by
  have hi : i.val < (List.ofFn field).length := by simp
  simp [pending, hj, List.drop_eq_getElem_cons hi, blockBytes, List.append_assoc]

theorem pushed_succ (f : Wires h (RawSlot w)) (next : List Bool) (i : Word h) :
    pushed f next (i.val+1) = (recordBytes (f i)).reverse ++ pushed f next i.val := by
  have hi : i.val < (List.ofFn f).length := by simp
  simp [pushed, List.take_succ_eq_append_getElem hi, blockBytes, List.append_assoc]

theorem latched_succ (f : Word h → List Bool) (flags : List Bool) (i : Word h) :
    latched f flags (i.val+1) = f i ++ latched f flags i.val := by
  have hi : i.val < (List.ofFn f).length := by simp
  simp [latched, List.take_succ_eq_append_getElem hi, List.append_assoc]

theorem prefixBank_zero (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) :
    prefixBank s v current send recv next sendTail recvTail flags 0 =
      bank v s.phase s.stride w (blockBytes (List.ofFn current)) next
        (fieldsBefore s send sendTail) (fieldsBefore s recv recvTail) flags := by
  simp [prefixBank, pushed, pending, latched, fieldsBefore, blockBytes]

theorem prefixBank_all (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) :
    prefixBank s v current send recv next sendTail recvTail flags (2^h) =
      bank v s.phase s.stride w (blockBytes (List.ofFn current))
        ((blockBytes (List.ofFn (selected s v current recv))).reverse ++ next) sendTail recvTail
        ((List.ofFn (checks s current send recv)).reverse.flatten ++ flags) := by
  have ht {α : Type} (f : Word h → α) : (List.ofFn f).take (2^h) = List.ofFn f :=
    List.take_of_length_le (by simp)
  have hd {α : Type} (f : Word h → α) : (List.ofFn f).drop (2^h) = [] :=
    List.drop_eq_nil_of_le (by simp)
  simp [prefixBank, pushed, pending, latched, ht, hd, blockBytes]

theorem budget_le (s : Stage (h+d)) :
    budget h d w s.phase s.stride ≤ 8192*(2^h+1)^2*(h+d+w+1) := by
  let N := 2^h
  let m := h+d+w+1
  have ha := s.phase_le
  have hj := s.stride_lt
  have hm : 1 ≤ m := by dsimp [m]; omega
  let C := (N+1)*m
  have hn : 1 ≤ N+1 := Nat.succ_pos _
  have hnm : h+d+w+1 ≤ C := Nat.le_mul_of_pos_left m hn
  have hnn : N ≤ C := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hm)
  have hmul : (N+1)*(w+1) ≤ C := Nat.mul_le_mul_left _ (by dsimp [m]; omega)
  have hstep : SortRowAddress.budget h d s.phase s.stride + 4096*(N+1)*(w+1) + 4*h+6 ≤
      8192*((N+1)*m) := by
    unfold SortRowAddress.budget
    rw [Nat.mul_assoc 4096]
    change 28*h+16*d+6*s.phase+12*s.stride+7*N+29 + 4096*((N+1)*(w+1)) + 4*h+6 ≤ 8192*C
    omega
  have hsmall : 6*h+7 ≤ 8192*C := by omega
  calc
    budget h d w s.phase s.stride ≤ 8192*((N+1)*m) + N*(8192*((N+1)*m)) :=
      Nat.add_le_add hsmall (Nat.mul_le_mul_left N hstep)
    _ = 8192*(N+1)^2*m := by ring

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortOneStageModel
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

theorem prepare_runs (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (tail flags : List Bool) :
    ∃ t ≤ 6*h+8+SortBoundary.splitCost (2^h) w,
      prepare.Runs t (bank v s.phase s.stride w h (blockBytes (List.ofFn current)) [] []
        (stream s send recv tail) flags)
        (bank v s.phase s.stride w h (blockBytes (List.ofFn current)) []
          (SortLayerRows.fieldsBefore s send []) (SortLayerRows.fieldsBefore s recv tail) flags) := by
  by_cases hl : s.stride < h
  · simp only [stream, SortLayerRows.fieldsBefore, hl, ↓reduceIte]
    exact ⟨_, by omega, prepare_local v s.phase s.stride w h _ _ _ hl⟩
  · simp only [stream, SortLayerRows.fieldsBefore, hl, ↓reduceIte, List.append_nil]
    exact ⟨_, by omega, prepare_cross v s.phase s.stride w h _ _ _ _ (by omega) (by simp)⟩

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortLayerRowsPost
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

/-- The address computation has prepared all record operands and scratch stacks. -/
theorem prepared_ready {h d w : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h)
    (block : Word h → RawSlot w) (next send recv flags : List Bool) :
    SortRow.Ready
      (prepared s v i (bank v s.phase s.stride w (blockBytes (List.ofFn block)) next send recv flags) ∘ rowPorts)
      block i (peerIndex s i) (decide (s.stride < h)) (keepMin s v i) := by
  constructor <;> first | rfl | constructor <;> rfl

/-- Install a record routine's execution on the layer ports. The next row
will see the selected record and flags at the heads of their reverse streams. -/
theorem row_run {h d w t : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h)
    (cur next send recv flags : List Bool) (a b : RawSlot w) (sent : Option (RawSlot w))
    (sendTail recvTail : List Bool) (prog : FiniteRoutine SortRow.Port)
    (hr : let rs := prepared s v i (bank v s.phase s.stride w cur next send recv flags) ∘ rowPorts
          prog.Runs t rs (SortRow.result rs (keepMin s v i) a b sent sendTail recvTail)) :
    (prog.onPorts rowPorts).Runs t
      (prepared s v i (bank v s.phase s.stride w cur next send recv flags))
      (SortOffsets.visit (bank v s.phase s.stride w cur
        ((recordBytes (SortRow.chosen (keepMin s v i) a b)).reverse ++ next) sendTail recvTail
        (SortRow.selectOK a b :: sent.elim flags (fun x => SortRow.verifyOK a x :: flags))) i) := by
  apply FiniteRoutine.runs_onPorts_framed _ rowPorts_injective hr
  · intro p; rfl
  · intro p; cases p <;> rfl
  · intro p hp
    rcases p with (r | e) | f
    · cases r <;> first | rfl | exact (hp .next rfl).elim
                            | exact (hp .crossSend rfl).elim | exact (hp .crossReceive rfl).elim
                            | exact (hp .partner rfl).elim | exact (hp .orientation rfl).elim
                            | exact (hp .localFlag rfl).elim | exact (hp .flags rfl).elim
    · cases e <;> rfl
    · rfl

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortLayerRowsProgram
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ} (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
  (next sendTail recvTail flags : List Bool)

/-- Each address preparation reaches the exact inputs of the record routine.
The outputs update all four streams for the subsequent row. -/
theorem visit_run (i : Word h) (hr : recordVisit s v current send recv next sendTail recvTail flags i) :
    let data := prefixBank s v current send recv next sendTail recvTail flags
    ∃ t ≤ SortRowAddress.budget h d s.phase s.stride + 4096*(2^h+1)*(w+1),
      row.Runs t (SortOffsets.visit (data i.val) i) (SortOffsets.visit (data (i.val+1)) i) := by
  let cur := blockBytes (List.ofFn current)
  let output := pushed (selected s v current recv) next i.val
  let ss := pending s send sendTail i.val
  let rr := pending s recv recvTail i.val
  let fs := latched (checks s current send recv) flags i.val
  obtain ⟨t,ht,ha⟩ := address_run s v i cur output ss rr fs
  obtain ⟨u,hu,hrec⟩ := hr
  have hrun := row_run s v i cur output ss rr fs (current i) (other s current recv i)
    (if s.stride < h then none else some (send i)) (pending s send sendTail (i.val+1))
    (pending s recv recvTail (i.val+1)) SortRow.program hrec
  have he :
      SortRow.selectOK (current i) (other s current recv i) ::
        (if s.stride < h then none else some (send i)).elim fs (fun x => SortRow.verifyOK (current i) x :: fs) =
      checks s current send recv i ++ fs := by
    by_cases hj : s.stride < h <;> simp [checks,hj]
  rw [he] at hrun
  refine ⟨_, Nat.add_le_add ht hu, ?_⟩
  simpa only [row, cur, output, ss, rr, fs, prefixBank, pushed_succ, latched_succ, selected] using
    (FiniteRoutine.Runs.followedBy ha hrun)

/-- The concrete counter traversal consumes the message blocks and accumulates
the selected rows and their flags. -/
theorem runs_of_visits
    (hr : ∀ i, recordVisit s v current send recv next sendTail recvTail flags i) :
    ∃ t ≤ budget h d w s.phase s.stride, program.Runs t
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current)) next
        (fieldsBefore s send sendTail) (fieldsBefore s recv recvTail) flags) h)
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current))
        ((blockBytes (List.ofFn (selected s v current recv))).reverse ++ next) sendTail recvTail
        ((List.ofFn (checks s current send recv)).reverse.flatten ++ flags)) h) := by
  have hrun := SortOffsets.runs row (prefixBank s v current send recv next sendTail recvTail flags) h
    (SortRowAddress.budget h d s.phase s.stride + 4096*(2^h+1)*(w+1))
    (fun i => visit_run s v current send recv next sendTail recvTail flags i (hr i))
  simpa only [budget, program, prefixBank_zero, prefixBank_all] using hrun

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowCompare
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

private theorem lift_compare {w n : ℕ} (r : FiniteRoutine Sorter.Port) (src : RightSource)
    (s : Stacks Port) (a b : RawSlot w) (lt rt chunk : List Bool) (flag : Bool) (ready : CompareReady w s)
    (hl : s .left = recordBytes a ++ lt) (hr : s src.port = recordBytes b ++ rt)
    (run : r.Runs n (Sorter.ready a b (bank s lt rt)).stacks
      (Sorter.returned w (bank s lt rt) flag chunk).stacks) :
    (r.onPorts (comparePorts src)).Runs n s (compareResult s src lt rt chunk flag) := by
  obtain ⟨hw, hwb, hsl, hsr, ht⟩ := ready
  apply FiniteRoutine.runs_onPorts_framed r (comparePorts_injective src) run
  · intro p
    cases p <;> first | rfl | assumption
  · intro p
    cases src <;> cases p <;> first | rfl | assumption
  · intro p h
    have h₁ : p ≠ .left := Ne.symm (h .left)
    have h₂ : p ≠ src.port := Ne.symm (h .right)
    have h₃ : p ≠ .next := Ne.symm (h .next)
    have h₄ : p ≠ .flags := Ne.symm (h .valid)
    simp only [compareResult, h₁, h₂, h₃, h₄, ite_false]

/-- Verify a cross-site send against the local slot, retaining its unread tail. -/
theorem verify_runs {w : ℕ} (s : Stacks Port) (a b : RawSlot w) (lt rt : List Bool)
    (ready : CompareReady w s) (hl : s .left = recordBytes a ++ lt)
    (hr : s .crossSend = recordBytes b ++ rt) :
    verify.Runs (50*w+18) s (compareResult s .outgoing lt rt [] (verifyOK a b)) :=
  lift_compare Sorter.verify .outgoing s a b lt rt [] (verifyOK a b) ready hl hr
    (Sorter.verify_runs a b (bank s lt rt))

/-- Execute a known comparator orientation on two prepared operand streams. -/
theorem select_runs {w : ℕ} (src : RightSource) (s : Stacks Port) (keepMin : Bool) (a b : RawSlot w)
    (lt rt : List Bool) (ready : CompareReady w s) (hl : s .left = recordBytes a ++ lt)
    (hr : s src.port = recordBytes b ++ rt) :
    (select src keepMin).Runs (65*w+19) s
      (compareResult s src lt rt (recordBytes (chosen keepMin a b)).reverse (selectOK a b)) :=
  lift_compare (Sorter.select keepMin) src s a b lt rt (recordBytes (chosen keepMin a b)).reverse
    (selectOK a b) ready hl hr (Sorter.select_runs keepMin a b (bank s lt rt))

/-- Reading the public orientation takes one instruction before selection. -/
theorem oriented_runs {w : ℕ} (src : RightSource) (s : Stacks Port) (keepMin : Bool) (a b : RawSlot w)
    (lt rt : List Bool) (ready : CompareReady w s) (hkeep : s .orientation = [keepMin])
    (hl : s .left = recordBytes a ++ lt) (hr : s src.port = recordBytes b ++ rt) :
    (oriented src).Runs (65*w+20) s (compareResult (Function.update s .orientation []) src lt rt
      (recordBytes (chosen keepMin a b)).reverse (selectOK a b)) := by
  let t := Function.update s .orientation []
  have ht : CompareReady w t :=
    ⟨ready.width, ready.widthBack, ready.savedLeft, ready.savedRight, ready.selectTmp⟩
  have hr' : t src.port = recordBytes b ++ rt := by cases src <;> exact hr
  have hs := select_runs src t keepMin a b lt rt ht hl hr'
  cases keepMin with
  | false => exact Routine.runs_popCase_false Port.orientation _ _ _ hkeep hs
  | true => exact Routine.runs_popCase_true Port.orientation _ _ _ hkeep hs

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowCrossPass
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem crossPass_runs {w B : ℕ} (s : Stacks Port) (block : Fin B → RawSlot w)
    (i j : Fin B) (keepMin : Bool) (sent peer : RawSlot w) (st rt : List Bool)
    (h : Ready s block i j false keepMin) (hs : s .crossSend = recordBytes sent ++ st)
    (hr : s .crossReceive = recordBytes peer ++ rt) :
    let f := 5*i.val+2+SortGather.cost i.val w
    crossPass.Runs (f + (50*w+18 + (f + (65*w+20)))) (Function.update s .localFlag [])
      (Function.update (result s keepMin (block i) peer (some sent) st rt) .partner (s .partner)) := by
  let t := Function.update s Port.localFlag []
  let a := block i
  let f := 5*i.val+2+SortGather.cost i.val w
  let r₁ := Function.update t Port.left (recordBytes a)
  have ht : FetchReady w t := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have h₁ : (fetch .first).Runs f t r₁ := by
    have he := fetch_runs .first t block i ht h.block_eq h.row_eq
    change (fetch .first).Runs f t (Function.update t Port.left (recordBytes a ++ t .left)) at he
    simpa only [show t .left = [] from h.left, List.append_nil] using he
  let r₂ := compareResult r₁ .outgoing [] st [] (verifyOK a sent)
  have hcmp₁ : CompareReady w r₁ := ⟨h.width,h.widthBack,h.savedLeft,h.savedRight,h.selectTmp⟩
  have h₂ : verify.Runs (50*w+18) r₁ r₂ := verify_runs r₁ a sent [] st hcmp₁ (by
    change recordBytes a = recordBytes a ++ []
    rw [List.append_nil]) hs
  let r₃ := Function.update r₂ Port.left (recordBytes a)
  have ht₂ : FetchReady w r₂ := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have h₃ : (fetch .first).Runs f r₂ r₃ := by
    have he := fetch_runs .first r₂ block i ht₂ h.block_eq h.row_eq
    change (fetch .first).Runs f r₂ (Function.update r₂ Port.left (recordBytes a ++ [])) at he
    simpa only [List.append_nil] using he
  have hcmp₃ : CompareReady w r₃ := ⟨h.width,h.widthBack,h.savedLeft,h.savedRight,h.selectTmp⟩
  have h₄ := oriented_runs .incoming r₃ keepMin a peer [] rt hcmp₃ h.orientation (by
    change recordBytes a = recordBytes a ++ []
    rw [List.append_nil]) hr
  have hrun := h₁.followedBy (h₂.followedBy (h₃.followedBy h₄))
  have he :
      compareResult (Function.update r₃ .orientation []) .incoming [] rt
        (recordBytes (chosen keepMin a peer)).reverse (selectOK a peer) =
      Function.update (result s keepMin a peer (some sent) st rt) .partner (s .partner) := by
    funext p
    cases p <;> first | rfl | exact h.left.symm
  rw [he] at hrun
  exact hrun

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowBranch
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

theorem program_of_local {s m : Stacks Port} {t : ℕ} (hflag : s .localFlag = [true])
    (h : localPass.Runs t (Function.update s .localFlag []) m) :
    program.Runs (t+1+(2*(m .partner).length+1)) s (Function.update m .partner []) := by
  apply FiniteRoutine.Runs.followedBy (a := _) (b := clearPartner) (s := s) (t := m)
  · exact Routine.runs_popCase_true Port.localFlag (Routine.halt false) crossPass.body localPass.body hflag h
  · exact clearPartner_runs m

theorem program_of_cross {s m : Stacks Port} {t : ℕ} (hflag : s .localFlag = [false])
    (h : crossPass.Runs t (Function.update s .localFlag []) m) :
    program.Runs (t+1+(2*(m .partner).length+1)) s (Function.update m .partner []) := by
  apply FiniteRoutine.Runs.followedBy (a := _) (b := clearPartner) (s := s) (t := m)
  · exact Routine.runs_popCase_false Port.localFlag (Routine.halt false) crossPass.body localPass.body hflag h
  · exact clearPartner_runs m

/-- One row visits at most two records of its block, verifies at most one
outgoing field, and selects one of its two operands. -/
theorem rowCost_le {i j B w : ℕ} (hi : i ≤ B) (hj : j ≤ B) :
    (5*i+2+SortGather.cost i w) + (50*w+18) + (5*j+2+SortGather.cost j w) +
      (65*w+20) + 1 + (2*B+1) ≤ 4096*(B+1)*(w+1) := by
  have hiw := Nat.mul_le_mul_right (40*w+12) hi
  have hjw := Nat.mul_le_mul_right (40*w+12) hj
  unfold SortGather.cost
  ring_nf at hiw hjw ⊢
  omega

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortReplayRow
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMSort RAMMemory RAMBoundary

variable {h d w : ℕ}

theorem parsed_chosen (hw : 2 ≤ w) (keepMin : Bool) (a b : RawSlot w) :
    parsedSlot hw (SortRow.chosen keepMin a b) = pick keepMin (parsedSlot hw a) (parsedSlot hw b) := by
  simp only [SortRow.chosen, Sorter.leDecision_eq hw, pick]
  split <;> rfl

theorem chosen_canonical (hw : 2 ≤ w) (keepMin : Bool) {a b : RawSlot w}
    (ha : Canonical hw a) (hb : Canonical hw b) : Canonical hw (SortRow.chosen keepMin a b) := by
  unfold SortRow.chosen
  split <;> assumption

theorem selectOK_iff (hw : 2 ≤ w) (a b : RawSlot w) :
    SortRow.selectOK a b = true ↔ Canonical hw a ∧ Canonical hw b := by
  simp only [SortRow.selectOK, Bool.and_eq_true, canonical_observed hw]

theorem verifyOK_iff (hw : 2 ≤ w) (a b : RawSlot w) :
    SortRow.verifyOK a b = true ↔ (Canonical hw a ∧ Canonical hw b) ∧ a = b := by
  simp only [SortRow.verifyOK, Bool.and_eq_true, selectOK_iff hw, Sorter.equalDecision_eq, decide_eq_true_eq]

private theorem bit_eq (s : Stage (h+d)) (v : Fin (2^d)) (i : Fin (2^h)) :
    (decide ((wireIndex h v.val i.val).eval < (wirePartner h v.val i.val s.stride).eval) ==
      decide ((directionBit h v.val i.val s.phase).eval = 0)) = rowBit s v i := by
  rw [wireIndex_eval, wirePartner_eval, directionBit_eval, orientation]
  rfl

variable (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Fin (2^d))
  (cur : Wires h (OrderedSlot (Word w))) (i : Fin (2^h))

theorem cross_ok (hc : h ≤ s.stride) :
    (scanRow hw raw s v cur i).ok = true ↔
      Canonical hw (fieldWords w raw s 0 i) ∧ Canonical hw (fieldWords w raw s 1 i) ∧
      parsedSlot hw (fieldWords w raw s 0 i) = cur i := by
  simp only [scanRow, hc, dite_true, readSlot_eq, compareSlots_result]
  by_cases ho : Canonical hw (fieldWords w raw s 0 i) <;>
    by_cases hi : Canonical hw (fieldWords w raw s 1 i) <;>
    simp [ho, hi, Bool.and_eq_true]
  rw [ite_eq_left ho, Option.getD_some]
  exact ⟨fun h => ⟨ho,hi,le_antisymm h.1.2 h.2⟩,
    fun h => ⟨⟨⟨ho,hi⟩,h.2.2.le⟩,h.2.2.ge⟩⟩

theorem cross_value (hc : h ≤ s.stride) (hi : Canonical hw (fieldWords w raw s 1 i)) :
    (scanRow hw raw s v cur i).slot =
      pick ((v.val*2^h+i.val).testBit s.stride == (v.val*2^h+i.val).testBit s.phase)
        (cur i) (parsedSlot hw (fieldWords w raw s 1 i)) := by
  simp only [scanRow, hc, dite_true, readSlot_eq]
  change (if (compareSlots _ _).1 == _ then cur i else _) = _
  rw [compareSlots_result, bit_eq, ite_eq_left hi, Option.getD_some]
  rfl

theorem local_ok (hc : s.stride < h) : (scanRow hw raw s v cur i).ok = true := by
  simp [scanRow, Nat.not_le.mpr hc]

theorem local_value (hc : s.stride < h) :
    (scanRow hw raw s v cur i).slot =
      pick ((v.val*2^h+i.val).testBit s.stride == (v.val*2^h+i.val).testBit s.phase)
        (cur i) (cur ⟨partner s.stride i, partner_lt i.isLt hc⟩) := by
  simp only [scanRow, Nat.not_le.mpr hc, dite_false]
  change (if (compareSlots _ _).1 == _ then cur i else _) = _
  rw [compareSlots_result, bit_eq]
  rfl

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortReplayLayer
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMBoundary SortLayerRows

variable {h d w : ℕ}

private theorem checks_row (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Word d)
    (cur : Wires h (RawSlot w)) (hcur : CanonicalBlock hw cur) (i : Word h) :
    (SortLayerRows.checks s cur (fieldWords w raw s 0) (fieldWords w raw s 1) i).all id = true ↔
      (scanRow hw raw s v (decoded hw cur) i).ok = true := by
  by_cases hc : s.stride < h
  · rw [local_ok hw raw s v _ i hc]
    simp only [SortLayerRows.checks, other, hc, ite_true, List.all_cons, List.all_nil,
      id_eq, Bool.and_true, selectOK_iff hw]
    exact ⟨fun _ => trivial, fun _ => ⟨hcur _, hcur _⟩⟩
  · rw [cross_ok hw raw s v _ i (Nat.le_of_not_gt hc)]
    simp only [SortLayerRows.checks, other, hc, ite_false, List.all_cons, List.all_nil,
      id_eq, Bool.and_true, Bool.and_eq_true, selectOK_iff hw, verifyOK_iff hw]
    constructor
    · rintro ⟨⟨_, hi⟩, ⟨_, ho⟩, he⟩
      exact ⟨ho, hi, congrArg (parsedSlot hw) he.symm⟩
    · rintro ⟨ho, hi, he⟩
      exact ⟨⟨hcur i, hi⟩, ⟨hcur i, ho⟩, ((parsed_eq_iff hw ho (hcur i)).mp he).symm⟩

private theorem accepted_row (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Word d)
    (cur : Wires h (RawSlot w)) (i : Word h)
    (hp : (SortLayerRows.checks s cur (fieldWords w raw s 0) (fieldWords w raw s 1) i).all id = true) :
    let result := selected s v cur (fieldWords w raw s 1) i
    Canonical hw result ∧ parsedSlot hw result = (scanRow hw raw s v (decoded hw cur) i).slot := by
  have hsel := (selectOK_iff hw ..).mp (Bool.and_eq_true_iff.mp hp).1
  refine ⟨chosen_canonical hw _ hsel.1 hsel.2, ?_⟩
  by_cases hc : s.stride < h
  · rw [local_value hw raw s v _ i hc]
    simp only [selected, parsed_chosen, other, hc, ite_true, peerIndex, dite_true, keepMin]
  · have hi : Canonical hw (fieldWords w raw s 1 i) := by simpa only [other, hc, ite_false] using hsel.2
    rw [cross_value hw raw s v _ i (Nat.le_of_not_gt hc) hi]
    simp only [selected, parsed_chosen, other, hc, ite_false, keepMin]

private theorem all_rows {α : Type} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).all p = true ↔ ∀ i, p (f i) = true := by
  simp [List.all_eq_true, List.mem_ofFn]

private theorem new_flags (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Word d)
    (cur : Wires h (RawSlot w)) (hcur : CanonicalBlock hw cur) :
    (List.ofFn (SortLayerRows.checks s cur (fieldWords w raw s 0) (fieldWords w raw s 1))).reverse.flatten.all id =
      (scanLayer hw raw s v (decoded hw cur)).ok := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_flatten, List.all_reverse, all_rows]
  simp only [scanLayer, Vector.getElem_ofFn, all_rows, id_eq]
  exact forall_congr' (checks_row hw raw s v cur hcur)

/-- Existing failure flags are retained even when this layer sees arbitrary bits. -/
theorem update_retains (raw : ℕ → Bool) (v : Word d) (x : State h w) (s : Stage (h+d))
    (hp : (update raw v x s).2.all id = true) : x.2.all id = true := by
  simp only [update, List.all_append, Bool.and_eq_true] at hp
  exact hp.2

theorem update_flags (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Word d) (x : State h w)
    (s : Stage (h+d)) (hcur : CanonicalBlock hw x.1) :
    (update raw v x s).2.all id =
      (x.2.all id && (scanLayer hw raw s v (decoded hw x.1)).ok) := by
  simp only [update, List.all_append, new_flags hw raw s v x.1 hcur]
  exact Bool.and_comm ..

theorem update_output (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Word d) (x : State h w)
    (s : Stage (h+d)) (hp : (update raw v x s).2.all id = true) :
    CanonicalBlock hw (update raw v x s).1 ∧
      decoded hw (update raw v x s).1 = (scanLayer hw raw s v (decoded hw x.1)).block := by
  simp only [update, List.all_append, Bool.and_eq_true, List.all_flatten, List.all_reverse, all_rows] at hp
  have rows := fun i => accepted_row hw raw s v x.1 i (hp.1 i)
  exact ⟨fun i => (rows i).1, funext fun i => by simp only [scanLayer, Vector.getElem_ofFn, update, decoded]; exact (rows i).2⟩

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortReplay
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMSort RAMMemory RAMBoundary

variable {h d w : ℕ}

theorem fold_retains (raw : ℕ → Bool) (v : Word d) (ss : List (Stage (h+d))) (x : State h w)
    (hp : (ss.foldl (update raw v) x).2.all id = true) : x.2.all id = true := by
  induction ss generalizing x with
  | nil => exact hp
  | cons s ss ih => exact update_retains raw v x s (ih _ hp)

/-- Starting from any canonical local block and any saved check flags, both
sort scans have the same acceptance. When they pass, parsing the physical
output gives the replayed record array. -/
theorem fold_spec (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Word d) (ss : List (Stage (h+d)))
    (x : State h w) (hcur : CanonicalBlock hw x.1) :
    let final := ss.foldl (update raw v) x
    let checked := scanStages hw raw v ss (decoded hw x.1)
    (final.2.all id = (x.2.all id && checked.ok)) ∧
      (final.2.all id = true → CanonicalBlock hw final.1 ∧ decoded hw final.1 = checked.block) := by
  induction ss generalizing x with
  | nil =>
    exact ⟨(Bool.and_true _).symm, fun _ => ⟨hcur,rfl⟩⟩
  | cons s ss ih =>
    let y := update raw v x s
    let layer := scanLayer hw raw s v (decoded hw x.1)
    have hy : y.2.all id = (x.2.all id && layer.ok) := update_flags hw raw v x s hcur
    change ((ss.foldl (update raw v) y).2.all id =
        (x.2.all id && (layer.ok && (scanStages hw raw v ss layer.block).ok))) ∧
      ((ss.foldl (update raw v) y).2.all id = true →
        CanonicalBlock hw (ss.foldl (update raw v) y).1 ∧
        decoded hw (ss.foldl (update raw v) y).1 = (scanStages hw raw v ss layer.block).block)
    rw [← Bool.and_assoc, ← hy]
    by_cases hgood : y.2.all id = true
    · obtain ⟨hcanon, hblock⟩ := update_output hw raw v x s hgood
      have ht := ih y hcanon
      change decoded hw y.1 = layer.block at hblock
      rw [← hblock]
      exact ht
    · have hfinal : (ss.foldl (update raw v) y).2.all id = false := by
        cases he : (ss.foldl (update raw v) y).2.all id
        · rfl
        · exact (hgood (fold_retains raw v ss y he)).elim
      have hold : y.2.all id = false := by cases he : y.2.all id <;> simp_all
      simp only [hold, hfinal, Bool.false_and, Bool.false_eq_true, false_implies, and_self]

variable {e : ℕ}

/-- For the actual incident messages, passing the physical rows checks both
canonicality and the typed send constraints at this site. -/
theorem fold_messages (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (b : RAMLayout.SendArrays d (2^e) w)
    (v : Word d) (x : State (2+e) w) (hcur : CanonicalBlock hw x.1) :
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    (ss.foldl (update (sortIncident b v) v) x).2.all id = true ↔
      x.2.all id = true ∧ SortCanonical hw hc b v ∧ RAMSort.checks v ss
        (physicalFieldsEquiv.{0,0} (2+e) d _ (unpackMessages (parseMessages hw hc b)).memory.sortSends)
        (decoded hw x.1) := by
  dsimp only
  rw [(fold_spec hw (sortIncident b v) v _ x hcur).1, Bool.and_eq_true, sortScan_messages hw hc b v]

/-- On passing physical messages the output supplied to the predecessor
test is the sorted record block of the typed distributed validator. -/
theorem fold_messages_output (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (b : RAMLayout.SendArrays d (2^e) w)
    (v : Word d) (x : State (2+e) w) (hcur : CanonicalBlock hw x.1) :
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let final := ss.foldl (update (sortIncident b v) v) x
    final.2.all id = true →
      (fun i => (parsedSlot hw (final.1 i)).record) =
        outputAt (unpackMessages (parseMessages hw hc b)).memory v (decoded hw x.1) := by
  intro ss final hp
  have hblock := ((fold_spec hw (sortIncident b v) v ss x hcur).2 hp).2
  have hcan := ((fold_messages hw hc b v x hcur).mp hp).2.1
  exact (congrArg (fun f : Wires (2+e) (OrderedSlot (Word w)) => fun i => (f i).record) hblock).trans
    (sortScan_output hw hc b v (decoded hw x.1) hcan)

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP BurstRAM RAMTape RAMSerialization

theorem digits_value {n m : ℕ} (hm : m ≤ n) : TapeWord.value (digits n m) = m := by
  simp only [digits, TapeWord.value_wordBits, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.lt_succ_of_le hm).trans_le (Nat.le_pow_clog (by decide) _))

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortStartup
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStartup

private theorem logarithm_run (d N : ℕ) :
    rowWidth.Runs (CeilLog.cost 1 N) (bank d N N 0 0) (bank d N 0 (Nat.clog 2 N) 0) := by
  apply FiniteRoutine.runs_ofStackCode_framed
    (by intro x y h; cases x <;> cases y <;> simp_all [logPorts]) rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) (CeilLog.runs 1 N [])
  · intro p; cases p <;> rfl
  · intro p; cases p <;> simp [logPorts, bank, Tally.encode, counts, CeilLog.store]
  · intro p hp; cases p <;> first | rfl | exact (hp .out rfl).elim | exact (hp .src rfl).elim

/-- Only the two new output registers change, even for a non-power-of-two slot count. -/
theorem runs (d N : ℕ) :
    routine.Runs (cost d N) (bank d N 0 0 0) (bank d N 0 (Nat.clog 2 N) (Nat.clog 2 N+d)) := by
  let h := Nat.clog 2 N
  have c₁ := Tally.copyAdd_runs Port.slots .copy .tmp (by decide) (by decide) (by decide)
    (counts d N 0 0 0) rfl
  have c₂ := Tally.copyAdd_runs Port.rowWidth .remaining .tmp (by decide) (by decide) (by decide)
    (counts d N 0 h 0) rfl
  have c₃ := Tally.copyAdd_runs Port.address .remaining .tmp (by decide) (by decide) (by decide)
    (counts d N 0 h h) rfl
  have e₁ : Function.update (counts d N 0 0 0) .copy (0+N) = counts d N N 0 0 := by
    funext p; cases p <;> simp [counts, Function.update]
  have e₂ : Function.update (counts d N 0 h 0) .remaining (0+h) = counts d N 0 h h := by
    funext p; cases p <;> simp [counts, Function.update]
  have e₃ : Function.update (counts d N 0 h h) .remaining (h+d) = counts d N 0 h (h+d) := by
    funext p; cases p <;> rfl
  change (copyAdd .slots .copy).Runs (5*N+2) _ (Tally.encode (Function.update (counts d N 0 0 0) .copy (0+N))) at c₁
  change (copyAdd .rowWidth .remaining).Runs (5*h+2) _ (Tally.encode (Function.update (counts d N 0 h 0) .remaining (0+h))) at c₂
  change (copyAdd .address .remaining).Runs (5*d+2) _ (Tally.encode (Function.update (counts d N 0 h h) .remaining (h+d))) at c₃
  rw [e₁] at c₁
  rw [e₂] at c₂
  rw [e₃] at c₃
  exact ((c₁.followedBy (logarithm_run d N)).followedBy c₂).followedBy c₃

set_option synthInstance.maxSize 1024

end RAMTape.SortStartup

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLink
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLink

open VPVNP.RAMTape TeamPrivateFragment

variable {K L Q R : Type} [DecidableEq K] [DecidableEq L]

/-- A normal return from an installed finite routine enters the caller's continuation at
the same clock tick. Ports outside the embedding retain their contents. -/
theorem routine {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (label : rt.State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename ports (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) (installStacks ports base s) resume (installStacks ports base out) := by
  have h := run.lift ports hp (fun q => q.elim resume label) base (by
    rintro (_ | q) hc
    · contradiction
    · exact rows q)
  exact h

end TeamLink

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowCross
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem program_cross_runs {w B : ℕ} (s : Stacks Port) (block : Fin B → RawSlot w)
    (i j : Fin B) (keepMin : Bool) (sent peer : RawSlot w) (st rt : List Bool)
    (h : Ready s block i j false keepMin) (hs : s .crossSend = recordBytes sent ++ st)
    (hr : s .crossReceive = recordBytes peer ++ rt) :
    ∃ t ≤ 4096*(B+1)*(w+1), program.Runs t s
      (result s keepMin (block i) peer (some sent) st rt) := by
  let out := result s keepMin (block i) peer (some sent) st rt
  have hp := crossPass_runs s block i j keepMin sent peer st rt h hs hr
  have run := program_of_cross h.localFlag hp
  simp only [Function.update_self, Function.update_idem, h.partner_eq, List.length_replicate] at run
  have hclear : Function.update out Port.partner [] = out := by
    change Function.update out Port.partner (out .partner) = out
    exact Function.update_eq_self ..
  rw [hclear] at run
  have hc := rowCost_le (w := w) i.isLt.le i.isLt.le
  have hj := j.isLt
  refine ⟨_, ?_, run⟩
  omega

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowLocal
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem program_local_runs {w B : ℕ} (s : Stacks Port) (block : Fin B → RawSlot w)
    (i j : Fin B) (keepMin : Bool) (h : Ready s block i j true keepMin) :
    ∃ t ≤ 4096*(B+1)*(w+1), program.Runs t s
      (result s keepMin (block i) (block j) none (s .crossSend) (s .crossReceive)) := by
  let t := Function.update s Port.localFlag []
  let a := block i
  let b := block j
  let u := Function.update t Port.left (recordBytes a)
  let v := Function.update u Port.right (recordBytes b)
  have ht : FetchReady w t := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have hu : FetchReady w u := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have h₁ : (fetch .first).Runs (5*i.val+2+SortGather.cost i.val w) t u := by
    have he := fetch_runs .first t block i ht h.block_eq h.row_eq
    change (fetch .first).Runs _ t (Function.update t .left (recordBytes a ++ t .left)) at he
    simpa only [show t .left = [] from h.left, List.append_nil] using he
  have h₂ : (fetch .other).Runs (5*j.val+2+SortGather.cost j.val w) u v := by
    have he := fetch_runs .other u block j hu h.block_eq h.partner_eq
    change (fetch .other).Runs _ u (Function.update u .right (recordBytes b ++ u .right)) at he
    simpa only [show u .right = [] from h.right, List.append_nil] using he
  have hcmp : CompareReady w v := ⟨h.width, h.widthBack, h.savedLeft, h.savedRight, h.selectTmp⟩
  have h₃ := oriented_runs .localRegister v keepMin a b [] [] hcmp h.orientation
    (by change recordBytes a = recordBytes a ++ []; rw [List.append_nil])
    (by change recordBytes b = recordBytes b ++ []; rw [List.append_nil])
  let out := result s keepMin a b none (s .crossSend) (s .crossReceive)
  have hpass := h₁.followedBy (h₂.followedBy h₃)
  have he : compareResult (Function.update v .orientation []) .localRegister [] []
      (recordBytes (chosen keepMin a b)).reverse (selectOK a b) =
      Function.update out .partner (s .partner) := by
    funext p
    cases p <;> first | rfl | exact h.left.symm | exact h.right.symm
  rw [he] at hpass
  have run := program_of_local h.localFlag hpass
  simp only [Function.update_self, Function.update_idem, h.partner_eq, List.length_replicate] at run
  have hclear : Function.update out Port.partner [] = out := by
    change Function.update out Port.partner (out .partner) = out
    exact Function.update_eq_self ..
  rw [hclear] at run
  have hc := rowCost_le (w := w) i.isLt.le j.isLt.le
  have hj := j.isLt
  exact ⟨_, by omega, run⟩

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortLayerRows
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

theorem recordVisit_all (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) (i : Word h) :
    recordVisit s v current send recv next sendTail recvTail flags i := by
  let cur := blockBytes (List.ofFn current)
  let output := pushed (selected s v current recv) next i.val
  let ss := pending s send sendTail i.val
  let rr := pending s recv recvTail i.val
  let fs := latched (checks s current send recv) flags i.val
  let data := bank v s.phase s.stride w cur output ss rr fs
  let rs := prepared s v i data ∘ rowPorts
  have hready := prepared_ready s v i current output ss rr fs
  change SortRow.Ready rs current i (peerIndex s i) (decide (s.stride < h)) (keepMin s v i) at hready
  change ∃ t ≤ _, SortRow.program.Runs t rs (SortRow.result rs _ _ _ _ _ _)
  have hs : rs .crossSend = pending s send sendTail i.val := rfl
  have hr : rs .crossReceive = pending s recv recvTail i.val := rfl
  by_cases hj : s.stride < h
  · rw [decide_eq_true hj] at hready
    have run := SortRow.program_local_runs rs current i (peerIndex s i) (keepMin s v i) hready
    simpa only [other, hj, ↓reduceIte, hs, hr, pending] using run
  · rw [decide_eq_false hj] at hready
    have hsend := hs.trans (pending_cross hj send sendTail i)
    have hrecv := hr.trans (pending_cross hj recv recvTail i)
    have run := SortRow.program_cross_runs rs current i (peerIndex s i) (keepMin s v i) (send i) (recv i)
      (pending s send sendTail (i.val+1)) (pending s recv recvTail (i.val+1)) hready hsend hrecv
    simpa only [other, hj, ↓reduceIte] using run

/-- Complete row traversal at the word width of the five-word record format. -/
theorem runs (_hw : 2 ≤ w) (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) :
    ∃ t ≤ budget h d w s.phase s.stride, program.Runs t
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current)) next
        (fieldsBefore s send sendTail) (fieldsBefore s recv recvTail) flags) h)
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current))
        ((blockBytes (List.ofFn (selected s v current recv))).reverse ++ next) sendTail recvTail
        ((List.ofFn (checks s current send recv)).reverse.flatten ++ flags)) h) :=
  runs_of_visits s v current send recv next sendTail recvTail flags
    (recordVisit_all s v current send recv next sendTail recvTail flags)

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortOneStage
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

/-- The validator returns the selected local block, the unconsumed tail of
the incident stream, and the comparator flags in reverse row order. -/
theorem runs (hw : 2 ≤ w) (s : Stage (h+d)) (v : Word d) (left : ℕ)
    (current send recv : Wires h (RawSlot w)) (tail flags : List Bool) :
    ∃ t ≤ budget h d w, layer.Runs t
      (SortSchedule.bank (data v w h current (stream s send recv tail) flags) left s.phase s.stride)
      (SortSchedule.bank (data v w h (SortLayerRows.selected s v current recv) tail
        ((List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags)) left s.phase s.stride) := by
  obtain ⟨t, ht, first⟩ := prepare_runs s v current send recv tail flags
  obtain ⟨u, hu, scan⟩ := SortLayerRows.runs hw s v current send recv [] [] tail flags
  simp only [List.append_nil] at scan
  have rows := rows_runs v s.phase s.stride w h scan
  let out := SortLayerRows.selected s v current recv
  let checks := (List.ofFn (SortLayerRows.checks s current send recv)).reverse.flatten ++ flags
  have move := advance_runs v s.phase s.stride w h (blockBytes (List.ofFn current))
    (blockBytes (List.ofFn out)) tail checks
  have native := (first.followedBy rows).followedBy move
  simp only [length_blockBytes, List.length_ofFn] at native
  refine ⟨_, ?_, schedule_run v s.phase s.stride w h left current out _ flags tail checks
    (native := program) native⟩
  have hu' := hu.trans (SortLayerRows.budget_le s)
  unfold budget
  omega

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortReplayInput
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary Boundary

variable {w : ℕ}

theorem recordBytes_words (hw : 2 ≤ w) (r : Option (WordRecord w)) :
    recordBytes ((recordFormat hw).words r) = List.ofFn ((recordFormat hw).encode r) := by
  have h := (SuccessorFields.raw_eq_flatten_words ((recordFormat hw).encode r)).symm
  simpa only [recordBytes, recordWords, Format.encode, Equiv.symm_apply_apply] using h

theorem emittedBlock_bytes (hw : 2 ≤ w) (e : ℕ) (records : List (WordRecord w)) :
    blockBytes (List.ofFn (emittedBlock hw e records)) =
      List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) records)) := by
  rw [RecordBuffer.block_serialized]
  simp only [blockBytes, RecordBuffer.serialized, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp [record_width])
  intro j hj hk
  simp only [List.getElem_ofFn, Function.comp_apply, emittedBlock, recordBytes_words]
  rfl

/-- The exact physical output of the record-emission routine supplies the
initial block of the finite sort without any data conversion. -/
theorem close_emittedBlock {hw : 2 ≤ w} {e : ℕ} {records : List (WordRecord w)}
    {s : Stacks RecordBuffer.Port} (h : RecordBuffer.Holds hw (2^e) records s) :
    RecordBuffer.close.Runs ((4*2^e-records.length)*(25*w+12)+1+(2*(4*2^e*5*w)+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer [])
        .output (blockBytes (List.ofFn (emittedBlock hw e records)))) := by
  rw [emittedBlock_bytes]
  exact h.close

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortStages
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStages

open BurstRAM RAMSort RAMLayout RAMBoundary

variable {h d H w : ℕ}

private theorem flags_step (raw : ℕ → Bool) (v : Word d) (x : SortReplay.State h w) (s : Stage (h+d)) :
    (SortReplay.update raw v x s).2.length ≤ x.2.length + 2*2^h := by
  have bound (ls : List (List Bool)) (each : ∀ l ∈ ls, l.length ≤ 2) :
      ls.flatten.length ≤ 2*ls.length := by
    induction ls with
    | nil => rfl
    | cons y ys ih =>
      have hy := each y (by simp)
      have ht := ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  let flags := SortLayerRows.checks s x.1 (SortReplay.fieldWords w raw s 0) (SortReplay.fieldWords w raw s 1)
  have each (i) : (flags i).length ≤ 2 := by
    simp only [flags, SortLayerRows.checks]; split <;> simp
  have hh := bound (List.ofFn flags).reverse (by
    intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hl)
    exact each i)
  simp only [List.length_reverse, List.length_ofFn] at hh
  change ((List.ofFn flags).reverse.flatten ++ x.2).length ≤ _
  rw [List.length_append]
  omega

theorem result_flags_length (raw : ℕ → Bool) (v : Word d) (x : SortReplay.State h w) :
    (result raw v x).2.length ≤ x.2.length + 2*2^h*((h+d+1).choose 2) := by
  have aux (ss : List (Stage (h+d))) (y : SortReplay.State h w) :
      (ss.foldl (SortReplay.update raw v) y).2.length ≤ y.2.length + 2*2^h*ss.length := by
    induction ss generalizing y with
    | nil => simp
    | cons s ss ih =>
      have hs := flags_step raw v y s
      have ht := ih (SortReplay.update raw v y s)
      simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
      omega
  simpa only [result, length_phases] using aux (phases (h+d) (h+d) le_rfl) x

/-- Every finite stage callback returns on every raw slot and field value.
Only the public stream lengths enter the clock. -/
theorem run_incident (hw : 2 ≤ w) (hslots : 2^h = 4*H) (incident : Fin (width d H w) → Bool)
    (raw : ℕ → Bool) (hraw : ∀ k : Fin (width d H w), raw k.val = incident k)
    (v : Word d) (x : SortReplay.State h w) :
    ∃ t ≤ ticks h d w, program.Runs t
      (SortSchedule.bank (data v x ((List.ofFn incident).drop (16*w))) (h+d) 0 0)
      (SortSchedule.bank (data v (result raw v x) []) 0 (h+d) 0) := by
  have one (y : SortReplay.State h w) (s : Stage (h+d)) (tail : List Bool) :
      ∃ t ≤ SortOneStage.budget h d w, SortOneStage.layer.Runs t
        (SortSchedule.bank (data v y (SortStream.bytes w raw s ++ tail)) (h+d-s.phase) s.phase s.stride)
        (SortSchedule.bank (data v (SortReplay.update raw v y s) tail) (h+d-s.phase) s.phase s.stride) := by
    have eq : SortOneStage.stream s (SortReplay.fieldWords w raw s 0) (SortReplay.fieldWords w raw s 1) tail =
        SortStream.bytes w raw s ++ tail := by
      by_cases hl : s.stride < h <;> simp [SortOneStage.stream, SortStream.bytes, hl, List.append_assoc]
    obtain ⟨t, ht, hr⟩ := SortOneStage.runs hw s v (h+d-s.phase) y.1
      (SortReplay.fieldWords w raw s 0) (SortReplay.fieldWords w raw s 1) tail y.2
    rw [eq] at hr
    exact ⟨t, ht, hr⟩
  have trace := SortSchedule.Visits.of_stream SortOneStage.layer (data v) (SortReplay.update raw v)
    (SortStream.bytes w raw) one (phases (h+d) (h+d) le_rfl) x []
  simp only [List.append_nil] at trace
  rw [SortStream.suffix hslots incident raw hraw]
  exact SortSchedule.runs_of_visits SortOneStage.layer trace

end RAMTape.SortStages

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSitePostBank
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMBoundary Boundary

variable {w h d : ℕ}

private theorem boundaryPorts_inj : Function.Injective boundaryPorts := by decide
private theorem flags_disjoint : ∀ j, boundaryPorts j ≠ flagPort := by decide

theorem terminal_count (v : Word d) (prev sent : RawSlot w) (y : SortReplay.State h w)
    (c : ℕ → Stacks Port → ℕ) (extra : ℕ) :
    terminal.body.count c (extra+SiteTerminal.steps d w (2^h) v y.2) (finalBank v prev sent y) =
      (decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent (List.ofFn y.1) && y.2.all id).toNat := by
  have ht := SiteTerminal.count boundaryPorts boundaryPorts_inj addressPort scanTmp flagPort
    (by decide) flags_disjoint prev sent (List.ofFn y.1) v (finalBank v prev sent y) rfl rfl
    (by intro j; cases j <;> first | rfl | simp [boundaryPorts, slotsPort, finalBank, bank,
        SortSchedule.bank, SortStages.data, SortOneStage.data, SortOneStage.bank, Boundary.store,
        SiteTerminal.inputs]) c extra
  simpa only [List.length_ofFn, show finalBank v prev sent y flagPort = y.2 from rfl, terminal] using ht

theorem terminal_total (v : Word d) (prev sent : RawSlot w) (y : SortReplay.State h w)
    (c : ℕ → Stacks Port → Prop) (extra : ℕ) :
    terminal.body.AllStops c (extra+SiteTerminal.steps d w (2^h) v y.2) (finalBank v prev sent y) := by
  have ht := SiteTerminal.total boundaryPorts boundaryPorts_inj addressPort scanTmp flagPort
    (by decide) flags_disjoint prev sent (List.ofFn y.1) v (finalBank v prev sent y) rfl rfl
    (by intro j; cases j <;> first | rfl | simp [boundaryPorts, slotsPort, finalBank, bank,
        SortSchedule.bank, SortStages.data, SortOneStage.data, SortOneStage.bank, Boundary.store,
        SiteTerminal.inputs]) c extra
  simpa only [List.length_ofFn, show finalBank v prev sent y flagPort = y.2 from rfl, terminal] using ht

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSitePostStartup
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMBoundary RAMSerialization RAMLayout Boundary

variable {d h w : ℕ}

theorem prepare_runs (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :
    prepare.Runs (SortStartup.cost d (2^h)) (prestate v prev sent x tail) (initialBank v prev sent x tail) := by
  have hlog : Nat.clog 2 (2^h) = h := Nat.clog_pow _ _ (by decide)
  apply FiniteRoutine.runs_onPorts_framed _ (by decide : Function.Injective preparePorts) (SortStartup.runs d (2^h))
  · intro p; cases p <;> rfl
  · intro p; cases p <;> first | rfl | (simp only [SortStartup.bank, Tally.encode, hlog]; rfl)
  · intro p hp
    have hr := Ne.symm (hp .remaining)
    have hw' := Ne.symm (hp .rowWidth)
    change p ≠ remainingPort at hr
    change p ≠ rowWidthPort at hw'
    simp only [prestate, Function.update_of_ne hr, Function.update_of_ne hw']

theorem prestate_eq_raw (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) (tail : List Bool) :
    prestate v prev sent x tail = rawBank d w (2^h) (BurstRAM.wordBits v)
      (blockBytes (List.ofFn x.1)) tail x.2 (recordBytes prev) (recordBytes sent) := by
  funext p
  rcases p with (c | (((r|e)|o)|u)) | extra
  · cases c <;> rfl
  · cases r <;> rfl
  · cases e <;> rfl
  · cases o <;> rfl
  · cases u; rfl
  · cases extra <;> rfl

theorem prepareSort_run {H : ℕ} (hw : 2 ≤ w) (hslots : 2^h = 4*H)
    (incident : Fin (width d H w) → Bool) (raw : ℕ → Bool) (hraw : ∀ j : Fin (width d H w), raw j.val = incident j)
    (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State h w) :
    ∃ t ≤ SortStartup.cost d (2^h)+SortStages.ticks h d w,
      prepareSort.Runs t (prestate v prev sent x ((List.ofFn incident).drop (16*w)))
        (finalBank v prev sent (SortStages.result raw v x)) := by
  obtain ⟨t, ht, hr⟩ := SortStages.run_incident hw hslots incident raw hraw v x
  have sort : (SortStages.program.onPorts Sum.inl).Runs t
      (initialBank v prev sent x ((List.ofFn incident).drop (16*w)))
      (finalBank v prev sent (SortStages.result raw v x)) := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hr
    · intro k; rfl
    · intro k; rfl
    · rintro (i|e) he
      · exact (he i rfl).elim
      · rfl
  exact ⟨_, Nat.add_le_add_left ht _, (prepare_runs v prev sent x _).followedBy sort⟩

open RAMSort

/-- Starting at the call-to-sort handoff, execute the scheduler and retain
the two physical boundary records for the final predecessor check. -/
theorem prepareSort_messages {e : ℕ} (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w)
    (b : SendArrays d (2^e) w) (v : Word d) (prev sent : RawSlot w) (x : SortReplay.State (2+e) w)
    (hcanon : SortReplay.CanonicalBlock hw x.1) :
    let incident := fun j => (incidentEquiv d (2^e) w b).val (v, (offset d (2^e) w).symm j)
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let mem := (unpackMessages (parseMessages hw hc b)).memory
    ∃ t ≤ SortStartup.cost d (4*2^e) + SortStages.ticks (2+e) d w, ∃ y : SortReplay.State (2+e) w,
      prepareSort.Runs t (prestate v prev sent x ((List.ofFn incident).drop (16*w))) (finalBank v prev sent y) ∧
      y.2.length ≤ x.2.length + 2*2^(2+e)*(((2+e)+d+1).choose 2) ∧
      (y.2.all id = true ↔ x.2.all id = true ∧ SortCanonical hw hc b v ∧
        RAMSort.checks v ss (physicalFieldsEquiv.{0,0} (2+e) d _ mem.sortSends) (SortReplay.decoded hw x.1)) ∧
      (y.2.all id = true → (fun i => (parsedSlot hw (y.1 i)).record) =
        outputAt mem v (SortReplay.decoded hw x.1)) := by
  intro incident ss mem
  have hraw (k : Fin (width d (2^e) w)) : sortIncident b v k.val = incident k := readIncident_at _ k
  obtain ⟨t, ht, hr⟩ := prepareSort_run hw (record_width e) incident (sortIncident b v) hraw v prev sent x
  rw [record_width] at ht
  exact ⟨t, ht, SortStages.result (sortIncident b v) v x, hr, SortStages.result_flags_length _ _ _,
    SortReplay.fold_messages hw hc b v x hcanon, SortReplay.fold_messages_output hw hc b v x hcanon⟩

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSitePostSpec
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMLayout RAMSort RAMBoundary Boundary

variable {d e w : ℕ}

theorem boundary_decision (hw : 2 ≤ w) {B S : ℕ} (hB : 0 < B)
    (messages : RAMBoundary.Sends S (Word w)) (v : Fin S) (previous sent : RawSlot w)
    (block : Fin B → RawSlot w)
    (hp : (parsedSlot hw previous).record = RAMBoundary.receive messages v)
    (hs : v.val+1 < S → (parsedSlot hw sent).record = RAMBoundary.outgoing messages v)
    (hzero : v.val = 0 → (recordBytes previous).all (!·) = true)
    (hlast : S ≤ v.val+1 → (recordBytes sent).all (!·) = true) :
    decision (decide (0<v.val)) (decide (v.val+1<S)) previous sent (List.ofFn block) = true ↔
      RAMBoundary.checkAt hB messages v (fun i => (parsedSlot hw (block i)).record) := by
  have iff := Boundary.path_count_checkAt_iff hw hB messages v previous sent block hp hs
  dsimp only at iff
  have cnt := Boundary.path_count (decide (0<v.val)) (decide (v.val+1<S)) previous sent (List.ofFn block)
  simp only [List.length_ofFn] at cnt
  rw [cnt, Bool.toNat_eq_one] at iff
  exact ⟨fun h => (iff.mp h).2.1, fun h => iff.mpr ⟨hzero,h,hlast⟩⟩

theorem decision_iff (hw : 2 ≤ w) (hc : 2^d*2^e<2^w) (b : SendArrays d (2^e) w) (v : Word d)
    (x y : SortReplay.State (2+e) w) (prev sent : RawSlot w) :
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let m := (unpackMessages (parseMessages hw hc b)).memory
    (y.2.all id = true ↔ x.2.all id = true ∧ SortCanonical hw hc b v ∧ RAMSort.checks v ss
      (physicalFieldsEquiv.{0,0} (2+e) d _ m.sortSends) (SortReplay.decoded hw x.1)) →
    (y.2.all id = true → (fun i => (parsedSlot hw (y.1 i)).record) = outputAt m v (SortReplay.decoded hw x.1)) →
    (parsedSlot hw prev).record = RAMBoundary.receive m.lastRecords v →
    (v.val+1 < 2^d → (parsedSlot hw sent).record = RAMBoundary.outgoing m.lastRecords v) →
    (v.val = 0 → (recordBytes prev).all (!·) = true) →
    (2^d ≤ v.val+1 → (recordBytes sent).all (!·) = true) →
    ((decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent (List.ofFn y.1) && y.2.all id) = true ↔
      x.2.all id = true ∧ SortCanonical hw hc b v ∧ MemoryAt m v (SortReplay.decoded hw x.1)) := by
  intro ss m flagSort blockSort hp hs hz hl
  have hb := boundary_decision hw (Nat.two_pow_pos (2+e)) m.lastRecords v prev sent y.1 hp hs hz hl
  rw [Bool.and_eq_true, hb, MemoryAt]
  constructor
  · rintro ⟨hb, hf⟩
    obtain ⟨h₁,h₂,h₃⟩ := flagSort.mp hf
    rw [blockSort hf] at hb
    exact ⟨h₁,h₂,h₃,hb⟩
  · rintro ⟨h₁,h₂,h₃,hb⟩
    have hf := flagSort.mpr ⟨h₁,h₂,h₃⟩
    rw [blockSort hf]
    exact ⟨hb,hf⟩

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSitePost
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM RAMLayout RAMSort RAMBoundary Boundary

variable {d e w : ℕ}

/-- At every time above the explicit cutoff, every continuation sees the same
closed decision, and every computation path has halted. -/
theorem complete_spec (hw : 2 ≤ w) (hc : 2^d*2^e<2^w) (b : SendArrays d (2^e) w) (v : Word d)
    (x : SortReplay.State (2+e) w) (hcanon : SortReplay.CanonicalBlock hw x.1) (prev sent : RawSlot w) :
    let m := (unpackMessages (parseMessages hw hc b)).memory
    let start := prestate v prev sent x ((List.ofFn (RAMLayout.incidentBits b v)).drop (16*w))
    let accepts := x.2.all id = true ∧ SortCanonical hw hc b v ∧ MemoryAt m v (SortReplay.decoded hw x.1)
    ∀ (_hp : (parsedSlot hw prev).record = RAMBoundary.receive m.lastRecords v)
      (_hs : v.val+1 < 2^d → (parsedSlot hw sent).record = RAMBoundary.outgoing m.lastRecords v)
      (_hz : v.val = 0 → (recordBytes prev).all (!·) = true)
      (_hl : 2^d ≤ v.val+1 → (recordBytes sent).all (!·) = true)
      (t : ℕ), budget d e w x.2.length ≤ t →
      (∀ c, complete.body.count c t start = @ite ℕ accepts (Classical.propDecidable _) 1 0) ∧
        (∀ c, complete.body.AllStops c t start) := by
  classical
  intro m start accepts hp hs hz hl t ht
  obtain ⟨ticks, hTicks, y, run, hflags, hsort, hout⟩ := prepareSort_messages hw hc b v prev sent x hcanon
  change prepareSort.Runs ticks start (finalBank v prev sent y) at run
  let k := SiteTerminal.steps d w (2^(2+e)) v y.2
  have hterm := SiteTerminal.steps_le d w (2^(2+e)) v y.2
  change k ≤ _ at hterm
  have hcost : ticks + k ≤ t := by
    unfold budget at ht
    omega
  let extra := t - (ticks + k)
  have heq : t = (extra+k)+ticks := by dsimp [extra]; omega
  let ok := decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent (List.ofFn y.1) && y.2.all id
  have iff : ok = true ↔ accepts := decision_iff hw hc b v x y prev sent hsort hout hp hs hz hl
  constructor
  · intro c
    change (prepareSort.body.followedBy terminal.body).count c t start = _
    rw [Routine.count_followedBy, heq, run.count_eq]
    exact (terminal_count v prev sent y c extra).trans (by
      change ok.toNat = _
      by_cases h : accepts
      · rw [ite_eq_left h, iff.mpr h]; rfl
      · have hfalse : ok = false := Bool.eq_false_iff.mpr (fun hg => h (iff.mp hg))
        rw [ite_eq_right h, hfalse]; rfl)
  · intro c
    change (prepareSort.body.followedBy terminal.body).AllStops c t start
    rw [Routine.allStops_followedBy, heq, run.allStops_iff]
    exact terminal_total v prev sent y c extra

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeSortingFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMLayout RAMMemory RAMSerialization RAMSort RAMTape RAMBoundary

variable {d e w : ℕ}

/-- Raw boundary positions decode to the successor and predecessor in the shared assignment. -/
theorem parsed_edges (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w) (v : Word d) :
    (parsedSlot hw (incoming a v)).record = RAMBoundary.receive (memory hw hc a).lastRecords v ∧
    (parsedSlot hw (outgoing a v)).record = RAMBoundary.outgoing (memory hw hc a).lastRecords v := by
  constructor
  · rcases v with ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ i =>
      change _ = (memory hw hc a).lastRecords ⟨i, by omega⟩
      rw [parseBoundary]
      simp [incoming]
  · by_cases hv : v.val+1 < 2^d
    · simp [outgoing, RAMBoundary.outgoing, hv, parseBoundary]
    · simp [outgoing, RAMBoundary.outgoing, hv]; rfl

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeSortingGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMBoundary SuccessorFields

attribute [local instance] portDecidableEq

private theorem guardPort_inj : Function.Injective guardPort := by
  intro i j he
  cases i <;> cases j <;> simp_all [guardPort]

private theorem checkBoundary_runs {w : ℕ} (src : SitePost.Port) (a : RawSlot w)
    (p : Stacks SitePost.Port) (ha : p src = Boundary.recordBytes a) :
    (checkBoundary src).Runs (100*w+22) (bank p w [] [])
      (bank (Function.update p SitePost.flagPort (Sorter.verifyOK a a :: p SitePost.flagPort)) w [] []) := by
  let bs := Boundary.recordBytes a
  have copyLeft : (prependCopy (.inr src) (.inl .left) (.inl .tmp)).Runs (25*w+2)
      (bank p w [] []) (bank p w bs []) := by
    have h := prependCopy_runs (K := Port) (.inr src) (.inl .left) (.inl .tmp)
      (by simp) (by simp) (by decide) (bank p w [] []) rfl
    rw [show bank p w [] [] (.inr src) = bs from ha, Boundary.length_recordBytes] at h
    convert h using 1
    · omega
    · funext k
      rcases k with k | k
      · cases k <;> simp [bank, Function.update]
      · simp [bank, Function.update]
  have copyRight : (prependCopy (.inr src) (.inl .right) (.inl .tmp)).Runs (25*w+2)
      (bank p w bs []) (bank p w bs bs) := by
    have h := prependCopy_runs (.inr src : Port) (.inl .right) (.inl .tmp)
      (by simp) (by simp) (by decide) (bank p w bs []) rfl
    rw [show bank p w bs [] (.inr src) = bs from ha, Boundary.length_recordBytes] at h
    convert h using 1
    · omega
    · funext k
      rcases k with k | k
      · cases k <;> simp [bank, Function.update]
      · simp [bank, Function.update]
  let z : Sorter.Bank := ⟨[],[],[],[],[],[],[],[],p SitePost.flagPort⟩
  let q := Function.update p SitePost.flagPort (Sorter.verifyOK a a :: p SitePost.flagPort)
  have verify : (Sorter.verify.onPorts guardPort).Runs (50*w+18) (bank p w bs bs) (bank q w [] []) := by
    apply Sorter.verify.runs_onPorts_framed guardPort_inj (Sorter.verify_runs a a z)
    · intro k; cases k <;> first | rfl | simp [bank, guardPort, Sorter.ready, Sorter.Bank.stacks, bs, z]
    · intro k; cases k <;> rfl
    · intro k hk
      rcases k with k | k
      · cases k <;> first | rfl | exact (hk .left rfl).elim | exact (hk .right rfl).elim
      · exact Function.update_of_ne (fun e => hk .valid (congrArg Sum.inr e.symm)) ..
  simpa only [checkBoundary, show 25*w+2+(25*w+2+(50*w+18)) = 100*w+22 by omega]
    using copyLeft.followedBy (copyRight.followedBy verify)

private theorem initWidth_runs (p : Stacks SitePost.Port) (w : ℕ)
    (hw : p SitePost.widthPort = List.replicate w true) :
    (prependCopy (.inr SitePost.widthPort) (.inl .width) (.inl .tmp)).Runs (5*w+2)
      (inputBank p) (bank p w [] []) := by
  have h := prependCopy_runs (.inr SitePost.widthPort : Port) (.inl .width) (.inl .tmp)
    (by decide) (by decide) (by decide) (inputBank p) rfl
  rw [show inputBank p (.inr SitePost.widthPort) = List.replicate w true from hw, List.length_replicate] at h
  convert h using 1
  funext k
  rcases k with k | k
  · cases k <;> simp [bank, inputBank, Function.update]
  · simp [bank, inputBank, Function.update]

private theorem replaceFlags {h d w : ℕ} (v : Word d) (prev sent : RawSlot w)
    (x : SortReplay.State h w) (tail flags : List Bool) :
    Function.update (SitePost.prestate v prev sent x tail) SitePost.flagPort flags =
      SitePost.prestate v prev sent (x.1, flags) tail := by
  simp only [SitePost.prestate_eq_raw]
  funext p
  rcases p with (c | (((r|e)|o)|u)) | extra
  · cases c <;> rfl
  · cases r <;> rfl
  · cases e <;> rfl
  · cases o <;> rfl
  · cases u; rfl
  · cases extra <;> rfl

/-- Both checks read the actual retained edge records and return before sorting,
contributing a verdict bit each. No well-formedness premise is needed. -/
theorem guard_runs {h d w : ℕ} (v : Word d) (prev sent : RawSlot w)
    (x : SortReplay.State h w) (tail : List Bool) :
    let flags := Sorter.verifyOK sent sent :: Sorter.verifyOK prev prev :: x.2
    ∃ out, guard.Runs (205*w+46) (inputBank (SitePost.prestate v prev sent x tail)) out ∧
      out ∘ Sum.inr = SitePost.prestate v prev sent (x.1, flags) tail := by
  let p := SitePost.prestate v prev sent x tail
  let q := Function.update p SitePost.flagPort (Sorter.verifyOK prev prev :: p SitePost.flagPort)
  let z := Function.update q SitePost.flagPort (Sorter.verifyOK sent sent :: q SitePost.flagPort)
  have a := initWidth_runs p w rfl
  have b := checkBoundary_runs SitePost.previousPort prev p rfl
  have c := checkBoundary_runs SitePost.sentPort sent q rfl
  refine ⟨bank z w [] [], ?_, ?_⟩
  · simpa only [guard, show 5*w+2+(100*w+22+(100*w+22)) = 205*w+46 by omega]
      using a.followedBy (b.followedBy c)
  · change Function.update q SitePost.flagPort _ = _
    simp only [q, Function.update_self, Function.update_idem]
    exact replaceFlags ..

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeSorting
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMLayout RAMMemory RAMSerialization RAMSort RAMBoundary

attribute [local instance] portDecidableEq

variable {d e w : ℕ}

private theorem decoded_rawBlock (hw : 2 ≤ w) (e : ℕ) (v : Word d)
    (x : ℕ → Option (WordRecord w)) :
    SortReplay.decoded hw (rawBlock hw e v x) = block (2+e) v.val (wire x) := by
  funext i
  simp [rawBlock, SortReplay.decoded, parsedSlot, Format.parse_words, block, wire]

/-- The actual finite table counts exactly one path on local success and zero otherwise.
All paths halt at the stated time, for arbitrary messages and malformed field contents. -/
theorem program_spec (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (v : Word d) (x : ℕ → Option (WordRecord w)) (t : ℕ) (ht : siteBudget d e w ≤ t) :
    let ok := FormatAt hw hc a v ∧ MemoryAt (memory hw hc a) v (block (2+e) v.val (wire x))
    (∀ c, program.body.count c t (siteInput hw a v x) = @ite ℕ ok (Classical.propDecidable _) 1 0) ∧
      (∀ c, program.body.AllStops c t (siteInput hw a v x)) := by
  classical
  intro ok
  let prev := incoming a v
  let sent := outgoing a v
  let flags := [Sorter.verifyOK sent sent, Sorter.verifyOK prev prev]
  let raw := rawBlock hw e v x
  let tail := (List.ofFn (incidentBits (embedFields a) v)).drop (16*w)
  obtain ⟨out, run, hout⟩ := guard_runs v prev sent (raw, []) tail
  change guard.Runs (205*w+46) (siteInput hw a v x) out at run
  change out ∘ Sum.inr = SitePost.prestate v prev sent (raw, flags) tail at hout
  have hcan : SortReplay.CanonicalBlock hw raw := fun i =>
    (SortReplay.canonical_iff hw _).mpr ⟨_, rfl⟩
  have zeroBytes : (Boundary.recordBytes (fun _ : Fin 5 => (0 : Word w))).all (!·) = true := by
    change (Boundary.recordBytes ((recordFormat hw).words none)).all (!·) = true
    rw [SortReplay.recordBytes_words, recordFormat_empty]
    simp
  obtain ⟨hp, hs⟩ := parsed_edges hw hc a v
  let remaining := t - (205*w+46)
  have htime : t = remaining + (205*w+46) := by unfold siteBudget at ht; dsimp [remaining]; omega
  have hbudget : SitePost.budget d e w flags.length ≤ remaining := by
    change SitePost.budget d e w 2 ≤ _
    unfold siteBudget at ht; dsimp [remaining]; omega
  have post := SitePost.complete_spec hw hc (embedFields a) v (raw, flags) hcan prev sent hp
    (fun _ => hs) (fun hv => by simpa [prev, incoming, hv] using zeroBytes)
    (fun hv => by simpa [sent, outgoing, Nat.not_lt.mpr hv] using zeroBytes) remaining hbudget
  have hok : (flags.all id = true ∧ SortCanonical hw hc (embedFields a) v ∧
      MemoryAt (memory hw hc a) v (SortReplay.decoded hw raw)) ↔ ok := by
    simp only [flags, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, id_eq,
      Sorter.verifyOK_iff hw, and_true, ← SortReplay.canonical_iff, raw, decoded_rawBlock,
      ok, FormatAt, prev, sent]
    tauto
  constructor
  · intro c
    change (guard.body.followedBy (SitePost.complete.onPorts Sum.inr).body).count _ _ _ = _
    rw [Routine.count_followedBy, htime, run.count_eq, FiniteRoutine.count_onPorts _ _ Sum.inr_injective, hout]
    apply (post.1 _).trans
    split <;> split <;> first | rfl | (rename_i hy hn; exact (hn (hok.mp hy)).elim) | (rename_i hn hy; exact (hn (hok.mpr hy)).elim)
  · intro c
    change (guard.body.followedBy (SitePost.complete.onPorts Sum.inr).body).AllStops _ _ _
    rw [Routine.allStops_followedBy, htime, run.allStops_iff, FiniteRoutine.allStops_onPorts _ _ Sum.inr_injective, hout]
    exact post.2 _

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteCut
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape

private theorem marks_runs (f : Field) (k : ℕ) (s : Stacks Port) (hs : s scratch = []) :
    (marks_C144 f k).Runs (k*(5*(s (template f)).length+2)+1) s
      (Function.update s count (List.replicate (k*(s (template f)).length) true ++ s count)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let L := (s (template f)).length
    let mid := Function.update s count (List.replicate L true ++ s count)
    have h₁ : (WordCopy.mapWord scratch count (fun _ => true) (template f)).Runs (5*L+2) s mid := by
      simpa [mid,L,List.map_const'] using WordCopy.mapWord_run scratch count (fun _ => true)
        (by cases f <;> decide : template f ≠ scratch) (by cases f <;> decide) (by decide) s hs
    have h₂ := ih mid (by simpa [mid] using hs)
    have eq : mid (template f) = s (template f) := by cases f <;> rfl
    rw [eq] at h₂
    change (marks_C144 f k).Runs (k*(5*L+2)+1) mid
      (Function.update mid count (List.replicate (k*L) true ++ mid count)) at h₂
    change (marks_C144 f (k+1)).Runs ((k+1)*(5*L+2)+1) s
      (Function.update s count (List.replicate ((k+1)*L) true ++ s count))
    rw [show (k+1)*(5*L+2)+1 = (5*L+2)+(k*(5*L+2)+1) by ring, Nat.succ_mul k L, List.replicate_add]
    simpa only [marks_C144, mid, Function.update_self, Function.update_idem, List.append_assoc]
      using h₁.followedBy h₂

private theorem reader_inj (lane : Bool) (f : Field) : Function.Injective (readerPorts lane f) := by
  intro i j h; cases i <;> cases j <;> simp_all [readerPorts]

/-- Bound-independent run on arbitrary raw bits, including malformed record tags. -/
theorem take_runs (lane : Bool) (f : Field) (s : Stacks Port) (data suffix : List Bool)
    (hin : s source = data ++ suffix) (hlen : data.length = copies f * (s (template f)).length)
    (hc : s count = []) (ht : s scratch = []) :
    (take lane f).Runs (10*data.length+2*copies f+3) s (putField s lane f data suffix) := by
  let mid := Function.update s count (List.replicate data.length true)
  have hm := marks_runs f (copies f) s ht
  rw [← hlen, hc, List.append_nil] at hm
  have hd := InputReader.readField_runs (mid ∘ readerPorts lane f) .header data suffix hin
    (by change mid count = _; exact Function.update_self ..) ht
  have hr : ((FiniteRoutine.ofRoutine (InputReader.readField .header)).onPorts (readerPorts lane f)).Runs
      (5*data.length+2) mid (putField s lane f data suffix) := by
    apply (FiniteRoutine.ofRoutine (InputReader.readField .header)).runs_onPorts_framed (reader_inj lane f) hd
    · intro p; rfl
    · intro p
      cases p <;> simp [putField, InputReader.fieldResult, InputReader.Field.counter, InputReader.Field.output,
        readerPorts, mid, hc]
    · intro p hp
      have h₁ : p ≠ source := fun e => hp .input e.symm
      have h₂ : p ≠ .post lane f.sink := fun e => hp .header e.symm
      have h₃ : p ≠ count := fun e => hp .count e.symm
      simp [putField,mid,h₁,h₂,h₃]
  have he : copies f*(5*(s (template f)).length+2)+1+(5*data.length+2) =
      10*data.length+2*copies f+3 := by rw [hlen]; ring
  simpa only [take, he] using hm.followedBy hr

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeSortingLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMMemory RAMSerialization RAMSort

attribute [local instance] portDecidableEq

variable {w e d : ℕ}

/-- After closing the local pair buffer the physical post-pass reads its bytes verbatim. -/
theorem rawBlock_eq_emitted (hw : 2 ≤ w) (rows : Word d → List (WordRecord w)) (v : Word d) :
    rawBlock hw e v (rowInput e rows) = SortReplay.emittedBlock hw e (rows v) := by
  funext i
  rw [rawBlock, rowInput_at]
  rfl

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeSortingLanes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting.Lanes

open VPVNP RAMTape

private theorem return_count {K Q : Type} [DecidableEq K] (r : Routine K Q)
    (n m weight : ℕ) (q : Option Q) (s : Stacks K) (hc : r.AllStopsFrom (fun _ _ => False) n q s)
    (c : ℕ → Stacks K → ℕ) (hnext : ∀ t ≥ m, ∀ z, c t z = weight) :
    (onAccept r).countFrom c (n+m) q s = r.countFrom (fun _ _ => 0) n q s * weight := by
  induction n generalizing q s with
  | zero => cases q <;> exact hc.elim
  | succ n ih =>
    cases q with
    | none => exact hc.elim
    | some q =>
      rw [Nat.succ_add, Routine.countFrom, Routine.countFrom]
      simp only [Routine.AllStopsFrom] at hc
      cases op : r.code q with
      | halt b => cases b <;> simp [onAccept, op, hnext _ (Nat.le_add_left ..)]
      | choose l u =>
        simp only [onAccept, op] at hc ⊢
        exact (congrArg₂ (·+·) (ih _ _ hc.1) (ih _ _ hc.2)).trans (Nat.add_mul ..).symm
      | _ => simp only [onAccept, op] at hc ⊢; exact ih _ _ hc

private theorem return_stops {K Q : Type} [DecidableEq K] (r : Routine K Q)
    (n m : ℕ) (q : Option Q) (s : Stacks K) (hc : r.AllStopsFrom (fun _ _ => False) n q s)
    (c : ℕ → Stacks K → Prop) (hnext : ∀ t ≥ m, ∀ z, c t z) :
    (onAccept r).AllStopsFrom c (n+m) q s := by
  induction n generalizing q s with
  | zero => cases q <;> exact hc.elim
  | succ n ih =>
    cases q with
    | none => exact hc.elim
    | some q =>
      rw [Nat.succ_add, Routine.AllStopsFrom]
      simp only [Routine.AllStopsFrom] at hc
      cases op : r.code q with
      | halt b => cases b <;> simp [onAccept, op, hnext _ (Nat.le_add_left ..)]
      | choose l u => simp only [onAccept, op] at hc ⊢; exact ⟨ih _ _ hc.1, ih _ _ hc.2⟩
      | _ => simp only [onAccept, op] at hc ⊢; exact ih _ _ hc

variable {K : Type} [DecidableEq K]

/-- On an owner of two virtual blocks the two observed path counts multiply, and all
branches finish within the sum of the clocks. Counts are uniform over caller continuations. -/
theorem both_spec (r : FiniteRoutine K) (s : Stacks (Bool × K)) (n m a b : ℕ)
    (hfirst : (∀ c, r.body.count c n (s ∘ Prod.mk false) = a) ∧
      (∀ c, r.body.AllStops c n (s ∘ Prod.mk false)))
    (hsecond : ∀ t ≥ m, (∀ c, r.body.count c t (s ∘ Prod.mk true) = b) ∧
      (∀ c, r.body.AllStops c t (s ∘ Prod.mk true))) :
    (∀ c, (both r).body.count c (n+m) s = a*b) ∧ (∀ c, (both r).body.AllStops c (n+m) s) := by
  have inj (flag : Bool) : Function.Injective (Prod.mk flag : K → Bool × K) := fun _ _ h => (Prod.mk.inj h).2
  have rest (z : Stacks K) : installStacks (Prod.mk false) s z ∘ Prod.mk true = s ∘ Prod.mk true := by
    funext k
    exact installStacks_outside _ _ (by simp)
  constructor
  · intro c
    change (((FiniteRoutine.ofRoutine (onAccept r.body)).onPorts (Prod.mk false)).body.followedBy
      (r.onPorts (Prod.mk true)).body).count c (n+m) s = _
    rw [Routine.count_followedBy, FiniteRoutine.count_onPorts _ _ (inj false)]
    exact (return_count r.body n m b _ _ (hfirst.2 _) _ (fun t ht z => by
      rw [FiniteRoutine.count_onPorts _ _ (inj true), rest]
      exact (hsecond t ht).1 _)).trans (congrArg (· * b) (hfirst.1 _))
  · intro c
    change (((FiniteRoutine.ofRoutine (onAccept r.body)).onPorts (Prod.mk false)).body.followedBy
      (r.onPorts (Prod.mk true)).body).AllStops c (n+m) s
    rw [Routine.allStops_followedBy, FiniteRoutine.allStops_onPorts _ _ (inj false)]
    apply return_stops r.body n m _ _ (hfirst.2 _)
    intro t ht z
    rw [FiniteRoutine.allStops_onPorts _ _ (inj true), rest]
    exact (hsecond t ht).2 _

attribute [local instance] TeamTapeSorting.portDecidableEq

end TeamTapeSorting.Lanes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRoute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes)

variable {d e w : ℕ}

/-- Starting from any raw assignment, this virtual site receives exactly its predecessor,
successor and comparator payloads. A trailing second virtual block or any other fields
remain available to the owner's continuation. -/
theorem row_runs (lane : Bool) (a : Fields d e w) (v : Word d) (s : Stacks Port) (rest : List Bool)
    (hin : s source = rowBits a v ++ rest) (hw : (s widthSource).length = w)
    (hc : (s .suffixSize).length = comparisonSize d e w) (hmarks : s (.work .count) = [])
    (ht : s (.work .tmp) = []) :
    (row lane).Runs (rowTime w (comparisonSize d e w)) s (routed lane a v rest s) := by
  let prev := recordBytes (incoming a v)
  let sent := recordBytes (outgoing a v)
  let cmp := comparisonBits a v
  let x := putField s lane .previous prev (sent ++ (cmp ++ rest))
  let y := putField x lane .sent sent (cmp ++ rest)
  have h₁ := take_runs lane .previous s prev (sent ++ (cmp ++ rest))
    (by simpa [rowBits,prev,sent,cmp,List.append_assoc] using hin)
    (by simp [copies,template,prev,hw]) hmarks ht
  have h₂ := take_runs lane .sent x sent (cmp ++ rest)
    (by simp [x,putField]) (by simp [copies,template,x,putField,sent,hw])
    (by simpa [x,putField] using hmarks) (by simpa [x,putField] using ht)
  have h₃ := take_runs lane .comparisons y cmp rest
    (by simp [y,putField]) (by simp [copies,template,y,x,putField,cmp,hc])
    (by simpa [y,x,putField] using hmarks) (by simpa [y,x,putField] using ht)
  have h := (h₁.followedBy h₂).followedBy h₃
  simp only [prev,sent,cmp, Boundary.length_recordBytes,comparisonBits_length,copies] at h
  convert h using 1 <;> first | rfl | (unfold rowTime; omega)

/-- The source and public layout after routing. -/
theorem routed_frame (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port) :
    routed lane a v rest s source = rest ∧ routed lane a v rest s widthSource = s widthSource ∧
    routed lane a v rest s .suffixSize = s .suffixSize ∧
    ∀ p, routed lane a v rest s (.work p) = s (.work p) := by simp [routed, putField]

/-- Each named sorting port receives exactly its field. These equations allow the verifier
to identify its initial bank after a raw extraction, even when boundary tags are malformed. -/
theorem routed_fields (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port) :
    let r := routed lane a v rest s
    r (.post lane SitePost.previousPort) = recordBytes (incoming a v) ++ s (.post lane SitePost.previousPort) ∧
    r (.post lane SitePost.sentPort) = recordBytes (outgoing a v) ++ s (.post lane SitePost.sentPort) ∧
    r (.post lane SitePost.incidentPort) = comparisonBits a v ++ s (.post lane SitePost.incidentPort) := by
  have h₁ : SitePost.incidentPort ≠ SitePost.previousPort := by decide
  have h₂ : SitePost.incidentPort ≠ SitePost.sentPort := by decide
  have h₃ : SitePost.sentPort ≠ SitePost.previousPort := by decide
  simp [routed, putField, Field.sink, h₁, h₂, h₃, h₁.symm, h₂.symm, h₃.symm]

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape TeamTapeSorting

private theorem sizePort_inj : Function.Injective sizePort := by
  intro i j h
  rcases i with i | i | _ | _ | _ <;> rcases j with j | j | _ | _ | _ <;>
    first | cases i <;> cases j <;> simp_all [sizePort] | cases i <;> simp_all [sizePort] |
      cases j <;> simp_all [sizePort] | simp_all [sizePort]

/-- After reading the tagged length, the literal remainder is preserved, the unary count
matches the actual Batcher suffix, and all other parser registers remain in place. -/
theorem readSize_runs (n d e w : ℕ) (hsize : comparisonSize d e w ≤ n)
    (s : Stacks Port) (rest : List Bool)
    (hin : s (.entry (.inl (.peek .input))) = sizeBits n d e w ++ rest)
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (hs : s (.entry (.inl .scratch)) = []) (hc : s .suffixSize = []) :
    ∃ t ≤ 7*comparisonSize d e w + 9*Nat.clog 2 (n+1)+3,
      readSize.Runs t s (Function.update (Function.update s (.entry (.inl (.peek .input))) rest)
        .suffixSize (List.replicate (comparisonSize d e w) true)) := by
  let L := comparisonSize d e w
  let bs := TeamTapeInput.digits n L
  let out := Function.update (Function.update s (.entry (.inl (.peek .input))) rest) .suffixSize (List.replicate L true)
  obtain ⟨t,ht,run⟩ := TeamTapeInput.readLength_runs .routing (s ∘ sizePort) bs rest hin hb hh hs hc
  have eq : TapeWord.value bs = L := TeamTapeInput.digits_value hsize
  rw [eq] at ht run
  have hl : bs.length = Nat.clog 2 (n+1) := length_wordBits _
  rw [hl] at ht
  refine ⟨t,ht,?_⟩
  apply (TeamTapeInput.readLength .routing).runs_onPorts_framed sizePort_inj run
  · intro i; rfl
  · intro i; rcases i with i | i | _ | _ | _ <;> first | cases i <;> rfl | rfl
  · intro i hi
    have h₁ : i ≠ .entry (.inl (.peek .input)) := fun e => hi (.peek .input) e.symm
    have h₂ : i ≠ .suffixSize := fun e => hi (.cut .incidentCount) e.symm
    simp [h₁,h₂]

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes blockBytes)

variable {d e w : ℕ}

/-- Only the parser's retained incident source and the three specified post-pass ports
can change. This also frames the complete ordinary RAM and private-call verification. -/
theorem routed_other (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port)
    (k : Port) (hi : k ≠ source) (hp : k ≠ .post lane SitePost.previousPort)
    (hs : k ≠ .post lane SitePost.sentPort) (hc : k ≠ .post lane SitePost.incidentPort) :
    routed lane a v rest s k = s k := by simp [routed,putField,Field.sink,hi,hp,hs,hc]

/-- A complete sorting bank with its three routed fields initially vacant becomes the
bank of the original post-pass, bit for bit. -/
theorem routed_post_bank (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool)
    (s : Stacks Port) (slots : ℕ) (addr block flags : List Bool)
    (hbank : s ∘ Port.post lane = SitePost.rawBank d w slots addr block [] flags [] []) :
    routed lane a v rest s ∘ Port.post lane = SitePost.rawBank d w slots addr block
      (comparisonBits a v) flags (recordBytes (incoming a v)) (recordBytes (outgoing a v)) := by
  have he (i : SitePost.Port) : s (.post lane i) = SitePost.rawBank d w slots addr block [] flags [] [] i :=
    congrFun hbank i
  obtain ⟨hprev,hsent,hcmp⟩ := routed_fields lane a v rest s
  funext i
  by_cases hp : i = SitePost.previousPort
  · subst i; rw [he, show SitePost.rawBank d w slots addr block [] flags [] [] SitePost.previousPort = [] from rfl, List.append_nil] at hprev; exact hprev
  by_cases ho : i = SitePost.sentPort
  · subst i; rw [he, show SitePost.rawBank d w slots addr block [] flags [] [] SitePost.sentPort = [] from rfl, List.append_nil] at hsent; exact hsent
  by_cases hc : i = SitePost.incidentPort
  · subst i; rw [he, show SitePost.rawBank d w slots addr block [] flags [] [] SitePost.incidentPort = [] from rfl, List.append_nil] at hcmp; exact hcmp
  rw [Function.comp_apply, routed_other _ _ _ _ _ _ (by simp) (by simpa) (by simpa) (by simpa), he]
  rcases i with (c | (((r|z)|o)|u)) | extra
  · cases c <;> rfl
  · cases r <;> first | rfl | exact (hc rfl).elim
  · cases z <;> rfl
  · cases o <;> rfl
  · cases u; rfl
  · cases extra <;> first | rfl | exact (hp rfl).elim | exact (ho rfl).elim

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape

private theorem tagged_inj (lane : Bool) : Function.Injective (taggedPorts lane) := by
  rintro (_ | ⟨⟩) (_ | ⟨⟩) h <;> simp_all [taggedPorts]

private theorem readId_runs (lane : Bool) (s : Stacks Port) (bs rest : List Bool)
    (hi : s metadata = Evaluator.InputBank.fieldBits bs ++ rest)
    (hz : s (.post lane SitePost.addressPort) = []) :
    (readId lane).Runs (3*bs.length+1) s
      (Function.update (Function.update s metadata rest) (.post lane SitePost.addressPort) bs) := by
  apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed (tagged_inj lane)
    (Evaluator.InputBank.readField_runs () bs rest (fun _ => []))
  · rintro (_ | ⟨⟩) <;> assumption
  · rintro (_ | ⟨⟩) <;> simp [taggedPorts, Evaluator.InputBank.frame]
  · intro p hp
    have h₁ : p ≠ metadata := fun e => hp none e.symm
    have h₂ : p ≠ .post lane SitePost.addressPort := fun e => hp (some ()) e.symm
    simp [h₁,h₂]

private theorem marks_run (src dst : Port) (k : ℕ) (s : Stacks Port) (hne : src ≠ dst)
    (h₁ : src ≠ tmp) (h₂ : tmp ≠ dst) (ht : s tmp = []) :
    (marks_C164 src dst k).Runs (k*(5*(s src).length+2)+1) s
      (Function.update s dst (List.replicate (k*(s src).length) true ++ s dst)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,List.replicate_zero,List.nil_append,Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let L := (s src).length
    let mid := Function.update s dst (List.replicate L true ++ s dst)
    have run := WordCopy.mapWord_run tmp dst (fun _ => true) h₁ hne h₂ s ht
    simp only [List.map_const',List.reverse_replicate] at run
    have rest := ih mid (by simpa [mid,Function.update_of_ne h₂] using ht)
    have hsrc : mid src = s src := Function.update_of_ne hne ..
    rw [hsrc] at rest
    change (marks_C164 src dst (k+1)).Runs ((k+1)*(5*L+2)+1) s
      (Function.update s dst (List.replicate ((k+1)*L) true ++ s dst))
    rw [show (k+1)*(5*L+2)+1 = (5*L+2)+(k*(5*L+2)+1) by ring,Nat.succ_mul k L,List.replicate_add]
    simpa only [marks_C164,mid,Function.update_self,Function.update_idem,List.append_assoc] using run.followedBy rest

private theorem block_run (lane : Bool) (s : Stacks Port) (ht : s tmp = [])
    (hb : s (.post lane SitePost.blockPort) = []) :
    (block lane).Runs (5*(s closedBlock).length+2) s
      (Function.update s (.post lane SitePost.blockPort) (blockContents lane (s closedBlock))) := by
  cases lane
  · simpa only [block,blockContents,Bool.false_eq_true,ite_false,hb,List.append_nil] using
      SuccessorFields.prependCopy_runs closedBlock (.post false SitePost.blockPort) tmp
        (by decide) (by decide) (by decide) s ht
  · exact WordCopy.zero_template tmp (.post true SitePost.blockPort) (by decide : closedBlock ≠ tmp)
      (by decide) (by decide) s ht hb

/-- All of the sorter's initially vacant stacks are actually prepared from the parsed
public fields and the emitted physical block. -/
theorem geometry_runs {d : ℕ} (lane : Bool) (w H : ℕ) (v : Word d) (s : Stacks Port)
    (rest : List Bool) (hi : s metadata = Evaluator.InputBank.fieldBits (wordBits v) ++ rest)
    (hw : (s widthSource).length = w) (hH : (s bucket).length = H) (ht : s tmp = [])
    (hz : ∀ p, s (.post lane p) = []) :
    (geometry lane).Runs (geometryTime d w H (s closedBlock).length) s (installed lane w H v rest s) := by
  let addr := Port.post lane SitePost.addressPort
  let wid := Port.post lane SitePost.widthPort
  let dw := Port.post lane SitePost.addressWidthPort
  let slots := Port.post lane SitePost.slotsPort
  let x := Function.update (Function.update s metadata rest) addr (wordBits v)
  let y := Function.update x wid (List.replicate w true)
  let z := Function.update y dw (List.replicate d true)
  let u := Function.update z slots (List.replicate (4*H) true)
  have idRun := readId_runs lane s (wordBits v) rest hi (hz _)
  rw [length_wordBits] at idRun
  have widthRun := marks_run widthSource wid 1 x (by simp [wid]) (by decide) (by simp [wid]) (by simpa [x,addr] using ht)
  have adrRun := marks_run addr dw 1 y (by simp [addr,dw,SitePost.addressPort,SitePost.addressWidthPort])
    (by simp [addr]) (by simp [dw]) (by simpa [y,x,wid,addr] using ht)
  have slotRun := marks_run bucket slots 4 z (by simp [slots]) (by decide) (by simp [slots])
    (by simpa [z,y,x,wid,dw,addr] using ht)
  have blockRun := block_run lane u (by simpa [u,z,y,x,slots,dw,wid,addr] using ht)
    (by cases lane <;> exact hz _)
  have wx : x widthSource = s widthSource := rfl
  have wy : x wid = [] := by cases lane <;> exact hz _
  have ay : y addr = wordBits v := by cases lane <;> rfl
  have dy : y dw = [] := by cases lane <;> exact hz _
  have bz : z bucket = s bucket := rfl
  have sz : z slots = [] := by cases lane <;> exact hz _
  have bu : u closedBlock = s closedBlock := rfl
  rw [wx,hw,wy,one_mul,List.append_nil,one_mul] at widthRun
  rw [ay,length_wordBits,dy,one_mul,List.append_nil,one_mul] at adrRun
  rw [bz,hH,sz,List.append_nil] at slotRun
  rw [bu] at blockRun
  have total := (((idRun.followedBy widthRun).followedBy adrRun).followedBy slotRun).followedBy blockRun
  convert total using 1 <;> first | rfl | (unfold geometryTime; omega)

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteSite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes blockBytes)

variable {d e w : ℕ}

/-- Bank of public sorter geometry immediately before the message fields are routed. -/
theorem installed_raw (lane : Bool) (H w : ℕ) (v : Word d) (tail : List Bool) (s : Stacks Port)
    (hz : ∀ i, s (.post lane i) = []) :
    installed lane w H v tail s ∘ Port.post lane =
      SitePost.rawBank d w (4*H) (wordBits v) (blockContents lane (s closedBlock)) [] [] [] [] := by
  funext i
  rcases i with (c | (((r|z)|o)|u)) | extra <;> cases lane <;>
    first | (cases c <;> first | rfl | exact hz _) | (cases r <;> first | rfl | exact hz _) |
      (cases z <;> first | rfl | exact hz _) | (cases o <;> first | rfl | exact hz _) |
      (cases u <;> rfl) | (cases extra <;> first | rfl | exact hz _)

/-- Both input pointers advance and no other public geometry or scratch changes. -/
theorem siteOutput_frame (lane : Bool) (a : Fields d e w) (v : Word d) (tail rest : List Bool)
    (s : Stacks Port) :
    let t := siteOutput lane a v tail rest s
    t metadata = tail ∧ t source = rest ∧ t widthSource = s widthSource ∧ t bucket = s bucket ∧
      t .suffixSize = s .suffixSize ∧ t closedBlock = s closedBlock ∧
      (∀ p, t (.work p) = s (.work p)) ∧ ∀ p, t (.post (!lane) p) = s (.post (!lane) p) := by
  intro t
  have hx := routed_frame lane a v rest (installed lane w (2^e) v tail s)
  refine ⟨?_,hx.1,hx.2.1,?_,hx.2.2.1,?_,fun p => hx.2.2.2 p,?_⟩
  · exact (routed_other lane a v rest _ _ (by decide) (by simp) (by simp) (by simp)).trans
      (by simp [installed])
  · exact routed_other lane a v rest _ _ (by decide) (by simp) (by simp) (by simp)
  · exact routed_other lane a v rest _ _ (by decide) (by simp) (by simp) (by simp)
  · intro p
    have h := routed_other lane a v rest (installed lane w (2^e) v tail s) (.post (!lane) p)
      (by simp) (by cases lane <;> simp) (by cases lane <;> simp) (by cases lane <;> simp)
    exact h.trans (by cases lane <;> simp [installed])

/-- Complete deterministic virtual-site loading, with the literal and interior inputs
still containing all their unused suffixes. -/
theorem site_runs (lane : Bool) (a : Fields d e w) (v : Word d) (s : Stacks Port) (tail rest : List Bool)
    (hid : s metadata = Evaluator.InputBank.fieldBits (wordBits v) ++ tail)
    (hin : s source = rowBits a v ++ rest) (hw : (s widthSource).length = w)
    (hH : (s bucket).length = 2^e) (hc : (s .suffixSize).length = comparisonSize d e w)
    (hcount : s (.work .count) = []) (ht : s (.work .tmp) = []) (hz : ∀ i, s (.post lane i) = []) :
    (site lane).Runs (geometryTime d w (2^e) (s closedBlock).length + rowTime w (comparisonSize d e w))
      s (siteOutput lane a v tail rest s) := by
  have geom := geometry_runs lane w (2^e) v s tail hid hw hH ht hz
  have links := row_runs lane a v (installed lane w (2^e) v tail s) rest hin hw hc hcount ht
  exact geom.followedBy links

/-- The two raw routed endpoint words and the complete padded block occupy the very ports
used by the original physical post-pass theorem. -/
theorem siteOutput_raw (lane : Bool) (a : Fields d e w) (v : Word d) (s : Stacks Port)
    (tail rest : List Bool) (hz : ∀ i, s (.post lane i) = []) :
    siteOutput lane a v tail rest s ∘ Port.post lane = SitePost.rawBank d w (4*2^e)
      (wordBits v) (blockContents lane (s closedBlock)) (comparisonBits a v) []
      (recordBytes (incoming a v)) (recordBytes (outgoing a v)) :=
  routed_post_bank lane a v rest _ _ _ _ _ (installed_raw lane (2^e) w v tail s hz)

private theorem vacant_bytes (hw : 2 ≤ w) :
    blockBytes (List.ofFn (SortReplay.emittedBlock hw e [])) =
      List.replicate (blockBits (2^e) w) false := by
  rw [SortReplay.emittedBlock_bytes]
  apply List.ext_getElem
  · simp [blockBits]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_replicate]
    obtain ⟨⟨j,t⟩,he⟩ := finProdFinEquiv.surjective (⟨i,by simpa using hi⟩ : Fin ((4*2^e*5)*w))
    rw [← he, Format.encode, arrayBits_at]
    change RAMSerialization.wordBits w (0 : Word w) t = false
    exact wordBits_zero t

/-- The primary bank carries the physically closed input records. The padded virtual bank
contains canonical empty slots even when the primary block has nonzero records. -/
theorem siteOutput_prestate (hw : 2 ≤ w) (lane : Bool) (a : Fields d e w) (v : Word d)
    (s : Stacks Port) (tail rest : List Bool) (rs : List (WordRecord w))
    (hb : s closedBlock = List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) rs)))
    (hz : ∀ i, s (.post lane i) = []) :
    siteOutput lane a v tail rest s ∘ Port.post lane =
      SitePost.prestate v (incoming a v) (outgoing a v)
        (SortReplay.emittedBlock hw e (if lane then [] else rs), []) (comparisonBits a v) := by
  rw [siteOutput_raw _ _ _ _ _ _ hz, SitePost.prestate_eq_raw]
  refine congrArg₂ (fun slots bytes => SitePost.rawBank d w slots (wordBits v) bytes (comparisonBits a v) []
    (recordBytes (incoming a v)) (recordBytes (outgoing a v))) (record_width e).symm ?_
  cases lane with
  | false => simp [blockContents,hb,SortReplay.emittedBlock_bytes]
  | true => simp [blockContents,hb,vacant_bytes,blockBits]

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape TeamTapeSorting RAMSerialization

variable {d e w : ℕ}

/-- The dispatcher reads the real public bit at the current metadata position. Primary
and secondary fields are consumed in order, with exactly two instructions for the branch
and the retained flag bit. -/
theorem dispatch_runs (a : Fields d e w) (v : Word d) (other : Option (Word d)) (s : Stacks Port)
    (tail rest : List Bool)
    (hi : s metadata = Evaluator.InputBank.fieldBits (wordBits v) ++ (secondId other ++ tail))
    (hs : s source = ownerBits a v other ++ rest) (hw : (s widthSource).length = w)
    (hH : (s bucket).length = 2^e) (hc : (s .suffixSize).length = comparisonSize d e w)
    (hm : s (.work .count) = []) (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = []) :
    dispatch.Runs (lanes other * siteTime d e w (s closedBlock).length + 2) s
      (ownerOutput a v other tail rest s) := by
  cases other with
  | none =>
    let f := siteOutput false a v (false :: tail) rest s
    have rf := site_runs false a v s (false :: tail) rest (by simpa [secondId] using hi)
      (by simpa [ownerBits] using hs) hw hH hc hm ht (hz false)
    have hmeta := (siteOutput_frame false a v (false::tail) rest s).1
    have put : (flag false).Runs 1 (Function.update f metadata tail) (marked f false tail) :=
      Routine.runs_push secondFlag false _
    have ro := Routine.runs_popCase_false metadata (Routine.halt false) (flag false).body
      ((flag true).followedBy (site true)).body hmeta put
    simpa only [dispatch, lanes, Option.isSome_none, Bool.false_eq_true, ite_false, one_mul, siteTime,
      ownerOutput, optionalSite, f] using rf.followedBy (show optionalSite.Runs 2 f (marked f false tail) from ro)
  | some u =>
    let publicTail := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
    let f := siteOutput false a v (true :: publicTail) (rowBits a u ++ rest) s
    let mid := marked f true publicTail
    have rf := site_runs false a v s (true :: publicTail) (rowBits a u ++ rest)
      (by simpa [secondId,publicTail] using hi) (by simpa [ownerBits,List.append_assoc] using hs)
      hw hH hc hm ht (hz false)
    obtain ⟨hmeta,hsrc,hwidth,hbucket,hsize,hblock,hwork,hpost⟩ :=
      siteOutput_frame false a v (true :: publicTail) (rowBits a u ++ rest) s
    have put : (flag true).Runs 1 (Function.update f metadata publicTail) mid :=
      Routine.runs_push secondFlag true _
    have second := site_runs true a u mid tail rest (by simp [mid,marked,publicTail]) hsrc
      ((congrArg List.length hwidth).trans hw) ((congrArg List.length hbucket).trans hH)
      ((congrArg List.length hsize).trans hc) ((hwork .count).trans hm) ((hwork .tmp).trans ht)
      (fun i => (hpost i).trans (hz true i))
    have hb : mid closedBlock = s closedBlock := hblock
    rw [hb] at second
    have branch := Routine.runs_popCase_true metadata (Routine.halt false) (flag false).body
      ((flag true).followedBy (site true)).body hmeta (put.followedBy second)
    have together := rf.followedBy (show optionalSite.Runs _ f _ from branch)
    let D := siteTime d e w (s closedBlock).length
    change dispatch.Runs (2*D+2) s (siteOutput true a u tail rest mid)
    rw [show 2*D+2 = D+(1+D+1) by omega]
    exact together

/-- Complete execution from the compact metadata and actual interior links, before the
sorter verifies the independently assigned records and messages. -/
theorem loader_runs (n : ℕ) (a : Fields d e w) (v : Word d) (other : Option (Word d)) (s : Stacks Port)
    (tail rest : List Bool) (fit : comparisonSize d e w ≤ n)
    (hi : s metadata = metadataBits n e w v other ++ tail) (hs : s source = ownerBits a v other ++ rest)
    (hw : (s widthSource).length = w) (hH : (s bucket).length = 2^e) (hc : s .suffixSize = [])
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (htmp : s (.entry (.inl .scratch)) = []) (hm : s (.work .count) = [])
    (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = []) :
    let suffix := Evaluator.InputBank.fieldBits (wordBits v) ++ (secondId other ++ tail)
    let mid := sized s (comparisonSize d e w) suffix
    ∃ t ≤ 7*comparisonSize d e w + 9*Nat.clog 2 (n+1)+3 +
      (lanes other * siteTime d e w (s closedBlock).length + 2),
      loader.Runs t s (ownerOutput a v other tail rest mid) := by
  intro suffix mid
  obtain ⟨t,htime,parsed⟩ := readSize_runs n d e w fit s suffix
    (by simpa [suffix,metadataBits,List.append_assoc] using hi) hb hh htmp hc
  have raw := dispatch_runs a v other mid tail rest (by simp [mid,sized,suffix]) hs hw hH
    (by simp [mid,sized]) hm ht (fun b i => by simpa [mid,sized] using hz b i)
  exact ⟨_,Nat.add_le_add_right htime _,parsed.followedBy raw⟩

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteVerified
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

variable {d e w : ℕ}

/-- Both input suffixes are retained verbatim, and the verdict wrapper can read the actual
choice of virtual banks on its saved flag stack. -/
theorem ownerOutput_frame (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (tail rest : List Bool) (s : Stacks Port) :
    let out := ownerOutput a v other tail rest s
    out metadata = tail ∧ out source = rest ∧ out secondFlag = other.isSome :: s secondFlag := by
  intro out
  cases other with
  | none =>
    let f := siteOutput false a v (false::tail) rest s
    have hf := siteOutput_frame false a v (false::tail) rest s
    exact ⟨by simp [out,ownerOutput,marked],hf.2.1,by
      change marked f false tail secondFlag = false :: s secondFlag
      simp only [marked,Function.update_self]
      exact congrArg (false :: ·) (hf.2.2.2.2.2.2.1 .size)⟩
  | some u =>
    let publicTail := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
    let f := siteOutput false a v (true::publicTail) (rowBits a u ++ rest) s
    let mid := marked f true publicTail
    have hf := siteOutput_frame false a v (true::publicTail) (rowBits a u ++ rest) s
    have hu := siteOutput_frame true a u tail rest mid
    refine ⟨hu.1,hu.2.1,?_⟩
    apply (hu.2.2.2.2.2.2.1 .size).trans
    change marked f true publicTail secondFlag = true :: s secondFlag
    simp only [marked,Function.update_self]
    exact congrArg (true :: ·) (hf.2.2.2.2.2.2.1 .size)

/-- The primary virtual bank seen by the terminal sorter contains exactly the real
canonical emitted array, for either public presence bit. -/
theorem ownerOutput_primary (hw : 2 ≤ w) (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (tail rest : List Bool) (s : Stacks Port) (rs : List (WordRecord w))
    (hb : s closedBlock = List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) rs)))
    (hz : ∀ i, s (.post false i) = []) :
    ownerOutput a v other tail rest s ∘ Port.post false = SitePost.prestate v (incoming a v)
      (outgoing a v) (SortReplay.emittedBlock hw e rs, []) (comparisonBits a v) := by
  cases other with
  | none => exact siteOutput_prestate hw false a v s (false::tail) rest rs hb hz
  | some u =>
    let pt := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
    let f := siteOutput false a v (true::pt) (rowBits a u ++ rest) s
    let mid := marked f true pt
    have real := siteOutput_prestate hw false a v s (true::pt) (rowBits a u ++ rest) rs hb hz
    have virtual := siteOutput_frame true a u tail rest mid
    funext p
    exact (virtual.2.2.2.2.2.2.2 p).trans (congrFun real p)

/-- A present second bank sees the canonical vacant block and its own virtual address,
boundary messages and comparator suffix, independent of the contents of the real block. -/
theorem ownerOutput_secondary (hw : 2 ≤ w) (a : Fields d e w) (v u : Word d)
    (tail rest : List Bool) (s : Stacks Port) (rs : List (WordRecord w))
    (hb : s closedBlock = List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) rs)))
    (hz : ∀ i, s (.post true i) = []) :
    ownerOutput a v (some u) tail rest s ∘ Port.post true = SitePost.prestate u (incoming a u)
      (outgoing a u) (SortReplay.emittedBlock hw e [], []) (comparisonBits a u) := by
  let pt := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
  let f := siteOutput false a v (true::pt) (rowBits a u ++ rest) s
  let mid := marked f true pt
  have hf := siteOutput_frame false a v (true::pt) (rowBits a u ++ rest) s
  exact siteOutput_prestate hw true a u mid tail rest rs (hf.2.2.2.2.2.1.trans hb)
    (fun i => (hf.2.2.2.2.2.2.2 i).trans (hz i))

/-- Quadratic clock envelope for a public router whose address width, word width, bucket,
and physical comparison-bit segment each fit within the processor's input length. -/
theorem loader_time_le (n : ℕ) (other : Option (Word d)) (hd : d ≤ n) (hw : w ≤ n)
    (hH : 2^e ≤ n) (hL : comparisonSize d e w ≤ n) :
    7*comparisonSize d e w + 9*Nat.clog 2 (n+1)+3 +
      (lanes other * siteTime d e w (blockBits (2^e) w) + 2) ≤ 600*(n+1)^2 := by
  have hc : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  have bytes : blockBits (2^e) w ≤ 20*(n*n) := by
    unfold blockBits
    rw [show 4*2^e*5*w = 20*(2^e*w) by ring]
    exact Nat.mul_le_mul_left 20 (Nat.mul_le_mul hH hw)
  have half : siteTime d e w (blockBits (2^e) w) ≤ 100*(n*n) + 143*n+49 := by
    unfold siteTime geometryTime rowTime
    omega
  have hlanes : lanes other ≤ 2 := by cases other <;> simp [lanes]
  have both := Nat.mul_le_mul hlanes half
  nlinarith only [both,hL,hc,Nat.zero_le n,Nat.zero_le (n*n)]

/-- On the processor's genuine public fields and raw links, all paths stop at the same
time. Exactly one return reaches the continuation. Its occupied banks are precisely the
prestates used by the physical sorting proof, and it preserves the two unread suffixes. -/
theorem loader_spec (n : ℕ) (hw₂ : 2 ≤ w) (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (s : Stacks Port) (tail rest : List Bool) (rs : List (WordRecord w))
    (hd : d ≤ n) (hw : w ≤ n) (hH : 2^e ≤ n) (hL : comparisonSize d e w ≤ n)
    (hi : s metadata = metadataBits n e w v other ++ tail)
    (hs : s source = ownerBits a v other ++ rest)
    (ww : (s widthSource).length = w) (bc : (s bucket).length = 2^e) (hc : s .suffixSize = [])
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (htmp : s (.entry (.inl .scratch)) = []) (hm : s (.work .count) = [])
    (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = [])
    (hblock : s closedBlock = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) rs))) :
    ∃ t ≤ 600*(n+1)^2, ∃ out, loader.Runs t s out ∧
      out metadata = tail ∧ out source = rest ∧ out secondFlag = other.isSome :: s secondFlag ∧
      out ∘ Port.post false = SitePost.prestate v (incoming a v) (outgoing a v)
        (SortReplay.emittedBlock hw₂ e rs, []) (comparisonBits a v) ∧
      (∀ u, other = some u → out ∘ Port.post true = SitePost.prestate u (incoming a u)
        (outgoing a u) (SortReplay.emittedBlock hw₂ e [], []) (comparisonBits a u)) ∧
      (∀ c fuel, loader.body.count c (fuel+t) s = c fuel out) ∧
      ∀ c fuel, loader.body.AllStops c (fuel+t) s ↔ c fuel out := by
  let suffix := Evaluator.InputBank.fieldBits (wordBits v) ++ (secondId other ++ tail)
  let mid := sized s (comparisonSize d e w) suffix
  let out := ownerOutput a v other tail rest mid
  have hb' : mid closedBlock = _ := hblock
  have hz' (b i) : mid (.post b i) = [] := by simpa [mid,sized] using hz b i
  obtain ⟨t,tt,run⟩ := loader_runs n a v other s tail rest hL hi hs ww bc hc hb hh htmp hm ht hz
  have hlen : (s closedBlock).length = blockBits (2^e) w := by rw [hblock,List.length_ofFn]; rfl
  rw [hlen] at tt
  obtain ⟨hmeta,stream,flag⟩ := ownerOutput_frame a v other tail rest mid
  refine ⟨t,tt.trans (loader_time_le n other hd hw hH hL),out,run,hmeta,stream,flag,
    ownerOutput_primary hw₂ a v other tail rest mid rs hb' (hz' false),?_,run.count_eq,run.allStops_iff⟩
  rintro u rfl
  exact ownerOutput_secondary hw₂ a v u tail rest mid rs hb' (hz' true)

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteVerify
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute.Verify

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

attribute [local instance] TeamTapeSorting.portDecidableEq

private theorem lane_inj (b : Bool) : Function.Injective (lanePort b) := by
  rintro (k | k) (j | j) h <;> simp_all [lanePort]

private theorem pair_inj : Function.Injective lanePair := by
  rintro ⟨b, k | k⟩ ⟨c, j | j⟩ h <;> simp_all [lanePair,lanePort]

private theorem stops_choice {K Q R : Type} [DecidableEq K] (k : K) (low : Routine K Q)
    (high : Routine K R) (b : Bool) (s : Stacks K) (rest : List Bool) (h : s k = b :: rest)
    (c : ℕ → Stacks K → Prop) (t : ℕ) :
    (Routine.popCase k (Routine.halt false) low high).AllStops c (t+1) s ↔
      if b then high.AllStops c t (Function.update s k rest)
      else low.AllStops c t (Function.update s k rest) := by
  let outer := Routine.popCase k (Routine.halt false) low high
  change outer.AllStopsFrom c (t+1) (some outer.entry) s ↔ _
  rw [Routine.AllStopsFrom]
  cases b with
  | false =>
    simpa only [outer,Routine.popCase,h,List.head?_cons,List.tail_cons,Function.comp_apply,
      Option.elim_some,Routine.allStopsFrom_none,Bool.false_eq_true,ite_false] using
      Routine.allStopsFrom_install outer low (Sum.inr ∘ Sum.inr ∘ Sum.inl) none (fun _ => rfl)
        c t (some low.entry) (Function.update s k rest)
  | true =>
    simpa only [outer,Routine.popCase,h,List.head?_cons,List.tail_cons,Function.comp_apply,
      Option.elim_some,Routine.allStopsFrom_none,ite_true] using
      Routine.allStopsFrom_install outer high (Sum.inr ∘ Sum.inr ∘ Sum.inr) none (fun _ => rfl)
        c t (some high.entry) (Function.update s k rest)

variable {d e w : ℕ}

/-- For every clock above the two-site budget the branch selected by the public flag
checks exactly the owner's occupied banks. Every branch halts. -/
theorem terminal_spec (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (x : ℕ → Option (WordRecord w)) (v : Word d) (other : Option (Word d))
    (s : Stacks Port) (tail : List Bool) (hflag : s presence = other.isSome :: tail)
    (hfirst : s ∘ lanePort false = siteInput hw a v x)
    (hsecond : ∀ u, other = some u → s ∘ lanePort true = siteInput hw a u x)
    (t : ℕ) (ht : 2*siteBudget d e w+1 ≤ t) :
    (∀ c, terminal.body.count c t s =
      @ite ℕ (ownerValid hw hc a x v other) (Classical.propDecidable _) 1 0) ∧
    ∀ c, terminal.body.AllStops c t s := by
  classical
  let n := t-1
  let next := Function.update s presence tail
  have he : t = n+1 := by dsimp [n]; omega
  have hn : siteBudget d e w ≤ n := by dsimp [n]; omega
  have eq (b : Bool) : next ∘ lanePort b = s ∘ lanePort b := by
    funext k; cases k <;> simp [next,lanePort]
  cases other with
  | none =>
    have hr := program_spec hw hc a v x n hn
    have ec (c) : one.body.count c n next =
        @ite ℕ (valid hw hc a x v) (Classical.propDecidable _) 1 0 := by
      rw [one, FiniteRoutine.count_onPorts _ _ (lane_inj false), eq, hfirst]
      exact hr.1 _
    have es (c) : one.body.AllStops c n next := by
      rw [one, FiniteRoutine.allStops_onPorts _ _ (lane_inj false), eq, hfirst]; exact hr.2 _
    constructor
    · intro c
      change (Routine.popCase presence (Routine.halt false) one.body two.body).count c t s = _
      rw [he, Routine.count_popCase, hflag]
      simpa [ownerValid] using ec c
    · intro c
      rw [he]
      exact (stops_choice presence one.body two.body false s tail hflag c n).mpr (es c)
  | some u =>
    let k := siteBudget d e w
    let m := n-k
    have hm : k ≤ m := by dsimp [m,k,n]; omega
    have hk : n = k+m := by dsimp [m,k]; omega
    let bank := next ∘ lanePair
    have hi₀ : bank ∘ Prod.mk false = siteInput hw a v x := (eq false).trans hfirst
    have hi₁ : bank ∘ Prod.mk true = siteInput hw a u x := (eq true).trans (hsecond u rfl)
    let I (p : Word d) := @ite ℕ (valid hw hc a x p) (Classical.propDecidable _) 1 0
    have first : (∀ c, TeamTapeSorting.program.body.count c k (bank ∘ Prod.mk false) = I v) ∧
        ∀ c, TeamTapeSorting.program.body.AllStops c k (bank ∘ Prod.mk false) := by
      rw [hi₀]; exact program_spec hw hc a v x k le_rfl
    have second : ∀ t ≥ m, (∀ c, TeamTapeSorting.program.body.count c t (bank ∘ Prod.mk true) = I u) ∧
        ∀ c, TeamTapeSorting.program.body.AllStops c t (bank ∘ Prod.mk true) := by
      intro t ht; rw [hi₁]; exact program_spec hw hc a u x t (hm.trans ht)
    have checks := Lanes.both_spec TeamTapeSorting.program bank k m (I v) (I u) first second
    have answer : I v * I u = @ite ℕ (ownerValid hw hc a x v (some u)) (Classical.propDecidable _) 1 0 := by
      by_cases hv : valid hw hc a x v <;> by_cases hu : valid hw hc a x u <;> simp [I,ownerValid,hv,hu]
    have ec (c) : two.body.count c n next = I v * I u := by
      rw [two, FiniteRoutine.count_onPorts _ _ pair_inj, hk]; exact checks.1 _
    have es (c) : two.body.AllStops c n next := by
      rw [two, FiniteRoutine.allStops_onPorts _ _ pair_inj, hk]; exact checks.2 _
    constructor
    · intro c
      change (Routine.popCase presence (Routine.halt false) one.body two.body).count c t s = _
      rw [he,Routine.count_popCase,hflag]
      exact (ec c).trans answer
    · intro c
      rw [he]
      exact (stops_choice presence one.body two.body true s tail hflag c n).mpr (es c)

end TeamTapeInputRoute.Verify

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputRouteProcessor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute.Verify

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

attribute [local instance] TeamTapeSorting.portDecidableEq

variable {d e w : ℕ}

private theorem bank_eq (hw : 2 ≤ w) (lane : Bool) (a : Fields d e w) (v : Word d)
    (rows : Word d → List (WordRecord w)) (out : Stacks TeamTapeInputRoute.Port)
    (h : out ∘ TeamTapeInputRoute.Port.post lane = SitePost.prestate v (incoming a v) (outgoing a v)
      (SortReplay.emittedBlock hw e (rows v),[]) (comparisonBits a v)) :
    initial out ∘ lanePort lane = siteInput hw a v (rowInput e rows) := by
  rw [siteInput,rawBlock_eq_emitted]
  funext p; cases p with
  | inl => rfl
  | inr => exact congrFun h _

/-- Starting from the raw metadata, incident link bits, and closed physical record array,
the owner checker counts exactly the joint local memory/format decision on its assigned
virtual blocks. It halts on all paths, including inconsistent or malformed link messages. -/
theorem processor_spec (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w)
    (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (rows : Word d → List (WordRecord w)) (empty : ∀ u, other = some u → rows u = [])
    (s : Stacks TeamTapeInputRoute.Port) (tail rest : List Bool) (hd : d ≤ n) (hw : w ≤ n)
    (hH : 2^e ≤ n) (hL : comparisonSize d e w ≤ n)
    (hi : s metadata = metadataBits n e w v other ++ tail) (hs : s source = ownerBits a v other ++ rest)
    (ww : (s widthSource).length = w) (bc : (s bucket).length = 2^e) (hc : s .suffixSize = [])
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (htmp : s (.entry (.inl .scratch)) = []) (hm : s (.work .count) = [])
    (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = [])
    (hblock : s closedBlock = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (hbudget : 600*(n+1)^2 + 2*siteBudget d e w+1 ≤ fuel) :
    (∀ c, processor.body.count c fuel (initial s) =
      @ite ℕ (ownerValid hw₂ cap a (rowInput e rows) v other) (Classical.propDecidable _) 1 0) ∧
      ∀ c, processor.body.AllStops c fuel (initial s) := by
  obtain ⟨t,bound,out,run,_,_,hflag,hfirst,hsecond,_,_⟩ :=
    loader_spec n hw₂ a v other s tail rest (rows v) hd hw hH hL hi hs ww bc hc hb hh htmp hm ht hz hblock
  have frame : (loader.onPorts Sum.inr).Runs t (initial s) (initial out) := by
    apply loader.runs_onPorts_framed Sum.inr_injective run (fun _ => rfl) (fun _ => rfl)
    rintro (k|k) h
    · rfl
    · exact (h k rfl).elim
  have hreal := bank_eq hw₂ false a v rows out hfirst
  have hvirtual (u : Word d) (hu : other = some u) := bank_eq hw₂ true a u rows out
    (by simpa only [empty u hu] using hsecond u hu)
  have hx := terminal_spec hw₂ cap a (rowInput e rows) v other (initial out) _ hflag hreal hvirtual
    (fuel-t) (by omega)
  have he : fuel = (fuel-t)+t := by omega
  constructor
  · intro c
    change ((loader.onPorts Sum.inr).body.followedBy terminal.body).count c fuel (initial s) = _
    rw [Routine.count_followedBy, he, frame.count_eq]
    exact hx.1 _
  · intro c
    change ((loader.onPorts Sum.inr).body.followedBy terminal.body).AllStops c fuel (initial s)
    rw [Routine.allStops_followedBy, he, frame.allStops_iff]
    exact hx.2 _

end TeamTapeInputRoute.Verify

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape RAMSerialization Layout TeamTapeSorting
open scoped Classical

variable {Q Γ : Type} {p r k a m g d e w n : ℕ}

/-- The router's fixed input fields are separate from all word-record destinations. -/
theorem RouteReady.installBuffer {f : Fields d e w} {v other}
    {s : Stacks (Layout.Port r k (m*g))} (ready : RouteReady n f v other s) (b : Stacks RecordBuffer.Port) :
    RouteReady n f v other (installStacks buffer s b) := by
  have eq {j : Layout.Port r k (m*g)} (h : ∀ i, buffer i ≠ j) :=
    installStacks_outside s b h
  rcases ready.literal with ⟨t,ht⟩; rcases ready.wires with ⟨z,hz⟩
  constructor
  · exact ⟨t,(eq (by simp)).trans ht⟩
  · exact ⟨z,(eq (by simp)).trans hz⟩
  · rw [eq (by simp)]; exact ready.width
  · rw [eq (by simp)]; exact ready.bucket
  · exact (eq (by simp)).trans ready.suffix
  · exact (eq (by simp)).trans ready.bits
  · exact (eq (by simp)).trans ready.high
  · exact (eq (by simp)).trans ready.tmp
  · exact (eq (by simp)).trans ready.count
  · exact (eq (by simp)).trans ready.scratch
  · exact fun j i => (eq (by simp)).trans (ready.post j i)
  · exact fun i => (eq (by simp)).trans (ready.guard i)

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorSortReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape RAMSerialization Layout TeamTapeSorting
attribute [local instance] TeamTapeSorting.portDecidableEq

private theorem terminal_quiet (q : SitePost.terminal.State) : quiet (SitePost.terminal.body.code q) = true := by
  rcases q with (q | q)
  · rcases q with (q | ⟨_,q⟩)
    · cases q <;> rfl
    · cases q with
      | field m j ok phase => cases phase <;> rfl
      | _ => rfl
  · cases q <;> rfl

variable {K L Q : Type} [DecidableEq K] [DecidableEq L]

private theorem terminal_of_stops (r : FiniteRoutine K) (det : ∀ q, quiet (r.body.code q) = true)
    (n : ℕ) (q : Option r.State) (s : Stacks K) (stop : r.body.AllStopsFrom (fun _ _ => False) n q s) :
    ∃ t u out b, StackRuns r.body.standalone t q s (some u) out ∧ r.body.code u = .halt b := by
  induction n generalizing q s with
  | zero => cases q <;> exact stop.elim
  | succ n ih =>
    cases q with
    | none => exact stop.elim
    | some q =>
      rw [Routine.AllStopsFrom] at stop
      have go {q' s'} (step : StackStep r.body.standalone (some q) s q' s')
          (h : r.body.AllStopsFrom (fun _ _ => False) n q' s') :
          ∃ t u out b, StackRuns r.body.standalone t (some q) s (some u) out ∧ r.body.code u = .halt b := by
        obtain ⟨t,u,out,b,run,halt⟩ := ih q' s' h
        exact ⟨t+1,u,out,b,StackRuns.cons step run,halt⟩
      cases he : r.body.code q with
      | push k b u => exact go (.push he) (by simpa only [he] using stop)
      | pop k f => exact go (.pop he) (by simpa only [he] using stop)
      | goto u => exact go (.goto he) (by simpa only [he] using stop)
      | choose l h => have hh := det q; simp [he,quiet] at hh
      | halt b => exact ⟨0,q,s,b,.nil ..,he⟩

private theorem installed {src : Routine K Q} {R : Type} {target : Routine K R}
    (labels : Q → R) (next : Option R) (rows : ∀ u, target.code (labels u) = src.install labels next u)
    {q u s out t} (run : StackRuns src.standalone t (some q) s (some u) out) :
    StackRuns target.standalone t (some (labels q)) s (some (labels u)) out := by
  let lab (x : Option Q) := x.elim next (some ∘ labels)
  have h := run.lift id Function.injective_id lab s (target := target.standalone) (by
    rintro (_ | i) h
    · contradiction
    · exact rows i)
  have eq (v : Stacks K) : installStacks id s v = v := funext fun i => installStacks_at Function.injective_id ..
  simpa only [lab,Option.elim_some,Function.comp_apply,eq] using h

private theorem followed {a b : FiniteRoutine K} {s mid : Stacks K} {n : ℕ}
    (first : a.Runs n s mid) (last : Ends b mid) : Ends (a.followedBy b) s := by
  obtain ⟨t,q,out,ok,run,halt⟩ := last
  let target := (a.followedBy b).body
  have l := first.link target Sum.inl (some (.inr b.body.entry)) (fun _ => rfl)
  have r := installed Sum.inr none (target := target) (fun _ => rfl) run
  exact ⟨_,.inr q,out,ok,l.trans r,by change (b.body.code q).rename _ _ = _; rw [halt]; rfl⟩

private theorem on_ports {r : FiniteRoutine K} (ports : K → L) (inj : Function.Injective ports)
    (s : Stacks L) (h : Ends r (s ∘ ports)) : Ends (r.onPorts ports) s := by
  obtain ⟨t,q,out,b,run,halt⟩ := h
  have lift := run.lift ports inj id s (target := (r.onPorts ports).body.standalone) (by
    intro i _; cases i <;> rfl)
  rw [installStacks_eq inj s (s ∘ ports) (fun _ => rfl)] at lift
  exact ⟨t,q,_,b,lift,by change (r.body.code q).rename _ _ = _; rw [halt]; rfl⟩

variable {d e w : ℕ}

private theorem site_ends (hw : 2 ≤ w) (cap : 2^d*2^e < 2^w) (a : Fields d e w)
    (v : Word d) (x : ℕ → Option (WordRecord w)) : Ends TeamTapeSorting.program (siteInput hw a v x) := by
  let prev := incoming a v
  let sent := outgoing a v
  let raw := rawBlock hw e v x
  let tail := (List.ofFn (RAMLayout.incidentBits (embedFields a) v)).drop (16*w)
  let flags := [Sorter.verifyOK sent sent,Sorter.verifyOK prev prev]
  obtain ⟨out,guardRun,hbank⟩ := guard_runs v prev sent (raw,[]) tail
  change guard.Runs _ (siteInput hw a v x) out at guardRun
  change out ∘ Sum.inr = SitePost.prestate v prev sent (raw,flags) tail at hbank
  apply followed guardRun
  apply on_ports Sum.inr Sum.inr_injective
  rw [hbank]
  have can : SortReplay.CanonicalBlock hw raw := fun i => (SortReplay.canonical_iff hw _).mpr ⟨_,rfl⟩
  obtain ⟨t,_,y,run,_,_,_⟩ := SitePost.prepareSort_messages hw cap (embedFields a) v prev sent (raw,flags) can
  apply followed run
  exact terminal_of_stops SitePost.terminal terminal_quiet _ _ _ (SitePost.terminal_total v prev sent y _ 0)

private theorem both_ends (r : FiniteRoutine K) (s : Stacks (Bool × K))
    (low : Ends r (s ∘ Prod.mk false)) (high : Ends r (s ∘ Prod.mk true)) : Ends (Lanes.both r) s := by
  let a := (firstLane r).onPorts (Prod.mk false)
  let b := r.onPorts (Prod.mk true)
  have eq : Lanes.both r = a.followedBy b := by
    unfold Lanes.both a b
    congr 3
    change Routine.mk _ _ = Routine.mk _ _
    congr 1
    funext q
    cases he : r.body.code q <;> first | rfl | (rename_i ok; cases ok <;> rfl)
  rw [eq]
  have inj (i : Bool) : Function.Injective (Prod.mk i : K → Bool × K) := fun _ _ h => (Prod.mk.inj h).2
  obtain ⟨t,q,out,ok,run,halt⟩ := low
  let z := installStacks (Prod.mk false) s out
  have h := run.lift (Prod.mk false) (inj false) id s (target := a.body.standalone) (by
    rintro (_|u) h
    · contradiction
    · change (((match r.body.code u with | .halt true => StackOp.goto none | op => op)).rename _ id) = _
      change (r.body.code u).returns = false at h
      cases op : r.body.code u <;> simp_all only [Routine.standalone,Routine.close,StackOp.returns,Bool.true_eq_false] <;> rfl)
  rw [installStacks_eq (inj false) s (s ∘ Prod.mk false) (fun _ => rfl)] at h
  change StackRuns a.body.standalone t (some a.body.entry) s (some q) z at h
  cases ok with
  | false =>
    have last : a.body.code q = .halt false := by change ((match r.body.code q with | .halt true => StackOp.goto none | op => op).rename _ id) = _; rw [halt]; rfl
    exact ⟨_,.inl q,z,false,installed Sum.inl (some (.inr b.body.entry)) (target := (a.followedBy b).body)
      (fun _ => rfl) h, by change (a.body.code q).rename _ _ = _; rw [last]; rfl⟩
  | true =>
    have last : a.body.standalone (some q) = .goto none := by change ((match r.body.code q with | .halt true => StackOp.goto none | op => op).rename _ id) = _; rw [halt]; rfl
    apply followed (h.trans (.cons (.goto last) (.nil ..)))
    apply on_ports (Prod.mk true) (inj true)
    have same : z ∘ Prod.mk true = s ∘ Prod.mk true := funext fun i => installStacks_outside s out (by simp)
    rwa [same]

private theorem pop_low {U V : Type} [Fintype U] [Fintype V] (port : K) (low : FiniteRoutine K) (high : Routine K U)
    (missing : Routine K V) (s : Stacks K) (tail : List Bool) (h : s port = false :: tail)
    (st : Ends low (Function.update s port tail)) : Ends (.ofRoutine (Routine.popCase port missing low.body high)) s := by
  let outer := Routine.popCase port missing low.body high
  obtain ⟨t,q,out,ok,run,halt⟩ := st
  let lab : low.State → Unit ⊕ (V ⊕ (low.State ⊕ U)) := Sum.inr ∘ Sum.inr ∘ Sum.inl
  have follow := installed lab none (target := outer) (fun _ => rfl) run
  have step : StackStep outer.standalone (some outer.entry) s (some (lab low.body.entry)) (Function.update s port tail) := by
    simpa only [lab,Function.comp_apply,h,List.head?_cons,List.tail_cons] using StackStep.pop (code := outer.standalone) (s := s)
      (q := some outer.entry) (show outer.standalone (some outer.entry) = .pop port _ from rfl)
  exact ⟨_,lab q,out,ok,.cons step follow,by change (low.body.code q).rename _ _ = _; rw [halt]; rfl⟩

private theorem pop_high {U V : Type} [Fintype U] [Fintype V] (port : K) (low : Routine K U) (high : FiniteRoutine K)
    (missing : Routine K V) (s : Stacks K) (tail : List Bool) (h : s port = true :: tail)
    (st : Ends high (Function.update s port tail)) : Ends (.ofRoutine (Routine.popCase port missing low high.body)) s := by
  let outer := Routine.popCase port missing low high.body
  obtain ⟨t,q,out,ok,run,halt⟩ := st
  let lab : high.State → Unit ⊕ (V ⊕ (U ⊕ high.State)) := Sum.inr ∘ Sum.inr ∘ Sum.inr
  have follow := installed lab none (target := outer) (fun _ => rfl) run
  have step : StackStep outer.standalone (some outer.entry) s (some (lab high.body.entry)) (Function.update s port tail) := by
    simpa only [lab,Function.comp_apply,h,List.head?_cons,List.tail_cons] using StackStep.pop (code := outer.standalone) (s := s)
      (q := some outer.entry) (show outer.standalone (some outer.entry) = .pop port _ from rfl)
  exact ⟨_,lab q,out,ok,.cons step follow,by change (high.body.code q).rename _ _ = _; rw [halt]; rfl⟩

private theorem owner_ends (hw : 2 ≤ w) (cap : 2^d*2^e < 2^w) (a : Fields d e w)
    (v : Word d) (x : ℕ → Option (WordRecord w)) (other : Option (Word d))
    (s : Stacks TeamTapeInputRoute.Verify.Port) (tail : List Bool)
    (flag : s (.inr TeamTapeInputRoute.secondFlag) = other.isSome :: tail)
    (real : s ∘ TeamTapeInputRoute.Verify.lanePort false = siteInput hw a v x)
    (virt : ∀ u, other = some u → s ∘ TeamTapeInputRoute.Verify.lanePort true = siteInput hw a u x) :
    Ends TeamTapeInputRoute.Verify.terminal s := by
  let port : TeamTapeInputRoute.Verify.Port := .inr TeamTapeInputRoute.secondFlag
  let pair (i : Bool × TeamTapeSorting.Port) := TeamTapeInputRoute.Verify.lanePort i.1 i.2
  let low := TeamTapeSorting.program.onPorts (TeamTapeInputRoute.Verify.lanePort false)
  let high := (Lanes.both TeamTapeSorting.program).onPorts pair
  let after := Function.update s port tail
  have eq (b : Bool) : after ∘ TeamTapeInputRoute.Verify.lanePort b = s ∘ TeamTapeInputRoute.Verify.lanePort b := by
    funext i; cases i <;> simp [after,port,TeamTapeInputRoute.Verify.lanePort]
  have hi : Function.Injective pair := by
    rintro ⟨b,i|i⟩ ⟨j,k|k⟩ he <;> simp_all [pair,TeamTapeInputRoute.Verify.lanePort]
  cases other with
  | none =>
    apply pop_low port low high.body (Routine.halt false) s tail flag
    apply on_ports _ (fun i j h => (Prod.mk.inj (hi (a₁ := (false,i)) (a₂ := (false,j)) h)).2)
    change Ends _ (after ∘ _)
    rw [eq,real]; exact site_ends hw cap a v x
  | some u =>
    apply pop_high port low.body high (Routine.halt false) s tail flag
    apply on_ports pair hi
    apply both_ends
    · change Ends _ (after ∘ TeamTapeInputRoute.Verify.lanePort false)
      rw [eq,real]; exact site_ends hw cap a v x
    · change Ends _ (after ∘ TeamTapeInputRoute.Verify.lanePort true)
      rw [eq,virt u rfl]; exact site_ends hw cap a u x

private theorem before_clock {C : StackCode K Q} {n q s u out t}
    (run : StackRuns C n q s u out) (stop : StopsWithin C t q s) : n < t := by
  by_contra hn
  have h := (run.stopsWithin_iff 0).mp (stop.mono (by omega))
  exact h

private theorem raw_sort_replay (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w)
    (v : Word d) (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (raw : Stacks TeamTapeInputRoute.Port)
    (tail rest : List Bool) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n) (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (hi : raw TeamTapeInputRoute.metadata = TeamTapeInputRoute.metadataBits n e w v other ++ tail)
    (hs : raw TeamTapeInputRoute.source = TeamTapeInputRoute.ownerBits f v other ++ rest)
    (width : (raw TeamTapeInputRoute.widthSource).length = w) (bucket : (raw TeamTapeInputRoute.bucket).length = 2^e)
    (suffix : raw .suffixSize = []) (bits : raw (.entry (.inl .bits)) = []) (hh : raw (.entry (.inl .high)) = [])
    (tmp : raw (.entry (.inl .scratch)) = []) (count : raw (.work .count) = []) (scratch : raw (.work .tmp) = [])
    (post : ∀ b i, raw (.post b i) = [])
    (closed : raw TeamTapeInputRoute.closedBlock = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let r := TeamTapeInputRoute.Verify.processor
    let ok := TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other
    ∃ t < fuel, ∃ q out b, StackRuns r.body.standalone t (some r.body.entry) (TeamTapeInputRoute.Verify.initial raw)
      (some q) out ∧ r.body.code q = .halt b ∧ (b = true ↔ ok) := by
  intro r ok
  obtain ⟨_,_,out,run,_,_,hflag,hfirst,hsecond,_,_⟩ := TeamTapeInputRoute.loader_spec n hw₂ f v other raw tail rest (rows v)
    hd hw hc hL hi hs width bucket suffix bits hh tmp count scratch post closed
  have load := run.lift Sum.inr Sum.inr_injective id (TeamTapeInputRoute.Verify.initial raw)
    (target := (TeamTapeInputRoute.loader.onPorts Sum.inr).body.standalone) (by intro q _; cases q <;> rfl)
  have eq (x : Stacks TeamTapeInputRoute.Port) : installStacks Sum.inr (TeamTapeInputRoute.Verify.initial raw) x =
      TeamTapeInputRoute.Verify.initial x := by
    apply installStacks_frame (target := TeamTapeInputRoute.Verify.initial x) (small := x) Sum.inr_injective (fun _ => rfl)
    rintro (i|i) h; exacts [rfl,(h i rfl).elim]
  rw [eq,eq] at load
  have bank_eq (lane : Bool) (u : Word d) (h : out ∘ TeamTapeInputRoute.Port.post lane = SitePost.prestate u (incoming f u) (outgoing f u)
      (SortReplay.emittedBlock hw₂ e (rows u),[]) (TeamTapeInputRoute.comparisonBits f u)) :
      TeamTapeInputRoute.Verify.initial out ∘ TeamTapeInputRoute.Verify.lanePort lane = siteInput hw₂ f u (rowInput e rows) := by
    rw [siteInput,rawBlock_eq_emitted]; funext i; cases i with | inl => rfl | inr => exact congrFun h _
  have endRun : Ends r (TeamTapeInputRoute.Verify.initial raw) := followed load (owner_ends hw₂ cap f v (rowInput e rows) other
    _ _ hflag (bank_eq _ _ hfirst) (fun u hu => bank_eq _ _ (by simpa only [empty u hu] using hsecond u hu)))
  obtain ⟨t,q,out,b,path,halt⟩ := endRun
  have spec := TeamTapeInputRoute.Verify.processor_spec n hw₂ cap f v other rows empty raw tail rest hd hw hc hL hi hs
    width bucket suffix bits hh tmp count scratch post closed fuel budget
  have bound : t < fuel := before_clock path ((Routine.stopsWithin_close_iff ..).2 (spec.2 _))
  refine ⟨t,bound,q,out,b,path,halt,?_⟩
  let rem := fuel - (t+1)
  have he : rem+1+t = fuel := by dsimp [rem]; omega
  have countEq := path.paths (rem+1)
  rw [he,stackPaths,show r.body.standalone (some q) = .halt b from halt,Routine.stackPaths_close] at countEq
  have verdict := (spec.1 (fun n _ => if n = 0 then 0 else false.toNat)).symm.trans countEq
  change (@ite ℕ ok (Classical.propDecidable _) 1 0) = b.toNat at verdict
  by_cases h : ok <;> cases b <;> simp [h] at verdict ⊢

variable {Γ : Type} {p r k a m g n : ℕ}

/-- The actual two-lane sorter reaches an internal terminal without reading any choices.
Its unmasked halt records owner validity. Its physical halt also accounts for zero weight. -/
theorem sort_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (closed : s (buffer .output) = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let checker := TeamTapeInputRoute.Verify.processor.body
    ∃ t < fuel, ∃ q out b, (∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (.sort sg (some checker.entry),suffix) s (.sort sg (some q),suffix) out) ∧
      checker.code q = .halt b ∧ (b = true ↔ TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other) ∧
      code P lib (.sort sg (some q)) = .halt (b && sg.isSome) := by
  intro checker
  let raw := s ∘ Layout.Port.route ∘ Sum.inr
  have eq : s ∘ Layout.Port.route = TeamTapeInputRoute.Verify.initial raw := by
    funext i; cases i with | inl i => exact ready.guard i | inr i => rfl
  rcases ready.literal with ⟨tail,hi⟩; rcases ready.wires with ⟨rest,hs⟩
  obtain ⟨t,ht,q,out,b,run,halt,hb⟩ := raw_sort_replay n hw₂ cap f v other rows empty raw tail rest hd hw hc hL
    hi hs ready.width ready.bucket ready.suffix ready.bits ready.high ready.tmp ready.count ready.scratch ready.post closed fuel budget
  have inj : Function.Injective (Layout.Port.route (r := r) (k := k) (d := m*g)) := fun _ _ h => Layout.Port.route.inj h
  have h := run.lift Layout.Port.route inj (.sort sg) s (target := code P lib) (by
    intro u hu
    change (withWeight sg checker.standalone u).rename _ _ = (checker.standalone u).rename _ _
    change (checker.standalone u).returns = false at hu
    unfold withWeight; cases op : checker.standalone u <;> first | rfl | (simp [op] at hu))
  rw [installStacks_eq inj s (TeamTapeInputRoute.Verify.initial raw) (congrFun eq)] at h
  refine ⟨t,ht,q,_,b,TeamPrivateFragment.replay_segment h,halt,hb,?_⟩
  change (withWeight sg checker.standalone (some q)).rename _ _ = _
  unfold withWeight; rw [show checker.standalone (some q) = .halt b from halt]; rfl

/-- Closing the record buffer and checking its one or two virtual blocks preserves every
unused choice bit, including when a valid signed path has weight zero. -/
theorem closeSort_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n) (records : RecordBuffer.Holds hw₂ (2^e) (rows v) (s ∘ buffer))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let closeTime := (4*2^e-(rows v).length)*(25*w+12)+1+(2*(4*2^e*5*w)+1)
    let checker := TeamTapeInputRoute.Verify.processor.body
    ∃ t < fuel+closeTime, ∃ q out b, (∀ suffix, StackRuns (TeamPrivateFragment.replay (code P lib)) t
      (.close sg RecordBuffer.close.body.entry,suffix) s (.sort sg (some q),suffix) out) ∧
      checker.code q = .halt b ∧ (b = true ↔ TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other) ∧
      code P lib (.sort sg (some q)) = .halt (b && sg.isSome) := by
  intro closeTime checker
  let out := Function.update (Function.update (Function.update (s ∘ buffer) .remaining []) .reverseBuffer [])
    .output (Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))))
  have hclose := SortReplay.close_emittedBlock records
  have inj : Function.Injective (buffer (r := r) (k := k) (d := m*g)) := by intro i j he; simpa using he
  have hr := TeamLink.routine hclose (code P lib) buffer inj (.close sg)
    (.sort sg (some checker.entry)) s (fun _ => rfl)
  rw [installStacks_eq inj s (s ∘ buffer) (fun _ => rfl)] at hr
  have closed : installStacks buffer s out (buffer .output) =
      List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))) := by
    rw [installStacks_at inj,show out .output = Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))) from Function.update_self ..]
    exact SortReplay.emittedBlock_bytes ..
  obtain ⟨t,ht,q,u,b,run,halt,valid,physical⟩ := sort_replay P lib sg n hw₂ cap f v other rows empty _
    (ready.installBuffer _) hd hw hc hL closed fuel budget
  exact ⟨closeTime+t,by omega,q,u,b,fun bs => (TeamPrivateFragment.replay_segment hr bs).trans (run bs),halt,valid,physical⟩

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM RAMTape UniversalMachine TeamPrivateFragment TeamPrivateTape

variable {p reg k routines m g : ℕ} {Q Γ : Type}

variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (mark : Fin routines → Γ)

/-- Every ordinary site instruction except entry to a private macro retains its original
continuations and stack actions in the larger physical bank. -/
theorem site_row (q : Processor.Label P Q (m+1) g)
    (ordinary : ∀ last sg j pc, q ≠ .block (.loop last (.privateCall sg j pc (.load .start)))) :
    code P lib mark (.site q) =
      (Processor.code P (fun j => extend (lib j) (mark j)) q).rename TeamClocked.Port.user Label.site := by
  cases q <;> try rfl
  rename_i q
  cases q <;> try rfl
  rename_i last q
  cases q <;> try rfl
  rename_i sg j pc q
  cases q <;> try rfl
  rename_i q
  cases q <;> first | rfl | exact False.elim (ordinary last sg j pc rfl)

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorPrelude
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout TeamPrivateFragment

variable {Q Γ : Type} {p r k a m g w d : ℕ}

/-- The endpoint's successful consistency result enters the shared record closer even
when its accumulated private weight is zero. -/
theorem endpoint_done (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (s : Stacks (Layout.Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (code P lib)) 1 (.block (.done sg),bits) s
      (.close sg RecordBuffer.close.body.entry,bits) s := .cons (.goto rfl) (.nil ..)

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedPostlude
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TrustedClock

variable {Q Γ : Type} {p r k a m g : ℕ}
variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
local notation "old" => Processor.code P (fun j => extend (lib j) (mark j))
local notation "Full" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

private theorem finish_post (sg : Option Bool) (ok : Bool) :
    postlude (m:=m) (g:=g) P (.block (Endpoint.finishLabel (Q:=Q) sg ok)) := by
  cases ok <;> trivial

private theorem post_step (q : Processor.Label P Q (m+1) g) (post : postlude P q) :
    successors (postlude P) (old q) := by
  cases q with
  | block ep =>
    cases ep with
    | loop last x => cases x <;> first | contradiction | trivial
    | finish sg x =>
      rw [Processor.code,OAI.Computability.BorderVNP.TeamSite.TrustedClock.successor_rename] <;> try (intro z eq; cases eq)
      cases x <;> simp only [Endpoint.code] <;> first | apply finish_post | exact OAI.Computability.BorderVNP.TeamSite.TrustedClock.all_successors _ _ (fun _ => by trivial) _
    | done | invalid => trivial
    | startup => contradiction
  | close sg x =>
    apply OAI.Computability.BorderVNP.TeamSite.TrustedClock.all_successors
    rintro (_|_) <;> trivial
  | sort sg x => apply OAI.Computability.BorderVNP.TeamSite.TrustedClock.all_successors; intro; trivial
  | reject => trivial
  | _ => contradiction

private theorem replay_successors {K S : Type} (good : S → Prop) (op : StackOp K S) (bits : List Bool)
    (h : successors good op) :
    successors (fun z : S × List Bool => good z.1)
      (match op with
       | .choose l r => match bits with | [] => .halt false | b::bs => .goto ((if b then r else l),bs)
       | instr => instr.rename id (fun s => (s,bits))) := by
  cases op <;> first | exact h | (cases bits with | nil => trivial | cons b bs => cases b <;> first | exact h.1 | exact h.2)

/-- The real frame comparison, record closure and both virtual sort lanes can run
unchanged after a native timeout. The enclosing template and clock are preserved. -/
theorem postlude_run {t q bits s q' rest s'} (path : StackRuns (replay old) t (q,bits) s (q',rest) s')
    (start : postlude P q) (outer : Full) :
    StackRuns (replay (code P lib mark)) t (.site q,bits) (installStacks TeamClocked.Port.user outer s)
      (.site q',rest) (installStacks TeamClocked.Port.user outer s') := by
  let ports := TeamClocked.Port.user (K := Layout.Port r k ((m+1)*g))
  have inj : Function.Injective ports := fun _ _ => TeamClocked.Port.user.inj
  let labels := fun z : Processor.Label P Q (m+1) g × List Bool => (Label.site (m:=m) z.1,z.2)
  have all {t : ℕ} {z z' : Processor.Label P Q (m+1) g × List Bool} {b b'}
      (run : StackRuns (replay old) t z b z' b') (late : postlude P z.1) :
      StackRuns (replay (code P lib mark)) t (labels z) (installStacks ports outer b)
        (labels z') (installStacks ports outer b') := by
    induction run with
    | nil => exact .nil ..
    | @cons z b u v z' b' t step tail ih =>
      have nxt := OAI.Computability.BorderVNP.TeamSite.TrustedClock.step_next step (replay_successors (postlude P) (old z.1) z.2 (post_step P lib mark z.1 late))
      apply StackRuns.cons _ (ih nxt)
      apply OAI.Computability.BorderVNP.TeamSite.TrustedClock.step_lift_row step ports inj labels outer
      obtain ⟨q,bs⟩ := z
      have row := site_row P lib mark q fun last sg j pc eq => by subst q; exact late
      dsimp only [labels]
      rw [replay,row,replay]
      cases h : old q <;> simp only [StackOp.rename,Function.comp_def,id_eq,ports]
      cases bs <;> simp; split <;> rfl
  exact all path start

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedRowFinish
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff Layout
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "oldLib" => fun j => extend (lib j) (mark j)
local notation "initial" => TrustedClock.installed (Layout.input (r:=r) (k:=k) (d:=(m+1)*g)) X.raw
local notation "Full" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Extending a real timed run through the physical sorter retains its actual sign,
including a valid row whose native private table returned zero. -/
theorem finish (es : List (TeamRAM.Event w)) (sg : Option Bool) (ok : Bool) (body : ℕ)
    {ticks : ℕ} {out : Full} (bound : ticks+1 ≤ X.preludeTicks+Processor.Budget.endpoint r w body)
    (path : StackRuns (replay (code P lib mark)) ticks (.site Processor.start,chunkBits es) initial
      (.site (.block (TeamSite.Endpoint.finishLabel sg ok)),[]) out)
    (route : Processor.RouteReady n X.fields X.primary X.secondary (out ∘ TeamClocked.Port.user))
    (buffered : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es) (out ∘ TeamClocked.Port.user ∘ buffer)) :
    Model X (chunkBits es) sg (ok = true ∧ X.sorted es) (X.cost body es) := by
  cases ok with
  | false =>
    refine ⟨ticks,?_,_,_,false,path,rfl,by simp,fun z => by simp [Checked,TeamSite.Endpoint.finishLabel],by simp⟩
    unfold Processor.Row.Context.cost
    have pos : 0 < Processor.Budget.sort n d e w := by unfold Processor.Budget.sort; omega
    omega
  | true =>
    let view := out ∘ TeamClocked.Port.user
    have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.rows es X.primary) (view ∘ buffer) := X.rows_primary es ▸ buffered
    obtain ⟨t,ht,q,b,sorted,go,unmasked,check,row⟩ := Processor.closeSort_replay P oldLib sg n X.hw₂ X.capacity
      X.fields X.primary X.secondary (X.rows es) (fun u h => by simp [Processor.Row.Context.rows,X.distinct u h])
      view route X.hd X.hw X.hB X.hL hb (Processor.Budget.sort n d e w) (by rfl)
    have run := postlude_run P lib mark ((Processor.endpoint_done P oldLib sg view []).trans (go [])) (by trivial) out
    rw [installStacks_eq (fun _ _ => TeamClocked.Port.user.inj) out view (fun _ => rfl)] at run
    have physical : code P lib mark (.site (.sort sg (some q))) = .halt (sorted && sg.isSome) := by
      change (Processor.code P _ _).rename _ _ = _
      rw [row]; rfl
    refine ⟨_,?_,_,_,_,path.trans run,physical,?_,?_,?_⟩
    · change t < Processor.Budget.sort n d e w+Processor.Budget.close w (2^e) (X.rows es X.primary).length at ht
      rw [X.rows_primary] at ht
      unfold Processor.Row.Context.cost; omega
    · simp only [Bool.and_eq_true_iff,true_and,Processor.Row.Context.sorted]
      exact and_congr_left (fun _ => check)
    · intro z
      constructor
      · rintro ⟨st,e,yes⟩
        obtain ⟨rfl,h⟩ := Processor.Label.sort.inj (Label.site.inj e)
        obtain rfl := Option.some.inj h
        exact ⟨⟨rfl,check.mp (StackOp.halt.inj (unmasked.symm.trans yes))⟩,rfl⟩
      · rintro ⟨⟨_,good⟩,rfl⟩
        exact ⟨q,rfl,check.mpr good ▸ unmasked⟩
    · intro _; rfl

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

theorem solution : type_of% @OAI.Computability.BorderVNP.TeamSite.TimedProcessor.Row.finish := @OAI.Computability.BorderVNP.TeamSite.TimedProcessor.Row.finish
