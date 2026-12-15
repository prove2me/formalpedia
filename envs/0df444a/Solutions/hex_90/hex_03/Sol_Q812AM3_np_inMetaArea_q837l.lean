-- Prove2me | solution 1 for Q812AM3.np_inMetaArea_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:11.159167+00:00
-- url     : https://prove2.me/submissions/e5bbcdc5-1bfc-4464-98e7-c2000d5e8a08

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000

section
-- module Solutions.Q837L.Q812.AllocMetaV3_Q
/-!
# q812 `__malloc_alloc_meta` (Brief R): a new `meta_area` page (the pure state)

`npSt st a`: the pure state `st` with a fresh `meta_area` page at `a.P` appended (no slot carved
yet, `avail_meta = P + 24`, `avail_meta_count = 101`), the old last page linked to it, and the
reservation / program-break words of `a`. List facts about `npAreas`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem nil_or_concat {α : Type} (l : List α) : l = [] ∨ ∃ d z, l = d ++ [z] := by
  rcases List.eq_nil_or_concat l with h | ⟨d, z, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨d, z, by rw [h, List.concat_eq_append]⟩

theorem npAreas_nil (P : BitVec 64) (mm : Bool) : npAreas P mm [] = [newMA P mm] := rfl

theorem npAreas_concat (P : BitVec 64) (mm : Bool) (d : List MetaAreaDesc) (z : MetaAreaDesc) :
    npAreas P mm (d ++ [z]) = d ++ [setNext P z, newMA P mm] := by
  unfold npAreas
  rw [List.getLast?_concat, List.dropLast_concat]

theorem npAreas_last (P : BitVec 64) (mm : Bool) (l : List MetaAreaDesc) :
    (npAreas P mm l).getLast? = some (newMA P mm) := by
  rcases nil_or_concat l with rfl | ⟨d, z, rfl⟩
  · rfl
  · rw [npAreas_concat]
    rw [show d ++ [setNext P z, newMA P mm] = (d ++ [setNext P z]) ++ [newMA P mm] by simp]
    exact List.getLast?_concat

/-- The members of the new list. -/
theorem npAreas_mem {P : BitVec 64} {mm : Bool} {l : List MetaAreaDesc} {x : MetaAreaDesc}
    (hx : x ∈ npAreas P mm l) :
    x = newMA P mm ∨ ∃ y ∈ l, x.base = y.base ∧ x.carvedSlots = y.carvedSlots ∧
      x.fromMmap = y.fromMmap ∧ (x.next = y.next ∨ (l.getLast? = some y ∧ x.next = P)) := by
  rcases nil_or_concat l with rfl | ⟨d, z, rfl⟩
  · rw [npAreas_nil, List.mem_singleton] at hx; exact Or.inl hx
  · rw [npAreas_concat] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact Or.inr ⟨x, by simp [hx], rfl, rfl, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨z, by simp, rfl, rfl, rfl, Or.inr ⟨List.getLast?_concat, rfl⟩⟩
    · exact Or.inl rfl

/-- Every old page is still there, with its base and carved slots. -/
theorem npAreas_old {P : BitVec 64} {mm : Bool} {l : List MetaAreaDesc} {y : MetaAreaDesc}
    (hy : y ∈ l) : ∃ x ∈ npAreas P mm l, x.base = y.base ∧ x.carvedSlots = y.carvedSlots := by
  rcases nil_or_concat l with rfl | ⟨d, z, rfl⟩
  · cases hy
  · rw [npAreas_concat]
    rcases List.mem_append.1 hy with hy | hy
    · exact ⟨y, by simp [hy], rfl, rfl⟩
    · rw [List.mem_singleton] at hy; subst hy
      exact ⟨setNext P y, by simp, rfl, rfl⟩

theorem np_inMetaArea_q837l_oai {st : MallocngState} {a : NPArgs} {x : BitVec 64} :
    InMetaArea (npSt st a) x ↔ InMetaArea st x ∨ InRange a.P 4096 x := by
  constructor
  · rintro ⟨ma, hma, h⟩
    rcases npAreas_mem hma with rfl | ⟨y, hy, e1, -⟩
    · exact Or.inr h
    · exact Or.inl ⟨y, hy, by rw [← e1]; exact h⟩
  · rintro (⟨ma, hma, h⟩ | h)
    · obtain ⟨x', hx', e1, -⟩ := npAreas_old (P := a.P) (mm := a.mm) hma
      exact ⟨x', hx', by rw [e1]; exact h⟩
    · refine ⟨newMA a.P a.mm, ?_, h⟩
      have := npAreas_last a.P a.mm st.metaAreas
      exact List.mem_of_getLast? this

end Q812AM3
end

theorem solution : type_of% @Q812AM3.np_inMetaArea_q837l_oai := @Q812AM3.np_inMetaArea_q837l_oai
