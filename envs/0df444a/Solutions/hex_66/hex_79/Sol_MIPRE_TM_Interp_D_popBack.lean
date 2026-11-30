-- Prove2me | solution 1 for MIPRE.TM.Interp.D_popBack
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T01:55:14.564737+00:00
-- url     : https://prove2.me/submissions/17cd1bd7-ec26-401d-8677-4a90f22b4a22

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/TM/Interp/Desc.lean (solution of MIPRE.TM.Interp.D_popBack);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.Language
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Sign.Defs
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_0c.hex_e6.Def_MIPRE_Cslib_Foundations_Data_RelatesInSteps
import Definitions.hex_7d.hex_23.Def_MIPRE_Cslib_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_30.hex_06.Def_MIPRE_TM_MultiInput_Deterministic
import Definitions.hex_ce.hex_39.Def_MIPRE_TM_Interp_Instr
import Definitions.hex_da.hex_04.Def_MIPRE_TM_Interp_Machine
import Definitions.hex_09.hex_a8.Def_MIPRE_TM_Interp_Tape
import Definitions.hex_ef.hex_93.Def_MIPRE_TM_Interp_Reach
import Definitions.hex_b8.hex_9a.Def_MIPRE_TM_Interp_Routines
import Definitions.hex_17.hex_7c.Def_MIPRE_TM_Interp_Repr
import Definitions.hex_6a.hex_ba.Def_MIPRE_TM_Interp_CopyTree
import Definitions.hex_c5.hex_55.Def_MIPRE_TM_Interp_GetEnv
import Definitions.hex_64.hex_6d.Def_MIPRE_TM_Interp_Desc
import Theorems.hex_cf.hex_da.Thm_MIPRE_TM_Interp_TapeIs_of_truncate
import Theorems.hex_a3.hex_17.Thm_MIPRE_TM_Interp_exec_popBack

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.TM.Interp.Holds
section
variable {τ : Tape} {p : ℤ}
theorem cons_iff {s : Sym} {l : List Sym} :
    Holds τ p (s :: l) ↔ τ p = some s ∧ Holds τ (p + 1) l := by
  constructor
  · intro h
    refine ⟨?_, fun k hk => ?_⟩
    · have h0 := h 0 (by simp)
      rw [Nat.cast_zero, add_zero] at h0
      exact h0
    · have := h (k + 1) (by simp; omega)
      rw [List.getElem_cons_succ] at this
      convert this using 2
      push_cast; ring
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => rw [Nat.cast_zero, add_zero]; exact h0
    | succ k =>
      have := h k (by simpa using hk)
      rw [List.getElem_cons_succ]
      convert this using 2
      push_cast; ring
end
end MIPRE.TM.Interp.Holds

namespace MIPRE.TM.Interp.Holds
section
variable {τ : Tape} {p : ℤ}
theorem append_iff {l₁ l₂ : List Sym} :
    Holds τ p (l₁ ++ l₂) ↔ Holds τ p l₁ ∧ Holds τ (p + l₁.length) l₂ := by
  induction l₁ generalizing p with
  | nil => simp
  | cons s l ih =>
    have e : p + ((l.length + 1 : ℕ) : ℤ) = p + 1 + (l.length : ℤ) := by push_cast; ring
    simp only [List.cons_append, cons_iff, ih, List.length_cons, e]
    tauto
end
end MIPRE.TM.Interp.Holds

namespace MIPRE.TM.Interp.Holds
section
variable {τ : Tape} {p : ℤ}
theorem of_append_left {l₁ l₂ : List Sym} (h : Holds τ p (l₁ ++ l₂)) : Holds τ p l₁ :=
  (append_iff.mp h).1
end
end MIPRE.TM.Interp.Holds

namespace MIPRE.TM.Interp.Holds
section
variable {τ : Tape} {p : ℤ}
theorem of_append_right {l₁ l₂ : List Sym} (h : Holds τ p (l₁ ++ l₂)) :
    Holds τ (p + l₁.length) l₂ := (append_iff.mp h).2
end
end MIPRE.TM.Interp.Holds

namespace MIPRE.TM.Interp.Untouched
section
open Turing MultiInputTM Phase
open MultiTapeTM (moveInputPos)
variable {input : Fin 7 → List Sym}
theorem tapes {c c' : Cfg input} {SI : List IT} {SW : List WT} (h : Untouched c c' SI SW) {d : WT}
    (hd : d ∉ SW) : c'.workTapes d = c.workTapes d := (h.2 d hd).1
end
end MIPRE.TM.Interp.Untouched

namespace MIPRE.TM.Interp.Untouched
section
open Turing MultiInputTM Phase
open MultiTapeTM (moveInputPos)
variable {input : Fin 7 → List Sym}
theorem pos {c c' : Cfg input} {SI : List IT} {SW : List WT} (h : Untouched c c' SI SW) {d : WT}
    (hd : d ∉ SW) : c'.workTapePos d = c.workTapePos d := (h.2 d hd).2
end
end MIPRE.TM.Interp.Untouched

namespace MIPRE.TM.Interp.TapeIs
section
open Turing MultiInputTM Phase MIPRE.Cost
variable {input : Fin 7 → List Sym}
variable {τ : Tape} {pos : ℤ} {s : TapeSt}
theorem holds (h : TapeIs τ pos s) : Holds τ 0 s.l := h.1
end
end MIPRE.TM.Interp.TapeIs

namespace MIPRE.TM.Interp.TapeIs
section
open Turing MultiInputTM Phase MIPRE.Cost
variable {input : Fin 7 → List Sym}
variable {τ : Tape} {pos : ℤ} {s : TapeSt}
theorem before (h : TapeIs τ pos s) (q : ℤ) (hq : q < 0) : τ q = none := h.2.1 q hq
end
end MIPRE.TM.Interp.TapeIs

namespace MIPRE.TM.Interp.TapeIs
section
open Turing MultiInputTM Phase MIPRE.Cost
variable {input : Fin 7 → List Sym}
variable {τ : Tape} {pos : ℤ} {s : TapeSt}
theorem beyond (h : TapeIs τ pos s) (q : ℤ) (hq : (s.l.length : ℤ) ≤ q) : τ q = none := h.2.2.1 q hq
end
end MIPRE.TM.Interp.TapeIs

namespace MIPRE.TM.Interp.TapeIs
section
open Turing MultiInputTM Phase MIPRE.Cost
variable {input : Fin 7 → List Sym}
variable {τ : Tape} {pos : ℤ} {s : TapeSt}
theorem pos_eq (h : TapeIs τ pos s) : pos = s.p := h.2.2.2
end
end MIPRE.TM.Interp.TapeIs

namespace MIPRE.TM.Interp.TapeIs
section
open Turing MultiInputTM Phase MIPRE.Cost
variable {input : Fin 7 → List Sym}
variable {τ : Tape} {pos : ℤ} {s : TapeSt}
/-- The cell `n`. -/
theorem read (h : TapeIs τ pos s) (n : ℕ) : τ n = s.l[n]? := by
  by_cases hn : n < s.l.length
  · rw [List.getElem?_eq_getElem hn]
    have := h.holds n hn
    rwa [zero_add] at this
  · rw [List.getElem?_eq_none (by omega)]
    exact h.beyond n (by omega)
end
end MIPRE.TM.Interp.TapeIs

namespace MIPRE.TM.Interp.TapeIs
section
open Turing MultiInputTM Phase MIPRE.Cost
variable {input : Fin 7 → List Sym}
variable {τ : Tape} {pos : ℤ} {s : TapeSt}
/-- A middle segment is held at its offset. -/
theorem holds_sub (h : TapeIs τ pos s) {l₁ l₂ l₃ : List Sym} (e : s.l = l₁ ++ l₂ ++ l₃) :
    Holds τ l₁.length l₂ := by
  have := h.holds
  rw [e] at this
  have := this.of_append_left.of_append_right
  rwa [zero_add] at this
end
end MIPRE.TM.Interp.TapeIs

namespace MIPRE.TM.Interp.Desc
section
open Turing MultiInputTM Phase MIPRE.Cost
variable {input : Fin 7 → List Sym}
variable {c : Cfg input} {q : Option Ctl} {ds : WT → TapeSt}
theorem state (h : Desc c q ds) : c.state = q := h.1
end
end MIPRE.TM.Interp.Desc

namespace MIPRE.TM.Interp.Desc
section
open Turing MultiInputTM Phase MIPRE.Cost
variable {input : Fin 7 → List Sym}
variable {c : Cfg input} {q : Option Ctl} {ds : WT → TapeSt}
theorem tape (h : Desc c q ds) (t : WT) : TapeIs (c.workTapes t) (c.workTapePos t) (ds t) := h.2 t
end
end MIPRE.TM.Interp.Desc

namespace MIPRE.TM.Interp.Desc
section
open Turing MultiInputTM Phase MIPRE.Cost
variable {input : Fin 7 → List Sym}
variable {c : Cfg input} {q : Option Ctl} {ds : WT → TapeSt}
theorem pos (h : Desc c q ds) (t : WT) : c.workTapePos t = (ds t).p := (h.2 t).pos_eq
end
end MIPRE.TM.Interp.Desc

namespace MIPRE.TM.Interp.Desc
section
open Turing MultiInputTM Phase MIPRE.Cost
variable {input : Fin 7 → List Sym}
variable {c : Cfg input} {q : Option Ctl} {ds : WT → TapeSt}
/-- A run touching only the tapes in `SW`, whose new descriptions are given. -/
theorem of_untouched (h : Desc c q ds) {c' : Cfg input} {SW : List WT}
    (hu : Untouched c c' [] SW) {q' : Option Ctl} (hq' : c'.state = q') {ds' : WT → TapeSt}
    (hT : ∀ t ∈ SW, TapeIs (c'.workTapes t) (c'.workTapePos t) (ds' t))
    (hS : ∀ t, t ∉ SW → ds' t = ds t) : Desc c' q' ds' := by
  refine ⟨hq', fun t => ?_⟩
  by_cases ht : t ∈ SW
  · exact hT t ht
  · rw [hS t ht, (hu.tapes ht), (hu.pos ht)]
    exact h.tape t
end
end MIPRE.TM.Interp.Desc

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.TM.Interp
open Turing MultiInputTM Phase MIPRE.Cost
variable {input : Fin 7 → List Sym}
variable {k : ProgId} {pc : Fin maxPc} {c : Cfg input} {ds : WT → TapeSt}
theorem _root_.solution {m : Sym} {t : WT} (hins : instrAt k pc = .popBack m t)
    (hpc : pc.val + 1 < maxPc) (hd : Desc c (at_ k pc) ds) {l₁ w : List Sym} {a : Sym}
    (hl : (ds t).l = l₁ ++ w ++ [a]) (hp : (ds t).p = (ds t).l.length)
    (hm : ∀ s ∈ w, s ≠ m) (hl₁ : l₁ = [] ∨ ∃ l₀, l₁ = l₀ ++ [m]) :
    ∃ c', Reach c (w.length + 3) c' [] ∧ Desc c' (next_ k pc hpc) (Function.update ds t ⟨l₁, l₁.length⟩) := by
  have hT := hd.tape t
  have hlen : (ds t).l.length = l₁.length + w.length + 1 := by rw [hl]; simp; omega
  obtain ⟨c', hr, hs, hu, hout, hbl, hpos⟩ := exec_popBack hins hpc w a c hd.state
    (by
      rw [hd.pos, hp, hlen]
      have := hT.holds_sub (l₁ := l₁) (l₂ := w ++ [a]) (l₃ := [])
        (by rw [hl, List.append_nil, List.append_assoc])
      convert this using 2; push_cast; ring)
    hm
    (by
      rw [hd.pos, hp, hlen]
      rcases hl₁ with rfl | ⟨l₀, rfl⟩
      · right; exact hT.before _ (by simp)
      · left
        have := hT.read l₀.length
        rw [hl, List.append_assoc, List.append_assoc, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at this
        convert this using 2
        simp only [List.length_append, List.length_singleton]; push_cast; ring)
  refine ⟨c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    rw [Function.update_self]
    have hpre : (ds t').l.take l₁.length = l₁ := by rw [hl, List.append_assoc, List.take_left]
    have := hT.of_truncate (n := l₁.length) (p' := l₁.length) (pos' := c'.workTapePos t')
      (by omega) (τ' := c'.workTapes t')
      (by
        intro q hq
        apply hout
        rw [hd.pos, hp, hlen]
        rcases hq with hq | hq
        · left; push_cast; omega
        · right; push_cast at hq ⊢; omega)
      (by
        intro q h1 h2
        apply hbl
        · rw [hd.pos, hp, hlen]; push_cast; omega
        · rw [hd.pos, hp, hlen]; push_cast at h2 ⊢; omega)
      (by rw [hpos, hd.pos, hp, hlen]; push_cast; ring)
    rwa [hpre] at this
  · intro t' ht'
    exact Function.update_of_ne (by simpa using ht') _ _
end MIPRE.TM.Interp
