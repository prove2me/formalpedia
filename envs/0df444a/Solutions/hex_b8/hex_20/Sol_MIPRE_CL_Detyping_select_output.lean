-- Prove2me | solution 1 for MIPRE.CL.Detyping.select_output
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T00:42:10.354254+00:00
-- url     : https://prove2.me/submissions/ae10df31-63da-4d03-810e-c753a0d22c94

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/CL/Detyping.lean (solution of MIPRE.CL.Detyping.select_output);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Theorems.hex_7e.hex_e1.Thm_MIPRE_CL_Detyping_select_eq_some_iff
import Theorems.hex_0d.hex_11.Thm_MIPRE_CL_Graph_decode_eq_some_iff

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.CL.Graph
noncomputable section
open Finset Classical
variable {T : Type*} [Fintype T] [DecidableEq T]
/-- Projecting onto one's own first-stage block does not affect decoding. -/
theorem mask_proj_own (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (z : Coord T → ZMod 2) : mask E w (proj (own w) z) = mask E w z := by
  unfold mask
  have he : (fun p => proj (own w) z (w, p)) = fun p => z (w, p) := by
    funext p
    simp
  rw [he]
end
end MIPRE.CL.Graph

namespace MIPRE.CL.Graph
noncomputable section
open Finset Classical
variable {T : Type*} [Fintype T] [DecidableEq T]
/-- The semantic output is the own block plus the selected opposite neighbor bit. -/
theorem presentation_eval (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (z : Coord T → ZMod 2) :
    (presentation E w).eval z = proj (own w) z + proj (mask E w z) z := by
  simp only [presentation, CLFun.eval_cons, CLFun.eval_zero, add_zero, RegLinear.id_apply]
  change _ + proj (mask E w (proj (own w) z)) (proj (own w)ᶜ z) = _
  rw [mask_proj_own, proj_proj_of_subset (mask_subset E w z)]
end
end MIPRE.CL.Graph

namespace MIPRE.CL.Graph
noncomputable section
open Finset Classical
variable {T : Type*} [Fintype T] [DecidableEq T]
/-- A player sees its entire own block unchanged. -/
theorem presentation_eval_own (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (z : Coord T → ZMod 2) (p : Bool × T) :
    (presentation E w).eval z (w, p) = z (w, p) := by
  have hn : (w, p) ∉ mask E w z := by
    intro hh
    have := mask_subset E w z hh
    simpa using this
  rw [presentation_eval]
  simp [proj_apply, hn]
end
end MIPRE.CL.Graph

namespace MIPRE.CL.Graph
noncomputable section
open Finset Classical
variable {T : Type*} [Fintype T] [DecidableEq T]
/-- On an encoded first-stage block, the selected opposite neighbor bit is visible unchanged. -/
theorem presentation_eval_bit (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (z : Coord T → ZMod 2) {u : T} (hu : (fun p => z (w, p)) = encode E u) :
    (presentation E w).eval z (!w, (true, u)) = z (!w, (true, u)) := by
  have hd := (decode_eq_some_iff E _ u).mpr hu
  rw [presentation_eval]
  simp [proj_apply, mask, hd]
end
end MIPRE.CL.Graph

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.CL.Detyping
open Finset Classical
set_option linter.unusedSectionVars false
variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]
theorem _root_.solution (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (g : Graph.Coord T → ZMod 2) : select E w ((Graph.presentation E w).eval g) = select E w g := by
  have hsome : ∀ u, select E w ((Graph.presentation E w).eval g) = some u ↔
      select E w g = some u := by
    intro u
    rw [select_eq_some_iff, select_eq_some_iff]
    have hown : (fun p => (Graph.presentation E w).eval g (w, p)) = fun p => g (w, p) :=
      funext (Graph.presentation_eval_own E w g)
    rw [hown]
    constructor <;> rintro ⟨hu, hb⟩ <;> refine ⟨hu, ?_⟩
    · rwa [Graph.presentation_eval_bit E w g hu] at hb
    · rwa [Graph.presentation_eval_bit E w g hu]
  cases h : select E w g with
  | some u => exact (hsome u).mpr h
  | none =>
    cases h' : select E w ((Graph.presentation E w).eval g) with
    | none => rfl
    | some u => have he := (hsome u).mp h'; rw [h] at he; cases he
end MIPRE.CL.Detyping
