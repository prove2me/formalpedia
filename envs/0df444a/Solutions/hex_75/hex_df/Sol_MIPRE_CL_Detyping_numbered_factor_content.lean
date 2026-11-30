-- Prove2me | solution 1 for MIPRE.CL.Detyping.numbered_factor_content
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T01:43:09.785993+00:00
-- url     : https://prove2.me/submissions/38c75496-8723-47a2-8a87-01e747f25bc4

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/CL/DetypingProgQueries.lean (solution of MIPRE.CL.Detyping.numbered_factor_content);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_47.hex_48.Def_MIPRE_Foundations_CL_DetypingQueries
import Definitions.hex_66.hex_b7.Def_MIPRE_Foundations_CL_DetypingProgBits
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_CL_DetypingProgQueries
import Theorems.hex_28.hex_dc.Thm_MIPRE_CL_Detyping_toBits_zero
import Theorems.hex_91.hex_b1.Thm_MIPRE_CL_pull_proj_compl

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.CL.CLFun
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {F ι κ : Type*} [Semiring F] [DecidableEq ι] [DecidableEq κ]
variable {ℓ : ℕ}
variable [Fintype ι] [Fintype κ]
/-- Factor queries from an arbitrary prefix commute with embedding. -/
theorem factorOfPrefix_embed (e : ι ↪ κ) (P : CLFun F ι ℓ) (j : ℕ) (x : κ → F) :
    (P.embed e).factorOfPrefix j x = (P.factorOfPrefix j (pull e x)).map e := by
  induction P generalizing j x with
  | zero => simp [embed]
  | cons S L next ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [embed, factorOfPrefix_cons_succ, pull_proj, ih, pull_proj_compl]
end
end MIPRE.CL.CLFun

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]
/-- Expanding the first two levels exposes the exact prefix used for type selection. -/
theorem presentation_cons {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) :
    presentation E w P =
      .cons ((Graph.own w).map Function.Embedding.inl) ((RegLinear.id (Graph.own w)).embed .inl)
        (fun a => .cons ((Graph.own w)ᶜ.map Function.Embedding.inl)
          ((Graph.second E w (pull .inl a)).embed .inl)
          (fun b => (selected P (select E w (pull .inl (a + b)))).embed .inr)) := by
  simp [presentation, Graph.presentation, CLFun.embed, CLFun.concat]
end
end MIPRE.CL.Detyping

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]
/-- Later factors are exactly the selected content factors, read from the content prefix. -/
theorem factor_content {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (j : ℕ) (x : Coord T ι → ZMod 2) :
    (presentation E w P).factorOfPrefix (j + 2) x =
      ((selected P (select E w (pull .inl x))).factorOfPrefix j (pull .inr x)).map
        Function.Embedding.inr := by
  rw [presentation_cons]
  simp only [Nat.add_succ, Nat.add_zero, CLFun.factorOfPrefix_cons_succ,
    CLFun.factorOfPrefix_embed, graph_prefix, content_proj_graph_compl]
end
end MIPRE.CL.Detyping

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]
theorem push_register (s : ℕ) (x : Coord T (Fin s) → 𝔽₂) :
    push (registerEquiv s).toEmbedding x =
      Fin.append (push graphEquiv.toEmbedding (pull .inl x)) (pull .inr x) := by
  funext i
  obtain ⟨q, rfl⟩ := (registerEquiv (T := T) s).surjective i
  calc _ = x q := push_apply (registerEquiv s).toEmbedding x q
    _ = _ := by
      cases q with
      | inl q =>
        simp only [registerEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
          Sum.map_inl, finSumFinEquiv_apply_left, Fin.append_left]
        exact (push_apply graphEquiv.toEmbedding (pull .inl x) q).symm
      | inr q => simp [registerEquiv, pull]
end
end MIPRE.CL.Detyping

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]
theorem toBits_append {m n : ℕ} (x : Fin m → 𝔽₂) (y : Fin n → 𝔽₂) :
    toBits (Fin.append x y) = toBits x ++ toBits y := by
  unfold toBits
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j; simp
  · intro j; simp
end
end MIPRE.CL.Detyping

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]
/-- Numbering the sum registers is exactly concatenation of their bit strings. -/
theorem toBits_register (s : ℕ) (x : Coord T (Fin s) → 𝔽₂) :
    toBits (push (registerEquiv s).toEmbedding x) =
      graphBits (pull .inl x) ++ toBits (pull .inr x) := by
  rw [push_register, toBits_append]
  rfl
end
end MIPRE.CL.Detyping

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]
theorem bits_split (s : ℕ) (z : Fin (graphDim T + s) → 𝔽₂) :
    toBits z =
      graphBits (pull .inl (pull (registerEquiv s).toEmbedding z)) ++
        toBits (pull .inr (pull (registerEquiv s).toEmbedding z)) := by
  rw [← toBits_register]
  congr 1
  funext i
  obtain ⟨q, rfl⟩ := (registerEquiv (T := T) s).surjective i
  exact (push_apply (registerEquiv s).toEmbedding
    (pull (registerEquiv s).toEmbedding z) q).symm
end
end MIPRE.CL.Detyping

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]
/-- The graph parser reads exactly the graph part of every well-formed vector. -/
theorem graphOfBits_take (s : ℕ) (z : Fin (graphDim T + s) → 𝔽₂) :
    graphOfBits ((toBits z).take (graphDim T)) =
      pull .inl (pull (registerEquiv s).toEmbedding z) := by
  rw [bits_split s z]
  simp only [← length_graphBits (pull .inl (pull (registerEquiv s).toEmbedding z)),
    List.take_left, graphOfBits_graphBits]
end
end MIPRE.CL.Detyping

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]
/-- The content parser reads exactly the independent content part. -/
theorem ofBits_drop (s : ℕ) (z : Fin (graphDim T + s) → 𝔽₂) :
    ofBits s ((toBits z).drop (graphDim T)) =
      pull .inr (pull (registerEquiv s).toEmbedding z) := by
  rw [bits_split s z]
  simp only [← length_graphBits (pull .inl (pull (registerEquiv s).toEmbedding z)),
    List.drop_left, ofBits_toBits]
end
end MIPRE.CL.Detyping

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]
theorem graphBits_zero : graphBits (0 : Graph.Coord T → 𝔽₂) = List.replicate (graphDim T) false := by
  simp [graphBits, toBits_zero]
end
end MIPRE.CL.Detyping

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]
theorem graph_part_ofBits {s : ℕ} (z : Cost.BitStr) (hz : z.length = graphDim T + s) :
    pull .inl (pull (registerEquiv s).toEmbedding (ofBits (graphDim T + s) z)) =
      graphOfBits (z.take (graphDim T)) := by
  rw [← graphOfBits_take s, toBits_ofBits hz]
end
end MIPRE.CL.Detyping

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]
theorem content_part_ofBits {s : ℕ} (z : Cost.BitStr) (hz : z.length = graphDim T + s) :
    pull .inr (pull (registerEquiv s).toEmbedding (ofBits (graphDim T + s) z)) =
      ofBits s (z.drop (graphDim T)) := by
  rw [← ofBits_drop s, toBits_ofBits hz]
end
end MIPRE.CL.Detyping

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]
theorem toBits_register_content (s : ℕ) (v : Fin s → 𝔽₂) :
    toBits (push (registerEquiv (T := T) s).toEmbedding (push .inr v)) =
      List.replicate (graphDim T) false ++ toBits v := by
  rw [toBits_register, pull_push]
  have h : pull (Function.Embedding.inl (β := Fin s)) (push .inr v) = (0 : Graph.Coord T → 𝔽₂) := by
    funext i; simp [pull]
  rw [h, graphBits_zero]
end
end MIPRE.CL.Detyping

namespace MIPRE.CL.Detyping
noncomputable section
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]
theorem indicatorBits_register_content {s : ℕ} (S : Finset (Fin s)) :
    indicatorBits ((S.map (Function.Embedding.inr (α := Graph.Coord T))).map (registerEquiv s).toEmbedding) =
      List.replicate (graphDim T) false ++ indicatorBits S := by
  rw [← toBits_indicator_equiv (registerEquiv s)]
  have h : indicatorVec (S.map (Function.Embedding.inr (α := Graph.Coord T))) =
      push .inr (indicatorVec S) := by
    funext q; cases q <;> simp [indicatorVec]
  rw [h, toBits_register_content]
  congr 1
  unfold toBits indicatorBits
  congr 1
  funext i
  simp [indicatorVec]
end
end MIPRE.CL.Detyping

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.CL.Detyping
open Finset Classical
set_option linter.unusedSectionVars false
variable {T : Type*} [Fintype T] [DecidableEq T]
theorem _root_.solution {s ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Player)
    (P : T → CLFun 𝔽₂ (Fin s) ℓ) (r : ℕ)
    (u : Cost.BitStr) (hu : u.length = graphDim T + s) :
    indicatorBits ((numbered E w P).factorOfPrefix (r + 2) (ofBits (graphDim T + s) u)) =
      List.replicate (graphDim T) false ++
        indicatorBits ((selected P (select E w.toBool (graphOfBits (u.take (graphDim T))))).factorOfPrefix r
          (ofBits s (u.drop (graphDim T)))) := by
  rw [numbered, CLFun.factorOfPrefix_embed, factor_content, indicatorBits_register_content,
    graph_part_ofBits u hu, content_part_ofBits u hu]
end MIPRE.CL.Detyping
