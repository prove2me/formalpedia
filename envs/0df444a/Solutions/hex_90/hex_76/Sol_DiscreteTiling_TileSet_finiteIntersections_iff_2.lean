-- Prove2me | solution 2 for DiscreteTiling.TileSet.finiteIntersections_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:13:36.829101+00:00
-- url     : https://prove2.me/submissions/81a7e871-86a3-41b0-b2e1-f4854b84dafd

module
public import Definitions.hex_67.hex_fd.Def_AM_Mathlib_Combinatorics_Tiling_Function_Basic
public import Mathlib.Logic.Equiv.Pairwise
public import Definitions.hex_e5.hex_57.Def_AM_Mathlib_Combinatorics_Tiling_Function_Disjoint
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Pointwise
variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ιₜ ιₜ' F : Type*}
variable [FunLike F ιₜ' ιₜ] [EmbeddingLike F ιₜ' ιₜ]
open DiscreteTiling.TileSet
theorem solution {t : TileSet ps ιₜ} :
    t.FiniteIntersections ↔ ∀ x, {i | x ∈ t i}.Finite := by 
  first | exact Iff.rfl | rfl | simp
