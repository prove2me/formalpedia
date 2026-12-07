-- Prove2me | solution 2 for DiscreteTiling.TileSetFunction.toVarTileSetFunction_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:40.625962+00:00
-- url     : https://prove2.me/submissions/170a0a07-1149-4f3b-a8d7-09feb4119795

module
public import Definitions.hex_cb.hex_9c.Def_AM_Mathlib_Combinatorics_Tiling_TileSet
public import Definitions.hex_67.hex_fd.Def_AM_Mathlib_Combinatorics_Tiling_Function_Basic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Pointwise
variable {G X Y ιₚ : Type*} [Group G] [MulAction G X] [MulAction G Y]
universe u
variable {ps : Protoset G X ιₚ} {ιᵤ ιᵤ' : Type u} {ιₜ ιₜ' Eᵤ α β γ : Type*}
variable {H : Subgroup G}
variable [EquivLike Eᵤ ιᵤ' ιᵤ]
open DiscreteTiling.TileSetFunction
variable (Y)
theorem solution (f : TileSetFunction ps α H) (fab : α → β) :
    (f.comp fab).toVarTileSetFunction Y = (f.toVarTileSetFunction Y).comp fab := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
